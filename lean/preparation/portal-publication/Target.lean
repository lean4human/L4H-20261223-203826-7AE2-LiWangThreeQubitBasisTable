import Mathlib

abbrev LiWangW_ThreeLabel := Fin 3 → Bool

def LiWangW_code (x : LiWangW_ThreeLabel) : ℕ :=
  (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0)

def LiWangW_threeTable (x : LiWangW_ThreeLabel) : List (ℕ × ℤ) :=
  match LiWangW_code x with
  | 0 => [(1, 1), (2, 1), (4, 1)]
  | 1 => [(0, 1), (3, -1), (5, -1)]
  | 2 => [(3, 1), (0, 1), (6, -1)]
  | 3 => [(2, 1), (1, -1), (7, 1)]
  | 4 => [(5, 1), (6, 1), (0, 1)]
  | 5 => [(4, 1), (7, -1), (1, -1)]
  | 6 => [(7, 1), (4, 1), (2, -1)]
  | 7 => [(6, 1), (5, -1), (3, 1)]
  | _ => []

def LiWangW_flipThree (j : Fin 3) (x : LiWangW_ThreeLabel) : LiWangW_ThreeLabel :=
  fun i => if i = j then !(x i) else x i

def LiWangW_zSign (j : Fin 3) (x : LiWangW_ThreeLabel) : ℤ :=
  if x j then -1 else 1

/-- The actual three-qubit column table agrees with its generating Pauli sum. -/
def wishpool_target_prop : Prop :=
  ∀ x y : LiWangW_ThreeLabel,
    (((LiWangW_threeTable x).map fun e => if e.1 = LiWangW_code y then e.2 else 0).sum) =
      (if y = LiWangW_flipThree 0 x then 1 else 0) +
      (if y = LiWangW_flipThree 1 x then LiWangW_zSign 0 x else 0) +
      (if y = LiWangW_flipThree 2 x then LiWangW_zSign 0 x * LiWangW_zSign 1 x else 0)

