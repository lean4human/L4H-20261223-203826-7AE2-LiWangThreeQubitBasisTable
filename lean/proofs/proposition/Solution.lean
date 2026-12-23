import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro x y
  have hx : x = ![x 0, x 1, x 2] := by
    funext i
    fin_cases i <;> rfl
  have hy : y = ![y 0, y 1, y 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, hy]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> decide
