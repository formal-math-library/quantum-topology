import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal

/-!
# Cells of a multi-simplex cut in one direction

If a multi-simplex is cut in one direction into a front and a back part, its cells are those of
the front part and those of the back part.
-/

open CategoryTheory Simplicial

namespace Canon.MultiSimplex

variable {m : ℕ}

/-- A cut in direction `i` splits the cells into those of the two parts. -/
theorem exists_cellEquiv_of_cut {a aF aB : MultiSimplex m} (i : Fin m) (gF : aF ⟶ a) (gB : aB ⟶ a)
    (hF : ∀ j x, ((gF j).toOrderHom x).val = x.val)
    (hB : ∀ j x, ((gB j).toOrderHom x).val = (if j = i then (aF i).len else 0) + x.val)
    (hi : (a i).len = (aF i).len + (aB i).len)
    (hne : ∀ j, j ≠ i → (aF j).len = (a j).len ∧ (aB j).len = (a j).len) :
    ∃ e : Cell aF ⊕ Cell aB ≃ Cell a, (∀ c, cellMap (e (.inl c)) = cellMap c ≫ gF) ∧
      ∀ c, cellMap (e (.inr c)) = cellMap c ≫ gB := by
  let shift (j : Fin m) : ℕ := if j = i then (aF i).len else 0
  have hlF : ∀ (c : Cell aF) j, (c j).val < (a j).len := fun c j ↦ by
    by_cases h : j = i
    · subst h; have := (c j).isLt; omega
    · exact (hne j h).1 ▸ (c j).isLt
  have hlB : ∀ (c : Cell aB) j, shift j + (c j).val < (a j).len := fun c j ↦ by
    by_cases h : j = i
    · subst h; have := (c j).isLt; simp [shift]; omega
    · simpa [shift, h] using (hne j h).2 ▸ (c j).isLt
  let f : Cell aF ⊕ Cell aB → Cell a :=
    Sum.elim (fun c j ↦ ⟨c j, hlF c j⟩) fun c j ↦ ⟨shift j + (c j).val, hlB c j⟩
  have hfl : ∀ c j, (f (.inl c) j).val = (c j).val := fun _ _ ↦ rfl
  have hfr : ∀ c j, (f (.inr c) j).val = shift j + (c j).val := fun _ _ ↦ rfl
  have hf : Function.Bijective f := by
    constructor
    · rintro (c | c) (c' | c') h
      · exact congrArg _ (funext fun j ↦ Fin.ext
          ((hfl c j).symm.trans ((congrArg (fun d : Cell a ↦ (d j).val) h).trans (hfl c' j))))
      · have := congrArg (fun d : Cell a ↦ (d i).val) h
        simp [hfl, hfr, shift] at this
        have := (c i).isLt
        omega
      · have := congrArg (fun d : Cell a ↦ (d i).val) h
        simp [hfl, hfr, shift] at this
        have := (c' i).isLt
        omega
      · exact congrArg _ (funext fun j ↦ Fin.ext (Nat.add_left_cancel
          ((hfr c j).symm.trans ((congrArg (fun d : Cell a ↦ (d j).val) h).trans (hfr c' j)))))
    · intro d
      by_cases h : (d i).val < (aF i).len
      · refine ⟨.inl fun j ↦ ⟨(d j).val, ?_⟩, funext fun j ↦ Fin.ext rfl⟩
        by_cases hj : j = i
        · subst hj; exact h
        · exact lt_of_lt_of_eq (d j).isLt (hne j hj).1.symm
      · refine ⟨.inr fun j ↦ ⟨(d j).val - shift j, ?_⟩,
          funext fun j ↦ Fin.ext ((hfr _ j).trans ?_)⟩
        · by_cases hj : j = i
          · subst hj; have := (d j).isLt; simp [shift]; omega
          · simpa [shift, hj] using lt_of_lt_of_eq (d j).isLt (hne j hj).2.symm
        · show shift j + ((d j).val - shift j) = _
          by_cases hj : j = i
          · subst hj; simp [shift]; omega
          · simp [shift, hj]
  refine ⟨Equiv.ofBijective f hf, fun c ↦ ?_, fun c ↦ ?_⟩ <;>
    funext j <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun (x : Fin 2) ↦
      Fin.ext ?_))
  · refine Eq.trans ?_ (hF j _).symm
    fin_cases x <;> rfl
  · refine Eq.trans ?_ (hB j _).symm
    fin_cases x
    · rfl
    · exact Nat.add_assoc _ _ _

end Canon.MultiSimplex
