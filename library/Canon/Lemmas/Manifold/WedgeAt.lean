import Canon.Lemmas.FurtherNotions.TopologicalWedge

/-!
# Values of the wedge product of two 2-forms

## Main results

* `Manifold.wedgeAt_two_two`: the sum over the six shuffles.
-/

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The signed sum over the permutations of four letters, written out. -/
theorem sum_perm_four (F : (Fin 4 → Fin 4) → ℂ) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) * F σ =
      F ![0, 1, 2, 3] - F ![0, 1, 3, 2] - F ![0, 2, 1, 3] + F ![0, 2, 3, 1] + F ![0, 3, 1, 2] -
      F ![0, 3, 2, 1] - F ![1, 0, 2, 3] + F ![1, 0, 3, 2] + F ![1, 2, 0, 3] - F ![1, 2, 3, 0] -
      F ![1, 3, 0, 2] + F ![1, 3, 2, 0] + F ![2, 0, 1, 3] - F ![2, 0, 3, 1] - F ![2, 1, 0, 3] +
      F ![2, 1, 3, 0] + F ![2, 3, 0, 1] - F ![2, 3, 1, 0] - F ![3, 0, 1, 2] + F ![3, 0, 2, 1] +
      F ![3, 1, 0, 2] - F ![3, 1, 2, 0] - F ![3, 2, 0, 1] + F ![3, 2, 1, 0] := by
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 3)).symm, Fintype.sum_prod_type]
  simp only [← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 2)).symm,
    ← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := 1)).symm, Fintype.sum_prod_type,
    Fintype.sum_unique, Fin.sum_univ_succ]
  have e : ∀ s : Equiv.Perm (Fin 4), F s =
      F ![s 0, s (Fin.succ 0), s (Fin.succ 0).succ, s ((Fin.succ 0).succ).succ] := fun s => by
    congr 1; funext i; fin_cases i <;> rfl
  simp only [e, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.Perm.decomposeFin.symm_sign]
  simp [Equiv.swap_apply_def, Fin.ext_iff]
  ring

/-- The wedge product of two 2-forms on four vectors is the sum over the six shuffles. -/
theorem wedgeAt_two_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f g : E [⋀^Fin 2]→L[ℝ] ℂ) (a b c d : E) :
    wedgeAt f g ![a, b, c, d] = f ![a, b] * g ![c, d] - f ![a, c] * g ![b, d] +
      f ![a, d] * g ![b, c] + f ![b, c] * g ![a, d] - f ![b, d] * g ![a, c] +
      f ![c, d] * g ![a, b] := by
  have hs : ∀ (h : E [⋀^Fin 2]→L[ℝ] ℂ) (x y : E), h ![y, x] = -h ![x, y] := fun h x y => by
    have := h.toAlternatingMap.map_swap ![x, y] (i := 0) (j := 1) (by decide)
    rw [show (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] from by
      funext i; fin_cases i <;> rfl] at this
    exact this
  have hf : ∀ (h : E [⋀^Fin 2]→L[ℝ] ℂ) (w : Fin 2 → E), h w = h ![w 0, w 1] := fun h w => by
    congr 1; funext i; fin_cases i <;> rfl
  rw [FurtherNotions.TopologicalWedge.wedgeAt_apply, FurtherNotions.TopologicalWedge.signedSum]
  have key := sum_perm_four fun t =>
    f ![![a, b, c, d] (t 0), ![a, b, c, d] (t 1)] * g ![![a, b, c, d] (t 2), ![a, b, c, d] (t 3)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at key
  rw [hs f a b, hs f a c, hs f a d, hs f b c, hs f b d, hs f c d,
    hs g a b, hs g a c, hs g a d, hs g b c, hs g b d, hs g c d] at key
  refine Eq.trans (b := ((Nat.factorial 2 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ • _)
    (congrArg _ (Eq.trans (Finset.sum_congr rfl fun t _ => ?_) key)) ?_
  · rw [Units.smul_def, zsmul_eq_mul, hf f, hf g]
    rfl
  · simp [Complex.real_smul]
    ring

end Manifold

end
