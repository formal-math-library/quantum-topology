/-
Matchings of ends by integral changes of coordinates are linear.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Data

/-!
# Integral changes of the coordinates of the tori

An integral matrix of determinant one acting on the torus is, in exponential coordinates, a
linear map keeping the coordinate along the end and the periods.  So matchings by such changes
are linear.

## Main results

* `SeibergWitten.TorsionSide.EndMatching.exists_isLinear_of_slope`
-/

noncomputable section

namespace SeibergWitten.TorsionSide.EndMatching

/-- **Matchings by integral matrices are linear.** -/
theorem exists_isLinear_of_slope {E M : TorusManifold} (F : EndMatching E M)
    (hF : ∀ i, ∃ (p q r s : ℤ) (h : s * p - q * r = 1),
      F.torusMap i = slopeDiffeomorph p q r s h) :
    ∃ L, F.IsLinear L := by
  choose p q r s h hφ using hF
  have hR : ∀ i, (s i : ℝ) * p i - q i * r i = 1 := fun i => by exact_mod_cast h i
  let L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) := fun i =>
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun y => ![s i * y 0 + q i * y 1, r i * y 0 + p i * y 1, y 2]
        map_add' := fun y z => by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c y => by ext j; fin_cases j <;> simp <;> ring
        invFun := fun y => ![p i * y 0 - q i * y 1, -r i * y 0 + s i * y 1, y 2]
        left_inv := fun y => by
          ext j
          fin_cases j
          · simp; linear_combination y 0 * hR i
          · simp; linear_combination y 1 * hR i
          · simp
        right_inv := fun y => by
          ext j
          fin_cases j
          · simp; linear_combination y 0 * hR i
          · simp; linear_combination y 1 * hR i
          · simp }
  refine ⟨L, ⟨fun i y => rfl, fun i k =>
    ⟨(s i * k.1 + q i * k.2, r i * k.1 + p i * k.2), ?_⟩, fun i y => ?_⟩⟩
  · ext j
    fin_cases j <;> simp [L]
  · rw [hφ]
    show slopeDiffeomorph _ _ _ _ _
      (Circle.exp (2 * Real.pi * y 0), Circle.exp (2 * Real.pi * y 1)) = _
    rw [slopeDiffeomorph_exp]
    simp only [torusCover, L, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk]
    exact Prod.ext (congrArg Circle.exp (by show _ = _; simp; ring))
      (congrArg Circle.exp (by show _ = _; simp; ring))

end SeibergWitten.TorsionSide.EndMatching

end
