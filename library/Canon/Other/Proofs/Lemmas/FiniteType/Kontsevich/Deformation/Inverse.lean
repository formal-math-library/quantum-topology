import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The parameter as a function of the height

A height `G (u, s)` with non-vanishing derivative in `s` on an interval can be solved for `s` as a
smooth function of `u` and the level.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

/-- The change of variable `(u, s) ↦ (u, G (u, s))`. -/
def levelMap (G : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1, G x)

/-- A linear map of the plane that fixes the first coordinate and has non-zero second diagonal
entry, as an equivalence. -/
def shearEquiv (D : ℝ × ℝ →L[ℝ] ℝ) (h : D (0, 1) ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (LinearEquiv.ofLinearMap ((LinearMap.fst ℝ ℝ ℝ).prod D.toLinearMap)
    ((LinearMap.fst ℝ ℝ ℝ).prod
      ((D (0, 1))⁻¹ • (LinearMap.snd ℝ ℝ ℝ - (D (1, 0)) • LinearMap.fst ℝ ℝ ℝ)))
    (LinearMap.ext fun x => by
      have hx : ∀ y : ℝ × ℝ, D y = y.1 * D (1, 0) + y.2 * D (0, 1) := fun y => by
        conv_lhs => rw [show y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) by simp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine Prod.ext rfl ?_
      show D (x.1, (D (0, 1))⁻¹ * (x.2 - D (1, 0) * x.1)) = x.2
      rw [hx]
      field_simp
      ring)
    (LinearMap.ext fun x => by
      have hx : ∀ y : ℝ × ℝ, D y = y.1 * D (1, 0) + y.2 * D (0, 1) := fun y => by
        conv_lhs => rw [show y = y.1 • ((1, 0) : ℝ × ℝ) + y.2 • ((0, 1) : ℝ × ℝ) by simp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine Prod.ext rfl ?_
      show (D (0, 1))⁻¹ * (D x - D (1, 0) * x.1) = x.2
      rw [hx x]
      field_simp
      ring)).toContinuousLinearEquiv

/-- A chosen parameter at each level of a height with non-vanishing slope is as smooth as the
height. -/
theorem contDiffAt_parameter {k : ℕ∞ω} (hk : k ≠ 0) {G : ℝ × ℝ → ℝ} {U : Set ℝ} {l r : ℝ}
    (hU : IsOpen U) (hG : ∀ u ∈ U, ∀ s ∈ Ioo l r, ContDiffAt ℝ k G (u, s))
    (hslope : ∀ u ∈ U, ∀ s ∈ Ioo l r, fderiv ℝ G (u, s) (0, 1) ≠ 0) {σ : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hy : y.1 ∈ U) (hσ : ∀ᶠ z in 𝓝 y, σ z ∈ Ioo l r ∧ G (z.1, σ z) = z.2) :
    ContDiffAt ℝ k σ y := by
  obtain ⟨hmem, heq⟩ := hσ.self_of_nhds
  set x : ℝ × ℝ := (y.1, σ y)
  have hGx : ContDiffAt ℝ k G x := hG _ hy _ hmem
  have hΦ : ContDiffAt ℝ k (levelMap G) x := contDiffAt_fst.prodMk hGx
  have hD : HasFDerivAt (levelMap G)
      (shearEquiv (fderiv ℝ G x) (hslope _ hy _ hmem) : ℝ × ℝ →L[ℝ] ℝ × ℝ) x :=
    (hasFDerivAt_fst.prodMk (hGx.differentiableAt hk).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hxy : levelMap G x = y := Prod.ext rfl heq
  have hloc := hΦ.to_localInverse hD hk
  rw [hxy] at hloc
  have hinv : hΦ.localInverse hD hk y = x := by
    simpa [hxy] using hΦ.localInverse_apply_image hD hk
  have hright : ∀ᶠ z in 𝓝 y, levelMap G (hΦ.localInverse hD hk z) = z := by
    simpa [hxy, ContDiffAt.localInverse] using
      (hΦ.hasStrictFDerivAt' hD hk).eventually_right_inverse
  have hnear : ∀ᶠ z in 𝓝 y, hΦ.localInverse hD hk z ∈ U ×ˢ Ioo l r :=
    hloc.continuousAt.eventually ((hU.prod isOpen_Ioo).mem_nhds (by rw [hinv]; exact ⟨hy, hmem⟩))
  refine (contDiffAt_snd.comp y hloc).congr_of_eventuallyEq ?_
  filter_upwards [hσ, hright, hnear] with z ⟨hzm, hze⟩ hzr hzn
  set p := hΦ.localInverse hD hk z
  have hp1 : p.1 = z.1 := congrArg Prod.fst (a₁ := levelMap G p) hzr
  have hp2 : G (z.1, p.2) = z.2 := by rw [← hp1]; exact congrArg Prod.snd (a₁ := levelMap G p) hzr
  have hd : ∀ s ∈ Ioo l r, HasDerivAt (fun s => G (z.1, s)) (fderiv ℝ G (z.1, s) (0, 1)) s :=
    fun s hs => ((hG _ (hp1 ▸ hzn.1) s hs).differentiableAt hk).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s z.1).prodMk (hasDerivAt_id s))
  rcases lt_trichotomy (σ z) p.2 with h | h | h
  · obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero h
      (fun s hs => (hd s ⟨hzm.1.trans_le hs.1, hs.2.trans_lt
          hzn.2.2⟩).continuousAt.continuousWithinAt)
      (hze.trans hp2.symm) fun s hs => hd s ⟨hzm.1.trans hs.1, hs.2.trans hzn.2.2⟩
    exact absurd hs0 (hslope _ (hp1 ▸ hzn.1) s ⟨hzm.1.trans hs.1, hs.2.trans hzn.2.2⟩)
  · exact h
  · obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero h
      (fun s hs => (hd s ⟨hzn.2.1.trans_le hs.1, hs.2.trans_lt
          hzm.2⟩).continuousAt.continuousWithinAt)
      (hp2.trans hze.symm) fun s hs => hd s ⟨hzn.2.1.trans hs.1, hs.2.trans hzm.2⟩
    exact absurd hs0 (hslope _ (hp1 ▸ hzn.1) s ⟨hzn.2.1.trans hs.1, hs.2.trans hzm.2⟩)

end Canon.Kontsevich
