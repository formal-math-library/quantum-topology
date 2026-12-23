/-
Positive tubes of period one turn around a link of space.
-/
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSubdivisionLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedField

/-!
# Positive tubes around a link

A link of space has disjoint tubes missing a given closed set, parametrised by an angle of period
`2π` along the link and preserving the orientation of space.

## Main results

* `SeibergWitten.TorsionSide.exists_positive_tubes`: the tubes.
-/

open scoped ContDiff
open Set Function

noncomputable section

namespace SeibergWitten.TorsionSide

open Canon (tripleProduct)

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- **Positive tubes.**  Around a link disjoint from a closed set there are disjoint tubes off it
of period `2π` along the components, with positive differentials. -/
theorem exists_positive_tubes (C : Canon.Link) {F : Set E3} (hF : IsClosed F)
    (hd : Disjoint C.image F) :
    ∃ T : Fin C.numComponents → ℝ × ℂ → E3,
      (∀ l, ContDiff ℝ ∞ (T l)) ∧ (∀ l t z, T l (t + 2 * Real.pi, z) = T l (t, z)) ∧
      (∀ l p, Bijective (fderiv ℝ (T l) p)) ∧
      (∀ l l' p q, T l p = T l' q →
        l = l' ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)) ∧
      (∀ l t, T l (t, 0) = C.curve l (t / (2 * Real.pi))) ∧ (∀ l p, T l p ∉ F) ∧
      ∀ l p, 0 < tripleProduct (fderiv ℝ (T l) p (Manifold3.realComplexBasis 0))
        (fderiv ℝ (T l) p (Manifold3.realComplexBasis 1))
        (fderiv ℝ (T l) p (Manifold3.realComplexBasis 2)) := by
  obtain ⟨τ, hτ, hτF⟩ := C.exists_isOpenTubeFamily_notMem hF hd
  have h2 : (2 * Real.pi) ≠ 0 := by positivity
  let b := Manifold3.realComplexBasis
  let δ : Fin C.numComponents → ℝ × ℂ → ℝ := fun l p =>
    tripleProduct (fderiv ℝ (τ l) p (b 0)) (fderiv ℝ (τ l) p (b 1)) (fderiv ℝ (τ l) p (b 2))
  have hδne : ∀ l p, δ l p ≠ 0 := fun l p =>
    Canon.tripleProduct_ne_zero_of_linearIndependent (by
      have h := b.linearIndependent.map' (fderiv ℝ (τ l) p).toLinearMap
        (LinearMap.ker_eq_bot.2 (hτ.deriv_bijective l p).1)
      rwa [show ⇑(fderiv ℝ (τ l) p).toLinearMap ∘ ⇑b = ![fderiv ℝ (τ l) p (b 0),
          fderiv ℝ (τ l) p (b 1), fderiv ℝ (τ l) p (b 2)] from
        funext fun i => by fin_cases i <;> rfl] at h)
  have hδc : ∀ l, Continuous (δ l) := fun l => by
    have hc : ∀ v, Continuous fun p => fderiv ℝ (τ l) p v := fun v =>
      ((hτ.smooth l).continuous_fderiv (by simp)).clm_apply continuous_const
    have := hc (b 0)
    have := hc (b 1)
    have := hc (b 2)
    simp only [δ, tripleProduct, Matrix.det_fin_three]
    simp
    fun_prop
  -- the sign of a tube is constant
  have hsign : ∀ l, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ p, 0 < s * δ l p := by
    intro l
    have key : ∀ p, 0 < δ l 0 * δ l p := fun p => by
      by_contra! h
      obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ 0)
        (continuous_const.mul (hδc l)).continuousOn
        (show (0 : ℝ) ∈ Icc (δ l 0 * δ l p) (δ l 0 * δ l 0) from ⟨h, mul_self_nonneg _⟩)
      exact mul_ne_zero (hδne l 0) (hδne l x) hx
    rcases (hδne l 0).lt_or_gt with h | h
    · exact ⟨-1, Or.inr rfl, fun p => by nlinarith [key p]⟩
    · exact ⟨1, Or.inl rfl, fun p => by nlinarith [key p]⟩
  choose s hs hspos using hsign
  let J : Fin C.numComponents → ℝ × ℂ → ℝ × ℂ := fun l p =>
    (p.1 / (2 * Real.pi), ⟨p.2.re, s l * p.2.im⟩)
  let D : Fin C.numComponents → (ℝ × ℂ) →L[ℝ] ℝ × ℂ := fun l =>
    (((2 * Real.pi)⁻¹ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight (1 : ℂ) +
        (s l • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).smulRight Complex.I)
  have hJD : ∀ l p, J l p = D l p := fun l p => by
    refine Prod.ext (div_eq_inv_mul _ _) (Complex.ext ?_ ?_) <;> simp [J, D]
  have hJ : ∀ l p, HasFDerivAt (J l) (D l) p := fun l p => by
    rw [show J l = D l from funext (hJD l)]
    exact (D l).hasFDerivAt
  have hsne : ∀ l, s l ≠ 0 := fun l => by rcases hs l with h | h <;> simp [h]
  have hDbij : ∀ l, Bijective (D l) := fun l => by
    have hinj : Injective (D l) := fun p q h => by
      rw [← hJD, ← hJD] at h
      simp only [J, Prod.mk.injEq, Complex.mk.injEq, div_left_inj' h2,
        mul_right_inj' (hsne l)] at h
      exact Prod.ext h.1 (Complex.ext h.2.1 h.2.2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (D l).toLinearMap)).1 hinj⟩
  have hd' : ∀ l p, fderiv ℝ (fun p => τ l (J l p)) p = (fderiv ℝ (τ l) (J l p)).comp (D l) :=
    fun l p => (((hτ.smooth l).differentiable (by simp) _).hasFDerivAt.comp p (hJ l p)).fderiv
  refine ⟨fun l p => τ l (J l p), fun l => ?_, fun l t z => ?_, fun l p => ?_,
    fun l l' p q e => ?_, fun l t => ?_, fun l p => hτF l _, fun l p => ?_⟩
  · show ContDiff ℝ ∞ fun p => τ l (J l p)
    rw [show (fun p => τ l (J l p)) = τ l ∘ D l from funext fun p => congrArg (τ l) (hJD l p)]
    exact (hτ.smooth l).comp (D l).contDiff
  · show τ l _ = τ l _
    rw [show J l (t + 2 * Real.pi, z) = ((J l (t, z)).1 + 1, (J l (t, z)).2) from
      Prod.ext (by simp [J, add_div, h2]) rfl]
    exact hτ.periodic l _ _
  · show Bijective (fderiv ℝ (fun p => τ l (J l p)) p)
    rw [hd']
    exact (hτ.deriv_bijective l _).comp (hDbij l)
  · obtain ⟨rfl, hz, k, hk⟩ := hτ.eq_imp l l' _ _ e
    refine ⟨rfl, ?_, -k, ?_⟩
    · simp only [J, Complex.mk.injEq, mul_right_inj' (hsne l)] at hz
      exact Complex.ext hz.1 hz.2
    · simp only [J] at hk
      field_simp at hk
      push_cast
      linarith
  · show τ l _ = _
    rw [show J l (t, 0) = (t / (2 * Real.pi), 0) from Prod.ext rfl (Complex.ext rfl (by simp [J]))]
    exact hτ.core l _
  · have e0 : D l (b 0) = (2 * Real.pi)⁻¹ • b 0 := by
      simp [D, b, Manifold3.realComplexBasis_zero]
    have e1 : D l (b 1) = b 1 := by
      simp [D, b, Manifold3.realComplexBasis_one]
    have e2 : D l (b 2) = s l • b 2 := by
      simp [D, b, Manifold3.realComplexBasis_two, Complex.real_smul]
    show 0 < tripleProduct (fderiv ℝ (fun p => τ l (J l p)) p _)
      (fderiv ℝ (fun p => τ l (J l p)) p _) (fderiv ℝ (fun p => τ l (J l p)) p _)
    rw [hd']
    simp only [ContinuousLinearMap.comp_apply, show D l (Manifold3.realComplexBasis 0) = _ from e0,
      show D l (Manifold3.realComplexBasis 1) = _ from e1,
      show D l (Manifold3.realComplexBasis 2) = _ from e2, map_smul]
    have h := mul_pos (inv_pos.2 Real.two_pi_pos) (hspos l (J l p))
    refine lt_of_lt_of_eq h ?_
    simp only [δ, b, tripleProduct, Matrix.det_fin_three]
    simp
    ring

end SeibergWitten.TorsionSide
