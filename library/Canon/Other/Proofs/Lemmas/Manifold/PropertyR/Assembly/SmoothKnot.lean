import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.SmoothTube
import Canon.Other.Proofs.Lemmas.Knot.SmoothKnotInSpace
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# A tame knot is ambient isotopic to a knot in space

A motion makes a tube of a tame knot smooth, so its core is a smooth knot of the sphere, and a
turn takes a point off it to the north pole.

## Main results

* `Canon.IsSmoothTube.isSmoothKnot_tubeCore`
* `Canon.IsTameKnot.exists_knot_areAmbientIsotopic`
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff Real

namespace Canon

open SphereThree

attribute [local instance] finrank_real_complex_fact'

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The core of a smooth tube is a smooth knot of the sphere. -/
theorem IsSmoothTube.isSmoothKnot_tubeCore {τ : SolidTorus → SphereThree} (hτ : IsSmoothTube τ) :
    IsSmoothKnot (tubeCore τ) := by
  obtain ⟨f, hf, hs, hi, hfτ⟩ := hτ
  let q : ℝ × ℂ → Circle × ℂ := fun p => (Circle.exp p.1, p.2)
  have hq : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ q := by
    have h := (TQFT.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  let c : ℝ → ℝ × ℂ := fun t => (2 * π * t, 0)
  let γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (f (q (c t))).1
  have hc : ∀ t, HasDerivAt c ((2 * π, 0) : ℝ × ℂ) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (2 * π)).prodMk (hasDerivAt_const t (0 : ℂ))
  have hγ : ContDiff ℝ ∞ γ := contMDiff_iff_contDiff.1 <|
    (contMDiff_coe_sphere.comp (hs.comp hq.contMDiff)).comp
      (ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ c))
  have hne : ∀ t, deriv γ t ≠ 0 := fun t e => by
    have hF := ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (f (q (c t))))
      |>.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp (c t)
      ((hs (q (c t))).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0) |>.hasMFDerivAt.comp (c t)
        ((hq.contMDiff (c t)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt)
    have h1 := (hasMFDerivAt_iff_hasFDerivAt.1 hF).comp_hasDerivAt t (hc t)
    replace h1 := h1.deriv.symm.trans e
    have h2 := injective_mvfderiv_subtypeVal_sphere (n := 3) (f (q (c t)))
      (h1.trans (map_zero _).symm)
    have h3 := hi (q (c t)) (h2.trans (map_zero _).symm)
    have h4 := ((hq (c t)).mfderivToContinuousLinearEquiv (by simp)).injective
      (h3.trans (map_zero _).symm)
    exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (congrArg Prod.fst h4)
  refine ⟨γ, hγ, fun t => ?_, hne, fun s t e => ?_, ?_⟩
  · simp [γ, q, c, mul_add]
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hf.injective (Subtype.ext e)))
    exact ⟨-m, by push_cast; nlinarith [Real.pi_pos]⟩
  · ext y
    simp only [tubeCore, mem_image, mem_range, comp_apply, γ, q, c]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      refine ⟨s / (2 * π), ?_⟩
      rw [hfτ, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
      simp [SolidTorus.core]
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨Circle.exp (2 * π * t), rfl⟩, by simp [hfτ, SolidTorus.core]⟩

/-- A tame knot of the sphere is ambient isotopic to a knot in space. -/
theorem IsTameKnot.exists_knot_areAmbientIsotopic {K : Set SphereThree} (hK : IsTameKnot K) :
    ∃ L : Knot, AreAmbientIsotopic K L.1.sphereImage := by
  obtain ⟨τ, ⟨f, hf, hfτ⟩, rfl⟩ := hK
  obtain ⟨Φ, hΦ, r, -, hsm⟩ := IsTube.exists_isSmoothTube Smoothing.handleStraightens hf
  have hcore : tubeCore (fun p : SolidTorus => Φ (f (squeezeTube r (squeezeTube 1 (p.1, p.2))))) =
      Φ '' tubeCore τ := by
    rw [tubeCore, tubeCore, ← range_comp]
    exact congrArg range (funext fun z => by simp [hfτ, SolidTorus.core])
  obtain ⟨L, hL⟩ := hsm.isSmoothKnot_tubeCore.exists_knot_areAmbientIsotopic
  exact ⟨L, AreAmbientIsotopic.trans ⟨Φ, hΦ, hcore.symm⟩ hL⟩

end Canon
