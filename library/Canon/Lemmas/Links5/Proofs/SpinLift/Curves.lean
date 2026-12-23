/-
Tangent lifts along the lifts of simple closed curves of a hyperbolic surface.
-/
import Canon.Lemmas.Links5.Proofs.SpinLift.Deck
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Skein.FrameSign.VerticalSign
import Canon.Lemmas.Teichmuller.SecantSimple
import Canon.Models.Published5.SpinLiftFlow

/-!
# Tangent lifts along closed curves

A regular closed curve of a hyperbolic surface lifts to a regular curve of the upper half-plane.
Following its direction gives a matrix of `SL(2, ℝ)`.  When the closed curve is simple this matrix
is `-1`, if the lift is closed, or has trace at least `2`.

## Main statements

* `Links5.SpinLift.eq_neg_one_or_two_le_trace`: the matrix of a simple closed curve.
* `Links5.SpinLift.exists_lift`: the lift of a regular closed curve and its matrix.
-/

open UpperHalfPlane Teichmuller Set
open scoped Manifold ContDiff MatrixGroups

namespace Links5.SpinLift

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- A closed curve as a function of the number of turns. -/
theorem periodic {X : Type*} (γ : Circle → X) :
    Function.Periodic (fun s : ℝ => γ (Circle.exp (2 * Real.pi * s))) 1 := fun t => by
  show γ (Circle.exp (2 * Real.pi * (t + 1))) = _
  rw [mul_add, mul_one, Circle.exp_add_two_pi]

/-- **The matrix of a simple closed curve.**  For a simple closed curve of a hyperbolic surface the
tangent lift is `-1`, if the lift of the curve is closed, or has trace at least `2`. -/
theorem eq_neg_one_or_two_le_trace (h : IsUniformization Γ p) {γ : C(Circle, S)}
    (hinj : Function.Injective γ) {l : C(ℝ, ℍ)} {T : SL(2, ℝ)}
    (hl : ∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s)))
    (hc : ContDiff ℝ 1 fun t => (l t : ℂ)) (hreg : ∀ t, deriv (fun s => (l s : ℂ)) t ≠ 0)
    (hT : IsTangentLift l T) : l 1 = l 0 ∧ T = -1 ∨ l 1 ≠ l 0 ∧ 2 ≤ T 0 0 + T 1 1 := by
  obtain ⟨A, hA, hAT, hAl⟩ := exists_deck h (periodic γ) hl hc hreg hT
  have hTA : ∀ z : ℍ, T • z = A • z := fun z => by
    rcases hAT with rfl | rfl
    · rfl
    · rw [neg_smul_eq]
  have hstep : ∀ t, l (t + 1) = T • l t := fun t => by rw [hTA, hAl]
  -- the lift takes the same value at two times only if they differ by an integer
  have hint : ∀ s t, l s = l t → ∃ m : ℤ, s = t + m := fun s t e => by
    have he : γ (Circle.exp (2 * Real.pi * s)) = γ (Circle.exp (2 * Real.pi * t)) := by
      rw [← hl, ← hl, e]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hinj he)
    exact ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  by_cases h01 : l 1 = l 0
  · have hfix := h.eq_one_or_eq_neg_one hA (z := l 0) (by rw [hAl, zero_add, h01])
    refine Or.inl ⟨h01, hT.eq_neg_one hc hreg (fun t => ?_) fun s hs t ht e => ?_⟩
    · rw [hstep, hTA]
      rcases hfix with rfl | rfl
      · rw [one_smul]
      · rw [neg_smul_eq, one_smul]
    · obtain ⟨m, hm⟩ := hint s t e
      have h0 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
      have h1 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
      norm_cast at h0 h1
      rw [hm, show m = 0 by omega, Int.cast_zero, add_zero]
  · have hfree : ∀ z : ℍ, T • z ≠ z := fun z hz => h01 <| by
      rw [hTA] at hz
      rw [← zero_add (1 : ℝ), ← hAl]
      rcases h.eq_one_or_eq_neg_one hA hz with rfl | rfl
      · rw [one_smul]
      · rw [neg_smul_eq, one_smul]
    obtain ⟨ε, hε, hsec⟩ := exists_pos_isTangentLift_iff_isFrameLiftOn_secantDir hc hreg hstep
    refine Or.inr ⟨h01, isFrameLiftOn_secantDir_two_le_trace l.continuous hfree hstep
      (lt_min hε one_pos) (min_le_right ε 1) (fun t δ h0 h1 e => ?_)
      (((hsec _ (lt_min hε one_pos) (min_le_left ε 1)).2 T).1 hT)⟩
    obtain ⟨m, hm⟩ := hint _ _ e
    have hδ : δ = m := by linarith
    have h0' : (0 : ℝ) < m := hδ ▸ (lt_min hε one_pos).trans_le h0
    rw [hδ] at h1
    norm_cast at h0' h1
    rw [hδ, show m = 1 by omega, Int.cast_one, hstep] at e
    exact hfree _ e

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A regular closed curve of a hyperbolic surface lifts to a regular curve of the upper
half-plane, which has a tangent lift. -/
theorem exists_lift (h : IsUniformization Γ p) (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p)
    {γ : C(Circle, S)} (hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    ∃ (l : C(ℝ, ℍ)) (T : SL(2, ℝ)), (∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s))) ∧
      ContDiff ℝ 1 (fun t => (l t : ℂ)) ∧ (∀ t, deriv (fun s => (l s : ℂ)) t ≠ 0) ∧
      IsTangentLift l T := by
  have hcov := isCoveringMap_of_orbits Γ p h.2.1 h.2.2.1 h.2.2.2
  obtain ⟨e₀, he₀⟩ := h.2.1.surjective (γ (Circle.exp (2 * Real.pi * 0)))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨fun s : ℝ => γ (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ 0 e₀ he₀
  have hl' : ∀ s, p (l s) = γ (Circle.exp (2 * Real.pi * s)) := congrFun hl
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun s : ℝ => γ (Circle.exp (2 * Real.pi * s)) :=
    hsm.comp (contDiff_const.mul contDiff_id).contMDiff
  have hls : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ l :=
    (hp.contMDiff_comp_iff_left l.continuous).1 (hc.congr hl')
  have hlC : ContDiff ℝ ∞ fun t => (l t : ℂ) :=
    ((contMDiff_isOpenEmbedding isOpenEmbedding_coe).comp hls).contDiff
  have hreg' : ∀ t, deriv (fun s => (l s : ℂ)) t ≠ 0 := fun t h0 => by
    have h1 := (hlC.differentiable (by simp) t).hasDerivAt
    rw [h0] at h1
    have h2 := (hp.contMDiff.mdifferentiable (by simp) (l t)).hasMFDerivAt.comp t
      (Published5.SpinLiftModel.hasMFDerivAt_curve h1 l.continuous)
    rw [show p ∘ l = fun s : ℝ => γ (Circle.exp (2 * Real.pi * s)) from funext hl'] at h2
    have h3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => γ (Circle.exp (2 * Real.pi * s))) t (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) = 0 :=
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) h2.mfderiv).trans
        ((congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p (l t)) (smul_zero (1 : ℝ))).trans (map_zero _))
    rw [Skein.mfderiv_comp_two_pi_mul (hsm.mdifferentiableAt (by simp)), smul_eq_zero] at h3
    exact hreg _ (ContinuousLinearMap.ext_ring (h3.resolve_left Real.two_pi_pos.ne'))
  obtain ⟨T, hT⟩ := exists_isFrameLiftOn zero_le_one l.continuous.continuousOn
    (hlC.continuous_deriv (by simp)).continuousOn fun t _ => hreg' t
  exact ⟨l, T, hl', hlC.of_le (by simp), hreg', (isTangentLift_iff_isFrameLiftOn l T).2 hT⟩

end Links5.SpinLift
