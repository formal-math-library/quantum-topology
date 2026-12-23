/-
Retractions onto patches of surfaces, and the displacements of moving patches.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The displacements of a moving patch of a surface

A smooth map of an open set of the plane into a vector space with injective differential at a
point has near this point a smooth left inverse `r`, defined on an open set of the vector space.
When the patch moves, the point `y` of the vector space is displaced as the point of the patch
with the parameters `r y` is.  At a hyperplane which the patch crosses along a line of its
parameters, and transversally, `r` can be chosen to carry the hyperplane to this line; so the
displacements vanish on the hyperplane if the line does not move.

## Main results

* `Skein.exists_retraction_of_patch`: the left inverse, compatible with a given linear projection.
* `Skein.exists_displacement_of_patch`: the displacements.
-/

open scoped ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A retraction onto a patch of a surface.**  Let `f` be a smooth map of an open set of the
plane into a vector space and `P` a linear map to the plane which is injective on the image of the
differential of `f` at `q₀`.  Then near `q₀` the map `f` has a smooth left inverse `r`, defined on
an open set, with `P (f (r y)) = P y`. -/
theorem exists_retraction_of_patch {f : ℝ × ℝ → E} {V : Set (ℝ × ℝ)} (hV : IsOpen V) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ V) (hf : ContDiffOn ℝ ∞ f V) (P : E →L[ℝ] ℝ × ℝ)
    (hP : Injective (P ∘ fderiv ℝ f q₀)) :
    ∃ (r : E → ℝ × ℝ) (O : Set E) (Q : Set (ℝ × ℝ)), IsOpen O ∧ IsOpen Q ∧ q₀ ∈ Q ∧ Q ⊆ V ∧
      ContDiffOn ℝ ∞ r O ∧ (∀ q ∈ Q, f q ∈ O ∧ r (f q) = q) ∧
      ∀ y ∈ O, r y ∈ Q ∧ P (f (r y)) = P y := by
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofInjectiveEndo ((P.comp (fderiv ℝ f q₀) : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
      ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) hP).toContinuousLinearEquiv
  have hA : HasFDerivAt (fun q => P (f q)) (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) q₀ := by
    have h1 := ((hf.contDiffAt (hV.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
    refine (P.hasFDerivAt.comp q₀ h1).congr_fderiv ?_
    ext <;> rfl
  obtain ⟨Γ, hqΓ, hΓV, hΓG, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hV hq₀
    (P.contDiff.comp_contDiffOn hf) hA
  refine ⟨fun y => Γ.symm (P y), P ⁻¹' Γ.target, Γ.source, Γ.open_target.preimage P.continuous,
    Γ.open_source, hqΓ, hΓV, hΓs.comp P.contDiff.contDiffOn fun y hy => hy, fun q hq => ?_,
    fun y hy => ⟨Γ.map_target hy, ?_⟩⟩
  · have e : P (f q) = Γ q := (hΓG q).symm
    refine ⟨?_, ?_⟩
    · show P (f q) ∈ Γ.target
      rw [e]
      exact Γ.map_source hq
    · show Γ.symm (P (f q)) = q
      rw [e, Γ.left_inv hq]
  · exact (hΓG _).symm.trans (Γ.right_inv hy)

/-- **The displacements of a moving patch.**  Let `c (w, q)` be a family of maps of an open set `V`
of the plane into a vector space, smooth for the times `|w| < δ`, with injective differential at
`q₀` at the time `0`, and `ℓ` a linear functional.  Suppose that either `ℓ` is positive at the point
`c (0, q₀)`, or the line of the parameters `(q₀.1, t)` lies on the hyperplane `ℓ = 0` and does not
move, and the patch crosses the hyperplane transversally at `q₀`.  Then near `q₀` the motion is
given by displacements `d (w, y)` of the vector space which vanish for `w = 0` and on the
hyperplane `ℓ = 0`. -/
theorem exists_displacement_of_patch [FiniteDimensional ℝ E] {c : ℝ × ℝ × ℝ → E} {δ : ℝ}
    (hδ : 0 < δ) {V : Set (ℝ × ℝ)} (hV : IsOpen V) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ V)
    (hc : ContDiffOn ℝ ∞ c (Ioo (-δ) δ ×ˢ V))
    (hinj : Injective (fderiv ℝ (fun q => c (0, q)) q₀)) (ℓ : E →L[ℝ] ℝ)
    (hℓ : 0 < ℓ (c (0, q₀)) ∨ ((∀ w ∈ Ioo (-δ) δ, ∀ t, (q₀.1, t) ∈ V →
      ℓ (c (w, q₀.1, t)) = 0 ∧ c (w, q₀.1, t) = c (0, q₀.1, t)) ∧
      ℓ (fderiv ℝ (fun q => c (0, q)) q₀ (1, 0)) ≠ 0)) :
    ∃ (d : ℝ × E → E) (O : Set E) (Q : Set (ℝ × ℝ)), IsOpen O ∧ IsOpen Q ∧ q₀ ∈ Q ∧ Q ⊆ V ∧
      ContDiffOn ℝ ∞ d (Ioo (-δ) δ ×ˢ O) ∧ (∀ y, d (0, y) = 0) ∧
      (∀ w ∈ Ioo (-δ) δ, ∀ y ∈ O, ℓ y = 0 → d (w, y) = 0) ∧
      ∀ q ∈ Q, c (0, q) ∈ O ∧ ∀ w, c (w, q) = c (0, q) + d (w, c (0, q)) := by
  have h0δ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hf : ContDiffOn ℝ ∞ (fun q => c (0, q)) V :=
    hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun q hq => ⟨h0δ, hq⟩
  -- a retraction gives displacements
  have key : ∀ (r : E → ℝ × ℝ) (O : Set E) (Q : Set (ℝ × ℝ)), IsOpen O → IsOpen Q → q₀ ∈ Q →
      Q ⊆ V → ContDiffOn ℝ ∞ r O → (∀ q ∈ Q, c (0, q) ∈ O ∧ r (c (0, q)) = q) →
      (∀ y ∈ O, r y ∈ Q) → (∀ w ∈ Ioo (-δ) δ, ∀ y ∈ O, ℓ y = 0 → c (w, r y) = c (0, r y)) →
      ∃ (d : ℝ × E → E) (O : Set E) (Q : Set (ℝ × ℝ)), IsOpen O ∧ IsOpen Q ∧ q₀ ∈ Q ∧ Q ⊆ V ∧
      ContDiffOn ℝ ∞ d (Ioo (-δ) δ ×ˢ O) ∧ (∀ y, d (0, y) = 0) ∧
      (∀ w ∈ Ioo (-δ) δ, ∀ y ∈ O, ℓ y = 0 → d (w, y) = 0) ∧
      ∀ q ∈ Q, c (0, q) ∈ O ∧ ∀ w, c (w, q) = c (0, q) + d (w, c (0, q)) := by
    intro r O Q hO hQ hqQ hQV hr hrc hrQ hrb
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E => r z.2) (Ioo (-δ) δ ×ˢ O) :=
      hr.comp contDiff_snd.contDiffOn fun z hz => hz.2
    refine ⟨fun z => c (z.1, r z.2) - c (0, r z.2), O, Q, hO, hQ, hqQ, hQV, ?_, fun y => sub_self _,
      fun w hw y hy hy0 => sub_eq_zero.2 (hrb w hw y hy hy0),
      fun q hq => ⟨(hrc q hq).1, fun w => ?_⟩⟩
    · exact (hc.comp (contDiff_fst.contDiffOn.prodMk h1) fun z hz => ⟨hz.1, hQV (hrQ _ hz.2)⟩).sub
        (hf.comp h1 fun z hz => hQV (hrQ _ hz.2))
    · simp only [(hrc q hq).2]
      abel
  rcases hℓ with hpos | ⟨hb, hs⟩
  · -- a point off the hyperplane
    obtain ⟨g, hg⟩ := ((fderiv ℝ (fun q => c (0, q)) q₀ : ℝ × ℝ →L[ℝ] E) :
      ℝ × ℝ →ₗ[ℝ] E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
    obtain ⟨r, O, Q, hO, hQ, hqQ, hQV, hr, hrc, hrO⟩ := exists_retraction_of_patch hV hq₀ hf
      (LinearMap.toContinuousLinearMap g) (by
        intro v w h
        have h1 := LinearMap.congr_fun hg v
        have h2 := LinearMap.congr_fun hg w
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
        rw [← h1, ← h2]
        exact h)
    have hcont : ContinuousOn (fun q => ℓ (c (0, q))) Q :=
      ℓ.continuous.comp_continuousOn (hf.continuousOn.mono hQV)
    refine key r (O ∩ {y | 0 < ℓ y} ∩ (O ∩ r ⁻¹' (Q ∩ (fun q => ℓ (c (0, q))) ⁻¹' Ioi 0)))
      (Q ∩ (fun q => ℓ (c (0, q))) ⁻¹' Ioi 0)
      ((hO.inter (isOpen_lt continuous_const ℓ.continuous)).inter
        (hr.continuousOn.isOpen_inter_preimage hO (hcont.isOpen_inter_preimage hQ isOpen_Ioi)))
      (hcont.isOpen_inter_preimage hQ isOpen_Ioi) ⟨hqQ, hpos⟩ (inter_subset_left.trans hQV)
      (hr.mono fun y hy => hy.1.1) (fun q hq => ⟨⟨⟨(hrc q hq.1).1, hq.2⟩, (hrc q hq.1).1, ?_⟩,
        (hrc q hq.1).2⟩) (fun y hy => hy.2.2) fun w _ y hy hy0 => absurd hy0 (ne_of_gt hy.1.2)
    rw [mem_preimage, (hrc q hq.1).2]
    exact hq
  · -- a point on the hyperplane
    set D : ℝ × ℝ →L[ℝ] E := fderiv ℝ (fun q => c (0, q)) q₀ with hD
    have hcurve : ∀ {γ : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {τ : ℝ}, HasDerivAt γ v τ → γ τ ∈ V →
        HasDerivAt (fun τ => ℓ (c (0, γ τ))) (ℓ (fderiv ℝ (fun q => c (0, q)) (γ τ) v)) τ :=
      fun {γ v τ} hγ hq => by
        have h1 := ((hf.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
        exact (ℓ.hasFDerivAt.comp (γ τ) h1).comp_hasDerivAt τ hγ
    have hD2 : ℓ (D (0, 1)) = 0 := by
      refine (hcurve (γ := fun τ => (q₀.1, τ)) (τ := q₀.2)
        (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)) hq₀).unique
        ((hasDerivAt_const q₀.2 (0 : ℝ)).congr_of_eventuallyEq ?_)
      have h1 : Continuous fun τ : ℝ => ((q₀.1, τ) : ℝ × ℝ) := by fun_prop
      filter_upwards [h1.continuousAt.preimage_mem_nhds (hV.mem_nhds (x := (q₀.1, q₀.2)) hq₀)]
        with τ hτ using (hb 0 h0δ _ hτ).1
    have hD01 : D (0, 1) ≠ 0 := fun h0 => by
      have := hinj (h0.trans (map_zero D).symm)
      simp at this
    obtain ⟨m, -, hm⟩ := exists_dual_vector ℝ (D (0, 1)) (norm_ne_zero_iff.2 hD01)
    have hm0 : m (D (0, 1)) ≠ 0 := by
      rw [hm]
      simpa using hD01
    have hPD : Injective (ℓ.prod m ∘ D) := by
      refine (injective_iff_map_eq_zero ((ℓ.prod m).comp D)).2 fun v hv => ?_
      have e : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        exact Prod.ext (by simp) (by simp)
      have hv' : (ℓ (D v), m (D v)) = (0, 0) := hv
      rw [e, Prod.mk.injEq, map_add, map_add, map_smul, map_smul, map_smul, map_smul, hD2,
        smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hv'
      have h1 : v.1 = 0 := (mul_eq_zero.1 hv'.1).resolve_right hs
      have h2 : v.2 = 0 := by
        have := hv'.2
        rw [h1, zero_mul, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_right hm0
      exact Prod.ext h1 h2
    -- a box in which the patch is steep
    have hcont : ContinuousOn (fun q => ℓ (fderiv ℝ (fun q => c (0, q)) q (1, 0))) V :=
      ℓ.continuous.comp_continuousOn
        ((hf.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hcont.isOpen_inter_preimage hV isOpen_compl_singleton) q₀ ⟨hq₀, hs⟩
    obtain ⟨r, O, Q, hO, hQ, hqQ, hQV, hr, hrc, hrO⟩ := exists_retraction_of_patch
      Metric.isOpen_ball (Metric.mem_ball_self hε) (hf.mono fun q hq => (hball hq).1)
      (ℓ.prod m) hPD
    refine key r O Q hO hQ hqQ (fun q hq => (hball (hQV hq)).1) hr hrc (fun y hy => (hrO y hy).1)
      fun w hw y hy hy0 => ?_
    have hry := hQV (hrO y hy).1
    have hzero : ℓ (c (0, r y)) = 0 := by
      have := congrArg Prod.fst (hrO y hy).2
      exact (show ℓ (c (0, r y)) = ℓ y from this).trans hy0
    obtain ⟨⟨s, t⟩, hz⟩ : ∃ z, r y = z := ⟨_, rfl⟩
    rw [hz] at hry hzero ⊢
    have hbox : ∀ σ, |σ - q₀.1| ≤ |s - q₀.1| → (σ, t) ∈ Metric.ball q₀ ε := fun σ hσ => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hry ⊢
      exact ⟨lt_of_le_of_lt hσ hry.1, hry.2⟩
    have hst : (q₀.1, t) ∈ V := (hball (hbox q₀.1 (by simp))).1
    have hs0 : s = q₀.1 := by
      by_contra hne
      have hderiv : ∀ σ ∈ uIcc q₀.1 s, HasDerivAt (fun σ => ℓ (c (0, σ, t)))
          (ℓ (fderiv ℝ (fun q => c (0, q)) (σ, t) (1, 0))) σ := fun σ hσ =>
        hcurve (γ := fun σ => (σ, t)) (HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _))
          (hball (hbox σ (abs_sub_left_of_mem_uIcc hσ))).1
      obtain ⟨σ, hσ, hσ0⟩ : ∃ σ ∈ uIcc q₀.1 s,
          ℓ (fderiv ℝ (fun q => c (0, q)) (σ, t) (1, 0)) = 0 := by
        obtain ⟨σ, hσ, hσ0⟩ := exists_hasDerivAt_eq_zero (f := fun σ => ℓ (c (0, σ, t)))
          (min_lt_max.2 (Ne.symm hne)) (fun σ hσ => (hderiv σ hσ).continuousAt.continuousWithinAt)
          (by
            have e1 : ℓ (c (0, q₀.1, t)) = 0 := (hb 0 h0δ t hst).1
            rcases le_total q₀.1 s with h | h
            · rw [min_eq_left h, max_eq_right h, e1, hzero]
            · rw [min_eq_right h, max_eq_left h, e1, hzero])
          fun σ hσ => hderiv σ (Ioo_subset_Icc_self hσ)
        exact ⟨σ, Ioo_subset_Icc_self hσ, hσ0⟩
      exact (hball (hbox σ (abs_sub_left_of_mem_uIcc hσ))).2 hσ0
    subst hs0
    exact (hb w hw t hst).2

end Skein
