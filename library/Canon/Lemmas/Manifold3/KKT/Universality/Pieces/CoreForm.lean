/-
The one-form obtained from a propagator by integration along a closed curve.
-/
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TimeIntegral
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Correction
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ClosedPullback
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The integral of a propagator along a closed curve

For a propagator `η` and a closed curve `γ` of period `2π` avoiding the point at infinity the
integral of `η` over the first point along `γ` is a one-form, smooth and closed off `γ` and the
point at infinity.  Its period along a closed curve disjoint from `γ` is symmetric in the two
curves.

## Main definitions and results

* `Manifold.coreForm η γ`: the one-form.
* `Manifold.IsPropagator.isSmoothFormOn_coreForm`, `Manifold.IsPropagator.extDeriv_coreForm`.
* `Manifold.IsPropagator.loopIntegral_coreForm`: its periods.
* `Manifold.IsPropagator.loopIntegral_coreForm_comm`: their symmetry.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- The integral over `0 ≤ θ ≤ 2π` of a two-form on pairs with the first point at `γ θ`. -/
def coreForm (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (γ : ℝ → M) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  timeIntegral (q := 1)
    (pullback ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (fun p : M × ℝ => (γ p.2, p.1)) η) 0
    (2 * Real.pi)

omit [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- A closed curve of period `2π` has closed range. -/
theorem isClosed_range_of_periodic [T2Space M] {γ : ℝ → M} (hγ : Continuous γ)
    (hp : Periodic γ (2 * Real.pi)) : IsClosed (range γ) := by
  rw [← hp.image_uIcc Real.two_pi_pos.ne' 0]
  exact (isCompact_uIcc.image hγ).isClosed

namespace IsPropagator

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The pull-back of a propagator by a smooth map of parameters into pairs of distinct points
other than infinity is smooth. -/
theorem contDiffAt_comp_mfderiv [T2Space M] (hη : IsPropagator o e r τ η) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Q : P → M × M}
    (hQ : ContMDiff 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) ∞ Q) {q : P}
    (hq : Q q ∈ {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0}) :
    ContDiffAt ℝ ∞ (fun x => ((η (Q x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, P) ((𝓡 3).prod (𝓡 3)) Q x) : P [⋀^Fin 2]→L[ℝ] ℝ)) q :=
  Manifold.contDiffAt_comp_mfderiv (Eventually.of_forall fun x => hQ x) (hη.isSmoothFormOn _ hq)

variable {γ : ℝ → M}

omit [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] in
/-- The map integrated over, off the curve and infinity. -/
theorem mapsTo_coreForm (hγe : ∀ θ, γ θ ≠ e 0) :
    MapsTo (fun p : M × ℝ => (γ p.2, p.1)) ((range γ ∪ {e 0})ᶜ ×ˢ univ)
      {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} := by
  rintro ⟨x, θ⟩ ⟨hx, -⟩
  simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
  exact ⟨fun h => hx.1 ⟨θ, h⟩, hγe θ, hx.2⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The map integrated over is smooth. -/
theorem contMDiff_coreMap (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) :
    ContMDiff ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞ fun p : M × ℝ => (γ p.2, p.1) :=
  (hγ.comp contMDiff_snd).prodMk contMDiff_fst

variable [T2Space M] (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (hp : Periodic γ (2 * Real.pi))
include hγ hp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The set off the curve and infinity is open. -/
theorem isOpen_compl_curve : IsOpen (range γ ∪ {e 0})ᶜ :=
  ((isClosed_range_of_periodic hγ.continuous hp).union isClosed_singleton).isOpen_compl

variable (hη : IsPropagator o e r τ η) (hγe : ∀ θ, γ θ ≠ e 0)
include hη hγe

/-- The form integrated is smooth on the lines over the set off the curve and infinity. -/
theorem isSmoothFormOn_coreMap :
    IsSmoothFormOn ((𝓡 3).prod 𝓘(ℝ)) ((range γ ∪ {e 0})ᶜ ×ˢ (univ : Set ℝ))
      (pullback ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (fun p : M × ℝ => (γ p.2, p.1)) η) :=
  hη.isSmoothFormOn.pullback ((isOpen_compl_curve hγ hp).prod isOpen_univ)
    (fun p _ => contMDiff_coreMap hγ p) (mapsTo_coreForm hγe)

/-- **The integral is smooth off the curve and infinity.** -/
theorem isSmoothFormOn_coreForm :
    IsSmoothFormOn (𝓡 3) (range γ ∪ {e 0})ᶜ (coreForm η γ) :=
  (hη.isSmoothFormOn_coreMap hγ hp hγe).timeIntegral (isOpen_compl_curve hγ hp) _ _

/-- **The integral is closed off the curve and infinity.** -/
theorem extDeriv_coreForm {x : M} (hx : x ∈ (range γ ∪ {e 0})ᶜ) :
    extDeriv (𝓡 3) (coreForm η γ) x = 0 := by
  have hU := isOpen_compl_curve (e := e) hγ hp
  rw [coreForm, extDeriv_timeIntegral hU (hη.isSmoothFormOn_coreMap hγ hp hγe) (fun p hp' => ?_) hx]
  · set σ := pullback ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) (fun p : M × ℝ => (γ p.2, p.1)) η
      with hσ
    have h : ∀ t, pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) σ x =
        pullback (𝓡 3) ((𝓡 3).prod (𝓡 3)) (fun y : M => (γ t, y)) η x := fun t => by
      ext v
      have hs : MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) x :=
        mdifferentiableAt_id.prodMk mdifferentiableAt_const
      have hg : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
          (fun p : M × ℝ => (γ p.2, p.1)) (x, t) :=
        (contMDiff_coreMap hγ _).mdifferentiableAt (by simp)
      rw [hσ, pullback_apply, pullback_apply, pullback_apply]
      show η (γ t, x) _ = η (γ t, x) _
      congr 1
      funext i
      rw [show (fun y : M => (γ t, y)) = (fun p : M × ℝ => (γ p.2, p.1)) ∘ fun y => (y, t) from rfl,
        mfderiv_comp x hg hs]
      rfl
    have h0 : γ (2 * Real.pi) = γ 0 := by simpa using hp 0
    rw [h, h, h0, sub_self]
  · rw [hη.isSmoothFormOn.extDeriv_pullback (hU.prod isOpen_univ)
      (fun p _ => contMDiff_coreMap hγ p) (mapsTo_coreForm hγe) hp']
    ext v
    obtain ⟨h1, h2, h3⟩ := mapsTo_coreForm (e := e) hγe hp'
    rw [pullback_apply, hη.2.2.1 _ h1 h2 h3]
    rfl

/-- The value of the integral on a tangent vector. -/
theorem coreForm_apply {x : M} (hx : x ∈ (range γ ∪ {e 0})ᶜ) (v : E₃) :
    coreForm η γ x ![v] = ∫ θ in (0 : ℝ)..2 * Real.pi,
      η (γ θ, x) ![(mfderiv 𝓘(ℝ) (𝓡 3) γ θ (1 : ℝ), 0), (0, v)] := by
  refine (timeIntegral_apply (hη.isSmoothFormOn_coreMap hγ hp hγe) hx ![v]).trans ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hd : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
      (fun p : M × ℝ => (γ p.2, p.1)) (x, θ)
      (show E₃ × ℝ →L[ℝ] E₃ × E₃ from
        ((show ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ) (𝓡 3) γ θ).comp (ContinuousLinearMap.snd ℝ E₃ ℝ)).prod
          (ContinuousLinearMap.fst ℝ E₃ ℝ)) :=
    (((hγ θ).mdifferentiableAt (by simp)).hasMFDerivAt.comp (x, θ)
      (hasMFDerivAt_snd (x, θ))).prodMk (hasMFDerivAt_fst (x, θ))
  show η (γ θ, x) (fun i => mfderiv ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3))
    (fun p : M × ℝ => (γ p.2, p.1)) (x, θ)
      ((Fin.cons (0, 1) fun i => (![v] i, 0) : Fin 2 → E₃ × ℝ) i)) = _
  rw [hd.mfderiv]
  congr 1
  funext i
  fin_cases i
  · exact Prod.ext rfl rfl
  · exact Prod.ext (map_zero (show ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ) (𝓡 3) γ θ)) rfl

variable {δ : ℝ → M}

/-- **The period of the integral along another curve is a double integral.** -/
theorem loopIntegral_coreForm (hδ : ∀ s, δ s ∈ (range γ ∪ {e 0})ᶜ) :
    loopIntegral δ (coreForm η γ) = ∫ s in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
      η (γ θ, δ s) ![(mfderiv 𝓘(ℝ) (𝓡 3) γ θ (1 : ℝ), 0), (0, mfderiv 𝓘(ℝ) (𝓡 3) δ s (1 : ℝ))] :=
  intervalIntegral.integral_congr fun s _ => hη.coreForm_apply hγ hp hγe (hδ s) _

omit hp in
/-- The integrand of the period is continuous. -/
theorem continuous_pairIntegrand (hδs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ δ)
    (hne : ∀ θ s, γ θ ≠ δ s) (hδe : ∀ s, δ s ≠ e 0) :
    Continuous fun q : ℝ × ℝ => η (γ q.1, δ q.2)
      ![(mfderiv 𝓘(ℝ) (𝓡 3) γ q.1 (1 : ℝ), 0), (0, mfderiv 𝓘(ℝ) (𝓡 3) δ q.2 (1 : ℝ))] := by
  set Q : ℝ × ℝ → M × M := fun q => (γ q.1, δ q.2) with hQ
  have hQs : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) ∞ Q :=
    (hγ.comp contDiff_fst.contMDiff).prodMk (hδs.comp contDiff_snd.contMDiff)
  have h1 : Continuous fun q => ((η (Q q)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) Q q) : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] ℝ) :=
    continuous_iff_continuousAt.2 fun q =>
      (hη.contDiffAt_comp_mfderiv hQs (q := q) ⟨hne _ _, hγe _, hδe _⟩).continuousAt
  refine ((ContinuousAlternatingMap.apply ℝ (ℝ × ℝ) ℝ
    ![((1 : ℝ), (0 : ℝ)), (0, 1)]).continuous.comp h1).congr fun q => ?_
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) Q q
      (show ℝ × ℝ →L[ℝ] E₃ × E₃ from
        ((show ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ) (𝓡 3) γ q.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          ((show ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ) (𝓡 3) δ q.2).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
    (((hγ q.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        hasFDerivAt_fst.hasMFDerivAt).prodMk
      (((hδs q.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        hasFDerivAt_snd.hasMFDerivAt)
  show η (γ q.1, δ q.2) (fun i => mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3)) Q q
    ((![((1 : ℝ), (0 : ℝ)), (0, 1)] : Fin 2 → ℝ × ℝ) i)) = _
  rw [hd.mfderiv]
  congr 1
  funext i
  fin_cases i
  · exact Prod.ext rfl (map_zero (show ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ) (𝓡 3) δ q.2))
  · exact Prod.ext (map_zero (show ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ) (𝓡 3) γ q.1)) rfl

/-- **The period is symmetric in the two curves.** -/
theorem loopIntegral_coreForm_comm (hδs : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ δ)
    (hδp : Periodic δ (2 * Real.pi)) (hne : ∀ θ s, γ θ ≠ δ s) (hδe : ∀ s, δ s ≠ e 0) :
    loopIntegral δ (coreForm η γ) = loopIntegral γ (coreForm η δ) := by
  rw [hη.loopIntegral_coreForm hγ hp hγe (fun s => by
      simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      exact ⟨fun ⟨θ, h⟩ => hne θ s h, hδe s⟩),
    hη.loopIntegral_coreForm hδs hδp hδe (fun θ => by
      simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      exact ⟨fun ⟨s, h⟩ => hne θ s h.symm, hγe θ⟩)]
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap ?_]
  · refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun s _ => ?_
    show η (γ θ, δ s) _ = η (δ s, γ θ) _
    rw [hη.2.2.2.1 (γ θ) (δ s) (hne θ s) (hγe θ) (hδe s) 0
      (mfderiv 𝓘(ℝ) (𝓡 3) δ s (1 : ℝ)) (mfderiv 𝓘(ℝ) (𝓡 3) γ θ (1 : ℝ)) 0]
    refine Eq.trans (congrArg (η (γ θ, δ s)) ?_) ((η (γ θ, δ s)).toAlternatingMap.map_swap
      ![((0 : E₃), mfderiv 𝓘(ℝ) (𝓡 3) δ s (1 : ℝ)), (mfderiv 𝓘(ℝ) (𝓡 3) γ θ (1 : ℝ), 0)]
      (show (0 : Fin 2) ≠ 1 by decide))
    funext i
    fin_cases i <;> rfl
  · have hc := (hη.continuous_pairIntegrand hγ hγe hδs hne hδe).comp continuous_swap
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

end IsPropagator

end Manifold

end
