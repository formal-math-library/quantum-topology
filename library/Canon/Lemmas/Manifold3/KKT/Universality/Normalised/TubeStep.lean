/-
The one-form which puts a split propagator in the shape of the coordinates of a solid torus.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeDifference
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeShape
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExtendAcross

/-!
# The step along one solid torus

Over pairs with first point in the solid torus of radius `ρ` and second point in an open set `Y`
off it, the difference of a split propagator less `(dθ / 2π) ∧ ψ`, with `ψ` the integral along
the core, has the periodic primitive of the contraction; less `g dθ / 2π` it is a one-form whose
derivative turns the propagator into the one shaped with `ψ - dg`.

## Main definitions and results

* `Manifold.SplitPropagator.tubeWedge`: the wedge of the angle with a form of the second point.
* `Manifold.SplitPropagator.tubeStepForm`, with `isSmoothFormOn_tubeStepForm` and
  `pullback_extDeriv_tubeStepForm`.
* `Manifold.SplitPropagator.tubeStepForm_apply_infinity`: it vanishes along second points at
  infinity.
* `Manifold.SplitPropagator.tubeStepForm_apply_shaped`: its value over points at which the
  propagator is shaped already.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The model of covered pairs. -/
private abbrev J₀ : ModelWithCorners ℝ ((E₃ × ℂ) × ℝ) (ModelProd (ModelProd E₃ ℂ) ℝ) :=
  ((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The wedge of the normalised angle with a form of the second point. -/
def tubeWedge {k : ℕ} (ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ) :
    (p : (M × ℂ) × ℝ) → TangentSpace J₀ p [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  pullback J₀ ((𝓡 3).prod 𝓘(ℝ)) tubeProj (angleWedge ψ)

/-- The values of the wedge. -/
theorem tubeWedge_apply {k : ℕ} (ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ)
    (p : (M × ℂ) × ℝ) (v : Fin (k + 1) → (E₃ × ℂ) × ℝ) :
    tubeWedge ψ p v = angleWedge ψ (tubeProj p) fun l => ((v l).1.1, (v l).2) := by
  refine (pullback_apply _ _ p v).trans ?_
  refine congrArg (angleWedge ψ (tubeProj p)) (funext fun l => ?_)
  rw [((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
    (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p)).prodMk
    (hasMFDerivAt_snd (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p) |>.mfderiv (f := tubeProj)]
  rfl

/-- The wedge with a form which is zero at the second point is zero. -/
theorem tubeWedge_eq_zero {k : ℕ} {ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ}
    {p : (M × ℂ) × ℝ} (h : ψ p.1.1 = 0) : tubeWedge ψ p = 0 :=
  ContinuousAlternatingMap.ext fun v => (tubeWedge_apply ψ p v).trans
    ((angleWedge_apply ψ _ _).trans (Finset.sum_eq_zero fun _ _ =>
      smul_eq_zero_of_right _ (mul_eq_zero_of_right _ (congrArg (fun A : E₃ [⋀^Fin k]→L[ℝ] ℝ => A _) h))))

/-- The wedge is additive. -/
theorem tubeWedge_sub {k : ℕ} (ψ φ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ)
    (p : (M × ℂ) × ℝ) : tubeWedge (ψ - φ) p = tubeWedge ψ p - tubeWedge φ p := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine ((tubeWedge_apply _ p v).trans (angleWedge_apply _ _ _)).trans (Eq.trans ?_
    ((ContinuousAlternatingMap.sub_apply _ _ v).trans (congrArg₂ (fun a b : ℝ => a - b)
      ((tubeWedge_apply ψ p v).trans (angleWedge_apply _ _ _))
      ((tubeWedge_apply φ p v).trans (angleWedge_apply _ _ _)))).symm)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← smul_sub, ← mul_sub]
  rfl

/-- The wedge of a function with the angle is the multiple of the angle by its value. -/
theorem tubeWedge_zeroForm_apply (g : M → ℝ) (p : (M × ℂ) × ℝ) (v : Fin 1 → (E₃ × ℂ) × ℝ) :
    tubeWedge (zeroForm (𝓡 3) g) p v = (v 0).2 / (2 * Real.pi) * g p.1.1 := by
  refine ((tubeWedge_apply _ p v).trans (angleWedge_apply _ _ _)).trans ?_
  rw [Fin.sum_univ_one]
  exact one_smul ℤ _

/-- The wedge of a smooth form is smooth. -/
theorem isSmoothFormOn_tubeWedge {k : ℕ} {U : Set M} (hU : IsOpen U) {A : Set ℂ} (hA : IsOpen A)
    {ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ} (h : IsSmoothFormOn (𝓡 3) U ψ) :
    IsSmoothFormOn J₀ ((U ×ˢ A) ×ˢ (univ : Set ℝ)) (tubeWedge ψ) :=
  (h.angleWedge hU).pullback (I := J₀) (f := tubeProj) ((hU.prod hA).prod isOpen_univ)
    (fun q _ => contMDiff_tubeProj q) fun _ hq => ⟨hq.1.1, mem_univ _⟩

/-- The derivative of the wedge. -/
theorem extDeriv_tubeWedge {k : ℕ} {U : Set M} (hU : IsOpen U) {A : Set ℂ} (hA : IsOpen A)
    {ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ} (h : IsSmoothFormOn (𝓡 3) U ψ)
    {p : (M × ℂ) × ℝ} (hp : p ∈ (U ×ˢ A) ×ˢ (univ : Set ℝ)) :
    extDeriv J₀ (tubeWedge ψ) p = -tubeWedge (extDeriv (𝓡 3) ψ) p := by
  rw [tubeWedge, (h.angleWedge hU).extDeriv_pullback ((hU.prod hA).prod isOpen_univ)
    (fun q _ => contMDiff_tubeProj q) (fun q hq => ⟨hq.1.1, mem_univ _⟩) hp]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.neg_apply, tubeWedge, pullback_apply, pullback_apply,
    extDeriv_angleWedge_eq_neg hU h hp.1.1]
  rfl

/-- The one-form of the step. -/
def tubeStepForm (T : Knot.Tube L) (i : Fin n) (e : E₃ → M)
    (S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (ρ : ℝ) (Y : Set M) (g : M → ℝ) :
    (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ :=
  descendForm J₀ I₂ (T.pairMap i) ((Y ×ˢ ball 0 ρ) ×ˢ univ)
    (tubePrimitive (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) -
      tubeWedge (zeroForm (𝓡 3) g))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the replacement of the second point by infinity. -/
theorem hasMFDerivAt_infinityMap {e : E₃ → M} (p : (M × ℂ) × ℝ) :
    HasMFDerivAt J₀ J₀ (fun q : (M × ℂ) × ℝ => ((e 0, q.1.2), q.2)) p
      (show (E₃ × ℂ) × ℝ →L[ℝ] (E₃ × ℂ) × ℝ from
        (((0 : (E₃ × ℂ) × ℝ →L[ℝ] E₃).prod
          ((ContinuousLinearMap.snd ℝ E₃ ℂ).comp (ContinuousLinearMap.fst ℝ (E₃ × ℂ) ℝ))).prod
          (ContinuousLinearMap.snd ℝ (E₃ × ℂ) ℝ))) :=
  ((hasMFDerivAt_const (I' := 𝓡 3) (e 0) p).prodMk
    ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓘(ℝ, ℂ)) p.1).comp p
      (hasMFDerivAt_fst (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p))).prodMk
    (hasMFDerivAt_snd (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ)) p)

variable {T : Knot.Tube L} {i : Fin n} {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}
  {ρ : ℝ} {Y : Set M} {g : M → ℝ}
  [T2Space M] (h : SplitPropagator o e r τ S β G N)
  (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
  (hρ0 : 0 < ρ) (hρ : ρ < 1) (hY : IsOpen Y) (hYT : Y ⊆ (T i '' (univ ×ˢ closedBall 0 ρ))ᶜ)
  (hg : ∀ y ∈ Y, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
include hρ0 hYT in
/-- The second points are off the core. -/
theorem subset_compl_range : Y ⊆ (range (L i))ᶜ := fun _ hy ⟨t, ht⟩ =>
  hYT hy ⟨(t, 0), ⟨mem_univ _, mem_closedBall_self hρ0.le⟩, (T.core i t).trans ht⟩

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
include hρ hρ0 hYT in
/-- The covered pairs of the step lie in the domain of the difference. -/
theorem subset_tubeDomain : (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) ⊆ tubeDomain T i :=
  fun p hp => by
  have hw : ‖p.1.2‖ < ρ := mem_ball_zero_iff.1 hp.1.2
  refine ⟨hw.trans hρ, fun he => hYT hp.1.1 ?_, fun he => hYT hp.1.1 ?_⟩
  · exact ⟨(p.2, p.1.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw.le⟩, he⟩
  · exact ⟨(0, 0), ⟨mem_univ _, mem_closedBall_self hρ0.le⟩, he⟩

include h hfar hρ0 hρ hY hYT

/-- The form to be integrated is smooth. -/
theorem isSmoothFormOn_stepIntegrand :
    IsSmoothFormOn J₀ ((Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ))
      (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) :=
  ((isSmoothFormOn_tubeDifference h hfar).mono (subset_tubeDomain hρ0 hρ hYT)).sub
    (isSmoothFormOn_tubeWedge hY isOpen_ball
      ((isSmoothFormOn_coreIntegral h hfar).mono (subset_compl_range hρ0 hYT)))

/-- The form to be integrated is closed. -/
theorem extDeriv_stepIntegrand {p : (M × ℂ) × ℝ}
    (hp : p ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ)) :
    extDeriv J₀ (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) p = 0 := by
  have hc := (isSmoothFormOn_coreIntegral h hfar).mono (subset_compl_range hρ0 hYT)
  rw [((isSmoothFormOn_tubeDifference h hfar).mono (subset_tubeDomain hρ0 hρ hYT)).extDeriv_sub
      (isSmoothFormOn_tubeWedge hY isOpen_ball hc) hp,
    extDeriv_tubeDifference h hfar (subset_tubeDomain hρ0 hρ hYT hp),
    extDeriv_tubeWedge hY isOpen_ball hc hp, sub_neg_eq_add, zero_add]
  exact tubeWedge_eq_zero (extDeriv_coreIntegral h hfar (subset_compl_range hρ0 hYT hp.1.1))

/-- The form to be integrated has no slice and no integral along the core. -/
theorem stepIntegrand_core {y : M} (hy : y ∈ Y) :
    pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun z : M => (z, (0 : ℝ)))
        (pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore
          (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β))) y = 0 ∧
      timeIntegral (pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore
        (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β))) 0 (2 * Real.pi) y = 0 := by
  have hc := (isSmoothFormOn_coreIntegral h hfar).mono (subset_compl_range hρ0 hYT)
  have hcw : ∀ z : M × ℝ, pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore
      (tubeWedge (coreIntegral T i e S β)) z = angleWedge (coreIntegral T i e S β) z := fun z => by
    rw [tubeWedge, pullback_pullback_at (contMDiff_tubeProj.mdifferentiableAt (by simp))
      (contMDiff_tubeCore.mdifferentiableAt (by simp)),
      show (fun q : M × ℝ => tubeProj (tubeCore q)) = id from rfl, pullback_id]
  constructor
  · rw [pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
      ((contMDiff_slice (0 : ℝ)).mdifferentiableAt (by simp)), Manifold.pullback_sub, Pi.sub_apply,
      show pullback (𝓡 3) J₀ (fun z : M => tubeCore (z, (0 : ℝ))) (tubeDifference T i e S β) y = 0
        from pullback_slice_tubeDifference y, zero_sub, neg_eq_zero]
    rw [← pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
      ((contMDiff_slice (0 : ℝ)).mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (pullback_apply _ _ _ _).trans ?_
    rw [hcw]
    refine (angleWedge_apply _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)
    rw [mfderiv_prod_left]
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    exact zero_div _
  · refine ContinuousAlternatingMap.ext fun v => ?_
    have hs := ((isSmoothFormOn_stepIntegrand h hfar hρ0 hρ hY hYT).tubeCore hY hρ0)
    have hs1 := ((isSmoothFormOn_tubeDifference h hfar).mono
      (subset_tubeDomain hρ0 hρ hYT)).tubeCore hY hρ0
    refine (timeIntegral_apply hs hy v).trans ?_
    have e1 := (timeIntegral_apply (a := 0) (b := 2 * Real.pi) hs1 hy v)
    have e2 := (timeIntegral_apply (a := 0) (b := 2 * Real.pi) (hc.angleWedge hY) hy v)
    rw [timeIntegral_angleWedge hY hc hy] at e2
    refine (intervalIntegral.integral_congr (g := fun t =>
      pullback ((𝓡 3).prod 𝓘(ℝ)) J₀ tubeCore (tubeDifference T i e S β) (y, t)
          (Fin.cons (0, 1) fun l => ((v l, 0) : E₃ × ℝ)) -
        angleWedge (coreIntegral T i e S β) (y, t)
          (Fin.cons (0, 1) fun l => ((v l, 0) : E₃ × ℝ))) fun t _ => ?_).trans ?_
    · rw [Manifold.pullback_sub]
      exact (ContinuousAlternatingMap.sub_apply _ _ _).trans
        (congrArg₂ (fun a b : ℝ => a - b) rfl (congrArg (fun A : TangentSpace ((𝓡 3).prod 𝓘(ℝ))
          (y, t) [⋀^Fin 2]→L[ℝ] ℝ => A _) (hcw (y, t))))
    · have hcont : ∀ {θ : (p : M × ℝ) → TangentSpace ((𝓡 3).prod 𝓘(ℝ)) p [⋀^Fin 2]→L[ℝ] ℝ},
          IsSmoothFormOn ((𝓡 3).prod 𝓘(ℝ)) (Y ×ˢ (univ : Set ℝ)) θ →
            IntervalIntegrable (fun t => θ (y, t) (Fin.cons (0, 1) fun l => ((v l, 0) : E₃ × ℝ)))
              MeasureTheory.volume 0 (2 * Real.pi) := fun hθ =>
        (((ContinuousAlternatingMap.apply ℝ E₃ ℝ v).continuous.comp
          (continuous_timeInsertion hθ hy))).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hcont hs1) (hcont (hc.angleWedge hY)), ← e1, ← e2]
      exact sub_self _

/-- The forms of the step are periodic. -/
theorem isTimePeriodic_stepForm :
    IsTimePeriodic (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (Y ×ˢ ball (0 : ℂ) ρ) (2 * Real.pi)
      (tubePrimitive (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) -
        tubeWedge (zeroForm (𝓡 3) g)) := by
  have hw : ∀ {k : ℕ} (ψ : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin k]→L[ℝ] ℝ),
      IsTimePeriodic (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (Y ×ˢ ball (0 : ℂ) ρ) (2 * Real.pi)
        (tubeWedge ψ) := fun ψ x _ t => ContinuousAlternatingMap.ext fun v =>
    (tubeWedge_apply ψ (x, t + 2 * Real.pi) v).trans
      ((congrArg (fun A : (E₃ × ℝ) [⋀^Fin _]→L[ℝ] ℝ => A _)
        (isTimePeriodic_angleWedge ψ univ (2 * Real.pi) x.1 (mem_univ _) t)).trans
        (tubeWedge_apply ψ (x, t) v).symm)
  have hσ : IsTimePeriodic (I := (𝓡 3).prod 𝓘(ℝ, ℂ)) (Y ×ˢ ball (0 : ℂ) ρ) (2 * Real.pi)
      (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) := fun x hx t =>
    congrArg₂ (fun a b => a - b) (isTimePeriodic_tubeDifference _ x hx t) (hw _ x hx t)
  have hξ := tubePrimitive_periodic hY hρ0 (isSmoothFormOn_stepIntegrand h hfar hρ0 hρ hY hYT) hσ
    fun y hy => (stepIntegrand_core h hfar hρ0 hρ hY hYT hy).2
  exact fun x hx t => congrArg₂ (fun a b => a - b) (hξ x hx t) (hw _ x hx t)

/-- The pull-back of the form to the covering. -/
theorem pullback_tubeStepForm {p : (M × ℂ) × ℝ}
    (hp : p ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ)) :
    pullback J₀ I₂ (T.pairMap i) (tubeStepForm T i e S β ρ Y g) p =
      tubePrimitive (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) p -
        tubeWedge (zeroForm (𝓡 3) g) p :=
  pullback_descendForm (fun x _ => T.isLocalDiffeomorphAt_pairMap i x)
    (T.isDescending_pairMap i (isTimePeriodic_stepForm (g := g) h hfar hρ0 hρ hY hYT)) hp

include hg

/-- The lifted form of the step is smooth. -/
theorem isSmoothFormOn_stepForm :
    IsSmoothFormOn J₀ ((Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ))
      (tubePrimitive (tubeDifference T i e S β - tubeWedge (coreIntegral T i e S β)) -
        tubeWedge (zeroForm (𝓡 3) g)) :=
  ((isSmoothFormOn_stepIntegrand h hfar hρ0 hρ hY hYT).tubePrimitive hY hρ0).sub
    (isSmoothFormOn_tubeWedge hY isOpen_ball (isSmoothFormOn_zeroForm hg))

/-- **The form is smooth.** -/
theorem isSmoothFormOn_tubeStepForm :
    IsSmoothFormOn I₂ ((T i '' (univ ×ˢ ball (0 : ℂ) ρ)) ×ˢ Y)
      (tubeStepForm T i e S β ρ Y g) := by
  rw [← T.image_pairMap i Y (ball (0 : ℂ) ρ)]
  exact (isSmoothFormOn_stepForm h hfar hρ0 hρ hY hYT hg).descendForm
    ((hY.prod isOpen_ball).prod isOpen_univ) (fun x _ => T.isLocalDiffeomorphAt_pairMap i x)
    (T.isDescending_pairMap i (isTimePeriodic_stepForm h hfar hρ0 hρ hY hYT))

/-- **Its derivative** is the difference less the wedge of the angle with the integral along the
core changed by the function. -/
theorem pullback_extDeriv_tubeStepForm {p : (M × ℂ) × ℝ}
    (hp : p ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ)) :
    pullback J₀ I₂ (T.pairMap i) (extDeriv I₂ (tubeStepForm T i e S β ρ Y g)) p =
      tubeDifference T i e S β p -
        tubeWedge (coreIntegral T i e S β - extDeriv (𝓡 3) (zeroForm (𝓡 3) g)) p := by
  have hs := isSmoothFormOn_stepIntegrand h hfar hρ0 hρ hY hYT
  rw [tubeStepForm, pullback_extDeriv_descendForm ((hY.prod isOpen_ball).prod isOpen_univ)
      (fun x _ => T.isLocalDiffeomorphAt_pairMap i x)
      (isSmoothFormOn_stepForm h hfar hρ0 hρ hY hYT hg)
      (T.isDescending_pairMap i (isTimePeriodic_stepForm h hfar hρ0 hρ hY hYT)) hp,
    (hs.tubePrimitive hY hρ0).extDeriv_sub
      (isSmoothFormOn_tubeWedge hY isOpen_ball (isSmoothFormOn_zeroForm hg)) hp,
    extDeriv_tubePrimitive hY hρ0 hs
      (fun q hq => extDeriv_stepIntegrand h hfar hρ0 hρ hY hYT hq)
      (fun y hy => (stepIntegrand_core h hfar hρ0 hρ hY hYT hy).1) hp,
    extDeriv_tubeWedge hY isOpen_ball (isSmoothFormOn_zeroForm hg) hp, Pi.sub_apply]
  rw [tubeWedge_sub]
  abel

omit hg in
/-- **Along second points at infinity the form vanishes**, if the function does there. -/
theorem tubeStepForm_apply_infinity (he : e 0 ∈ Y) (hge : g (e 0) = 0) {x : M}
    (hx : x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ)) (u : E₃) :
    tubeStepForm T i e S β ρ Y g (x, e 0) ![(u, 0)] = 0 := by
  obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := hx
  have hp : ((e 0, w), θ) ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) :=
    ⟨⟨he, hw⟩, mem_univ _⟩
  let A : ℝ × ℂ →L[ℝ] E₃ := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (θ, w)
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 (T.mfderiv_injective i (θ, w)) u
  set v : Fin 1 → (E₃ × ℂ) × ℝ := ![((0, a.2), a.1)] with hv
  have e1 : (fun l => mfderiv J₀ I₂ (T.pairMap i) ((e 0, w), θ) (v l)) = ![(u, 0)] :=
    funext fun l => by
      refine (T.mfderiv_pairMap_apply i ((e 0, w), θ) (v l)).trans ?_
      fin_cases l
      exact Prod.ext ha rfl
  have e2 := congrArg (fun A : TangentSpace J₀ ((e 0, w), θ) [⋀^Fin 1]→L[ℝ] ℝ => A v)
    (pullback_tubeStepForm (g := g) h hfar hρ0 hρ hY hYT hp)
  have e3 := (pullback_apply _ _ ((e 0, w), θ) v).symm.trans e2
  rw [e1] at e3
  refine e3.trans ((ContinuousAlternatingMap.sub_apply _ _ _).trans ?_)
  have hF := pullback_tubePrimitive_eq_zero (I' := 𝓡 3) (f := fun _ : M => e 0) hY hρ0
    (isSmoothFormOn_stepIntegrand h hfar hρ0 hρ hY hYT) isOpen_univ
    (fun _ _ => contMDiffAt_const) (fun _ _ => he) (fun y _ w' hw' θ' => ?_)
    (p := ((e 0, w), θ)) ⟨⟨mem_univ _, hw⟩, mem_univ _⟩
  swap
  · refine ContinuousAlternatingMap.ext fun b => ?_
    rw [Manifold.pullback_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      pullback_infinity_tubeDifference h]
    refine (zero_sub _).trans (neg_eq_zero.2 ?_)
    refine (pullback_apply _ _ _ _).trans ((tubeWedge_apply _ _ _).trans
      ((angleWedge_apply _ _ _).trans (Finset.sum_eq_zero fun l _ => ?_)))
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
    refine ContinuousMultilinearMap.map_coord_zero _ 0 ?_
    rw [(hasMFDerivAt_infinityMap (e := e) _).mfderiv]
    rfl
  have e4 := (pullback_apply _ _ ((e 0, w), θ) v).symm.trans
    (congrArg (fun A : TangentSpace J₀ ((e 0, w), θ) [⋀^Fin 1]→L[ℝ] ℝ => A v) hF)
  rw [(hasMFDerivAt_infinityMap (e := e) ((e 0, w), θ)).mfderiv] at e4
  refine sub_eq_zero.2 (Eq.trans ?_ ((tubeWedge_zeroForm_apply g _ v).trans (by rw [hge, mul_zero])).symm)
  refine Eq.trans (congrArg _ (funext fun l => ?_)) e4
  fin_cases l
  rfl

omit hg in
/-- **Over points at which the propagator is shaped already** the form is the multiple of the
angle by the value of the function. -/
theorem tubeStepForm_apply_shaped {y : M} (hy : y ∈ Y)
    (hs : ∀ w ∈ ball (0 : ℂ) ρ, ∀ θ,
      tubeDifference T i e S β ((y, w), θ) = tubeWedge (coreIntegral T i e S β) ((y, w), θ))
    (θ : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) (u : ℝ × ℂ) (a : E₃) :
    tubeStepForm T i e S β ρ Y g (T i (θ, w), y) ![(T.deriv i (θ, w) u, a)] =
      -(u.1 / (2 * Real.pi) * g y) := by
  set v : Fin 1 → (E₃ × ℂ) × ℝ := ![((a, u.2), u.1)] with hv
  have hp : ((y, w), θ) ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) := ⟨⟨hy, hw⟩, mem_univ _⟩
  have e1 : (fun l => mfderiv J₀ I₂ (T.pairMap i) ((y, w), θ) (v l)) =
      ![(T.deriv i (θ, w) u, a)] :=
    funext fun l => by
      refine (T.mfderiv_pairMap_apply i ((y, w), θ) (v l)).trans ?_
      fin_cases l
      rfl
  have e3 := (pullback_apply _ _ ((y, w), θ) v).symm.trans
    (congrArg (fun A : TangentSpace J₀ ((y, w), θ) [⋀^Fin 1]→L[ℝ] ℝ => A v)
      (pullback_tubeStepForm (g := g) h hfar hρ0 hρ hY hYT hp))
  rw [e1] at e3
  refine e3.trans ((ContinuousAlternatingMap.sub_apply _ _ _).trans ?_)
  rw [tubePrimitive_eq_zero hρ0 (fun w' hw' θ' => sub_eq_zero.2 (hs w' hw' θ')) hw θ]
  exact (congrArg (fun r : ℝ => (0 : ℝ) - r) (tubeWedge_zeroForm_apply g _ v)).trans (zero_sub _)

end Manifold.SplitPropagator

end
