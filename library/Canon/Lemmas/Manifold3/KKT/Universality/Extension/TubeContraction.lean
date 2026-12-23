/-
Primitives of closed periodic forms on the product of a manifold with a covered solid torus.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.FormCalculus
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.Periodic
import Mathlib.Geometry.Manifold.Algebra.SMul

/-!
# Closed forms over a solid torus

A form on the product of a manifold with a solid torus is read as a form of period `L` in `θ` on
`(M × ℂ) × ℝ`, the points being `((x, w), θ)`.  If it is closed, vanishes on the slice
`w = 0, θ = 0` and has vanishing integral along the core, it has a periodic primitive: the
integral along the contraction of the discs plus the primitive along the core.

## Main definitions and results

* `Manifold.tubeCore`, `Manifold.tubeProj`: the core and the projection.
* `Manifold.tubePrimitive σ`: the primitive, with its smoothness, derivative and periodicity.
* `Manifold.tubePrimitive_eq_zero`: it vanishes over the points over which the form does.
* `Manifold.pullback_tubePrimitive_eq_zero`: its pull-back along a map of the base vanishes if
  that of the form does.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The core of the covered solid torus over a point. -/
def tubeCore (p : M × ℝ) : (M × ℂ) × ℝ := ((p.1, 0), p.2)

/-- The projection of the covered solid torus to its core. -/
def tubeProj (p : (M × ℂ) × ℝ) : M × ℝ := (p.1.1, p.2)

/-- The contraction of the discs, parametrised by the last coordinate: the core at time `0`, the
identity from time `1` on. -/
def tubeContraction (p : ((M × ℂ) × ℝ) × ℝ) : (M × ℂ) × ℝ :=
  ((p.1.1.1, Real.smoothTransition p.2 • p.1.1.2), p.1.2)

/-- The core is smooth. -/
theorem contMDiff_tubeCore :
    ContMDiff (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ (tubeCore (M := M)) :=
  (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd

/-- The projection is smooth. -/
theorem contMDiff_tubeProj :
    ContMDiff ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (tubeProj (M := M)) :=
  (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd

/-- The contraction is smooth. -/
theorem contMDiff_tubeContraction :
    ContMDiff (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞
      (tubeContraction (M := M)) := by
  have hc : ContMDiff (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      fun p : ((M × ℂ) × ℝ) × ℝ => Real.smoothTransition p.2 :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.comp contMDiff_snd
  exact ((contMDiff_fst.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
    (ContMDiff.smul hc (contMDiff_snd.comp (contMDiff_fst.comp contMDiff_fst)))).prodMk
    (contMDiff_snd.comp contMDiff_fst)

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The contraction does not leave a ball. -/
theorem mapsTo_tubeContraction {U : Set M} (a : ℝ) :
    MapsTo (tubeContraction (M := M)) (((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) ×ˢ univ)
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ univ) := fun p hp => by
  refine ⟨⟨hp.1.1.1, mem_ball_zero_iff.2 ?_⟩, mem_univ _⟩
  show ‖Real.smoothTransition p.2 • p.1.1.2‖ < a
  rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
    (mem_ball_zero_iff.1 hp.1.1.2)

variable [IsManifold I ∞ M] {q : ℕ}

/-- The primitive: along the contraction of the discs, then along the core. -/
def tubePrimitive
    (σ : (p : (M × ℂ) × ℝ) →
      TangentSpace ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ) :
    (p : (M × ℂ) × ℝ) → TangentSpace ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) p [⋀^Fin q]→L[ℝ] ℝ :=
  timeIntegral (pullback (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) tubeContraction σ) 0 1 +
    pullback ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) tubeProj
      (linePrimitive (pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) tubeCore σ) 0)

variable [I.Boundaryless] [FiniteDimensional ℝ E] {U : Set M} {a L : ℝ}
  {σ : (p : (M × ℂ) × ℝ) →
    TangentSpace ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The form on the core is smooth. -/
theorem IsSmoothFormOn.tubeCore (hU : IsOpen U) (ha : 0 < a)
    (h : IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) σ) :
    IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ))
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) :=
  h.pullback (hU.prod isOpen_univ) (fun p _ => contMDiff_tubeCore p)
    fun _ hp => ⟨⟨hp.1, Metric.mem_ball_self ha⟩, mem_univ _⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The form along the contraction is smooth. -/
theorem IsSmoothFormOn.tubeContraction (hU : IsOpen U)
    (h : IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) σ) :
    IsSmoothFormOn (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      (((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) ×ˢ univ)
      (Manifold.pullback (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeContraction σ) :=
  h.pullback (((hU.prod Metric.isOpen_ball).prod isOpen_univ).prod isOpen_univ)
    (fun p _ => contMDiff_tubeContraction p) (mapsTo_tubeContraction a)

/-- The primitive is smooth. -/
theorem IsSmoothFormOn.tubePrimitive (hU : IsOpen U) (ha : 0 < a)
    (h : IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) σ) :
    IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) (Manifold.tubePrimitive σ) :=
  ((h.tubeContraction hU).timeIntegral ((hU.prod Metric.isOpen_ball).prod isOpen_univ) 0 1).add
    (((h.tubeCore hU ha).linePrimitive hU 0).pullback
      ((hU.prod Metric.isOpen_ball).prod isOpen_univ) (fun p _ => contMDiff_tubeProj p)
      fun _ hp => ⟨hp.1.1, mem_univ _⟩)

/-- **The derivative of the primitive is the form**, if it is closed and vanishes on the slice
`w = 0, θ = 0`. -/
theorem extDeriv_tubePrimitive (hU : IsOpen U) (ha : 0 < a)
    (h : IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) σ)
    (hd : ∀ p ∈ (U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ),
      extDeriv ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) σ p = 0)
    (h0 : ∀ x ∈ U, Manifold.pullback I (I.prod 𝓘(ℝ)) (fun y : M => (y, (0 : ℝ)))
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) x = 0)
    {p : (M × ℂ) × ℝ} (hp : p ∈ (U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) :
    extDeriv ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (Manifold.tubePrimitive σ) p = σ p := by
  have hQ : IsOpen ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) :=
    (hU.prod Metric.isOpen_ball).prod isOpen_univ
  have hl := (h.tubeCore hU ha).linePrimitive hU 0
  have hpm : MapsTo (Manifold.tubeProj (M := M)) ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ))
      (U ×ˢ (univ : Set ℝ)) := fun _ hp => ⟨hp.1.1, mem_univ _⟩
  have hcd : ∀ z ∈ U ×ˢ (univ : Set ℝ), extDeriv (I.prod 𝓘(ℝ))
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) z = 0 :=
    fun z hz => by
      rw [h.extDeriv_pullback (hU.prod isOpen_univ) (fun p _ => contMDiff_tubeCore p)
        (fun _ hp => ⟨⟨hp.1, Metric.mem_ball_self ha⟩, mem_univ _⟩) hz]
      ext v
      rw [pullback_apply, hd _ ⟨⟨hz.1, Metric.mem_ball_self ha⟩, mem_univ _⟩]
      rfl
  have hGd : ∀ z ∈ ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      extDeriv (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (Manifold.pullback (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
          ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeContraction σ) z = 0 := fun z hz => by
    rw [h.extDeriv_pullback (hQ.prod isOpen_univ) (fun p _ => contMDiff_tubeContraction p)
      (mapsTo_tubeContraction a) hz]
    ext v
    rw [pullback_apply, hd _ (mapsTo_tubeContraction a hz)]
    rfl
  have hc : ∀ (u : ℝ) (f : (M × ℂ) × ℝ → (M × ℂ) × ℝ),
      (∀ y, Manifold.tubeContraction (y, u) = f y) →
      Manifold.pullback ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (fun y : (M × ℂ) × ℝ => (y, u))
        (Manifold.pullback (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
          ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeContraction σ) p =
      Manifold.pullback ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) f σ p :=
    fun u f hf => by
      rw [← pullback_comp (contMDiff_tubeContraction.mdifferentiable (by simp))
        ((contMDiff_slice u).mdifferentiable (by simp))]
      exact congrArg (fun g => Manifold.pullback _ _ g σ p) (funext hf)
  rw [Manifold.tubePrimitive, ((h.tubeContraction hU).timeIntegral hQ 0 1).extDeriv_add
      (hl.pullback hQ (fun p _ => contMDiff_tubeProj p) hpm) hp,
    extDeriv_timeIntegral hQ (h.tubeContraction hU) hGd hp,
    hl.extDeriv_pullback hQ (fun p _ => contMDiff_tubeProj p) hpm hp,
    hc 1 id (fun y => by simp [Manifold.tubeContraction]),
    hc 0 (fun y => Manifold.tubeCore (Manifold.tubeProj y))
      (fun y => by simp [Manifold.tubeContraction, Manifold.tubeCore, Manifold.tubeProj]),
    pullback_id, ← pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
      (contMDiff_tubeProj.mdifferentiableAt (by simp)) σ]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have he : extDeriv (I.prod 𝓘(ℝ)) (Manifold.linePrimitive
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) 0)
      (Manifold.tubeProj p) =
      Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ
        (Manifold.tubeProj p) := by
    rw [extDeriv_linePrimitive hU (h.tubeCore hU ha) hcd hp.1.1]
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [ContinuousAlternatingMap.sub_apply, pullback_apply (Prod.fst : M × ℝ → M),
      h0 (Manifold.tubeProj p).1 hp.1.1]
    simp
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, pullback_apply]
  rw [he]
  exact sub_add_cancel _ _

omit [FiniteDimensional ℝ E] in
/-- The primitive is periodic, if the form is and its integral along the core over one period
vanishes. -/
theorem tubePrimitive_periodic (hU : IsOpen U) (ha : 0 < a)
    (h : IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) σ)
    (hper : IsTimePeriodic (I := I.prod 𝓘(ℝ, ℂ)) (U ×ˢ Metric.ball (0 : ℂ) a) L σ)
    (hint : ∀ x ∈ U, Manifold.timeIntegral
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ)
        0 L x = 0) :
    IsTimePeriodic (I := I.prod 𝓘(ℝ, ℂ)) (U ×ˢ Metric.ball (0 : ℂ) a) L
      (Manifold.tubePrimitive σ) := by
  have hB : IsOpen (U ×ˢ Metric.ball (0 : ℂ) a) := hU.prod Metric.isOpen_ball
  have hQ : IsOpen ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) := hB.prod isOpen_univ
  have hcm : MapsTo (Manifold.tubeCore (M := M)) (U ×ˢ (univ : Set ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) :=
    fun _ hp => ⟨⟨hp.1, Metric.mem_ball_self ha⟩, mem_univ _⟩
  have hcper : IsTimePeriodic U L
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) := by
    refine IsTimePeriodic.of_pullback fun p hp => ?_
    rw [pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
      ((contMDiff_timeShift L).mdifferentiableAt (by simp)),
      show (fun y : M × ℝ => Manifold.tubeCore (timeShift L y)) =
        fun y => timeShift L (Manifold.tubeCore y) from rfl,
      ← pullback_pullback_at ((contMDiff_timeShift L).mdifferentiableAt (by simp))
        (contMDiff_tubeCore.mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hper.pullback_timeShift_apply (hcm ⟨hp, mem_univ _⟩).1]
    rfl
  refine IsTimePeriodic.of_pullback fun p hp => ?_
  rw [Manifold.tubePrimitive, pullback_add, Pi.add_apply, Pi.add_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [pullback_timeIntegral hQ (h.tubeContraction hU) (fun p _ => contMDiff_timeShift L p)
      (fun _ hq => ⟨hq.1, mem_univ _⟩) ⟨hp, mem_univ _⟩]
    refine timeIntegral_congr fun t _ => ?_
    have hP : ContMDiff (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ∞
        fun q : ((M × ℂ) × ℝ) × ℝ => (timeShift L q.1, q.2) :=
      ((contMDiff_timeShift L).comp contMDiff_fst).prodMk contMDiff_snd
    rw [pullback_pullback_at (contMDiff_tubeContraction.mdifferentiableAt (by simp))
      (hP.mdifferentiableAt (by simp)),
      show (fun q : ((M × ℂ) × ℝ) × ℝ => Manifold.tubeContraction (timeShift L q.1, q.2)) =
        fun q => timeShift L (Manifold.tubeContraction q) from rfl,
      ← pullback_pullback_at ((contMDiff_timeShift L).mdifferentiableAt (by simp))
        (contMDiff_tubeContraction.mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hper.pullback_timeShift_apply
      (mapsTo_tubeContraction a (x := (p, t)) ⟨⟨hp, mem_univ _⟩, mem_univ _⟩).1]
    rfl
  · rw [pullback_pullback_at (contMDiff_tubeProj.mdifferentiableAt (by simp))
      ((contMDiff_timeShift L).mdifferentiableAt (by simp)),
      show (fun y : (M × ℂ) × ℝ => Manifold.tubeProj (timeShift L y)) =
        fun y => timeShift L (Manifold.tubeProj y) from rfl,
      ← pullback_pullback_at ((contMDiff_timeShift L).mdifferentiableAt (by simp))
        (contMDiff_tubeProj.mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, (linePrimitive_periodic (h.tubeCore hU ha) hcper
      hint).pullback_timeShift_apply hp.1]
    rfl

omit [IsManifold I ∞ M] [I.Boundaryless] [FiniteDimensional ℝ E] in
/-- The primitive vanishes over the points over which the form vanishes. -/
theorem tubePrimitive_eq_zero (ha : 0 < a) {x : M}
    (hσ : ∀ w ∈ Metric.ball (0 : ℂ) a, ∀ θ, σ ((x, w), θ) = 0) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) a) (θ : ℝ) : Manifold.tubePrimitive σ ((x, w), θ) = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Manifold.tubePrimitive, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  rw [timeIntegral_eq_zero (x := ((x, w), θ)) fun t _ => by
    refine ContinuousAlternatingMap.ext fun u => ?_
    rw [pullback_apply, show Manifold.tubeContraction (((x, w), θ), t) =
      ((x, Real.smoothTransition t • w), θ) from rfl,
      hσ (Real.smoothTransition t • w) (mapsTo_tubeContraction (U := univ) a (x := (((x, w), θ), t))
        ⟨⟨⟨mem_univ _, hw⟩, mem_univ _⟩, mem_univ _⟩).1.2 θ]
    rfl]
  have hl : Manifold.linePrimitive
      (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) 0
      (x, θ) = 0 := by
    show (show E [⋀^Fin q]→L[ℝ] ℝ from
      Manifold.timeIntegral _ 0 θ x).compContinuousLinearMap _ = 0
    rw [timeIntegral_eq_zero fun t _ => by
      refine ContinuousAlternatingMap.ext fun u => ?_
      rw [pullback_apply, show Manifold.tubeCore (x, t) = ((x, (0 : ℂ)), t) from rfl,
        hσ 0 (Metric.mem_ball_self ha) t]
      rfl]
    rfl
  rw [pullback_apply, show Manifold.tubeProj ((x, w), θ) = (x, θ) from rfl, hl]
  simp

section Naturality

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {f : N → M} {V : Set N}

omit [FiniteDimensional ℝ E] in
/-- The pull-back of the primitive along a map of the base vanishes if that of the form does. -/
theorem pullback_tubePrimitive_eq_zero (hU : IsOpen U) (ha : 0 < a)
    (h : IsSmoothFormOn ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) σ)
    (hV : IsOpen V) (hf : ∀ y ∈ V, ContMDiffAt I' I ∞ f y) (hVU : MapsTo f V U)
    (h0 : ∀ y ∈ V, ∀ w ∈ Metric.ball (0 : ℂ) a, ∀ θ,
      Manifold.pullback ((I'.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
        (fun p : (N × ℂ) × ℝ => ((f p.1.1, p.1.2), p.2)) σ ((y, w), θ) = 0)
    {p : (N × ℂ) × ℝ} (hp : p ∈ (V ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) :
    Manifold.pullback ((I'.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ))
      (fun p : (N × ℂ) × ℝ => ((f p.1.1, p.1.2), p.2)) (Manifold.tubePrimitive σ) p = 0 := by
  set F : (N × ℂ) × ℝ → (M × ℂ) × ℝ := fun p => ((f p.1.1, p.1.2), p.2)
  have hVQ : IsOpen ((V ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) :=
    (hV.prod Metric.isOpen_ball).prod isOpen_univ
  have hF : ∀ q ∈ (V ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ),
      ContMDiffAt ((I'.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ∞ F q :=
    fun q hq => ((((hf q.1.1 hq.1.1).comp q.1 contMDiffAt_fst).prodMk contMDiffAt_snd).comp q
      contMDiffAt_fst).prodMk contMDiffAt_snd
  have hFm : MapsTo F ((V ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ))
      ((U ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ)) :=
    fun q hq => ⟨⟨hVU hq.1.1, hq.1.2⟩, mem_univ _⟩
  have hf1 : ∀ z ∈ V ×ˢ (univ : Set ℝ), ContMDiffAt (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞
      (fun z : N × ℝ => (f z.1, z.2)) z :=
    fun z hz => ((hf z.1 hz.1).comp z contMDiffAt_fst).prodMk contMDiffAt_snd
  rw [Manifold.tubePrimitive, pullback_add, Pi.add_apply]
  have e1 : Manifold.pullback ((I'.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) F
      (Manifold.timeIntegral (Manifold.pullback (((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeContraction σ) 0 1) p = 0 := by
    rw [pullback_timeIntegral hVQ (h.tubeContraction hU) hF hFm hp]
    refine timeIntegral_eq_zero fun t _ => ?_
    have hq := mapsTo_tubeContraction (U := V) a (x := (p, t)) ⟨hp, mem_univ _⟩
    rw [pullback_pullback_at (g := fun q : ((N × ℂ) × ℝ) × ℝ => (F q.1, q.2))
      (contMDiff_tubeContraction.mdifferentiableAt (by simp))
      (((((hF p hp).comp (p, t) contMDiffAt_fst).prodMk contMDiffAt_snd)).mdifferentiableAt
        (by simp)),
      show (fun q : ((N × ℂ) × ℝ) × ℝ => Manifold.tubeContraction (F q.1, q.2)) =
        fun q => F (Manifold.tubeContraction q) from rfl,
      ← pullback_pullback_at ((hF _ hq).mdifferentiableAt (by simp))
        (contMDiff_tubeContraction.mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, show Manifold.tubeContraction (p, t) =
      ((p.1.1, Real.smoothTransition t • p.1.2), p.2) from rfl, h0 _ hp.1.1 (Real.smoothTransition t • p.1.2) hq.1.2]
    rfl
  have e2 : Manifold.pullback (I'.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (fun z : N × ℝ => (f z.1, z.2))
      (Manifold.linePrimitive
        (Manifold.pullback (I.prod 𝓘(ℝ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)) Manifold.tubeCore σ) 0)
      (Manifold.tubeProj p) = 0 := by
    rw [pullback_linePrimitive (h.tubeCore hU ha) hV hf hVU (p := Manifold.tubeProj p) hp.1.1]
    show (show E' [⋀^Fin q]→L[ℝ] ℝ from
      Manifold.timeIntegral _ 0 p.2 p.1.1).compContinuousLinearMap _ = 0
    rw [timeIntegral_eq_zero fun t _ => by
      have hz : ((p.1.1, t) : N × ℝ) ∈ V ×ˢ (univ : Set ℝ) := ⟨hp.1.1, mem_univ _⟩
      have hq : Manifold.tubeCore ((p.1.1, t) : N × ℝ) ∈
          (V ×ˢ Metric.ball (0 : ℂ) a) ×ˢ (univ : Set ℝ) :=
        ⟨⟨hp.1.1, Metric.mem_ball_self ha⟩, mem_univ _⟩
      rw [pullback_pullback_at (contMDiff_tubeCore.mdifferentiableAt (by simp))
        ((hf1 _ hz).mdifferentiableAt (by simp)),
        show (fun q : N × ℝ => Manifold.tubeCore (f q.1, q.2)) =
          fun q => F (Manifold.tubeCore q) from rfl,
        ← pullback_pullback_at ((hF _ hq).mdifferentiableAt (by simp))
          (contMDiff_tubeCore.mdifferentiableAt (by simp))]
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [pullback_apply, show Manifold.tubeCore (p.1.1, t) = ((p.1.1, (0 : ℂ)), t) from rfl,
        h0 _ hp.1.1 0 (Metric.mem_ball_self ha)]
      rfl]
    rfl
  rw [e1, zero_add, pullback_pullback_at (contMDiff_tubeProj.mdifferentiableAt (by simp))
    ((hF p hp).mdifferentiableAt (by simp)),
    show (fun q : (N × ℂ) × ℝ => Manifold.tubeProj (F q)) =
      fun q => (fun z : N × ℝ => (f z.1, z.2)) (Manifold.tubeProj q) from rfl,
    ← pullback_pullback_at ((hf1 _ ⟨hp.1.1, mem_univ _⟩).mdifferentiableAt (by simp))
      (contMDiff_tubeProj.mdifferentiableAt (by simp))]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, e2]
  rfl

end Naturality

end Manifold
