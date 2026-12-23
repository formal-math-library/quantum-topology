/-
The pairs which record points of the blow-up, in a semilinear flow.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombFlow

/-!
# The pairs which record points of the blow-up

## Main results

* `MonopoleFloer.toPair_gauge`: gauge transformations.
* `MonopoleFloer.IsCoulombFlow.apply_embed_eq_zero_iff`: where the circle acts freely.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

section Point

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- Gauge transformations of points are those of their pairs. -/
theorem toPair_gauge (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (g : Y → ℂ) (c : BlownUp Y) :
    (c.gauge (e := e) he u g).toPair = gaugeField he u g c.toPair :=
  blowDown_gauge g ⟨c.form, 1 + c.radius, c.spinor⟩

/-- The direction of the constant gauge transformations. -/
theorem orbitDirection_one (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (x : Field Y) : orbitDirection he u x 1 =
      (0, fun y => SeibergWitten.spinorSMul (direction he u y) Complex.I (x.2 y)) := by
  refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => one_smul ℝ _)
  have h : frameDeriv e k (1 : Y → ℝ) y = 0 := Manifold.FrameHodge.frameDeriv_constant (1 : ℝ) k y
  simp [orbitDirection, h]

end Point

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
  {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {b : HilbertBasis ι ℝ (Completion (FrameFields e.isFrame SpinorPair))}
  {lam : ι → ℝ} {J : Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
    Completion (FrameFields e.isFrame SpinorPair)} {s : ℝ} {q : P → Field Y → Field Y}
  {N : ℕ → P → Completion (FrameFields e.isFrame SpinorPair) →
    Completion (FrameFields e.isFrame SpinorPair)}

/-- The maps are smooth at each parameter where the circle acts freely. -/
theorem IsCoulombFlow.contDiffAt (h : IsCoulombFlow hT b lam J s q N) (n : ℕ) (ε : P)
    {x : Completion (FrameFields e.isFrame SpinorPair)} (hx : J x ≠ 0) :
    ContDiffAt ℝ ∞ (N n ε) x :=
  ((h.contDiffOn n).contDiffAt (x := (ε, x)) ((isOpen_univ.prod
    (isOpen_ne_fun J.continuous continuous_const)).mem_nhds ⟨mem_univ ε, hx⟩)).comp
      (f := fun x => (ε, x)) x (contDiffAt_const.prodMk contDiffAt_id)

/-- The circle fixes exactly the triples without a spinor. -/
theorem IsCoulombFlow.apply_embed_eq_zero_iff (h : IsCoulombFlow hT b lam J s q N)
    (hu0 : ∀ y, u y ≠ 0) (n : ℕ) (v : FrameFields e.isFrame SpinorPair) :
    J (hT.embed n v) = 0 ↔ (extendedSection.symm ⇑v).2.2 = 0 := by
  obtain ⟨w, hw, hJ⟩ := h.exists_phase v
  have h1 (y : Y) : ‖SeibergWitten.spinorSMul (direction e.isFrame u y) Complex.I
      ((extendedSection.symm ⇑v).2.2 y)‖ = ‖(extendedSection.symm ⇑v).2.2 y‖ :=
    SeibergWitten.norm_spinorSMul
      (SeibergWitten.direction_sq_add_sq_add_sq e.isFrame u (hu0 y)) Complex.norm_I _
  rw [hJ, map_eq_zero_iff _ (hT.embed_injective n), ← DFunLike.coe_injective.eq_iff, hw,
    FrameFields.coe_zero, map_eq_zero_iff _ extendedSection.injective]
  rw [orbitDirection_one]
  refine ⟨fun h2 => funext fun y => norm_eq_zero.1 ?_, fun h2 => ?_⟩
  · rw [← h1]
    exact norm_eq_zero.2 (congrFun (congrArg (fun w : Extended Y => w.2.2) h2) y)
  · refine Prod.ext rfl (Prod.ext rfl (funext fun y => norm_eq_zero.1 ?_))
    rw [h1, h2, Pi.zero_apply, norm_zero]

end MonopoleFloer
