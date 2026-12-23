/-
The terms of order zero of points of the blow-up on sections with several derivatives.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.PointTerm

/-!
# The terms of points in higher orders

The term of order zero of a point of the blow-up extends to a bounded operator on the sections of
any order but one.  In each of these orders the operator depends continuously on the point.

## Main definition

* `MonopoleFloer.IsScaleTerm hT m q c B`: the bounded operator `B` is the term of the point `c` in
  the order `m`.

## Main results

* `MonopoleFloer.exists_isScaleTerm`: the terms exist.
* `MonopoleFloer.tendsto_of_isScaleTerm`: they depend continuously on the point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter FurtherProofs.MonopoleKnot UniformSpace
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)} {m : ℕ} {q : Field Y → Field Y}
  {c : BlownUp Y}

variable (hT m q c) in
/-- The bounded operator `B` is the *term of the point* `c` of the blow-up *in the order* `m`: on
sections it is the operator of `c` plus the free operator. -/
def IsScaleTerm
    (B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)) :
    Prop :=
  ∀ v w : FrameFields he SpinorPair,
    ⇑w = extendedSection (extendedHessian he u q c (extendedSection.symm ⇑v)) →
      B (hT.embed m v) = hT.embed m (w + freeOperator hn v)

variable [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {B B' : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}

include hu hu0 hq

/-- The operator of a point has values in the sections. -/
theorem exists_eq_extendedHessian (hc : IsConfiguration e c) (v : FrameFields he SpinorPair) :
    ∃ w : FrameFields he SpinorPair,
      ⇑w = extendedSection (extendedHessian he u q c (extendedSection.symm ⇑v)) := by
  have hn := SeibergWitten.contMDiff_direction he u hu hu0
  obtain ⟨-, Q, -, -, -, hv⟩ := exists_isPointTerm hn hu hu0 hq hc
  exact ⟨_, (hv v).symm⟩

/-- The term of a point in an order is unique. -/
theorem IsScaleTerm.eq (h : IsScaleTerm hT m q c B) (h' : IsScaleTerm hT m q c B')
    (hc : IsConfiguration e c) : B = B' :=
  SolvableOperator.ext_embed fun v =>
    have ⟨w, hw⟩ := exists_eq_extendedHessian hu hu0 hq hc v
    (h v w hw).trans (h' v w hw).symm

omit hu hu0 hq [T2Space Y] [ConnectedSpace Y] in
/-- The term of a point is its term in the order zero. -/
theorem IsPointTerm.isScaleTerm (h : IsPointTerm hn q c B) : IsScaleTerm hT 0 q c B := by
  obtain ⟨Q, -, hQ, -, hv⟩ := h
  intro v w hw
  rw [FrameFields.ext' (hw.trans (hv v)), sub_add_cancel]
  exact hQ v

omit hq in
/-- The terms of points which tend to a point tend to a term in any order but one. -/
private theorem exists_tendsto_isScaleTerm {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction e.isFrame u)}
    {hT : SolvableOperator (freeOperator (he := e.isFrame) hn)} {ι : Type*} {l : Filter ι} {z : ι}
    (hq : IsTame e.isFrame u q) {δ : ι → BlownUp Y} (hδ : ∀ i, IsConfiguration e.toFun (δ i))
    (hp : IsTendingFamily hT l z fun i => pairSection e.isFrame (hδ i).1)
    (hρ : Tendsto (fun i => (δ i).radius) l (𝓝 (δ z).radius)) (hm : m ≠ 1) :
    ∃ B : ι → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair),
      Tendsto B l (𝓝 (B z)) ∧ ∀ i, IsScaleTerm hT m q (δ i) (B i) := by
  have h := isJetScale_freeOperator hu hu0 hn hT
  obtain ⟨M, N, N', hM⟩ := exists_isMeanTerm h (hasSmoothCore_freeOperator hu hu0 hn hT) hq
  have hK := blownTerm_mem_tendingTerms hu hu0 hδ hp hρ hq hM
  obtain ⟨L, hL, hv⟩ : ∃ L : ι → Completion (FrameFields e.isFrame SpinorPair) →L[ℝ]
      Completion (FrameFields e.isFrame SpinorPair), Tendsto L l (𝓝 (L z)) ∧
        ∀ i v, L i (hT.embed m v) = hT.embed m (blownTerm hn hq.isSmoothMap (hδ i) M N v) := by
    rcases eq_or_ne m 0 with rfl | h0
    · obtain ⟨L, _, hL, hv⟩ := exists_tendsto_extension hK
      exact ⟨L, hL, fun i => (hv i).1⟩
    · exact hK.1 m (by omega)
  refine ⟨L, hL, fun i v w hw => ?_⟩
  have h1 := extendedSection_extendedHessian_eq hn (hδ i) hu hu0 h hq hM
    (extendedSection.apply_symm_apply ⇑v)
  rw [blownOperator_eq _ _ _ _ hT.isSymmetric] at h1
  rw [FrameFields.ext' (hw.trans h1), LinearMap.sub_apply, sub_add_cancel]
  exact hv i v

variable (hT) in
/-- **The terms of points** exist in any order but one. -/
theorem exists_isScaleTerm (hc : IsConfiguration e c) (hm : m ≠ 1) :
    ∃ B, IsScaleTerm hT m q c B := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨B, -, hB⟩ := exists_tendsto_isScaleTerm (ι := Unit) (l := ⊥) (z := ()) (hT := hT) hu hu0
    hq (fun _ => hc) (fun _ => tendsto_bot) tendsto_bot hm
  exact ⟨B (), hB ()⟩

/-- **The terms in higher orders depend continuously on the point.** -/
theorem tendsto_of_isScaleTerm (hc : IsConfiguration e c) {x : ℕ → BlownUp Y}
    (hx : ∀ᶠ n in atTop, IsConfiguration e (x n)) (h : TendsToPair e x c) (hm : m ≠ 1)
    {b : ℕ → Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hb : ∀ᶠ n in atTop, IsScaleTerm hT m q (x n) (b n)) (hB : IsScaleTerm hT m q c B) :
    Tendsto b atTop (𝓝 B) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  obtain ⟨δ, hδ, rfl, hδx, hp, hρ⟩ := exists_isTendingFamily hu hu0 hT hc hx h
  obtain ⟨b', hb', h'⟩ := exists_tendsto_isScaleTerm hu hu0 hq hδ hp hρ hm
  rw [(h' none).eq hu hu0 hq hB hc] at hb'
  refine (tendsto_map'_iff.1 hb').congr' ?_
  filter_upwards [hδx, hb] with n h1 h2
  exact (h1 ▸ h' (some n)).eq hu hu0 hq h2 (h1 ▸ hδ (some n))

end MonopoleFloer
