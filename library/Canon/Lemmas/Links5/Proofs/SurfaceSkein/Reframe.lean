/-
Ribbon diagrams of a surface with other band vectors.
-/
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.Fields
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.PictureFamily

/-!
# Ribbon diagrams of a surface with other band vectors

The vectors in the bands of a ribbon diagram of a surface may be replaced by others that are nowhere
tangent to the cores, have the same directions at the coupons and are the same near the two faces.
When the segments between the old and the new vectors are such vectors too, the new diagram is
isotopic to the old one.

## Main definitions and results

* `Links5.SurfaceSkein.IsFraming`: vectors that may replace those in the bands.
* `Links5.SurfaceSkein.IsFraming.isIsotopic_diagram`: the new diagram is isotopic to the old one.
-/

open CategoryTheory MonoidalCategory Set Bundle Function
open scoped Manifold ContDiff

universe v u w

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram CouponColour EmbeddedRibbonGraph)
open Canon.Skein (RibbonPicture)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V I S}

/-- The vectors in the bands of a diagram. -/
def bandVector (T : SkeinDiagram X Y) (e : T.graph.Strand) (t : ℝ) : E × ℝ := (T.graph.band e t).2

/-- Vectors along the strands of a diagram that may replace those in its bands. -/
structure IsFraming (T : SkeinDiagram X Y) (w : T.graph.Strand → ℝ → E × ℝ) : Prop where
  smooth : ∀ e, ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ)).tangent ∞
    (fun t => (⟨T.graph.curve e t, w e t⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))) (T.graph.domain e)
  periodic : ∀ i, Periodic (w (.inl i)) 1
  independent : ∀ e, ∀ t ∈ T.graph.domain e,
    LinearIndependent ℝ ![(T.graph.velocity e t : E × ℝ), w e t]
  port : ∀ i (b : Fin 2) x, T.graph.endpoint (i, b) = Sum.inl x → ∃ k : ℝ, 0 < k ∧
    w (.inr i) ((b : ℕ) : ℝ) = k • bandVector T (.inr i) ((b : ℕ) : ℝ)
  collar : ∃ η > 0, ∀ e, ∀ t ∈ T.graph.domain e, (T.graph.curve e t).2 ∉ Ioo η (1 - η) →
    w e t = bandVector T e t

namespace IsFraming

variable {T : SkeinDiagram X Y} {w : T.graph.Strand → ℝ → E × ℝ}

/-- The graph with the new vectors. -/
def graph (h : IsFraming T w) :
    EmbeddedRibbonGraph V (CouponColour V) (I.prod 𝓘(ℝ)) (S × ℝ) where
  numLoops := T.graph.numLoops
  numEdges := T.graph.numEdges
  numCoupons := T.graph.numCoupons
  numEnds := T.graph.numEnds
  loop i t := ⟨(T.graph.loop i t).proj, w (.inl i) t⟩
  edge i t := ⟨(T.graph.edge i t).proj, w (.inr i) t⟩
  coupon := T.graph.coupon
  loopColour := T.graph.loopColour
  edgeColour := T.graph.edgeColour
  label := T.graph.label
  endpoint := T.graph.endpoint
  isFramedLinkBand := by
    refine ⟨fun i => contMDiffOn_univ.1 (h.smooth (.inl i)), fun i t => ?_,
      fun i j s t e => T.graph.isFramedLinkBand.injective i j s t e, fun i t => ?_⟩
    · show (⟨(T.graph.loop i (t + 1)).proj, w (.inl i) (t + 1)⟩ :
        TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) = _
      rw [h.periodic i t, T.graph.isFramedLinkBand.periodic i t]
    · have h := h.independent (.inl i) t (mem_univ t)
      rw [EmbeddedRibbonGraph.velocity, show T.graph.domain (.inl i) = univ from rfl,
        mfderivWithin_univ] at h
      exact h
  smooth_edge i := h.smooth (.inr i)
  independent_edge i t ht := h.independent (.inr i) t ht
  smooth_coupon := T.graph.smooth_coupon
  immersed_coupon := T.graph.immersed_coupon
  injOn_edge := T.graph.injOn_edge
  injOn_coupon := T.graph.injOn_coupon
  loop_ne_edge := T.graph.loop_ne_edge
  loop_notMem_coupon := T.graph.loop_notMem_coupon
  edge_notMem_coupon := T.graph.edge_notMem_coupon
  end_notMem_coupon := T.graph.end_notMem_coupon
  attached i b c p hx := by
    obtain ⟨h₁, h₂, h₃, a, e, ha, hae, hv, hf⟩ := T.graph.attached i b c p hx
    obtain ⟨k, hk, hw⟩ := h.port i b _ hx
    refine ⟨h₁, h₂, h₃, a, k * e, ha, ?_, hv, ?_⟩
    · rw [mul_left_comm]
      exact mul_neg_of_pos_of_neg hk hae
    · exact hw.trans ((congrArg (k • ·) hf).trans (smul_smul _ _ _))

/-- What the ribbons with the new vectors put into a picture. -/
theorem ofGraph_graph (h : IsFraming T w) : RibbonPicture.ofGraph h.graph =
    ({d | ∃ e, ∃ t ∈ T.graph.domain e, ∃ r : ℝ, 0 < r ∧
      d = (⟨T.graph.curve e t, w e t⟩, ⟨T.graph.curve e t, r • T.graph.velocity e t⟩,
        T.graph.strandColour e)}, T.picture.coupons) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    exacts [⟨.inl i, t, ht, r, hr, rfl⟩, ⟨.inr i, t, ht, r, hr, rfl⟩]
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    exacts [⟨.inl i, t, ht, r, hr, rfl⟩, ⟨.inr i, t, ht, r, hr, rfl⟩]

/-- The diagram with the new vectors. -/
def diagram (h : IsFraming T w) : SkeinDiagram X Y where
  graph := h.graph
  free_end := T.free_end
  collar := by
    obtain ⟨η, hη⟩ := T.collar
    obtain ⟨ε, hε, hw⟩ := h.collar
    have hm : T.IsCollarWidth (min η ε) := SkeinDiagram.IsCollarWidth.mono (T := T) hη
      (lt_min hη.1 hε) (min_le_left _ _)
    refine ⟨min η ε, hm.1, hm.2.1, Eq.trans ?_ hm.2.2⟩
    rw [h.ofGraph_graph]
    have key : ∀ e, ∀ t ∈ T.graph.domain e, (T.graph.curve e t).2 ∉ Ioo (min η ε) (1 - min η ε) →
        (⟨T.graph.curve e t, w e t⟩ : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)) = T.graph.band e t :=
      fun e t ht hh => TotalSpace.ext rfl (heq_of_eq (hw e t ht fun h' => hh
        ⟨(min_le_right _ _).trans_lt h'.1, h'.2.trans_le (sub_le_sub_left (min_le_right _ _) _)⟩))
    refine Prod.ext (Set.ext fun d => and_congr_left fun hd => exists_congr fun e =>
      exists_congr fun t => and_congr_right fun ht => exists_congr fun r => and_congr_right fun _ =>
        ⟨?_, ?_⟩) rfl
    · rintro rfl
      rw [key e t ht hd]
    · rintro rfl
      rw [key e t ht hd]

/-- The diagram with the new vectors has the cores, coupons and colours of the old one. -/
theorem hasPieces_diagram (h : IsFraming T w) : h.diagram.graph.HasPieces T.graph
    (fun i t => ⟨(T.graph.loop i t).proj, w (.inl i) t⟩)
    (fun i t => ⟨(T.graph.edge i t).proj, w (.inr i) t⟩) T.graph.coupon :=
  ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- **The diagram with the new vectors is isotopic to the old one** when all vectors between the old
and the new ones may replace the old ones. -/
theorem isIsotopic_diagram (h : IsFraming T w) (hl : ∀ l ∈ Icc (0 : ℝ) 1,
    IsFraming T fun e t => (1 - l) • bandVector T e t + l • w e t) : T.IsIsotopic h.diagram := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have key : ∀ e, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ)).tangent ∞ (fun p : ℝ × ℝ =>
      (⟨T.graph.curve e p.2, (1 - σ p.1) • bandVector T e p.2 + σ p.1 • w e p.2⟩ :
        TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ))) (univ ×ˢ T.graph.domain e) := fun e p hp => by
    have hs : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ T.graph.domain e) (T.graph.domain e) :=
      fun q hq => hq.2
    exact Canon.contMDiffWithinAt_smul_add_smul
      ((T.graph.contMDiffOn_band e p.2 hp.2).comp p (contDiff_snd.contMDiff p).contMDiffWithinAt hs)
      ((h.smooth e p.2 hp.2).comp p (contDiff_snd.contMDiff p).contMDiffWithinAt hs)
      ((contDiff_const.sub hσ).contMDiff p).contMDiffWithinAt (hσ.contMDiff p).contMDiffWithinAt
  refine .rel _ _ ⟨fun i p => ⟨(T.graph.loop i p.2).proj,
      (1 - σ p.1) • bandVector T (.inl i) p.2 + σ p.1 • w (.inl i) p.2⟩,
    fun i p => ⟨(T.graph.edge i p.2).proj,
      (1 - σ p.1) • bandVector T (.inr i) p.2 + σ p.1 • w (.inr i) p.2⟩,
    fun c p => T.graph.coupon c p.2, fun i => ?_, fun i => key (.inr i), fun c => ?_, fun s => ?_,
    fun i t => ?_, fun i t ht => ?_, fun _ _ _ => rfl, ?_⟩
  · have := key (.inl i)
    rwa [show T.graph.domain (.inl i) = univ from rfl, univ_prod_univ, contMDiffOn_univ] at this
  · exact (T.graph.smooth_coupon c).comp contDiff_snd.contMDiff
  · exact ⟨_, (hl _ ⟨Real.smoothTransition.nonneg s,
      Real.smoothTransition.le_one s⟩).hasPieces_diagram⟩
  · simp only [σ, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
    rfl
  · simp only [σ, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
    rfl
  · simp only [σ, Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
    exact h.hasPieces_diagram

end IsFraming

end Links5.SurfaceSkein

end
