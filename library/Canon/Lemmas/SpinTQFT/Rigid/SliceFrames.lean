/-
Frames of a disjoint union and frames of a cylinder at one time.
-/
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds
import Canon.Lemmas.Bordism.GluingTransport
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.SpinTQFT.Rigid.PushEmbedding

/-!
# Frames over parts and over slices

Transports on the frames of a disjoint union are determined over the parts, and the adapted frames
of a cylinder are those of the surface at one time.

## Main results

* `PathTransport.eq_of_comap_frames_sum`, `PathTransport.exists_frame_sum`
* `BordismB.cylinderFrame_injective`

## Main definitions

* `BordismB.timeFrame M t`: the adapted frames at one time.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold.OrientedFrameBundle

noncomputable section

namespace PathTransport

/-- Transports agree when they agree on two clopen pieces that cover the space. -/
theorem eq_of_comap_eq_of_clopen {A B X G : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] [Group G] {a : C(A, X)} {b : C(B, X)} (ha : Topology.IsEmbedding a)
    (hb : Topology.IsEmbedding b) (hcov : range a ∪ range b = univ) (hca : IsClopen (range a))
    (hcb : IsClopen (range b)) {τ τ' : PathTransport X G} (h : τ.comap a = τ'.comap a)
    (h' : τ.comap b = τ'.comap b) : τ = τ' := by
  refine ext' fun {x y} γ => ?_
  have aux : ∀ {C : Type} [TopologicalSpace C] (c : C(C, X)), Topology.IsEmbedding c →
      IsClopen (range c) → x ∈ range c → τ.comap c = τ'.comap c → τ.toFun γ = τ'.toFun γ := by
    intro C _ c hc hcl hx he
    have hmem : ∀ t, γ t ∈ range c := fun t =>
      ((hcl.preimage γ.continuous).eq_univ ⟨0, show γ 0 ∈ range c from γ.source.symm ▸ hx⟩).symm.subset
        (mem_univ t)
    let l : C(unitInterval, C) := γ.toContinuousMap.liftOfEmbedding hc hmem
    have hl : ∀ t, c (l t) = γ t := fun t => ContinuousMap.apply_liftOfEmbedding hc _ _ t
    let δ : Path (l 0) (l 1) := ⟨l, rfl, rfl⟩
    rw [τ.toFun_congr γ (δ.map c.continuous) fun t => (hl t).symm,
      τ'.toFun_congr γ (δ.map c.continuous) fun t => (hl t).symm]
    exact congrArg (fun ρ : PathTransport C G => ρ.toFun δ) he
  rcases (hcov.symm ▸ mem_univ x : x ∈ range a ∪ range b) with hx | hx
  · exact aux a ha hca hx h
  · exact aux b hb hcb hx h'

/-- Transports on the frames of a disjoint union agree when they agree over both parts. -/
theorem eq_of_comap_frames_sum {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I M') {G : Type} [Group G]
    {τ τ' : PathTransport (Manifold.OrientedFrameBundle (o.sum o')) G}
    (h : τ.comap (push (Manifold.Orientation.preserves_inl o o') ContMDiff.inl) =
      τ'.comap (push (Manifold.Orientation.preserves_inl o o') ContMDiff.inl))
    (h' : τ.comap (push (Manifold.Orientation.preserves_inr o o') ContMDiff.inr) =
      τ'.comap (push (Manifold.Orientation.preserves_inr o o') ContMDiff.inr)) : τ = τ' := by
  refine eq_of_comap_eq_of_clopen (isEmbedding_push _ _ Topology.IsEmbedding.inl)
    (isEmbedding_push _ _ Topology.IsEmbedding.inr) ?_ ?_ ?_ h h'
  · rw [range_push, range_push, ← preimage_union, range_inl_union_range_inr, preimage_univ]
  · rw [range_push]
    exact isClopen_range_inl.preimage (proj (o := o.sum o')).continuous
  · rw [range_push]
    exact isClopen_range_inr.preimage (proj (o := o.sum o')).continuous

/-- A frame of a disjoint union is carried from one of the parts. -/
theorem exists_frame_sum {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M']
    [ChartedSpace H M'] [IsManifold I 1 M'] {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I M'} (r : Manifold.OrientedFrameBundle (o.sum o')) :
    (∃ a, push (Manifold.Orientation.preserves_inl o o') ContMDiff.inl a = r) ∨
      ∃ b, push (Manifold.Orientation.preserves_inr o o') ContMDiff.inr b = r :=
  (range_inl_union_range_inr.symm.subset (mem_univ (proj r))).imp
    (mem_range_push _ _ r) (mem_range_push _ _ r)

end PathTransport

namespace BordismB

/-- A cylinder frame determines its time and its frame of the surface. -/
theorem cylinderFrame_injective {m : ℕ} (M : ClosedOrientedManifold m) :
    Function.Injective (cylinderFrame M) := by
  rintro ⟨t, p⟩ ⟨t', p'⟩ h
  have hb := (proj_cylinderFrame (M := M) (t, p)).symm.trans
    ((congrArg (fun a => cylinderDiffeomorph M (proj a)) h).trans (proj_cylinderFrame (t', p')))
  refine Prod.ext (congrArg Prod.fst hb :) (Subtype.ext (Prod.ext (congrArg Prod.snd hb :)
    (funext fun k => ?_)))
  obtain ⟨i, rfl⟩ : ∃ i : Fin m, k = Fin.cast finrank_euclideanSpace_fin.symm i :=
    ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
  exact ((isAdapted_cylinderFrame t p).2.2.2 i).2.symm.trans
    ((congrArg (fun a : Manifold.OrientedFrameBundle (cylinder M).orientation =>
      tangentMap (𝓡∂ (m + 1)) (𝓡 m) (fun w => (cylinderDiffeomorph M w).2)
        (a.1.2 (Fin.cast finrank_euclideanSpace_fin.symm i.succ))) h).trans
      ((isAdapted_cylinderFrame t' p').2.2.2 i).2)

variable {M : ClosedOrientedManifold 2}

/-- The adapted frames at one time. -/
def timeFrame (M : ClosedOrientedManifold 2) (t : Icc (0 : ℝ) 1) :
    C(Manifold.OrientedFrameBundle M.orientation,
      Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  (cylinderFrame M).comp ⟨fun p => (t, p), continuous_const.prodMk continuous_id⟩

end BordismB
