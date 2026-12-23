/-
Composites whose inserted coupons are off the base points of the surface between the parts.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Moved
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.OffGraph

/-!
# Composites with inserted coupons off the base points

A coupon that is inserted in a composite can contain base points of the surface between the parts.
The parts can be moved, so that it does not.

## Main results

* `Supplements.GraphHQFT.exists_composite_off`: a coloured cobordism that is composed of two is
  composed of them in such a way that no base point of the surface between them is on its graph.
-/

open Set Function Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB Clasper
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N}

theorem isClosed_bothGraphs (K : P.Composite R Q) : IsClosed (bothGraphs K) :=
  (K.isClosedEmbedding₀.isClosedMap _ P.graph.isClosed_support).union
    (K.isClosedEmbedding₁.isClosedMap _ R.graph.isClosed_support)

/-- A base point of the surface between the parts is moved off the graph. -/
theorem exists_isClear (K : P.Composite R Q) {m : M.M} (hm : m ∈ M.basepoints)
    (hmQ : K.j₀ (P.target.toFun m) ∈ Q.graph.support) :
    ∃ Ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W, IsClear K Ψ ∧
      Ψ.toFun 1 (K.j₀ (P.target.toFun m)) ∉ Q.graph.support ∧ ∀ m' ∈ M.basepoints, m' ≠ m →
        Ψ.toFun 1 (K.j₀ (P.target.toFun m')) = K.j₀ (P.target.toFun m') := by
  have hmK : K.j₀ (P.target.toFun m) ∉ bothGraphs K := fun h =>
    disjoint_left.1 M.disjoint_marks ((P.target.mem_marks m).1 ((mem_bothGraphs_iff₀ K _).1 h)) hm
  obtain ⟨a, q, hq, hqm⟩ := mem_iUnion.1
    (((support_composite K).subset hmQ).resolve_left hmK)
  have hqb := RibbonGraph.square_subset hq
  have hinj : Injective (K.j₀ ∘ P.target.toFun) :=
    K.isClosedEmbedding₀.injective.comp P.target.injective
  let F : Set Q.space.W := basePoints Q.toXGraph ∪ copies Q.toXGraph ∪
    (K.j₀ ∘ P.target.toFun) '' (M.basepoints \ {m})
  have hb : ∀ M : HQFT.PointedClosedManifold.{0} 2, M.basepoints.Finite :=
    HQFTExterior.finite_basepoints
  have hF : F.Finite := (((((hb _).image _).union ((hb _).image _)).union Q.finite_points).union
    (finite_range _)).union (((hb _).subset sdiff_subset).image _)
  have hmF : K.j₀ (P.target.toFun m) ∉ F := by
    rintro (((h | h) | ⟨e, h⟩) | ⟨m', hm', h⟩)
    exacts [Q.graph.boundaryPoint_notMem h hmQ, (Q.point_mem _ h).1 hmQ,
      (Q.graph.copy e).2 (mem_of_eq_of_mem h hmQ), hm'.2 (hinj h)]
  let B : Set Q.space.W := ⋃ c : {c // c ≠ (K.junction a).coupon}, Q.graph.coupon c '' box
  have hB : IsClosed B := isClosed_iUnion_of_finite fun c =>
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn
      (Q.graph.continuousOn_thick (.inr c))).isClosed
  have hmB : K.j₀ (P.target.toFun m) ∉ B := fun h => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (Q.graph.coupon_disjoint c _ c.2) hc ⟨q, hqb, hqm⟩
  obtain ⟨Ψ, hΨ, h, hr⟩ := exists_isotopy_off (Γ := Q.graph) hqb hq.2.2
    (((isClosed_bothGraphs K).union (hF.isClosed.union hB)).isOpen_compl)
    (by rw [hqm]; exact fun h => h.elim hmK fun h => h.elim hmF hmB)
  rw [hqm] at h
  refine ⟨Ψ, ⟨disjoint_left.2 fun w hw h => hΨ hw (.inl h),
    disjoint_left.2 fun w hw h => hΨ hw (.inr (.inl (.inl h))),
    fun c hc p hp => Ψ.fixed 1 _ fun h => hΨ h <| .inr <| .inr <|
      mem_iUnion.2 ⟨⟨c, (hc a).symm⟩, mem_image_of_mem _ hp⟩, fun r p hp => ?_⟩,
    h, fun m' hm' h => Ψ.fixed 1 _ fun hw => hΨ hw (.inr (.inl (.inr ⟨m', ⟨hm', h⟩, rfl⟩)))⟩
  obtain ⟨t, ht, h, H⟩ := hr r p hp
  exact ⟨t, ht, h, H.imp_right fun ⟨top, e, H⟩ => ⟨a, top, e, H⟩⟩

/-- **No base point on the inserted coupons**: a coloured cobordism that is composed of two is also
composed of them in such a way that the base points of the surface between them are off its
graph. -/
theorem exists_composite_off (K : P.Composite R Q) : ∃ K' : P.Composite R Q,
    Disjoint ((K'.j₀ ∘ P.target.toFun) '' M.basepoints) Q.graph.support := by
  induction hn : {m ∈ M.basepoints | K.j₀ (P.target.toFun m) ∈ Q.graph.support}.ncard
    generalizing K with
  | zero =>
    have h := (ncard_eq_zero ((HQFTExterior.finite_basepoints _).subset (sep_subset _ _))).1 hn
    refine ⟨K, disjoint_left.2 ?_⟩
    rintro _ ⟨m, hm, rfl⟩ hmQ
    exact h.subset ⟨hm, hmQ⟩
  | succ n ih =>
    obtain ⟨m, hm, hmQ⟩ := nonempty_of_ncard_ne_zero (hn.trans_ne n.succ_ne_zero)
    obtain ⟨Ψ, hΨ, h, h'⟩ := exists_isClear K hm hmQ
    obtain ⟨K', hK', -⟩ := exists_moved hΨ
    refine ih K' ?_
    have hs : {m ∈ M.basepoints | K'.j₀ (P.target.toFun m) ∈ Q.graph.support} =
        {m ∈ M.basepoints | K.j₀ (P.target.toFun m) ∈ Q.graph.support} \ {m} := by
      ext m'
      refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨h₁, ?_⟩⟩
      · rw [hK'] at h₂
        have h₃ : m' ≠ m := fun e => h (e ▸ h₂)
        exact ⟨⟨h₁, h' m' h₁ h₃ ▸ h₂⟩, h₃⟩
      · rw [hK']
        exact mem_of_eq_of_mem (h' m' h₁ h₃) h₂
    rw [hs]
    exact (ncard_sdiff_singleton_of_mem
      (s := {m ∈ M.basepoints | K.j₀ (P.target.toFun m) ∈ Q.graph.support}) ⟨hm, hmQ⟩).trans
        (congrArg (· - 1) hn)

end Supplements.GraphHQFT

end
