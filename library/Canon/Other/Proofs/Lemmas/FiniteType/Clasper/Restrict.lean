import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeryLinkUnique
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink

/-!
# The parts of a graph clasper made of whole components

A set of constituents closed under adjacency carries a graph clasper with the same charts. If
surgery on such a part gives the manifold back, surgery on the whole clasper is surgery on the
other part carried by the gluing map.

## Main definitions

* `Canon.GraphClasper.IsUnionOfComponents`: a set of constituents closed under adjacency;
* `Canon.GraphClasper.restrict`: the clasper on such a set.

## Main results

* `Canon.GraphClasper.exists_isSurgery_transport_compl`: the part that gives the manifold back
  may be dropped.
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

namespace GraphClasper

/-- A set of constituents is a union of components when it is closed under adjacency. -/
def IsUnionOfComponents (G : GraphClasper o) (A : Set (Fin G.numConstituents)) : Prop :=
  ∀ v w, G.Adjacent v w → (v ∈ A ↔ w ∈ A)

variable {G : GraphClasper o} {A : Set (Fin G.numConstituents)}

theorem IsUnionOfComponents.compl (hA : G.IsUnionOfComponents A) : G.IsUnionOfComponents Aᶜ :=
  fun v w h => not_congr (hA v w h)

theorem IsUnionOfComponents.mem_iff (hA : G.IsUnionOfComponents A) {v w : Fin G.numConstituents}
    (h : G.InSameComponent v w) : v ∈ A ↔ w ∈ A := by
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (hA _ _ hadj)

/-- The two ends of an edge lie in the same part. -/
theorem IsUnionOfComponents.attach_mem_iff (hA : G.IsUnionOfComponents A)
    (i : Fin G.numEdges × Bool) : (G.attach i).1 ∈ A ↔ (G.attach (i.1, false)).1 ∈ A :=
  hA _ _ ⟨(G.attach i).2, (G.attach (i.1, false)).2,
    (congrArg Prod.fst (G.endEquiv.apply_symm_apply i)).trans
      (congrArg Prod.fst (G.endEquiv.apply_symm_apply (i.1, false))).symm⟩

theorem IsUnionOfComponents.edge_mem_iff (hA : G.IsUnionOfComponents A)
    (x : Σ v, Fin (G.kind v).numEnds) :
    x.1 ∈ A ↔ (G.attach ((G.endEquiv x).1, false)).1 ∈ A := by
  have h := hA.attach_mem_iff (G.endEquiv x)
  rwa [show G.attach (G.endEquiv x) = x from G.endEquiv.symm_apply_apply x] at h

variable (G A)

/-- The edges of the part on `A`. -/
def restrictEdges : Set (Fin G.numEdges) := {f | (G.attach (f, false)).1 ∈ A}

/-- The constituents of the part on `A`, numbered. -/
def restrictConstituent : Fin (Nat.card A) ≃ A := (Finite.equivFin A).symm

/-- The edges of the part on `A`, numbered. -/
def restrictEdge : Fin (Nat.card (G.restrictEdges A)) ≃ G.restrictEdges A :=
  (Finite.equivFin _).symm

/-- The end of the whole clasper at which an end of the part on `A` is. -/
def restrictEnd (i : Fin (Nat.card (G.restrictEdges A)) × Bool) : Fin G.numEdges × Bool :=
  ((G.restrictEdge A i.1 : Fin G.numEdges), i.2)

variable {G A}

theorem restrictEnd_injective : Injective (G.restrictEnd A) := fun _ _ h =>
  Prod.ext ((G.restrictEdge A).injective (Subtype.ext (congrArg Prod.fst h)))
    (congrArg Prod.snd h :)

variable (hA : G.IsUnionOfComponents A)

/-- The ends of the constituents of the part on `A`. -/
def restrictEnds :
    (Σ v : Fin (Nat.card A), Fin (G.kind (G.restrictConstituent A v)).numEnds) ≃
      Fin (Nat.card (G.restrictEdges A)) × Bool :=
  ((G.restrictConstituent A).sigmaCongrLeft
      (β := fun v : A => Fin (G.kind v).numEnds)).trans
    ((Equiv.subtypeSigmaEquiv (fun v => Fin (G.kind v).numEnds) (· ∈ A)).symm.trans
      ((G.endEquiv.subtypeEquiv fun x => hA.edge_mem_iff x).trans
        ((Equiv.prodSubtypeFstEquivSubtypeProd
            (p := fun f => f ∈ G.restrictEdges A)).trans
          ((G.restrictEdge A).symm.prodCongr (Equiv.refl Bool)))))

theorem restrictEnd_restrictEnds (v : Fin (Nat.card A))
    (x : Fin (G.kind (G.restrictConstituent A v)).numEnds) :
    G.restrictEnd A (G.restrictEnds hA ⟨v, x⟩) =
      G.endEquiv ⟨(G.restrictConstituent A v : Fin G.numConstituents), x⟩ := by
  refine Prod.ext ?_ rfl
  exact congrArg Subtype.val ((G.restrictEdge A).apply_symm_apply _)

/-- The clasper on a union of components. -/
def restrict : GraphClasper o where
  numConstituents := Nat.card A
  numEdges := Nat.card (G.restrictEdges A)
  kind v := G.kind (G.restrictConstituent A v)
  endEquiv := G.restrictEnds hA
  constituentChart v := G.constituentChart (G.restrictConstituent A v)
  edgeChart f := G.edgeChart (G.restrictEdge A f)
  constituentChart_isPositiveEmbeddingOn _ := G.constituentChart_isPositiveEmbeddingOn _
  edgeChart_isPositiveEmbeddingOn _ := G.edgeChart_isPositiveEmbeddingOn _
  constituents_disjoint v w hvw := G.constituents_disjoint fun h =>
    hvw ((G.restrictConstituent A).injective (Subtype.ext h))
  edges_disjoint f g hfg := G.edges_disjoint fun h =>
    hfg ((G.restrictEdge A).injective (Subtype.ext h))
  joined := by
    rintro ⟨v, x⟩
    obtain ⟨s, hs⟩ := G.joined ⟨(G.restrictConstituent A v : Fin G.numConstituents), x⟩
    refine ⟨s, fun p hp => (hs p hp).trans ?_⟩
    rw [← G.restrictEnd_restrictEnds hA v x]
    rfl
  inter_subset v f := by
    rintro p hp
    obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 (G.inter_subset _ _ hp)
    refine mem_iUnion₂.2 ⟨j, (G.restrictEdge A).injective (Subtype.ext ?_), hm⟩
    rw [← hj, ← G.restrictEnd_restrictEnds hA v j]
    rfl

/-- A half of an edge of a part is that half in the whole clasper. -/
theorem halfEdgeImage_restrict (i : Fin (G.restrict hA).numEdges × Bool) (S : Set V) :
    (G.restrict hA).halfEdgeImage i S = G.halfEdgeImage (G.restrictEnd A i) S := by
  obtain ⟨⟨v, x⟩, rfl⟩ := (G.restrict hA).endEquiv.surjective i
  have h : G.restrictEnd A ((G.restrict hA).endEquiv ⟨v, x⟩) =
      G.endEquiv ⟨(G.restrictConstituent A v : Fin G.numConstituents), x⟩ :=
    G.restrictEnd_restrictEnds hA v x
  rw [halfEdgeImage, halfEdgeImage, Equiv.symm_apply_apply, h, Equiv.symm_apply_apply]
  congr 2
  exact congrArg G.edgeChart (congrArg Prod.fst h)

include hA in
/-- The ends of the part on `A` are the ends at constituents in `A`. -/
theorem exists_restrictEnd_eq {i : Fin G.numEdges × Bool} (hi : (G.attach i).1 ∈ A) :
    ∃ x, G.restrictEnd A x = i := by
  refine ⟨((G.restrictEdge A).symm ⟨i.1, (hA.attach_mem_iff i).1 hi⟩, i.2), Prod.ext ?_ rfl⟩
  exact congrArg Subtype.val ((G.restrictEdge A).apply_symm_apply _)

include hA in
theorem attach_restrictEnd_mem (x : Fin (Nat.card (G.restrictEdges A)) × Bool) :
    (G.attach (G.restrictEnd A x)).1 ∈ A :=
  (hA.attach_mem_iff _).2 (G.restrictEdge A x.1).2

theorem restrict_region_subset : (G.restrict hA).region ⊆ G.region :=
  union_subset_union (iUnion_subset fun _ => subset_iUnion_of_subset _ subset_rfl)
    (iUnion_subset fun f =>
      subset_iUnion_of_subset (G.restrictEdge A f : Fin G.numEdges) subset_rfl)

/-- A point of the region of a part lies in a constituent or an edge of the part. -/
theorem mem_restrict_region {p : M} (hp : p ∈ (G.restrict hA).region) :
    (∃ v ∈ A, p ∈ G.constituentChart v '' (G.kind v).region) ∨
      ∃ f ∈ G.restrictEdges A, p ∈ G.edgeChart f '' edgeRegion := by
  rcases hp with h | h
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact .inl ⟨_, (G.restrictConstituent A v).2, hv⟩
  · obtain ⟨f, hf⟩ := mem_iUnion.1 h
    exact .inr ⟨_, (G.restrictEdge A f).2, hf⟩

/-- The regions of complementary parts are disjoint. -/
theorem disjoint_restrict_compl :
    Disjoint (G.restrict hA).region (G.restrict hA.compl).region := by
  have key : ∀ {v f p}, p ∈ G.constituentChart v '' (G.kind v).region →
      p ∈ G.edgeChart f '' edgeRegion → (v ∈ A ↔ f ∈ G.restrictEdges A) := fun {v f p} h h' => by
    obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 (G.inter_subset v f ⟨h, h'⟩)
    exact (hA.edge_mem_iff ⟨v, j⟩).trans (by rw [hj]; rfl)
  refine disjoint_left.2 fun p hp hp' => ?_
  rcases mem_restrict_region hA hp with ⟨v, hv, h⟩ | ⟨f, hf, h⟩ <;>
    rcases mem_restrict_region hA.compl hp' with ⟨w, hw, h'⟩ | ⟨g, hg, h'⟩
  · exact disjoint_left.1 (G.constituents_disjoint (i := v) (j := w)
      fun e => hw (show w ∈ A from e ▸ hv)) h h'
  · exact hg ((key h h').1 hv)
  · exact hw ((key h' h).2 hf)
  · exact disjoint_left.1 (G.edges_disjoint (i := f) (j := g)
      fun e => hg (show g ∈ G.restrictEdges A from e ▸ hf)) h h'

theorem region_eq_restrict_union :
    G.region = (G.restrict hA).region ∪ (G.restrict hA.compl).region := by
  refine Subset.antisymm ?_ (union_subset (restrict_region_subset _) (restrict_region_subset _))
  rintro p (h | h)
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    by_cases hvA : v ∈ A
    · refine .inl (.inl (mem_iUnion.2 ⟨(G.restrictConstituent A).symm ⟨v, hvA⟩, ?_⟩))
      show p ∈ G.constituentChart _ '' (G.kind _).region
      rwa [Equiv.apply_symm_apply]
    · refine .inr (.inl (mem_iUnion.2 ⟨(G.restrictConstituent Aᶜ).symm ⟨v, hvA⟩, ?_⟩))
      show p ∈ G.constituentChart _ '' (G.kind _).region
      rwa [Equiv.apply_symm_apply]
  · obtain ⟨f, hf⟩ := mem_iUnion.1 h
    by_cases hfA : f ∈ G.restrictEdges A
    · refine .inl (.inr (mem_iUnion.2 ⟨(G.restrictEdge A).symm ⟨f, hfA⟩, ?_⟩))
      show p ∈ G.edgeChart _ '' edgeRegion
      rwa [Equiv.apply_symm_apply]
    · refine .inr (.inr (mem_iUnion.2 ⟨(G.restrictEdge Aᶜ).symm ⟨f, hfA⟩, ?_⟩))
      show p ∈ G.edgeChart _ '' edgeRegion
      rwa [Equiv.apply_symm_apply]

variable [T2Space M]

/-- The tubes of the link of a clasper that belong to a part give the link of the part. -/
theorem IsSurgeryLink.restrict {τ : Fin G.numEdges × Bool → Circle × ℂ → M}
    (hτ : G.IsSurgeryLink τ) :
    (G.restrict hA).IsSurgeryLink (τ ∘ G.restrictEnd A) := by
  refine ⟨⟨fun x => hτ.1.tube _, fun x y hxy => hτ.1.disjoint (restrictEnd_injective.ne hxy),
    inferInstanceAs (Finite (Fin (Nat.card (G.restrictEdges A)) × Bool))⟩, fun x => ?_⟩
  obtain ⟨hr, hc, hp⟩ := hτ.2 (G.restrictEnd A x)
  refine ⟨?_, hc.trans (halfEdgeImage_restrict hA x hairpin).symm,
    fun z t ht => (halfEdgeImage_restrict hA x framingPlane).symm ▸ hp z t ht⟩
  set O := ((G.restrict hA.compl).region)ᶜ ∩ interior G.region
  have hO : IsOpen O :=
    (G.restrict hA.compl).isCompact_region.isClosed.isOpen_compl.inter isOpen_interior
  have hOR : O ⊆ (G.restrict hA).region := fun p hp =>
    ((region_eq_restrict_union hA).subset (interior_subset hp.2)).resolve_right hp.1
  refine Subset.trans ?_ (interior_maximal hOR hO)
  have hcon : IsPreconnected (range (τ (G.restrictEnd A x))) :=
    isPreconnected_range (hτ.1.tube _).isOpenEmbedding.continuous
  refine fun p hpr => ⟨fun hm => ?_, hr hpr⟩
  obtain ⟨q, hq⟩ : (coreCircle (τ (G.restrictEnd A x))).Nonempty := range_nonempty _
  have hqA : q ∈ (G.restrict hA).region := by
    rw [hc, ← halfEdgeImage_restrict hA] at hq
    exact halfEdgeImage_subset subset_union_left x hq
  obtain ⟨r, -, hrA, hrAc⟩ := isPreconnected_closed_iff.1 hcon _ _
    (G.restrict hA).isCompact_region.isClosed (G.restrict hA.compl).isCompact_region.isClosed
    ((hr.trans interior_subset).trans (region_eq_restrict_union hA).subset)
    ⟨q, coreCircle_subset_range _ hq, hqA⟩ ⟨p, hpr, hm⟩
  exact disjoint_left.1 (disjoint_restrict_compl hA) hrA hrAc

variable {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N]
  {o' : ManifoldOrientation (𝓡 3) N}

/-- If surgery on a part gives the manifold back, surgery on the clasper is surgery on the other
part, carried by a map of the manifold defined off the link of the first. -/
theorem exists_isSurgery_transport_compl (hN : G.IsSurgery o')
    (hself : (G.restrict hA).IsSurgery o) :
    ∃ (U : Set M) (f : M → M) (hf : IsOpenPush o o U f) (hU : (G.restrict hA.compl).region ⊆ U),
      ((G.restrict hA.compl).transport hf hU).IsSurgery o' := by
  obtain ⟨τ, hτ, hs⟩ := hN
  obtain ⟨τ', hτ', hs'⟩ := hself
  obtain ⟨σ, ψ, h₁⟩ := (hτ'.isFramedSurgery_iff (hτ.restrict hA)).1 hs'
  let Fmap : (Fin (Nat.card (G.restrictEdges A)) × Bool) ⊕
      (Fin (Nat.card (G.restrictEdges Aᶜ)) × Bool) → Fin G.numEdges × Bool :=
    Sum.elim (G.restrictEnd A) (G.restrictEnd Aᶜ)
  have hF : Bijective Fmap := by
    refine ⟨restrictEnd_injective.sumElim restrictEnd_injective fun a b h =>
      attach_restrictEnd_mem hA.compl b (h ▸ attach_restrictEnd_mem hA a), fun i => ?_⟩
    by_cases hi : (G.attach i).1 ∈ A
    · obtain ⟨x, hx⟩ := exists_restrictEnd_eq hA hi
      exact ⟨.inl x, hx⟩
    · obtain ⟨x, hx⟩ := exists_restrictEnd_eq hA.compl hi
      exact ⟨.inr x, hx⟩
  obtain ⟨σ₂, ψ₂, h₂⟩ : IsFramedSurgery o o'
      (Sum.elim (τ ∘ G.restrictEnd A) (τ ∘ G.restrictEnd Aᶜ)) := by
    have h := hs.reindex (Equiv.ofBijective Fmap hF)
    rwa [show τ ∘ ⇑(Equiv.ofBijective Fmap hF) =
      Sum.elim (τ ∘ G.restrictEnd A) (τ ∘ G.restrictEnd Aᶜ) from
        Sum.comp_elim τ (G.restrictEnd A) (G.restrictEnd Aᶜ)] at h
  obtain ⟨φ, hφ⟩ := h₁.sublink h₂
  have hU : (G.restrict hA.compl).region ⊆ (⋃ x, coreCircle ((τ ∘ G.restrictEnd A) x))ᶜ :=
    fun p hp hm => by
      obtain ⟨x, hx⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (disjoint_restrict_compl hA)
        (interior_subset (((hτ.restrict hA).2 x).1 (coreCircle_subset_range _ hx))) hp
  exact ⟨_, ψ, h₁.isOpenPush, hU, _,
    (G.restrict hA.compl).isSurgeryLink_transport h₁.isOpenPush hU (hτ.restrict hA.compl),
    _, φ, hφ⟩

end GraphClasper

end Canon
