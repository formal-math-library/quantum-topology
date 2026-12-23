/-
Filling systems of disjoint unions.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.ThinStrips
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.SeamOrder
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Unions
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Fillings

/-!
# Filling systems of disjoint unions

The filling systems of a disjoint union of surfaces are the pairs of filling systems of its parts.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.addFillings`: the filling system of a pair.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion.surjective_addFillings`: all are of this form.
-/

open ChainFactorization Set Function Topology Manifold
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The strips of a cut system that lie in an open and closed part of a surface form a cut system of
this part. -/
theorem IsCutSystem.exists_part {S P ι : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [T2Space P] [Finite ι] {κ : ι → Strip P}
    (hκ : IsCutSystem κ) {g : S → P} (hg : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ g) (hgi : Injective g)
    (hgc : IsClosed (range g)) :
    ∃ ν : {k // range (κ k).toFun ⊆ range g} → Strip S,
      (∀ k, (ν k).map hg hgi = κ k) ∧ IsCutSystem ν := by
  have hgo := isOpenEmbedding_of_isLocalDiffeomorph hg hgi
  choose ν hν using fun k : {k // range (κ k).toFun ⊆ range g} => (κ k).exists_map_eq hg hgi k.2
  have h1 : ∀ k, g '' range (ν k).arc.1 = range (κ k).arc.1 := fun k => by
    rw [← hν k, range_arc_map]
  refine ⟨ν, hν, hκ.comap hgo hgc.isOpen_compl disjoint_compl_right (fun z _ => em _)
    (fun k k' hk => ?_) ?_⟩
  · refine (disjoint_image_iff hgi).1 ?_
    rw [h1, h1]
    exact hκ.disjoint fun h => hk (Subtype.ext h)
  · ext y
    rw [mem_preimage, mem_iUnion, mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, (h1 k).le (mem_image_of_mem g hk)⟩
    · rintro ⟨k, t, hk⟩
      have h2 : range (κ k).toFun ⊆ range g :=
        (κ k).range_subset (V := ⟨range g, hgo.isOpen_range⟩) hgc (z := middlePoint t) ⟨y, hk.symm⟩
      exact ⟨⟨k, h2⟩, hgi.mem_set_image.1 ((h1 ⟨k, h2⟩).ge ⟨t, hk⟩)⟩

namespace SurfaceFamily.IsUnion

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {Y : SurfaceFamily α' β' n} {Z : SurfaceFamily (α.union α') (β.union β') n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
  (h : IsUnion X Y Z i j)

include h

/-- The classes of arcs of the parts of a union are different. -/
theorem arcs_ne (c : ArcClass ((𝓡∂ 2).boundary X.carrier))
    (c' : ArcClass ((𝓡∂ 2).boundary Y.carrier)) :
    h.left.isEmbeddingFamily.arcs c ≠ h.right.isEmbeddingFamily.arcs c' := by
  obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨γ', rfl⟩ := ZerothHomotopy.mk_surjective c'
  intro h'
  have h1 := pathComponent_subset_component _ (ArcClass.joinedIn_of_mk_eq_mk h').joined
  obtain ⟨x, hx⟩ := IsClopen.connectedComponent_subset ⟨h.isClosed_range_left _,
    (h.left.isEmbeddingFamily.isOpenEmbedding _).isOpen_range⟩ (mem_range_self _) h1
  exact h.ne _ _ _ hx

/-- Filling systems of the parts of a union as filling systems of the union. -/
def addFillings : X.Fillings × Y.Fillings →o Z.Fillings where
  toFun A := ⟨_, h.isFilling A.1.2 A.2.2⟩
  monotone' _ _ hA := union_subset_union (image_mono hA.1) (image_mono hA.2)

/-- The order of the filling systems of a union. -/
theorem le_of_addFillings_le {A B : X.Fillings × Y.Fillings}
    (hA : h.addFillings A ≤ h.addFillings B) : A ≤ B := by
  constructor
  · intro c hc
    rcases hA (.inl ⟨c, hc, rfl⟩) with ⟨c', hc', h'⟩ | ⟨c', -, h'⟩
    · exact injective_mapArcs _ (h.left.injective _) (h.isClosed_range_left _) h' ▸ hc'
    · exact (h.arcs_ne c c' h'.symm).elim
  · intro c hc
    rcases hA (.inr ⟨c, hc, rfl⟩) with ⟨c', -, h'⟩ | ⟨c', hc', h'⟩
    · exact (h.arcs_ne c' c h').elim
    · exact injective_mapArcs _ (h.right.injective _) (h.isClosed_range_right _) h' ▸ hc'

/-- **The filling systems of a union** are the pairs of filling systems of its parts. -/
theorem surjective_addFillings : Surjective h.addFillings := by
  rintro ⟨C, hC⟩
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  have hi := h.left.isEmbeddingFamily.isLocalDiffeomorph_apply b
  have hj := h.right.isEmbeddingFamily.isLocalDiffeomorph_apply b
  have hii := h.left.injective b
  have hji := h.right.injective b
  obtain ⟨m, κ, hκ, hCκ⟩ := hC b
  obtain ⟨ν, hν, hν'⟩ := hκ.exists_part hi hii (h.isClosed_range_left b)
  obtain ⟨μ, hμ, hμ'⟩ := hκ.exists_part hj hji (h.isClosed_range_right b)
  refine ⟨(⟨_, (isFilling_iff b).2 (hν'.isFillingSystem _)⟩,
    ⟨_, (isFilling_iff b).2 (hμ'.isFillingSystem _)⟩), Subtype.ext ?_⟩
  show mapArcs hi '' (_ ∪ _) ∪ mapArcs hj '' (_ ∪ _) = C
  have h1 : arcClasses (Z.collarStrip b) = mapArcs hi '' arcClasses (X.collarStrip b) ∪
      mapArcs hj '' arcClasses (Y.collarStrip b) := by
    rw [mapArcs_arcClasses hi hii, mapArcs_arcClasses hj hji, ← arcClasses_sum, arcClasses,
      ← unionEnds.surjective.iUnion_comp]
    refine iUnion_congr fun e => ?_
    have h2 : Z.collarStrip b (unionEnds e) = Sum.elim (Strip.map hi hii ∘ X.collarStrip b)
        (Strip.map hj hji ∘ Y.collarStrip b) e := by
      rcases e with (k | k) | (k | k)
      exacts [Strip.ext (funext (h.incoming_left k b)), Strip.ext (funext (h.outgoing_left k b)),
        Strip.ext (funext (h.incoming_right k b)), Strip.ext (funext (h.outgoing_right k b))]
    rw [h2]
  have h2 : arcClasses κ = mapArcs hi '' arcClasses ν ∪ mapArcs hj '' arcClasses μ := by
    rw [mapArcs_arcClasses hi hii, mapArcs_arcClasses hj hji,
      show Strip.map hi hii ∘ ν = κ ∘ Subtype.val from funext hν,
      show Strip.map hj hji ∘ μ = κ ∘ Subtype.val from funext hμ]
    refine Subset.antisymm (iUnion_subset fun k => ?_) (union_subset
      (iUnion_subset fun k => subset_iUnion_of_subset k.1 subset_rfl)
      (iUnion_subset fun k => subset_iUnion_of_subset k.1 subset_rfl))
    have hio := (h.left.isEmbeddingFamily.isOpenEmbedding b).isOpen_range
    have hjo := (h.right.isEmbeddingFamily.isOpenEmbedding b).isOpen_range
    rcases h.mem_range b ((κ k).toFun (middlePoint 0)) with hk | hk
    · exact .trans (subset_iUnion_of_subset ⟨k, (κ k).range_subset (V := ⟨_, hio⟩)
        (h.isClosed_range_left b) hk⟩ subset_rfl) subset_union_left
    · exact .trans (subset_iUnion_of_subset ⟨k, (κ k).range_subset (V := ⟨_, hjo⟩)
        (h.isClosed_range_right b) hk⟩ subset_rfl) subset_union_right
  rw [hCκ, h1, h2, constantArcs_union hi hj (eq_univ_of_forall (h.mem_range b)), image_union,
    image_union, image_union, image_union, union_union_union_comm _ (mapArcs hi '' arcClasses ν),
    union_union_union_comm (mapArcs hi '' constantArcs _)]

end SurfaceFamily.IsUnion

end StatementNotions.OpenModuli

end
