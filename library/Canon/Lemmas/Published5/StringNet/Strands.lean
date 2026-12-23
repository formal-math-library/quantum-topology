import Canon.Lemmas.Published5.StringNet.StraightStrands
import Canon.Published5.StringNet.Annulus

/-!
# Vertical strands of the cylinder

The strands of a boundary value, and the graph of vertical strands through the whole annulus.

## Main results

* `Published5.StringNet.exists_verticalGraph`: vertical strands through the annulus are a coloured
  graph.
* `Published5.StringNet.verticalGraph_agree`: near the circles they are the legs.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe s v u

namespace Published5.StringNet

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph of vertical strands. -/
theorem strands_map_vertical (a b : ℝ) (P : List (ℝ × C)) :
    strands (P.map (vertical a b)) = segments (P.map fun x => (⟨x.1, a⟩, ⟨x.1, b⟩, x.2)) := by
  rw [← strands_map_segmentStrand, List.map_map]
  rfl

/-- The graph of the legs of two boundary values. -/
theorem strands_annulusLegs (V W : CircleValue C) : strands (annulusLegs V W) =
    segments (V.points.map (fun x => (⟨x.1, 2⟩, ⟨x.1, 3 / 4⟩, x.2)) ++
      W.points.map fun x => (⟨x.1, 1 / 4⟩, ⟨x.1, -1⟩, x.2)) := by
  rw [← strands_map_segmentStrand, List.map_append, List.map_map, List.map_map]
  rfl

/-- Vertical strands through the annulus are a coloured graph. -/
theorem exists_verticalGraph (V : CircleValue C) :
    ∃ G : ColouredGraph C orientation (univ : Set Cylinder),
      G.toGraphData = strands (V.points.map (vertical 2 (-1))) := by
  rw [strands_map_vertical]
  exact exists_vertical V.pairwise fun x hx y hy => by linarith [(V.mem x hx).1, (V.mem y hy).2]

/-- The legs alone are a coloured graph. -/
theorem exists_legsGraph (V W : CircleValue C) :
    ∃ G : ColouredGraph C orientation (univ : Set Cylinder),
      G.toGraphData = strands (annulusLegs V W) := by
  rw [strands_annulusLegs]
  have hpts : ∀ (U : CircleValue C) (a b : ℝ),
      (U.points.map fun x => ((⟨x.1, a⟩, ⟨x.1, b⟩, x.2) : ℂ × ℂ × C)).Pairwise fun p q =>
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          proj (AffineMap.lineMap p.1 p.2.1 s) ≠ proj (AffineMap.lineMap q.1 q.2.1 t) :=
    fun U a b => List.pairwise_map.2 (U.pairwise.imp_of_mem fun {x y} hx hy hxy s _ t _ =>
      proj_ne_of_lt (by rw [lineMap_re, lineMap_re]; simpa using hxy)
        (by rw [lineMap_re, lineMap_re]; simp; linarith [(U.mem x hx).1, (U.mem y hy).2]))
  refine exists_segments _ (fun p hp e => ?_) (fun p hp => ?_)
    (List.pairwise_append.2 ⟨hpts V _ _, hpts W _ _, fun p hp q hq s hs t ht e => ?_⟩)
  · have := congrArg Complex.im e
    rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp <;>
      norm_num at this
  · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp <;> simp
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
    have := (proj_eq_iff.1 e).2
    rw [lineMap_im, lineMap_im] at this
    linarith [hs.2, ht.1]

/-- The annulus between two heights is compact. -/
theorem isCompact_annulus (a b : ℝ) : IsCompact {x : Cylinder | x.2 ∈ Icc a b} :=
  (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
    (isClosed_Icc.preimage continuous_snd) fun _ hx => ⟨mem_univ _, hx⟩

/-- Near the circles vertical strands through the annulus are the legs. -/
theorem verticalGraph_agree (V : CircleValue C) : ∃ K ⊆ {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1},
    IsCompact K ∧ (strands (V.points.map (vertical 2 (-1)))).AgreeOutside
      (strands (annulusLegs V V)) K := by
  refine ⟨{x | x.2 ∈ Icc (1 / 4) (1 - 1 / 4)}, fun x hx => ⟨?_, ?_⟩, isCompact_annulus _ _, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) hx.1
  · exact lt_of_le_of_lt hx.2 (by norm_num)
  · rw [strands_map_vertical, strands_annulusLegs]
    exact vertical_agreeOutside V.points

end Published5.StringNet
