/-
Graphs on the annulus whose legs all run out of it.
-/
import Canon.Published5.StringNet.Annulus

/-!
# Graphs on the annulus with outward legs

The graphs on the annulus from one boundary value to another have legs into the annulus and out of
it. Here all of the legs run out of it, with the dual objects on the upper circle.

## Main definitions

* `Links5.StringNet.outLegs`: the legs.
* `Links5.StringNet.OutGraph`: a coloured graph on the annulus with these legs.
* `Links5.StringNet.OutSpace`: the string-net space of these graphs.
-/

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet FurtherTheorems.AnnularNets Published5.StringNet

noncomputable section

namespace Links5.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The legs of the graphs whose legs all run out of the annulus: at the points of `V` upwards, with
the duals of the objects of `V`, at the points of `W` downwards, with the objects of `W`. -/
def outLegs (V W : CircleValue C) : List ((ℝ → Cylinder) × C) :=
  V.points.map (fun x => vertical (3 / 4) 2 (x.1, (x.2ᘁ : C))) ++
    W.points.map (vertical (1 / 4) (-1))

/-- They are legs near the boundary of the annulus. -/
theorem isLegFamily_outLegs (V W : CircleValue C) :
    IsLegFamily {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (outLegs V W) := by
  refine ⟨isOpen_Ioo.preimage continuous_snd, List.pairwise_append.2
    ⟨List.pairwise_map.2 (disjoint_vertical V _ _), List.pairwise_map.2 (disjoint_vertical W _ _),
      List.forall_mem_map.2 fun x _ => List.forall_mem_map.2 fun y _ => disjoint_left.2 ?_⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun x _ => ⟨isPLPath_proj _,
      injOn_vertical (by norm_num), .inl ?_⟩, List.forall_mem_map.2 fun x _ => ⟨isPLPath_proj _,
        injOn_vertical (by norm_num), .inl ?_⟩⟩⟩
  · rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    have h := (proj_eq_iff.1 h).2
    rw [lineMap_im, lineMap_im] at h
    linarith [hs.1, ht.1]
  · exact leavesAcross_vertical Subset.rfl (fun _ h => h) (by norm_num) (by norm_num)
  · exact leavesAcross_vertical Subset.rfl (fun _ h => h) (by norm_num) (by norm_num)

/-- The boundary value of the graphs with outward legs. -/
abbrev outValue (V W : CircleValue C) : LegFamily C {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} :=
  ⟨outLegs V W, isLegFamily_outLegs V W⟩

variable [Preadditive C]

/-- A coloured graph on the annulus whose legs all run out of it. -/
abbrev OutGraph (V W : CircleValue C) : Type max v u :=
  GraphWithLegs orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (outValue V W)

/-- The string-net space of the graphs with outward legs. -/
abbrev OutSpace (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C] (V W : CircleValue C) :
    Type max w v u :=
  SpaceWithLegs k orientation {x : Cylinder | x.2 ∈ Ioo (0 : ℝ) 1} (outValue V W)

end Links5.StringNet

end
