import Canon.Lemmas.Published5.StringNet.AnnulusCut
import Canon.Published5.StringNet.Identity

/-!
# The identity graph, cut along a radius

## Main results

* `Published5.StringNet.cutEquiv_identityGraph`: the identity graph is the identity cut net.
-/

open CategoryTheory MonoidalCategory Autonomous Set TensorCat
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] (hC : IsUnitCentral C) {V : CircleValue C} {δ : ℝ}

/-- **The identity graph** is the identity. -/
theorem cutEquiv_identityGraph (hV : ∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) :
    cutEquiv k hC hV hV (SpaceWithLegs.mk k (identityGraph V)) = Tube.id k _ := by
  have h : (netEquiv δ hV hV (identityGraph V)).toGraphData =
      segments ((V.shift δ hV).points.map fun x => (⟨x.1, 2⟩, ⟨x.1, -1⟩, x.2)) := by
    refine (mapData_strands (rotation δ) _).trans ?_
    rw [List.map_map, rotation_comp_vertical, ← List.map_map]
    exact strands_map_vertical _ _ _
  rw [cutEquiv_mk', toTube_of_isStraight k hC _ (isStraight_vertical
    (G := (netEquiv δ hV hV (identityGraph V)).toColouredGraph) h (by norm_num) one_pos
      (by norm_num)), homCast_id]

end Published5.StringNet
