import Canon.Lemmas.StringNet.Decoration

/-!
# Reversing edges under a labelling by objects

An orientation of the edges of a combinatorial map turns objects on the edges into the colours
of the strands that leave the faces: the object of the edge across a positive dart, its dual
across the other dart. This file shows that, in a pivotal category, another orientation gives
isomorphic colours when the objects on the reversed edges are replaced by their duals, and
hence isomorphic spaces of vertex colours.

## Main results

* `StringNet.nonempty_leg_iso_leg_dual`: the colours of the strand across a dart are
  isomorphic.
* `StringNet.nonempty_linearEquiv_piTensorProduct_hom_dual`: the tensor products over the
  faces of the spaces of morphisms from the unit object to the products of the colours are
  isomorphic.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous
open scoped TensorProduct

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)

open Classical in
/-- The colour of the strand that leaves a face across a dart, for objects on the edges and an
orientation, is isomorphic to the colour for another orientation and the objects in which
those on the edges where the orientations differ are replaced by their duals: across a dart
that becomes negative by the pivotal isomorphism of the object with its double dual. -/
theorem nonempty_leg_iso_leg_dual (X : E → C) (d : D) :
    Nonempty (leg M o X d ≅
      leg M o' (fun e => if ∀ d', M.edge d' = e → o.1 d' = o'.1 d' then X e else (X e)ᘁ) d) := by
  by_cases h : ∀ d', M.edge d' = M.edge d → o.1 d' = o'.1 d'
  · rw [leg, leg, if_pos h, h d rfl]
    exact ⟨Iso.refl _⟩
  · obtain ⟨d₀, hd₀, hne⟩ := not_forall₂.1 h
    have hd : o'.1 d = !o.1 d := by
      have := orientation_ne_of_edge_eq M o o' hne hd₀.symm
      cases ho : o.1 d <;> cases ho' : o'.1 d <;> simp_all
    rw [leg, leg, if_neg h, hd]
    cases o.1 d
    · exact ⟨Iso.refl _⟩
    · exact ⟨PivotalCategoryB.pivotalIso _⟩

end

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)

open Classical in
/-- In a pivotal category, the tensor product over the faces of the spaces of morphisms from
the unit object to the products of the colours of the sides, for objects on the edges and an
orientation, is isomorphic to the same tensor product for another orientation and the objects
in which those on the edges where the orientations differ are replaced by their duals. -/
theorem nonempty_linearEquiv_piTensorProduct_hom_dual (base : F → D) (X : E → C) :
    Nonempty ((⨂[k] f : F, (𝟙_ C ⟶ listObj (leg M o X) (walk M (base f)))) ≃ₗ[k]
      ⨂[k] f : F, (𝟙_ C ⟶ listObj
        (leg M o' fun e => if ∀ d', M.edge d' = e → o.1 d' = o'.1 d' then X e else (X e)ᘁ)
        (walk M (base f)))) :=
  ⟨legsEquiv k (fun d => Classical.choice (nonempty_leg_iso_leg_dual M o o' X d)) base⟩

end

end StringNet
