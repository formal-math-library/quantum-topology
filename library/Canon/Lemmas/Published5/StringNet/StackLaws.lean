import Canon.Lemmas.Published5.StringNet.IdentityCut
import Canon.Lemmas.Published5.StringNet.StackCut

/-!
# The laws of stacking

Stacking string nets on the annulus is associative, and the identity graphs are its identities.

## Main results

* `Published5.StringNet.mk_identityGraph_stackSpace`, `stackSpace_mk_identityGraph`: the identities.
* `Published5.StringNet.stackSpace_assoc`: associativity.
* `Published5.StringNet.isUnitCentral_of_isFusion`: the case of a fusion category.
-/

open CategoryTheory MonoidalCategory Set TensorCat
open BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe w v u

namespace Published5.StringNet

/-- A rotation that moves the points of four boundary values off the base point. -/
theorem exists_common_angle {C : Type u} (V W X Y : CircleValue C) : ∃ δ ∈ Ioo (0 : ℝ) 1,
    (∀ x ∈ V.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) ∧ (∀ x ∈ W.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ X.points, x.1 + δ ∈ Ioo (0 : ℝ) 1) ∧ ∀ x ∈ Y.points, x.1 + δ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, h⟩ := exists_angle (V.points ++ (W.points ++ (X.points ++ Y.points))) (by
    simp only [List.forall_mem_append]
    exact ⟨V.mem, W.mem, X.mem, Y.mem⟩)
  simp only [List.forall_mem_append] at h
  exact ⟨δ, hδ, h⟩

/-- Endomorphisms of the unit object of a fusion category are central. -/
theorem isUnitCentral_of_isFusion (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] : IsUnitCentral C :=
  isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] (hC : IsUnitCentral C) {V W X Y : CircleValue C}

include hC

/-- The identity graph above string nets does not change them. -/
theorem mk_identityGraph_stackSpace (x : AnnulusSpace k V W) :
    stackSpace k (SpaceWithLegs.mk k (identityGraph V)) x = x := by
  obtain ⟨δ, -, hV, hW, -⟩ := exists_common_angle V W V V
  refine (cutEquiv k hC hV hW).injective ?_
  rw [cutEquiv_stackSpace hV hV hW, cutEquiv_identityGraph, Tube.id_comp]

/-- The identity graph below string nets does not change them. -/
theorem stackSpace_mk_identityGraph (x : AnnulusSpace k V W) :
    stackSpace k x (SpaceWithLegs.mk k (identityGraph W)) = x := by
  obtain ⟨δ, -, hV, hW, -⟩ := exists_common_angle V W V V
  refine (cutEquiv k hC hV hW).injective ?_
  rw [cutEquiv_stackSpace hV hW hW, cutEquiv_identityGraph, Tube.comp_id]

/-- Stacking is associative. -/
theorem stackSpace_assoc (x : AnnulusSpace k V W) (y : AnnulusSpace k W X)
    (z : AnnulusSpace k X Y) :
    stackSpace k (stackSpace k x y) z = stackSpace k x (stackSpace k y z) := by
  obtain ⟨δ, -, hV, hW, hX, hY⟩ := exists_common_angle V W X Y
  refine (cutEquiv k hC hV hY).injective ?_
  rw [cutEquiv_stackSpace hV hX hY, cutEquiv_stackSpace hV hW hX, cutEquiv_stackSpace hV hW hY,
    cutEquiv_stackSpace hW hX hY, Tube.assoc]

end Published5.StringNet
