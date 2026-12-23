import Canon.Lemmas.StringNet.VecGWord
import Canon.Lemmas.TensorCat.VecG.Pivotal
import Canon.StringNet.LabelledStateSpace

/-!
# The state space of a labelled surface: dimensions

This file computes the dimension of `StringNet.labelledStateSpace`, the state space of a
combinatorial map with objects on its edges, for graded vector spaces of a finite group.

## Main results

* `StringNet.finrank_labelledStateSpace`: the dimension is the product over the faces of the
  dimensions of the spaces of morphisms from the unit object to the product of the labels of
  the sides.
* `StringNet.finrank_piTensorProduct_unit_hom_boundaryWord_vecG`,
  `StringNet.finrank_labelledStateSpace_vecG`: for graded vector spaces of a group and simple
  objects on the edges, the tensor product over the faces of the spaces of the faces, which
  for a finite group is the state space, is a line when the labelling is flat and zero
  otherwise.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The state space of a labelled surface is finite-dimensional. -/
instance (l : E → C) : Module.Finite k (labelledStateSpace k M o base l) :=
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  inferInstanceAs (Module.Finite k (⨂[k] f : F, (𝟙_ C ⟶ boundaryWord M o base.1 l f)))

/-- The dimension of the state space of a labelled surface is the product, over the faces, of
the dimensions of the spaces of morphisms from the unit object to the product of the labels
of the sides of the face. -/
theorem finrank_labelledStateSpace [Fintype F] (l : E → C) :
    Module.finrank k (labelledStateSpace k M o base l) =
      ∏ f, Module.finrank k (𝟙_ C ⟶ boundaryWord M o base.1 l f) :=
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  PiTensorProduct.finrank_eq_prod fun f => (𝟙_ C ⟶ boundaryWord M o base.1 l f)

end General

section VecG

open TensorCat.VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)

open Classical in
/-- For graded vector spaces of a group `G` and the simple objects of the degrees `c e` on the
edges, the tensor product over the faces of the spaces of morphisms from the unit object to
the product of the labels of the sides, read from the side `base f`, is a line when the
product of the labels along each of these walks, inverted on the sides that are not positive,
is trivial, and it is zero otherwise. -/
theorem finrank_piTensorProduct_unit_hom_boundaryWord_vecG (base : F → D) (c : E → G) :
    Module.finrank k (⨂[k] f : F, (𝟙_ (VecG k ω) ⟶
        boundaryWord M o base (fun e => (simpleClassEquiv k ω (c e)).out) f)) =
      if ∀ f, ((walk M (base f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1 then 1 else 0 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have := fun X Y : VecG k ω => finite_hom X Y
  rw [PiTensorProduct.finrank_eq_prod]
  simp_rw [finrank_unit_hom_boundaryWord, classDeg_simpleClassEquiv, Finset.prod_ite_zero,
    Finset.prod_const_one]
  refine (if_congr ⟨fun h f => h f (Finset.mem_univ f), fun h f _ => h f⟩ rfl rfl).trans ?_
  congr

open Classical in
/-- For graded vector spaces of a finite group `G`, the state space of the surface labelled by
the simple objects of the degrees `c e` is a line when the labelling is flat, that is, when
the product of the labels along every face, read counterclockwise and inverted on the sides
that are not positive, is trivial, and it is zero otherwise. -/
theorem finrank_labelledStateSpace_vecG [Finite G]
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (c : E → G) :
    Module.finrank k
        (labelledStateSpace k M o base fun e => (simpleClassEquiv k ω (c e)).out) =
      if ∀ f, ((walk M (base.1 f)).map fun d =>
        if o.1 d = true then c (M.edge d) else (c (M.edge d))⁻¹).prod = 1 then 1 else 0 :=
  finrank_piTensorProduct_unit_hom_boundaryWord_vecG ω M o base.1 c

end VecG

end StringNet
