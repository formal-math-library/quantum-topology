import Canon.Lemmas.StringNet.Decoration
import Canon.Lemmas.StringNet.PointedWord
import Canon.Lemmas.StringNet.VecGWord
import Canon.StringNet.ExtendedLabelledStateSpace

/-!
# The state space of a labelled extended surface: dimensions

This file computes the dimension of `StringNet.extendedLabelledStateSpace`, the state space
of a combinatorial map with objects on its edges some of whose faces are embedded discs
coloured by objects of the Drinfeld centre, for the pointed category `TensorCat.Pointed b` of
a bicharacter `b` on a commutative group `G`: its objects are the elements of `G`.

## Main results

* `StringNet.finrank_extendedLabelledStateSpace`: the dimension is the product over the faces
  of the dimensions of the spaces of morphisms from the unit object to the word of the face.
* `StringNet.nonempty_linearEquiv_extendedLabelledStateSpace`: isomorphic spaces of the
  faces give isomorphic state spaces; `StringNet.nonempty_discWord_iso`: isomorphic colours
  and isomorphic objects along a list give isomorphic words.
* `StringNet.rotateDiscWord`, `StringNet.nonempty_linearEquiv_hom_discWord`: in a pivotal
  category the space of a face does not depend, up to isomorphism, on its first side.
* `StringNet.finrank_extendedLabelledStateSpace_pointed`: in a pointed category the state
  space is a line when the degrees around every face, with the degree of the colour of an
  embedded disc, add up to zero, and it is zero otherwise.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB
open scoped TensorProduct

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))

/-- The state space of a labelled coloured extended surface is finite-dimensional when the
spaces of morphisms of the category are. -/
instance [∀ X Y : C, Module.Finite k (X ⟶ Y)] (l : E → C) :
    Module.Finite k (extendedLabelledStateSpace k M o base Y l) :=
  have : Finite F := Finite.of_surjective _ M.face_surjective
  inferInstanceAs (Module.Finite k
    (⨂[k] f : F, (𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base.1 f))))))

/-- The dimension of the state space of a labelled coloured extended surface is the product,
over the faces, of the dimensions of the spaces of morphisms from the unit object to the word
of the face. -/
theorem finrank_extendedLabelledStateSpace [Fintype F] [∀ X Y : C, Module.Finite k (X ⟶ Y)]
    (l : E → C) :
    Module.finrank k (extendedLabelledStateSpace k M o base Y l) =
      ∏ f, Module.finrank k (𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base.1 f)))) :=
  PiTensorProduct.finrank_eq_prod fun f =>
    (𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base.1 f))))

/-- The state space of a labelled coloured extended surface only depends on the spaces of
the faces up to isomorphism: if for every face the space of morphisms from the unit object to
the word for the orientation `o`, the colours `Y` and the labels `l`, read from the first
sides `base`, is isomorphic to the space for the orientation `o'`, the colours `Y'` and the
labels `l'`, read from the first sides `base'`, then the state spaces are isomorphic. -/
theorem nonempty_linearEquiv_extendedLabelledStateSpace (o' : Orientation M)
    (base' : {b : F → D // ∀ f, M.face (b f) = f}) (Y' : F → Option (Center C)) (l l' : E → C)
    (h : ∀ f, Nonempty ((𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base.1 f)))) ≃ₗ[k]
      (𝟙_ C ⟶ discWord (Y' f) (listObj (leg M o' l') (walk M (base'.1 f)))))) :
    Nonempty (extendedLabelledStateSpace k M o base Y l ≃ₗ[k]
      extendedLabelledStateSpace k M o' base' Y' l') :=
  ⟨PiTensorProduct.congr fun f => Classical.choice (h f)⟩

omit [Preadditive C] [PivotalCategoryB C] [RightRigidCategory C] in
/-- Isomorphic colours and isomorphic objects along a list give isomorphic words: for
colours `a` and `a'` that are both ordinary or are isomorphic objects of the Drinfeld centre,
and objects `A d` isomorphic to `A' d`. -/
theorem nonempty_discWord_iso {ι : Type*} (a a' : Option (Center C)) (A A' : ι → C)
    (ha : Option.Rel (fun y y' => Nonempty (y ≅ y')) a a') (hA : ∀ d, Nonempty (A d ≅ A' d))
    (L : List ι) : Nonempty (discWord a (listObj A L) ≅ discWord a' (listObj A' L)) := by
  have e := listIso (fun d => Classical.choice (hA d)) L
  cases ha with
  | none => exact ⟨e⟩
  | some hy =>
    obtain ⟨g⟩ := hy
    exact ⟨(Center.forget C).mapIso g ⊗ᵢ e⟩

omit [Preadditive C] [PivotalCategoryB C] [RightRigidCategory C] in
/-- Isomorphic objects along a list give isomorphic words for the same colour. -/
theorem nonempty_discWord_iso_of_iso {ι : Type*} (a : Option (Center C)) (A A' : ι → C)
    (hA : ∀ d, Nonempty (A d ≅ A' d)) (L : List ι) :
    Nonempty (discWord a (listObj A L) ≅ discWord a (listObj A' L)) := by
  refine nonempty_discWord_iso a a A A' ?_ hA L
  cases a with
  | none => exact Option.Rel.none
  | some y => exact Option.Rel.some ⟨Iso.refl y⟩

end General

section Rotate

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- In a pivotal category, the morphisms from the unit object to the word of an embedded disc
coloured by an object `y` of the Drinfeld centre only depend, up to isomorphism, on the list
of the sides up to rotation: the second part of the list is rotated to the first place and
moved back across the colour by the half-braiding of `y`. -/
noncomputable def rotateDiscWord {ι : Type t} (y : Center C) (A : ι → C) (L₁ L₂ : List ι) :
    (𝟙_ C ⟶ y.1 ⊗ listObj A (L₁ ++ L₂)) ≃ₗ[k] (𝟙_ C ⟶ y.1 ⊗ listObj A (L₂ ++ L₁)) :=
  (Linear.homCongr k (Iso.refl (𝟙_ C))
    ((Iso.refl y.1 ⊗ᵢ appIso A L₁ L₂) ≪≫ (α_ y.1 (listObj A L₁) (listObj A L₂)).symm)).trans
    ((rotateHom k (y.1 ⊗ listObj A L₁) (listObj A L₂)).trans
      (Linear.homCongr k (Iso.refl (𝟙_ C))
        ((α_ (listObj A L₂) y.1 (listObj A L₁)).symm ≪≫
          ((y.2.β (listObj A L₂)).symm ⊗ᵢ Iso.refl (listObj A L₁)) ≪≫
          α_ y.1 (listObj A L₂) (listObj A L₁) ≪≫
          (Iso.refl y.1 ⊗ᵢ (appIso A L₂ L₁).symm))))

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (Y : F → Option (Center C))

/-- In a pivotal category the spaces of morphisms from the unit object to the word of a face
for two first sides of the face are isomorphic: by the rotation for an ordinary 2-cell, and
by the rotation and the half-braiding of the colour for an embedded disc. -/
theorem nonempty_linearEquiv_hom_discWord {base base' : F → D} (l : E → C) (f : F)
    (h : M.face (base' f) = M.face (base f)) :
    Nonempty ((𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base f)))) ≃ₗ[k]
      (𝟙_ C ⟶ discWord (Y f) (listObj (leg M o l) (walk M (base' f))))) := by
  obtain ⟨L₁, L₂, h1, h2⟩ := exists_walk_eq_append M h
  rw [h1, h2]
  cases Y f with
  | none => exact ⟨rotateWord k (leg M o l) L₁ L₂⟩
  | some y => exact ⟨rotateDiscWord k y (leg M o l) L₁ L₂⟩

end Rotate

section Pointed

open TensorCat.Pointed

variable {k : Type v} [Field k] {G : Type u} [AddCommGroup G] {b : Bicharacter G k}
  [PivotalCategoryB (Pointed b)]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center (Pointed b)))

omit [PivotalCategoryB (Pointed b)] in
/-- The degree of the word of a face of an extended surface in a pointed category: the degree
of the product of the sides, with the degree of the colour added for an embedded disc. -/
theorem deg_discWord (y : Option (Center (Pointed b))) (W : Pointed b) :
    (discWord y W).deg = (y.elim 0 fun y => y.1.deg) + W.deg := by
  cases y with
  | none => exact (zero_add _).symm
  | some y => rfl

open Classical in
/-- In a pointed category, the state space of a labelled coloured extended surface is a line
when for every face the degrees of the labels of its sides, negated on the sides that are not
positive, and the degree of the colour of the face if it is an embedded disc, add up to zero;
it is zero otherwise. -/
theorem finrank_extendedLabelledStateSpace_pointed (l : E → Pointed b) :
    Module.finrank k (extendedLabelledStateSpace k M o base Y l) =
      if ∀ f, ((Y f).elim 0 fun y => y.1.deg) + ((walk M (base.1 f)).map fun d =>
        if o.1 d = true then (l (M.edge d)).deg else -(l (M.edge d)).deg).sum = 0
      then 1 else 0 := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite F
  have := fun x y : Pointed b => finite_hom x y
  rw [finrank_extendedLabelledStateSpace]
  simp_rw [finrank_unit_hom, deg_discWord, deg_listObj_leg, Finset.prod_ite_zero,
    Finset.prod_const_one]
  refine (if_congr ⟨fun h f => h f (Finset.mem_univ f), fun h f _ => h f⟩ rfl rfl).trans ?_
  congr

end Pointed

end StringNet
