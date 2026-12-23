/-
Modularity for the trivial twist of a symmetric fusion category, and of subcategories with
one class of simple objects.
-/
import Canon.Lemmas.TensorCat.FDRep
import Canon.Lemmas.TensorCat.IsModular
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.Lemmas.TensorCat.SubcategoryRep
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Modularity of symmetric fusion categories and of trivial subcategories

* `TensorCat.isModular_restrictTwist_of_simple_iso_unit`: a fusion subcategory of a pre-modular
  category that contains the duals of its objects and whose simple objects are all isomorphic
  to the unit object is a modular category: its S-matrix is the matrix `(1)`.
* `TensorCat.isPremodular_refl_of_symmetric`, `TensorCat.not_isModular_refl_of_symmetric`: a
  symmetric fusion category with the trivial twist is pre-modular, and it is not modular as
  soon as it has a simple object that is not isomorphic to the unit object.
* `TensorCat.fgModuleCat_isModular_refl`: the finite-dimensional vector spaces are modular.
* `TensorCat.fdRep_intUnits_not_isModular_refl`,
  `TensorCat.fdRep_intUnits_isModular_restrictTwist_trivialOn`: over a field in which `2 ≠ 0`,
  the fusion category of the representations of the group `ℤˣ` with two elements is not
  modular for the trivial twist, while the representations with trivial action are.

The file does not depend on the definition of a modular subcategory.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

section Trivial

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects and all of whose simple objects are isomorphic to the unit object is a modular
category, for the restriction of the ribbon structure: its S-matrix is the matrix `(1)`. -/
theorem isModular_restrictTwist_of_simple_iso_unit (P : ObjectProperty C) [IsThickMonoidal P]
    (h : ∀ X : C, P X → P Xᘁ) (hC : IsPremodular k θ)
    (hP : ∀ X : C, Simple X → P X → Nonempty (X ≅ 𝟙_ C)) :
    letI := P.rightRigidFullSubcategory h
    IsModular k (restrictTwist P θ) := by
  classical
  have hF := hC.1
  have hs1 := IsFusion.simple_unit k C
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hK : ∀ a : SimpleClass C, a ∈ ({SimpleClass.unit k C} : Finset (SimpleClass C)) ↔
      P a.out := by
    intro a
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact IsThickMonoidal.prop_of_iso P eu.symm P.prop_unit
    · intro ha
      obtain ⟨e⟩ := hP a.out inferInstance ha
      exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ eu.symm⟩
  rw [isModular_restrictTwist_iff_isUnit_det k θ P h hC {SimpleClass.unit k C} hK]
  have hsub : Subsingleton ({SimpleClass.unit k C} : Finset (SimpleClass C)) :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.1 a.2).trans (Finset.mem_singleton.1 b.2).symm)⟩
  rw [Matrix.det_eq_elem_of_subsingleton _
    (⟨SimpleClass.unit k C, Finset.mem_singleton_self _⟩ :
      ({SimpleClass.unit k C} : Finset (SimpleClass C))), Matrix.of_apply,
    sMatrix_unit_right, ribbonScalarDim_eq_of_iso k θ eu,
    hC.2.1.ribbonScalarDim_unit k (id_nonzero (𝟙_ C))]
  exact isUnit_one

end Trivial

section Symmetric

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]

/-- A symmetric fusion category is pre-modular for the trivial twist. -/
theorem isPremodular_refl_of_symmetric (hF : IsFusion k C) : IsPremodular k (Iso.refl (𝟭 C)) :=
  ⟨hF, isRibbon_refl_of_symmetric⟩

/-- A symmetric fusion category with a simple object that is not isomorphic to the unit object
is not modular for the trivial twist: its S-matrix `(d(X) d(Y))` has rank one and at least two
rows. -/
theorem not_isModular_refl_of_symmetric {X : C} (hX : Simple X) (hne : IsEmpty (X ≅ 𝟙_ C)) :
    ¬ IsModular k (Iso.refl (𝟭 C)) := by
  rintro ⟨⟨hF, -⟩, hfin, hnd⟩
  have hs1 := IsFusion.simple_unit k C
  have hab : SimpleClass.mk X ≠ SimpleClass.mk (𝟙_ C) := fun h =>
    hne.false ((SimpleClass.mk_eq_mk_iff X (𝟙_ C)).1 h).some
  exact not_nondegenerate_sPairing_refl_of_symmetric k (IsTensor.unit_end (k := k) (C := C)) hab
    hnd

end Symmetric

section Vec

variable (k : Type u) [Field k]

/-- The category of finite-dimensional vector spaces is modular for the trivial twist: it has
one class of simple objects and its S-matrix is the matrix `(1)`. -/
theorem fgModuleCat_isModular_refl : IsModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) := by
  classical
  let _ := fgModuleCatSimpleClassUnique k
  have h1 : ∀ a b, sMatrix k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a b = 1 := fun a b => by
    change endScalar k (sPairing _ a.out b.out) = 1
    rw [fgModuleCat_endScalar_sPairing_refl, fgModuleCat_finrank_simpleClass_out,
      fgModuleCat_finrank_simpleClass_out]
    simp
  refine ⟨⟨fgModuleCat_isFusion, isRibbon_refl_of_symmetric⟩, inferInstance, ?_⟩
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_unique, h1]
  exact one_ne_zero

end Vec

section Dual

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {G : Type w} [Group G]

/-- If a set of elements of a group is stable under inverses and acts trivially on an object
with an action of the group, it acts trivially on the right dual of the object. -/
theorem Witnesses.trivialOn_rightDual (N : Set G) (hN : ∀ n ∈ N, n⁻¹ ∈ N) (X : Action V G)
    (hX : Witnesses.trivialOn N X) : Witnesses.trivialOn N Xᘁ := by
  intro n hn
  rw [Action.rightDual_ρ, hX _ (hN n hn)]
  exact rightAdjointMate_id

end Dual

section IntUnits

variable (k : Type) [Field k]

/-- Over a field in which `2 ≠ 0`, the representations of the group with two elements are not
modular for the trivial twist: the sign representation is simple and is not trivial. -/
theorem fdRep_intUnits_not_isModular_refl (h2 : (2 : k) ≠ 0) :
    ¬ IsModular k (Iso.refl (𝟭 (FDRep k ℤˣ))) :=
  not_isModular_refl_of_symmetric k (characterLine_simple (intUnitsSign k))
    ⟨fun e => (characterLine_intUnitsSign_not_iso k h2).false
      (e ≪≫ characterLine_one_iso.some.symm)⟩

/-- A simple representation of the group with two elements on which `-1` acts as the identity
is isomorphic to the trivial representation. -/
theorem fdRep_intUnits_simple_iso_unit (X : FDRep k ℤˣ) (hX : Simple X)
    (h : Witnesses.trivialOn ({-1} : Set ℤˣ) X) : Nonempty (X ≅ 𝟙_ (FDRep k ℤˣ)) := by
  obtain ⟨x, hx⟩ := fdRep_exists_ne_zero_of_simple X
  refine fdRep_simple_iso_unit X x hx fun g => ?_
  rcases Int.units_eq_one_or g with rfl | rfl
  · simp
  · have h1 : Action.ρ X (-1) = 𝟙 X.V := h (-1) rfl
    exact congrArg (fun f : X.V ⟶ X.V => f.hom.hom x) h1

/-- The representations of the group with two elements on which `-1` acts as the identity
contain the duals of their objects. -/
theorem fdRep_intUnits_trivialOn_rightDual (X : FDRep k ℤˣ)
    (hX : Witnesses.trivialOn ({-1} : Set ℤˣ) X) : Witnesses.trivialOn ({-1} : Set ℤˣ) Xᘁ :=
  Witnesses.trivialOn_rightDual _ (fun n hn => by rw [Set.mem_singleton_iff.1 hn]; rfl) X hX

/-- Over a field in which `2 ≠ 0`, the representations of the group with two elements on which
`-1` acts as the identity are a modular category for the trivial twist, although the category
of all representations is not. -/
theorem fdRep_intUnits_isModular_restrictTwist_trivialOn (h2 : (2 : k) ≠ 0)
    (h : ∀ X : FDRep k ℤˣ, Witnesses.trivialOn ({-1} : Set ℤˣ) X →
      Witnesses.trivialOn ({-1} : Set ℤˣ) Xᘁ) :
    letI := (Witnesses.trivialOn ({-1} : Set ℤˣ)).rightRigidFullSubcategory h
    IsModular k (restrictTwist (Witnesses.trivialOn ({-1} : Set ℤˣ))
      (Iso.refl (𝟭 (FDRep k ℤˣ)))) :=
  isModular_restrictTwist_of_simple_iso_unit k _ _ h
    (isPremodular_refl_of_symmetric k (fdRep_intUnits_isFusion k h2))
    (fdRep_intUnits_simple_iso_unit k)

end IntUnits

end TensorCat
