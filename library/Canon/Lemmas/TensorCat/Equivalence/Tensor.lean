/-
Multitensor, tensor, multifusion and fusion categories are invariant under tensor
equivalence.
-/
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.Functor
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Tensor equivalences preserve the classes of tensor categories

Let `e : C ≌ D` be an equivalence of `k`-linear monoidal categories whose functor is
monoidal, additive and `k`-linear. Then each of the properties

`IsMultitensor k`, `IsTensor k`, `IsMultifusion k`, `IsFusion k`

passes from `C` to `D` (`TensorCat.IsFusion.of_equivalence` and its companions). In terms
of the relation `TensorCat.IsTensorEquivalent k C D`, tensor equivalent categories have
these properties together (`TensorCat.IsTensorEquivalent.isFusion_iff` and its
companions), and likewise for semisimplicity, local finiteness and finiteness.

The ingredients are stated separately, for use with classes that have further fields:
rigidity (`TensorCat.nonempty_rigidCategory_of_equivalence`), bilinearity of the tensor
product (`TensorCat.monoidalPreadditive_of_equivalence`,
`TensorCat.monoidalLinear_of_equivalence`) and the endomorphisms of the unit object
(`TensorCat.bijective_algebraMap_end_unit_of_equivalence`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- A monoidal category that is monoidally equivalent to a rigid one is rigid. -/
theorem nonempty_rigidCategory_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    (h : Nonempty (RigidCategory C)) : Nonempty (RigidCategory D) := by
  obtain ⟨r⟩ := h
  let := e.inverseMonoidal
  exact ⟨rigidCategoryOfEquivalence (F := e.inverse) e.symm.toAdjunction⟩

end Monoidal

section Preadditive

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [MonoidalCategory D]

/-- If the tensor product of `C` is additive in each variable, so is the tensor product of
a category equivalent to `C` by an additive monoidal functor. -/
theorem monoidalPreadditive_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [MonoidalPreadditive C] : MonoidalPreadditive D := by
  let := e.inverseMonoidal
  exact monoidalPreadditive_of_faithful e.inverse

end Preadditive

section Linear

variable (k : Type w) [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- If the tensor product of `C` is linear in each variable, so is the tensor product of a
category equivalent to `C` by a linear monoidal functor. -/
theorem monoidalLinear_of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalPreadditive D] :
    MonoidalLinear k D := by
  let := e.inverseMonoidal
  exact MonoidalLinear.ofFaithful k e.inverse

/-- If the endomorphisms of the unit object of `C` are the scalars, the same holds in a
category equivalent to `C` by a linear monoidal functor. -/
theorem bijective_algebraMap_end_unit_of_equivalence (e : C ≌ D) [e.functor.Monoidal]
    [e.functor.Additive] [e.functor.Linear k]
    (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    Function.Bijective (algebraMap k (End (𝟙_ D))) := by
  let ε : 𝟙_ D ≅ e.functor.obj (𝟙_ C) := Functor.Monoidal.εIso e.functor
  have hφ : Function.Bijective
      (fun g : End (𝟙_ C) => (ε.hom ≫ e.functor.map g ≫ ε.inv : End (𝟙_ D))) := by
    constructor
    · intro g g' hgg
      apply e.functor.map_injective
      have h1 : ε.hom ≫ e.functor.map g ≫ ε.inv = ε.hom ≫ e.functor.map g' ≫ ε.inv := hgg
      rwa [cancel_epi, cancel_mono] at h1
    · intro f
      obtain ⟨g, hg⟩ := e.functor.map_surjective (ε.inv ≫ f ≫ ε.hom)
      refine ⟨g, ?_⟩
      change ε.hom ≫ e.functor.map g ≫ ε.inv = f
      rw [hg]
      simp
  have hcomp : (algebraMap k (End (𝟙_ D)) : k → End (𝟙_ D)) =
      (fun g : End (𝟙_ C) => (ε.hom ≫ e.functor.map g ≫ ε.inv : End (𝟙_ D))) ∘
        algebraMap k (End (𝟙_ C)) := by
    funext a
    change algebraMap k (End (𝟙_ D)) a =
      ε.hom ≫ e.functor.map (algebraMap k (End (𝟙_ C)) a) ≫ ε.inv
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.one_def, End.one_def,
      Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, ε.hom_inv_id]
  rw [hcomp]
  exact hφ.comp h

/-- A category equivalent to a multitensor category by a linear monoidal functor is a
multitensor category. -/
theorem IsMultitensor.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [IsMultitensor k C] : IsMultitensor k D :=
  haveI : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  haveI : MonoidalLinear k C := IsMultitensor.monoidalLinear
  haveI : MonoidalPreadditive D := monoidalPreadditive_of_equivalence e
  { IsLocallyFinite.of_equivalence k e with
    rigid := nonempty_rigidCategory_of_equivalence e (IsMultitensor.rigid k)
    monoidalPreadditiveB := inferInstance
    monoidalLinear := monoidalLinear_of_equivalence k e }

/-- A category equivalent to a tensor category by a linear monoidal functor is a tensor
category. -/
theorem IsTensor.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [IsTensor k C] : IsTensor k D :=
  { IsMultitensor.of_equivalence k e with
    unit_end := bijective_algebraMap_end_unit_of_equivalence k e (IsTensor.unit_end) }

/-- A category equivalent to a multifusion category by a linear monoidal functor is a
multifusion category. -/
theorem IsMultifusion.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [IsMultifusion k C] : IsMultifusion k D :=
  { IsMultitensor.of_equivalence k e, IsFiniteAbelian.of_equivalence k e,
    IsSemisimple.of_isEquivalence e.functor with }

/-- A category equivalent to a fusion category by a linear monoidal functor is a fusion
category. -/
theorem IsFusion.of_equivalence (e : C ≌ D) [e.functor.Monoidal] [e.functor.Additive]
    [e.functor.Linear k] [IsFusion k C] : IsFusion k D :=
  { IsMultifusion.of_equivalence k e, IsTensor.of_equivalence k e with }

end Linear

namespace IsTensorEquivalent

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A category tensor equivalent to a semisimple category is semisimple. -/
theorem isSemisimple (h : IsTensorEquivalent k C D) [IsSemisimple C] : IsSemisimple D := by
  obtain ⟨F, _, _, hE⟩ := h
  exact IsSemisimple.of_isEquivalence F

/-- Tensor equivalent categories are semisimple together. -/
theorem isSemisimple_iff (h : IsTensorEquivalent k C D) : IsSemisimple C ↔ IsSemisimple D :=
  ⟨fun _ => h.isSemisimple, fun _ => h.symm.isSemisimple⟩

/-- A category tensor equivalent to a locally finite category is locally finite. -/
theorem isLocallyFinite (h : IsTensorEquivalent k C D) [IsLocallyFinite k C] :
    IsLocallyFinite k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsLocallyFinite.of_equivalence k e

/-- Tensor equivalent categories are locally finite together. -/
theorem isLocallyFinite_iff (h : IsTensorEquivalent k C D) :
    IsLocallyFinite k C ↔ IsLocallyFinite k D :=
  ⟨fun _ => h.isLocallyFinite, fun _ => h.symm.isLocallyFinite⟩

/-- A category tensor equivalent to a finite linear abelian category is one. -/
theorem isFiniteAbelian (h : IsTensorEquivalent k C D) [IsFiniteAbelian k C] :
    IsFiniteAbelian k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsFiniteAbelian.of_equivalence k e

/-- Tensor equivalent categories are finite linear abelian categories together. -/
theorem isFiniteAbelian_iff (h : IsTensorEquivalent k C D) :
    IsFiniteAbelian k C ↔ IsFiniteAbelian k D :=
  ⟨fun _ => h.isFiniteAbelian, fun _ => h.symm.isFiniteAbelian⟩

/-- A category tensor equivalent to a multitensor category is a multitensor category. -/
theorem isMultitensor (h : IsTensorEquivalent k C D) [IsMultitensor k C] :
    IsMultitensor k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsMultitensor.of_equivalence k e

/-- Tensor equivalent categories are multitensor categories together. -/
theorem isMultitensor_iff (h : IsTensorEquivalent k C D) :
    IsMultitensor k C ↔ IsMultitensor k D :=
  ⟨fun _ => h.isMultitensor, fun _ => h.symm.isMultitensor⟩

/-- A category tensor equivalent to a tensor category is a tensor category. -/
theorem isTensor (h : IsTensorEquivalent k C D) [IsTensor k C] : IsTensor k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsTensor.of_equivalence k e

/-- Tensor equivalent categories are tensor categories together. -/
theorem isTensor_iff (h : IsTensorEquivalent k C D) : IsTensor k C ↔ IsTensor k D :=
  ⟨fun _ => h.isTensor, fun _ => h.symm.isTensor⟩

/-- A category tensor equivalent to a multifusion category is a multifusion category. -/
theorem isMultifusion (h : IsTensorEquivalent k C D) [IsMultifusion k C] :
    IsMultifusion k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsMultifusion.of_equivalence k e

/-- Tensor equivalent categories are multifusion categories together. -/
theorem isMultifusion_iff (h : IsTensorEquivalent k C D) :
    IsMultifusion k C ↔ IsMultifusion k D :=
  ⟨fun _ => h.isMultifusion, fun _ => h.symm.isMultifusion⟩

/-- A category tensor equivalent to a fusion category is a fusion category. -/
theorem isFusion (h : IsTensorEquivalent k C D) [IsFusion k C] : IsFusion k D := by
  obtain ⟨e, _, _, _⟩ := (isTensorEquivalent_iff k C D).1 h
  exact IsFusion.of_equivalence k e

/-- Tensor equivalent categories are fusion categories together. -/
theorem isFusion_iff (h : IsTensorEquivalent k C D) : IsFusion k C ↔ IsFusion k D :=
  ⟨fun _ => h.isFusion, fun _ => h.symm.isFusion⟩

end IsTensorEquivalent

end TensorCat
