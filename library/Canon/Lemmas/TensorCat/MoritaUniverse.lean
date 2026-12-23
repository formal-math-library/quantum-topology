/-
The universe of the module category in categorical Morita equivalence.
-/
import Canon.Lemmas.Ostrik.Main
import Canon.Lemmas.TensorCat.ExactModuleGenerator
import Canon.Lemmas.TensorCat.FiniteAbelianSmall
import Canon.Lemmas.TensorCat.ShrinkHomsModule
import Canon.TensorCat.Morita

/-!
# The universe of the module category of a Morita equivalence

`TensorCat.IsMoritaEquivalent k C D` asks for an exact module category over `C` in the
universes of `C`. This file shows what this restriction costs.

* `TensorCat.small_of_isTensor`: the field is small with respect to the morphisms of a tensor
  category over it.
* `TensorCat.IsMoritaEquivalent.of_forall_exists_iso`: for tensor categories `C` and `D`,
  `C` finite, an
  exact module category `M` over `C` with objects and morphisms in any universes, whose objects
  are up to isomorphism the members of a family indexed by a type of the universe of the
  objects of `C`, and whose dual category is `D` with the opposite tensor product, makes `C`
  and `D` Morita equivalent. So the universe of the morphisms of `M` never matters, and the
  universe of its objects matters only through the size of the set of isomorphism classes.
* `TensorCat.IsMoritaEquivalent.of_isExactModuleCategory`: in particular this holds when the
  objects of `M` form a type of the universe of the objects of `C`.
* `TensorCat.IsExactModuleCategory.isFiniteAbelian`: an exact module category over a finite
  multitensor category whose dual category is a tensor category is finite.
* `TensorCat.IsMoritaEquivalent.of_isFiniteAbelian`: the family exists when `M` is a finite
  abelian category and the field is small with respect to the universe of the objects of `C`.
* `TensorCat.IsMoritaEquivalent.of_isExactModuleCategory_of_isFiniteAbelian`: so over a finite
  tensor category `C` every exact module category, in any universes, whose dual category is
  `D` with the opposite tensor product makes `C` and `D` Morita equivalent, when the field is
  small with respect to the universe of the objects of `C`.
* `TensorCat.IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion`: over a fusion category
  `C` the same holds without the condition on the field.

The condition on the field holds whenever the universe of the morphisms of `C` is at most
that of its objects, the field being small with respect to the morphisms of a tensor category
(`TensorCat.small_of_isTensor`).
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

variable (k : Type w) [Field k]

/-- The field is small with respect to the universe of the morphisms of a tensor category over
it, being in bijection with the endomorphisms of the unit object. -/
theorem small_of_isTensor (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsTensor k C] : Small.{v₁} k :=
  small_of_injective (IsTensor.unit_end (k := k) (C := C)).1

section General

variable {k}
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- Tensor categories `C` and `D` are Morita equivalent as soon as `D` with the opposite tensor
product is the dual category of an exact module category `M` over `C`, with objects and
morphisms in any universes, whose objects are up to isomorphism the members of a family
indexed by a type of the universe of the objects of `C`. -/
theorem IsMoritaEquivalent.of_forall_exists_iso [IsFiniteAbelian k C] (hC : IsTensor k C)
    (hD : IsTensor k D)
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] {T : Type u₁} (g : T → M)
    (hg : ∀ m : M, ∃ t, Nonempty (m ≅ g t))
    (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) : IsMoritaEquivalent k C D := by
  have := small_of_isTensor k C
  obtain ⟨M₀, _, _, _, _, hM₀, hM⟩ :=
    exists_small_isExactModuleCategory_of_forall_exists_iso k (C := C) M g hg
  exact ⟨⟨hC, ‹_›⟩, hD, M₀, inferInstance, inferInstance, inferInstance, inferInstance, hM₀,
    h.trans hM⟩

/-- Tensor categories `C` and `D` are Morita equivalent as soon as `D` with the opposite tensor
product is the dual category of an exact module category over `C` whose objects form a type of
the universe of the objects of `C`, whatever the universe of its morphisms. -/
theorem IsMoritaEquivalent.of_isExactModuleCategory [IsFiniteAbelian k C] (hC : IsTensor k C)
    (hD : IsTensor k D)
    (M : Type u₁) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    IsMoritaEquivalent k C D :=
  IsMoritaEquivalent.of_forall_exists_iso hC hD M id (fun m => ⟨m, ⟨Iso.refl m⟩⟩) h

end General

section Finite

variable {k}
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- An exact module category over a finite multitensor category whose dual category, with the
opposite tensor product, is a tensor category is a finite abelian category: the endomorphisms
of its identity module functor are the scalars, so it is indecomposable. -/
theorem IsExactModuleCategory.isFiniteAbelian [IsMultitensor k C] [IsFiniteAbelian k C]
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] [IsTensor k (ModuleEnd k C M)ᴹᵒᵖ] : IsFiniteAbelian k M := by
  have hunit := Ostrik.bijective_algebraMap_end_unit_moduleEnd k (C := C) (M := M)
  refine IsExactModuleCategory.isFiniteAbelian_of_forall_smul k C M fun ν hν => ?_
  obtain ⟨a, ha⟩ := hunit.2 (⟨ν, fun c n =>
    (Category.id_comp _).trans ((hν c n).trans (Category.comp_id _).symm)⟩ :
    End (𝟙_ (ModuleEnd k C M)))
  refine ⟨a, fun n => ?_⟩
  have h1 := congrArg (fun f : End (𝟙_ (ModuleEnd k C M)) => (ModuleEnd.natTrans f).app n) ha
  rw [Algebra.algebraMap_eq_smul_one] at h1
  exact h1.symm

/-- Tensor categories `C` and `D` are Morita equivalent as soon as `D` with the opposite tensor
product is the dual category of an exact module category over `C` that is a finite abelian
category, with objects and morphisms in any universes, if the field is small with respect to
the universe of the objects of `C`. -/
theorem IsMoritaEquivalent.of_isFiniteAbelian [Small.{u₁} k] [IsFiniteAbelian k C]
    (hC : IsTensor k C)
    (hD : IsTensor k D) (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [IsExactModuleCategory k C M] [IsFiniteAbelian k M]
    (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) : IsMoritaEquivalent k C D := by
  obtain ⟨T, g, hg⟩ : ∃ (T : Type u₁) (g : T → M), ∀ m : M, ∃ t, Nonempty (m ≅ g t) :=
    IsFiniteAbelian.exists_small_family k M
  exact IsMoritaEquivalent.of_forall_exists_iso hC hD M g hg h

/-- Over a finite tensor category the universes of the module category do not matter, if the
field is small with respect to the universe of the objects of the category: a tensor category
`D` that, with the opposite tensor product, is the dual category of the finite tensor category
`C` with respect to any exact module category, with objects and morphisms in any universes,
is Morita equivalent to `C`. -/
theorem IsMoritaEquivalent.of_isExactModuleCategory_of_isFiniteAbelian [Small.{u₁} k]
    [IsFiniteAbelian k C] (hC : IsTensor k C) (hD : IsTensor k D) (M : Type u₃)
    [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    IsMoritaEquivalent k C D := by
  have : IsTensor k (ModuleEnd k C M)ᴹᵒᵖ := h.isTensor_iff.1 hD
  have hfin : IsFiniteAbelian k M := IsExactModuleCategory.isFiniteAbelian (C := C) M
  exact IsMoritaEquivalent.of_isFiniteAbelian hC hD M h

end Finite

section Fusion

variable {k}
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- Over a fusion category the universes of the module category do not matter: a tensor
category `D` that, with the opposite tensor product, is the dual category of the fusion
category `C` with respect to any exact module category, with objects and morphisms in any
universes, is Morita equivalent to `C`. The module category is semisimple and finite, so its
isomorphism classes form a countable set. -/
theorem IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion (hD : IsTensor k D)
    (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [IsExactModuleCategory k C M] (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    IsMoritaEquivalent k C D := by
  have : IsTensor k (ModuleEnd k C M)ᴹᵒᵖ := h.isTensor_iff.1 hD
  have hss : IsSemisimple M := Ostrik.isSemisimple_of_isExactModuleCategory k C M
  have hfin : IsFiniteAbelian k M := IsExactModuleCategory.isFiniteAbelian (C := C) M
  obtain ⟨T, g, hg⟩ := exists_family_forall_exists_iso.{w, v₃, u₁, u₃} k M hss hfin
  exact IsMoritaEquivalent.of_forall_exists_iso inferInstance hD M g hg h

end Fusion

end TensorCat
