/-
A model of an exact module category with a small type of objects and the same dual category.
-/
import Canon.Lemmas.TensorCat.ModuleEndEquivalence
import Canon.Lemmas.TensorCat.ExactModuleEquivalence
import Canon.Lemmas.TensorCat.SmallModuleModel

/-!
# A small model of an exact module category

Let `M` be a semisimple finite exact module category over a fusion category `C`, with objects
in any universe, and let `C₀` be a fusion category tensor equivalent to `C`. Then there is an
exact module category `M₀` over `C₀` whose objects form a type of the universe of the objects
of `C₀` and whose dual category is tensor equivalent to the dual category of `M`.

The proof has three steps. The tensor equivalence `C₀ ≌ C` lets `C₀` act on `M`
(`TensorCat.RestrictAlong`), without changing the dual category
(`TensorCat.isTensorEquivalent_mop_moduleEnd_restrictAlong`). A semisimple finite module category
over `C₀` has a model `M₀` with a small type of objects and a linear module functor `M₀ ⥤ M`
that is an equivalence (`TensorCat.exists_small_moduleCategory`). Such a functor transports
exactness (`TensorCat.IsExactModuleCategory.of_equivalence`) and induces a tensor equivalence of
the dual categories (`TensorCat.isTensorEquivalent_mop_moduleEnd_of_equivalence`).

## Main results

* `TensorCat.exists_small_isExactModuleCategory`: the small model.
-/

universe w v u u₂ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

variable (k : Type w) [Field k]

/-- A semisimple finite exact module category over a fusion category `C` has a model whose
objects form a type of any given universe, over any fusion category `C₀` tensor equivalent to
`C`, with the same dual category. -/
theorem exists_small_isExactModuleCategory {C₀ : Type u} [Category.{v} C₀] [Preadditive C₀]
    [Linear k C₀] [MonoidalCategory C₀] [IsFusion k C₀] {C : Type u₂} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (e : IsTensorEquivalent k C₀ C) (M : Type u₃) [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M]
    (hss : IsSemisimple M) (hfin : IsFiniteAbelian k M) :
    ∃ (M₀ : Type u) (_ : Category.{v} M₀) (_ : Preadditive M₀) (_ : Linear k M₀)
      (_ : MonoidalLeftAction C₀ M₀) (_ : IsExactModuleCategory k C₀ M₀),
      IsTensorEquivalent k (ModuleEnd k C M)ᴹᵒᵖ (ModuleEnd k C₀ M₀)ᴹᵒᵖ := by
  obtain ⟨e', hM, hA, hL⟩ := (isTensorEquivalent_iff k C₀ C).1 e
  have hss' : IsSemisimple (RestrictAlong e'.functor M) := hss
  have hfin' : IsFiniteAbelian k (RestrictAlong e'.functor M) := hfin
  obtain ⟨M₀, _, _, _, _, F, _, hFa, hFl, hFe⟩ :=
    exists_small_moduleCategory.{w, v, u} k (C₀ := C₀) (RestrictAlong e'.functor M) hss' hfin'
  have hex : IsExactModuleCategory k C₀ M₀ := IsExactModuleCategory.of_equivalence F
  exact ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, hex,
    (isTensorEquivalent_mop_moduleEnd_restrictAlong e').trans
      (isTensorEquivalent_mop_moduleEnd_of_equivalence F)⟩

end TensorCat
