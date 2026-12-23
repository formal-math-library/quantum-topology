import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Functors for which all maps are cartesian

## Main results

* `StatementNotions.isStronglyCartesian_of_existsUnique`: a criterion for cartesian maps.
* `StatementNotions.isStronglyCartesian_forget`: the maps between points of an object.
* `StatementNotions.isStronglyCartesian_ι_comp`: restriction to a full subcategory.
-/

universe v v' w w'

open CategoryTheory

namespace StatementNotions

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮} {a b : 𝒳}

/-- A map is cartesian if every map to its target factors uniquely through it over each
factorisation of its map of bases. -/
theorem isStronglyCartesian_of_existsUnique (φ : a ⟶ b)
    (h : ∀ (c : 𝒳) (k : c ⟶ b) (g : p.obj c ⟶ p.obj a), g ≫ p.map φ = p.map k →
      ∃! χ : c ⟶ a, p.map χ = g ∧ χ ≫ φ = k) :
    p.IsStronglyCartesian (p.map φ) φ where
  universal_property' {c} g k _ := by
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := h c k g (IsHomLift.eq_of_isHomLift p (g ≫ p.map φ) k)
    exact ⟨χ, ⟨h₁ ▸ inferInstance, h₂⟩, fun χ' ⟨_, h'⟩ =>
      hu χ' ⟨(IsHomLift.eq_of_isHomLift p g χ').symm, h'⟩⟩

/-- Every map factors as required through a cartesian one. -/
theorem existsUnique_of_isStronglyCartesian (φ : a ⟶ b) [p.IsStronglyCartesian (p.map φ) φ]
    {c : 𝒳} (k : c ⟶ b) (g : p.obj c ⟶ p.obj a) (h : g ≫ p.map φ = p.map k) :
    ∃! χ : c ⟶ a, p.map χ = g ∧ χ ≫ φ = k := by
  have : p.IsHomLift (g ≫ p.map φ) k := h ▸ inferInstance
  obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ :=
    Functor.IsStronglyCartesian.universal_property' (p := p) (f := p.map φ) (φ := φ) g k
  exact ⟨χ, ⟨(IsHomLift.eq_of_isHomLift p g χ).symm, h₂⟩, fun χ' ⟨h', h''⟩ =>
    hu χ' ⟨h' ▸ inferInstance, h''⟩⟩

/-- Every map between points of an object is cartesian. -/
theorem isStronglyCartesian_forget {X : 𝒮} {a b : Over X} (φ : a ⟶ b) :
    (Over.forget X).IsStronglyCartesian ((Over.forget X).map φ) φ :=
  isStronglyCartesian_of_existsUnique φ fun c k (g : c.left ⟶ a.left) (h : g ≫ φ.left = k.left) =>
    ⟨Over.homMk g (by rw [← Over.w φ, ← Over.w k, ← h, Category.assoc]),
      ⟨rfl, Over.OverMorphism.ext h⟩, fun _ hχ => Over.OverMorphism.ext hχ.1⟩

/-- A cartesian map remains one in a full subcategory. -/
theorem isStronglyCartesian_ι_comp {P : ObjectProperty 𝒳} {a b : P.FullSubcategory} (φ : a ⟶ b)
    [p.IsStronglyCartesian (p.map φ.hom) φ.hom] :
    (P.ι ⋙ p).IsStronglyCartesian ((P.ι ⋙ p).map φ) φ :=
  isStronglyCartesian_of_existsUnique φ fun _ k g h => by
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := existsUnique_of_isStronglyCartesian (p := p) φ.hom k.hom g h
    exact ⟨ObjectProperty.homMk χ, ⟨h₁, ObjectProperty.hom_ext _ h₂⟩, fun χ' h' =>
      ObjectProperty.hom_ext _ (hu χ'.hom ⟨h'.1, congrArg (fun f => f.hom) h'.2⟩)⟩

end StatementNotions
