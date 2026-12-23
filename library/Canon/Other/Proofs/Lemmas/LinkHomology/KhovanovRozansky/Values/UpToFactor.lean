import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.GradedMap
import Mathlib.CategoryTheory.Quotient

/-!
# Graded maps of homology up to non-zero factors

Link diagrams with the graded maps of their homology form a category, and so they do with these
maps taken up to non-zero rational factors.

## Main definitions

* `LinkHomology.KhovanovRozansky.UpToFactor`;
* `LinkHomology.KhovanovRozansky.GradedMap.upToFactor`: the class of a map.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory

/-- Link diagrams, as the objects of the category of graded maps of their homology. -/
structure DiagramWithHomology (n : ℕ) where
  /-- The diagram. -/
  diagram : LinkDiagram

variable {n : ℕ}

instance : Category (DiagramWithHomology n) where
  Hom D D' := GradedMap n D.diagram D'.diagram
  id D := GradedMap.id n D.diagram
  comp := GradedMap.comp
  id_comp := GradedMap.id_comp
  comp_id := GradedMap.comp_id
  assoc := GradedMap.comp_assoc

/-- Maps that differ by a non-zero factor. -/
def factorRel (n : ℕ) : HomRel (DiagramWithHomology n) :=
  fun {D D'} (φ ψ : GradedMap n D.diagram D'.diagram) => ∃ a : ℚ, a ≠ 0 ∧ ψ = a • φ

instance : Congruence (factorRel n) where
  equivalence :=
    { refl := fun φ => ⟨1, one_ne_zero, (GradedMap.one_smul φ).symm⟩
      symm := by
        rintro φ ψ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
        rw [GradedMap.smul_smul, inv_mul_cancel₀ ha, GradedMap.one_smul]
      trans := by
        rintro φ ψ χ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨b * a, mul_ne_zero hb ha, GradedMap.smul_smul φ b a⟩ }
  comp_left := by
    rintro D D' D'' φ ψ ψ' ⟨a, ha, rfl⟩
    exact ⟨a, ha, GradedMap.comp_smul φ ψ a⟩
  comp_right := by
    rintro D D' D'' φ φ' ψ ⟨a, ha, rfl⟩
    exact ⟨a, ha, GradedMap.smul_comp φ ψ a⟩

/-- Link diagrams with the maps of their homology up to non-zero rational factors. -/
abbrev UpToFactor (n : ℕ) : Type := CategoryTheory.Quotient (factorRel n)

/-- The object of a diagram. -/
abbrev UpToFactor.of (n : ℕ) (D : LinkDiagram) : UpToFactor n := ⟨⟨D⟩⟩

namespace GradedMap

variable {D D' D'' : LinkDiagram}

/-- The class of a map up to non-zero factors. -/
def upToFactor (φ : GradedMap n D D') : UpToFactor.of n D ⟶ UpToFactor.of n D' :=
  (CategoryTheory.Quotient.functor (factorRel n)).map (X := ⟨D⟩) (Y := ⟨D'⟩) φ

/-- Two maps have one class just when they differ by a non-zero factor. -/
theorem upToFactor_eq_iff {φ ψ : GradedMap n D D'} :
    φ.upToFactor = ψ.upToFactor ↔ ∃ a : ℚ, a ≠ 0 ∧ ψ = a • φ :=
  CategoryTheory.Quotient.functor_map_eq_iff (factorRel n) φ ψ

theorem upToFactor_comp (φ : GradedMap n D D') (ψ : GradedMap n D' D'') :
    (comp φ ψ).upToFactor = φ.upToFactor ≫ ψ.upToFactor :=
  (CategoryTheory.Quotient.functor (factorRel n)).map_comp (X := ⟨D⟩) (Y := ⟨D'⟩) (Z := ⟨D''⟩) φ ψ

theorem upToFactor_id (D : LinkDiagram) : (GradedMap.id n D).upToFactor = 𝟙 _ :=
  (CategoryTheory.Quotient.functor (factorRel n)).map_id ⟨D⟩

end GradedMap

end Canon.LinkHomology.KhovanovRozansky
