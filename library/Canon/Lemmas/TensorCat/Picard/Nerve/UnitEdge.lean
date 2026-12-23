/-
Multiplications by an object isomorphic to the unit object.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# Multiplications by an object isomorphic to the unit

For `ε : E ≅ 𝟙` the canonical morphisms `E ⊗ A ⟶ A` and `A ⊗ E ⟶ A` are the only isomorphisms
that are associative over the multiplication of `E`, and they commute with every isomorphism out
of a product.

* `CategoryTheory.MonoidalCategory.unitEdgeLeft`, `CategoryTheory.MonoidalCategory.unitEdgeRight`:
  the canonical morphisms.
* `CategoryTheory.MonoidalCategory.eq_unitEdgeLeft`,
  `CategoryTheory.MonoidalCategory.eq_unitEdgeRight`: their uniqueness.
-/

namespace CategoryTheory.MonoidalCategory

variable {P : Type*} [Category P] [MonoidalCategory P] {E : P} (ε : E ≅ 𝟙_ P)

/-- The canonical morphism `E ⊗ A ⟶ A`. -/
def unitEdgeLeft (A : P) : E ⊗ A ⟶ A :=
  ε.hom ▷ A ≫ (λ_ A).hom

/-- The canonical morphism `A ⊗ E ⟶ A`. -/
def unitEdgeRight (A : P) : A ⊗ E ⟶ A :=
  A ◁ ε.hom ≫ (ρ_ A).hom

instance (A : P) : IsIso (unitEdgeLeft ε A) := by
  dsimp [unitEdgeLeft]
  infer_instance

instance (A : P) : IsIso (unitEdgeRight ε A) := by
  dsimp [unitEdgeRight]
  infer_instance

theorem unitEdgeLeft_self : unitEdgeLeft ε E = unitEdgeRight ε E := by
  rw [← cancel_mono ε.hom, unitEdgeLeft, unitEdgeRight, Category.assoc, Category.assoc,
    ← leftUnitor_naturality, ← rightUnitor_naturality, whisker_exchange_assoc, unitors_equal]

theorem whiskerLeft_comp_unitEdgeLeft {A B : P} (f : A ⟶ B) :
    E ◁ f ≫ unitEdgeLeft ε B = unitEdgeLeft ε A ≫ f := by
  rw [unitEdgeLeft, unitEdgeLeft, whisker_exchange_assoc, Category.assoc, leftUnitor_naturality]

theorem whiskerRight_comp_unitEdgeRight {A B : P} (f : A ⟶ B) :
    f ▷ E ≫ unitEdgeRight ε B = unitEdgeRight ε A ≫ f := by
  rw [unitEdgeRight, unitEdgeRight, ← whisker_exchange_assoc, Category.assoc,
    rightUnitor_naturality]

theorem unitEdgeLeft_whiskerRight (A B : P) :
    unitEdgeLeft ε A ▷ B = (α_ E A B).hom ≫ unitEdgeLeft ε (A ⊗ B) := by
  simp [unitEdgeLeft]

theorem unitEdgeRight_whiskerRight (A B : P) :
    unitEdgeRight ε A ▷ B = (α_ A E B).hom ≫ A ◁ unitEdgeLeft ε B := by
  simp [unitEdgeRight, unitEdgeLeft]

theorem whiskerLeft_unitEdgeRight (A B : P) :
    (α_ A B E).hom ≫ A ◁ unitEdgeRight ε B = unitEdgeRight ε (A ⊗ B) := by
  simp [unitEdgeRight]

/-- An associative isomorphism `E ⊗ A ⟶ A` is the canonical one. -/
theorem eq_unitEdgeLeft {A : P} (t : E ⊗ A ⟶ A) [IsIso t]
    (h : unitEdgeLeft ε E ▷ A ≫ t = (α_ E E A).hom ≫ E ◁ t ≫ t) : t = unitEdgeLeft ε A := by
  rw [unitEdgeLeft_self, unitEdgeRight_whiskerRight, Category.assoc, cancel_epi,
    cancel_mono] at h
  exact ((cancel_epi (unitEdgeLeft ε (E ⊗ A))).1 (by
    rw [← whiskerLeft_comp_unitEdgeLeft, ← whiskerLeft_comp_unitEdgeLeft, h])).symm

/-- An associative isomorphism `A ⊗ E ⟶ A` is the canonical one. -/
theorem eq_unitEdgeRight {A : P} (t : A ⊗ E ⟶ A) [IsIso t]
    (h : t ▷ E ≫ t = (α_ A E E).hom ≫ A ◁ unitEdgeLeft ε E ≫ t) : t = unitEdgeRight ε A := by
  rw [← Category.assoc (α_ A E E).hom, ← unitEdgeRight_whiskerRight, cancel_mono] at h
  exact (cancel_epi (unitEdgeRight ε (A ⊗ E))).1 (by
    rw [← whiskerRight_comp_unitEdgeRight, ← whiskerRight_comp_unitEdgeRight, h])

/-- A morphism out of a product is associative with a unit in the first place. -/
theorem assoc_unitEdge_first {A B D : P} (t : A ⊗ B ⟶ D) :
    unitEdgeLeft ε A ▷ B ≫ t = (α_ E A B).hom ≫ E ◁ t ≫ unitEdgeLeft ε D := by
  rw [unitEdgeLeft_whiskerRight, whiskerLeft_comp_unitEdgeLeft, Category.assoc]

/-- A morphism out of a product is associative with a unit in the middle. -/
theorem assoc_unitEdge_middle {A B D : P} (t : A ⊗ B ⟶ D) :
    unitEdgeRight ε A ▷ B ≫ t = (α_ A E B).hom ≫ A ◁ unitEdgeLeft ε B ≫ t := by
  rw [unitEdgeRight_whiskerRight, Category.assoc]

/-- A morphism out of a product is associative with a unit in the last place. -/
theorem assoc_unitEdge_last {A B D : P} (t : A ⊗ B ⟶ D) :
    t ▷ E ≫ unitEdgeRight ε D = (α_ A B E).hom ≫ A ◁ unitEdgeRight ε B ≫ t := by
  rw [whiskerRight_comp_unitEdgeRight, ← whiskerLeft_unitEdgeRight, Category.assoc]

end CategoryTheory.MonoidalCategory
