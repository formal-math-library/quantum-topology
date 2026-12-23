/-
Objects all whose simple constituents are unit objects.
-/
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.Semisimple.SchurFamily
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Sums of copies of the unit object

* `TensorCat.IsUnitSum X`: every simple object with a non-zero morphism to `X` is isomorphic to
  the unit object.

In a fusion category such an `X` is a finite direct sum of copies of the unit object
(`TensorCat.IsUnitSum.nonempty_decomposition`), and the
class is closed under retracts, direct sums, tensor products and duals.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- Every simple object with a non-zero morphism to `X` is isomorphic to the unit object. -/
def IsUnitSum (X : C) : Prop :=
  ∀ S : C, Simple S → ∀ f : S ⟶ X, f ≠ 0 → Nonempty (S ≅ 𝟙_ C)

/-- A retract of a sum of copies of the unit object is one. -/
theorem IsUnitSum.of_retract {X A : C} (i : A ⟶ X) (r : X ⟶ A) (h : i ≫ r = 𝟙 A)
    (hX : IsUnitSum X) : IsUnitSum A := fun S hS f hf => hX S hS (f ≫ i) fun h0 => hf <| by
  rw [← Category.comp_id f, ← h, ← Category.assoc, h0, zero_comp]

/-- An object isomorphic to a sum of copies of the unit object is one. -/
theorem IsUnitSum.of_iso {X Y : C} (e : X ≅ Y) (hX : IsUnitSum X) : IsUnitSum Y :=
  hX.of_retract e.inv e.hom e.inv_hom_id

/-- A finite direct sum of sums of copies of the unit object is one. -/
theorem IsUnitSum.of_total {J : Type*} [Fintype J] {Y : J → C} {X : C} (ι : ∀ j, Y j ⟶ X)
    (π : ∀ j, X ⟶ Y j) (total : ∑ j, π j ≫ ι j = 𝟙 X) (hY : ∀ j, IsUnitSum (Y j)) :
    IsUnitSum X := fun S hS f hf => by
  obtain ⟨j, hj⟩ : ∃ j, f ≫ π j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hf
    rw [← Category.comp_id f, ← total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hno j, zero_comp]
  exact hY j S hS _ hj

variable (k : Type w) [Field k] [Linear k C] [IsFusion k C]

include k in
/-- The unit object is a sum of copies of the unit object. -/
theorem isUnitSum_tensorUnit : IsUnitSum (𝟙_ C) := fun S hS f hf => by
  have : HasKernels C := IsLocallyFinite.hasKernels k C
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : IsIso f := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

include k in
/-- A sum of copies of the unit object is a finite direct sum of copies of the unit object. -/
theorem IsUnitSum.nonempty_decomposition {X : C} (hX : IsUnitSum X) :
    Nonempty (Decomposition (fun _ : Unit => 𝟙_ C) X) := by
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  have hne : ∀ j, D.ι j ≠ 0 := fun j h0 => SimpleClass.id_out_ne_zero (D.idx j) <| by
    rw [← D.ι_π j, h0, zero_comp]
  let e := fun j => (hX (D.idx j).out inferInstance (D.ι j) (hne j)).some
  exact ⟨
    { n := D.n
      idx := fun _ => ()
      ι := fun j => (e j).inv ≫ D.ι j
      π := fun j => D.π j ≫ (e j).hom
      ι_π := fun j => by
        rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π, Category.id_comp, Iso.inv_hom_id]
      ι_π_ne := fun j j' h => by
        rw [Category.assoc, ← Category.assoc (D.ι j), D.ι_π_ne j j' h, zero_comp, comp_zero]
      total := by simpa using D.total }⟩

include k in
/-- The tensor product of two sums of copies of the unit object is one. -/
theorem IsUnitSum.tensor {X Y : C} (hX : IsUnitSum X) (hY : IsUnitSum Y) :
    IsUnitSum (X ⊗ Y) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨D⟩ := hX.nonempty_decomposition k
  refine IsUnitSum.of_total (fun j => D.ι j ▷ Y) (fun j => D.π j ▷ Y) ?_
    fun _ => hY.of_iso (λ_ Y).symm
  simp only [← comp_whiskerRight]
  rw [← sum_whiskerRight, D.total, id_whiskerRight]

include k in
/-- A right dual of a sum of copies of the unit object is one. -/
theorem IsUnitSum.of_exactPairing {X X' : C} [ExactPairing X X'] (hX : IsUnitSum X) :
    IsUnitSum X' := fun S hS f hf => by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  obtain ⟨D⟩ := hX.nonempty_decomposition k
  have hg : f ▷ X ≫ ε_ X X' ≠ 0 := by
    intro h0
    apply hf
    calc f = 𝟙 _ ⊗≫ f ⊗≫ (X' ◁ η_ X X' ⊗≫ ε_ X X' ▷ X') ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ X' ◁ η_ X X') ⊗≫ ε_ X X' ▷ X' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ S ◁ η_ X X' ⊗≫ (f ▷ X ≫ ε_ X X') ▷ X' ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = 0 := by rw [h0]; simp [monoidalComp, MonoidalPreadditive.zero_whiskerRight]
  obtain ⟨j, hj⟩ : ∃ j, (ρ_ S).inv ≫ S ◁ D.ι j ≫ f ▷ X ≫ ε_ X X' ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hg
    have h1 : ∀ j, S ◁ D.ι j ≫ f ▷ X ≫ ε_ X X' = 0 := fun j => by
      rw [← cancel_epi (ρ_ S).inv, hno j, comp_zero]
    rw [← Category.id_comp (f ▷ X ≫ ε_ X X'), ← whiskerLeft_id, ← D.total, whiskerLeft_sum,
      Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h1, comp_zero]
  exact isUnitSum_tensorUnit k S hS _ hj

end TensorCat
