/-
Cyclic traces compatible with partial traces, and the double braiding.
-/
import Canon.Lemmas.Pivotal.Braided
import Canon.Lemmas.Pivotal.Linear
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Tactic.Ring

/-!
# Cyclic traces and the double braiding

Let `C` be a linear monoidal category over a field `k` and let `tr` be a family of linear maps
`tr A : (A ⟶ A) →ₗ[k] k`, one for each object.  The hypotheses used below are:

* `hcyc`: the trace is cyclic, `tr A (f ≫ g) = tr B (g ≫ f)`;
* `hptr`: the trace on `V ⊗ X` is the trace on `V` of the partial trace over `X`, for a two-sided
  dual `X'` of `X`;
* `hunit`: every endomorphism `g` of the unit object is `tr (𝟙_ C) g • 𝟙`.

They hold for the scalar-valued trace of a ribbon or spherical category whose unit object has
only scalar endomorphisms.  From them we derive the properties of the numbers
`tr (V ⊗ X) (monodromy V X)` (the entries of the S-matrix when `V` and `X` are simple) that do
not involve semisimplicity: symmetry, the value for a trivial double braiding, and the
multiplicativity in `X` when every endomorphism of `V` is a scalar (Etingof–Gelaki–Nikshych–
Ostrik, Proposition 8.13.11).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right partial trace of the identity of `V ⊗ X` is the right trace of the identity of
`X`, acting on `V`. -/
theorem rightPartialTrace_id (V : C) :
    rightPartialTrace X X' (𝟙 (V ⊗ X)) =
      (ρ_ V).inv ≫ V ◁ rightTrace X X' (𝟙 X) ≫ (ρ_ V).hom := by
  dsimp only [rightPartialTrace, rightTrace]
  monoidal

/-- The right partial trace of the identity of `𝟙_ C ⊗ X` is the right trace of the identity of
`X`. -/
theorem rightPartialTrace_id_unit :
    rightPartialTrace X X' (𝟙 (𝟙_ C ⊗ X)) = rightTrace X X' (𝟙 X) := by
  dsimp only [rightPartialTrace, rightTrace]
  monoidal

end

section braided

variable [BraidedCategory C]

/-- The double braiding with the unit object is trivial. -/
theorem monodromy_unit_right (V : C) : monodromy V (𝟙_ C) = 𝟙 (V ⊗ 𝟙_ C) := by
  simp [monodromy]

/-- Triviality of the double braiding is invariant under isomorphism in the second variable. -/
theorem monodromy_eq_id_of_iso_right (V : C) {X Y : C} (e : X ≅ Y)
    (h : monodromy V Y = 𝟙 (V ⊗ Y)) : monodromy V X = 𝟙 (V ⊗ X) := by
  calc monodromy V X = monodromy V X ≫ V ◁ e.hom ≫ V ◁ e.inv := by
        rw [← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id, MonoidalCategory.whiskerLeft_id,
          Category.comp_id]
    _ = V ◁ e.hom ≫ monodromy V Y ≫ V ◁ e.inv := by
        rw [← Category.assoc, ← monodromy_naturality_right, Category.assoc]
    _ = 𝟙 (V ⊗ X) := by
        rw [h, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp, e.hom_inv_id,
          MonoidalCategory.whiskerLeft_id]

/-- Triviality of the double braiding is symmetric in the two objects. -/
theorem monodromy_eq_id_symm (V X : C) (h : monodromy V X = 𝟙 (V ⊗ X)) :
    monodromy X V = 𝟙 (X ⊗ V) := by
  have h1 := braiding_comp_monodromy V X
  rw [h, Category.id_comp] at h1
  calc monodromy X V = (β_ V X).inv ≫ (β_ V X).hom ≫ monodromy X V := by simp
    _ = 𝟙 (X ⊗ V) := by rw [h1, Iso.inv_hom_id]

end braided

section cyclic

variable [Preadditive C] {k : Type*} [Field k] [Linear k C]
variable (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)

omit [MonoidalCategory C] in
/-- A cyclic trace is invariant under conjugation by an isomorphism. -/
theorem trace_conj (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    {A B : C} (e : A ≅ B) (f : B ⟶ B) : tr A (e.hom ≫ f ≫ e.inv) = tr B f := by
  rw [hcyc, Category.assoc, e.inv_hom_id, Category.comp_id]

omit [MonoidalCategory C] in
/-- A cyclic trace takes the same value on the identities of isomorphic objects. -/
theorem trace_id_of_iso (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    {A B : C} (e : A ≅ B) : tr A (𝟙 A) = tr B (𝟙 B) := by
  rw [← trace_conj tr hcyc e (𝟙 B), Category.id_comp, e.hom_inv_id]

/-- If every endomorphism of the unit object is its trace times the identity, and the unit object
is not zero, then the trace of the identity of the unit object is `1`. -/
theorem trace_unit_id (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C))
    (h1 : 𝟙 (𝟙_ C) ≠ 0) : tr (𝟙_ C) (𝟙 (𝟙_ C)) = 1 := by
  have h := hunit (𝟙 (𝟙_ C))
  have h2 : (1 - tr (𝟙_ C) (𝟙 (𝟙_ C))) • 𝟙 (𝟙_ C) = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact (sub_eq_zero.mp h3).symm
  · exact absurd h3 h1

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- For a cyclic trace compatible with the partial trace over `X`, the right trace of the identity
of `X`, an endomorphism of the unit object, is the scalar `tr X (𝟙 X)`. -/
theorem rightTrace_id_eq_smul
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h = tr V (rightPartialTrace X X' h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C)) :
    rightTrace X X' (𝟙 X) = tr X (𝟙 X) • 𝟙 (𝟙_ C) := by
  have h := hunit (rightTrace X X' (𝟙 X))
  rw [← rightPartialTrace_id_unit X X', ← hptr, trace_id_of_iso tr hcyc (λ_ X),
    rightPartialTrace_id_unit] at h
  exact h

section

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- For a cyclic trace compatible with the partial trace over `X`, the right partial trace of the
identity of `V ⊗ X` is the scalar `tr X (𝟙 X)`. -/
theorem rightPartialTrace_id_eq_smul
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h = tr V (rightPartialTrace X X' h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C)) (V : C) :
    rightPartialTrace X X' (𝟙 (V ⊗ X)) = tr X (𝟙 X) • 𝟙 V := by
  rw [rightPartialTrace_id, rightTrace_id_eq_smul tr X X' hcyc hptr hunit]
  simp

variable [BraidedCategory C]

/-- If the double braiding of `V` and `X` is trivial, a loop coloured `X` around `V` is the
scalar `tr X (𝟙 X)`. -/
theorem encircle_eq_smul_of_monodromy_eq_id
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h = tr V (rightPartialTrace X X' h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C)) (V : C)
    (h : monodromy V X = 𝟙 (V ⊗ X)) : encircle X X' V = tr X (𝟙 X) • 𝟙 V := by
  rw [encircle, h, rightPartialTrace_id_eq_smul tr X X' hcyc hptr hunit]

/-- If the double braiding of `V` and `X` is trivial, its trace is the product of the traces of
the identities of `V` and `X`. -/
theorem trace_monodromy_of_monodromy_eq_id
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptr : ∀ (V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h = tr V (rightPartialTrace X X' h))
    (hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C)) (V : C)
    (h : monodromy V X = 𝟙 (V ⊗ X)) :
    tr (V ⊗ X) (monodromy V X) = tr V (𝟙 V) * tr X (𝟙 X) := by
  rw [hptr, ← encircle, encircle_eq_smul_of_monodromy_eq_id tr X X' hcyc hptr hunit V h, map_smul,
    smul_eq_mul, mul_comm]

end

variable [BraidedCategory C]

omit [Preadditive C] in
/-- The trace of the double braiding is symmetric. -/
theorem trace_monodromy_symm [Preadditive C] [Linear k C]
    (tr : ∀ A : C, (A ⟶ A) →ₗ[k] k)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f)) (V W : C) :
    tr (V ⊗ W) (monodromy V W) = tr (W ⊗ V) (monodromy W V) :=
  hcyc _ _ (β_ V W).hom (β_ W V).hom

variable (Y Y' : C) [ExactPairing Y Y'] [ExactPairing Y' Y]

/-- The trace of the double braiding of `V` with `X ⊗ Y` is the trace of the composite of the
loops coloured `Y` and `X` around `V`. -/
theorem trace_monodromy_tensor
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptrX : ∀ (V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h = tr V (rightPartialTrace X X' h))
    (hptrY : ∀ (V : C) (h : V ⊗ Y ⟶ V ⊗ Y), tr (V ⊗ Y) h = tr V (rightPartialTrace Y Y' h))
    (V : C) :
    tr (V ⊗ (X ⊗ Y)) (monodromy V (X ⊗ Y)) = tr V (encircle Y Y' V ≫ encircle X X' V) := by
  rw [← encircle_tensor, encircle, rightPartialTrace_tensor, ← hptrX, ← hptrY]
  exact (trace_conj tr hcyc (α_ V X Y) _).symm

/-- **Characters from the double braiding.**  If every endomorphism of `V` is a scalar, then
`tr (monodromy V X) * tr (monodromy V Y) = tr (𝟙 V) * tr (monodromy V (X ⊗ Y))`. -/
theorem trace_monodromy_mul
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f))
    (hptrX : ∀ (V : C) (h : V ⊗ X ⟶ V ⊗ X), tr (V ⊗ X) h = tr V (rightPartialTrace X X' h))
    (hptrY : ∀ (V : C) (h : V ⊗ Y ⟶ V ⊗ Y), tr (V ⊗ Y) h = tr V (rightPartialTrace Y Y' h))
    (V : C) (hV : ∀ f : V ⟶ V, ∃ c : k, f = c • 𝟙 V) :
    tr (V ⊗ X) (monodromy V X) * tr (V ⊗ Y) (monodromy V Y) =
      tr V (𝟙 V) * tr (V ⊗ (X ⊗ Y)) (monodromy V (X ⊗ Y)) := by
  obtain ⟨a, ha⟩ := hV (encircle X X' V)
  obtain ⟨b, hb⟩ := hV (encircle Y Y' V)
  rw [trace_monodromy_tensor tr X X' Y Y' hcyc hptrX hptrY, hptrX, hptrY, ← encircle, ← encircle,
    ha, hb]
  simp only [Linear.comp_smul, Category.comp_id, map_smul, smul_eq_mul]
  ring

end cyclic

end Pivotal
