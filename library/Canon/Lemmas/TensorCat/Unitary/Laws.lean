import Canon.Lemmas.KazhdanWenzl.PartialTraceNondeg
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Relations between the laws of a unitary fusion category

Two of the laws of a unitary fusion category follow from the others.  When `f† ∘ f` is a square
`g† ∘ g` of an endomorphism for every morphism `f`, then `f ∘ f† = 0` only for `f = 0`, because
every non-zero morphism out of a simple object has a retraction.  When the associator is unitary and
the dagger respects the tensor product, one of the two unitors is unitary as soon as the other is.

## Main results

* `TensorCat.eq_zero_of_dagger_comp_self_of_exists_comp_dagger`: the first statement.
* `TensorCat.dagger_leftUnitor_iff_dagger_rightUnitor`: the second statement.
* `TensorCat.isUnitaryFusion_of_dagger_rightUnitor`: a unitary fusion category from four laws.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

section Definite

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [IsLocallyFinite ℂ C]
  [IsSemisimple C] [DaggerCategory C]

/-- In a semisimple category, if `f† ∘ f` is a square `g† ∘ g` of an endomorphism `g` for every
morphism `f`, then `f ∘ f† = 0` only for `f = 0`. -/
theorem eq_zero_of_dagger_comp_self_of_exists_comp_dagger
    (hpos : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g)
    {X Y : C} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0 := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  by_contra hf
  -- a simple object `S` with a non-zero isotropic morphism `v` to `X`
  obtain ⟨S, _, u, hu⟩ := KazhdanWenzl.exists_simple_comp_ne_zero (exists_bicone_simple ℂ Y)
    (mt (dagger_eq_zero_iff f).1 hf)
  have hv : (u ≫ dagger f) ≫ dagger (u ≫ dagger f) = 0 := by
    rw [dagger_comp, dagger_dagger, Category.assoc, ← Category.assoc (dagger f), h,
      Limits.zero_comp, Limits.comp_zero]
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple ℂ X) hu
  have hr' : dagger r ≫ dagger (u ≫ dagger f) = 𝟙 S := by
    rw [← dagger_comp, hr, DaggerCategory.dagger_id]
  generalize u ≫ dagger f = v at hv hr hr'
  -- the squares of morphisms out of `S` are non-negative multiples of the identity
  have hsq (w : S ⟶ X) : ∃ a : ℝ, 0 ≤ a ∧ w ≫ dagger w = (a : ℂ) • 𝟙 S := by
    have hfin : FiniteDimensional ℂ (S ⟶ S) := IsLocallyFinite.finite_hom (k := ℂ) S S
    obtain ⟨g, hg⟩ := hpos w
    obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ g
    refine ⟨Complex.normSq c, Complex.normSq_nonneg c, ?_⟩
    rw [hg, ← hc, DaggerCategory.dagger_smul, DaggerCategory.dagger_id, Linear.smul_comp,
      Linear.comp_smul, Category.comp_id, smul_smul, Complex.normSq_eq_conj_mul_self, mul_comm]
  obtain ⟨a, ha, hra⟩ := hsq (dagger r)
  rw [dagger_dagger] at hra
  -- the square of `r† - (a + 1) v` is `a - 2 (a + 1) < 0`
  obtain ⟨b, hb, hb'⟩ := hsq (dagger r - ((a + 1 : ℝ) : ℂ) • v)
  rw [map_sub, dagger_dagger, DaggerCategory.dagger_smul, Complex.conj_ofReal,
    Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hv, hr, hr', hra, smul_zero, smul_zero,
    sub_zero, ← sub_smul, ← sub_smul, ← sub_eq_zero, ← sub_smul] at hb'
  have h0 := (smul_eq_zero.1 hb').resolve_right (id_nonzero S)
  have h1 : a - (a + 1) - (a + 1) - b = 0 := by exact_mod_cast h0
  linarith

end Definite

section Unitors

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- If the dagger respects the tensor product and the associator is unitary, then the left unitor is
unitary exactly when the right unitor is. -/
theorem dagger_leftUnitor_iff_dagger_rightUnitor
    (htensor : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    (hassoc : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv) :
    (∀ X : C, dagger (λ_ X).hom = (λ_ X).inv) ↔ ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv := by
  -- the dagger of the triangle identity
  have key (X Y : C) :
      X ◁ dagger (λ_ Y).hom ≫ (α_ X (𝟙_ C) Y).inv = dagger (ρ_ X).hom ▷ Y := by
    have h := congrArg dagger (triangle X Y)
    rwa [dagger_comp, hassoc, ← id_tensorHom, htensor, ← tensorHom_id, htensor,
      DaggerCategory.dagger_id, DaggerCategory.dagger_id, id_tensorHom, tensorHom_id] at h
  constructor
  · intro hleft X
    have h := key X (𝟙_ C)
    rw [hleft, triangle_assoc_comp_left_inv] at h
    simpa using congrArg (fun f => (ρ_ _).inv ≫ f ≫ (ρ_ _).hom) h.symm
  · intro hright X
    have h := key (𝟙_ C) X
    rw [hright, ← triangle_assoc_comp_left_inv, cancel_mono] at h
    simpa using congrArg (fun f => (λ_ _).inv ≫ f ≫ (λ_ _).hom) h

end Unitors

/-- A fusion category with a dagger is a unitary fusion category when `f† ∘ f` is a square `g† ∘ g`
of an endomorphism for every morphism `f`, the dagger respects the tensor product, and the
associator and the right unitor are unitary. -/
theorem isUnitaryFusion_of_dagger_rightUnitor {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    (hpos : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : X ⟶ X, f ≫ dagger f = g ≫ dagger g)
    (htensor : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    (hassoc : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv)
    (hright : ∀ X : C, dagger (ρ_ X).hom = (ρ_ X).inv) : IsUnitaryFusion C where
  eq_zero_of_dagger_comp_self := eq_zero_of_dagger_comp_self_of_exists_comp_dagger hpos
  exists_comp_dagger_eq := hpos
  dagger_tensorHom := htensor
  dagger_associator := hassoc
  dagger_leftUnitor := (dagger_leftUnitor_iff_dagger_rightUnitor htensor hassoc).2 hright
  dagger_rightUnitor := hright

end TensorCat
