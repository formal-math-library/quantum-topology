/-
Morphisms between semisimple objects.
-/
import Canon.Lemmas.Semisimple.Multiplicity
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Morphisms between semisimple objects

Between two direct sums of finitely many simple objects of a preadditive category with
kernels, a nonzero morphism in one direction gives a nonzero morphism in the other direction
(`TensorCat.IsSemisimpleObject.exists_ne_zero_symm`): a nonzero matrix entry between simple
summands is an isomorphism by Schur's lemma, and its inverse is an entry of a morphism back.

Over a field, the space of morphisms from a simple object `W` whose endomorphisms are the
scalars to a finite direct sum of simple objects has for dimension the number of summands
isomorphic to `W` (`TensorCat.finrank_hom_biproduct_of_finrank_end`); the field need not be
algebraically closed and no other space of morphisms need be finite-dimensional.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- Between direct sums `A` and `B` of finitely many simple objects, if there is a nonzero
morphism `A ⟶ B` then there is a nonzero morphism `B ⟶ A`. -/
theorem IsSemisimpleObject.exists_ne_zero_symm {A B : C}
    (hA : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (A ≅ b.pt))
    (hB : ∃ (n : ℕ) (S : Fin n → C) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (B ≅ b.pt))
    {f : A ⟶ B} (hf : f ≠ 0) : ∃ g : B ⟶ A, g ≠ 0 := by
  obtain ⟨n, S, bA, hS, ⟨hbA⟩, ⟨eA⟩⟩ := hA
  obtain ⟨m, T, bB, hT, ⟨hbB⟩, ⟨eB⟩⟩ := hB
  let h : bA.pt ⟶ bB.pt := eA.inv ≫ f ≫ eB.hom
  have hh : ∃ i j, bA.ι i ≫ h ≫ bB.π j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hf
    have h0 : h = 0 := by
      have e1 : h = (𝟙 bA.pt ≫ h) ≫ 𝟙 bB.pt := by simp
      rw [e1, ← IsBilimit.total hbA, ← IsBilimit.total hbB]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      rw [← Category.assoc (bA.ι i), ← Category.assoc (bA.ι i ≫ h), Category.assoc (bA.ι i),
        hcon i j, zero_comp, comp_zero]
    have h1 : f = eA.hom ≫ h ≫ eB.inv := by simp [h]
    rw [h1, h0, zero_comp, comp_zero]
  obtain ⟨i, j, hij⟩ := hh
  have := hS i
  have := hT j
  have hiso : IsIso (bA.ι i ≫ h ≫ bB.π j) := isIso_of_hom_simple hij
  refine ⟨eB.hom ≫ bB.π j ≫ inv (bA.ι i ≫ h ≫ bB.π j) ≫ bA.ι i ≫ eA.inv, fun hg => ?_⟩
  have h2 : bB.ι j ≫ eB.inv ≫ (eB.hom ≫ bB.π j ≫ inv (bA.ι i ≫ h ≫ bB.π j) ≫ bA.ι i ≫
      eA.inv) ≫ eA.hom ≫ bA.π i = inv (bA.ι i ≫ h ≫ bB.π j) := by
    simp
  rw [hg] at h2
  simp only [zero_comp, comp_zero] at h2
  apply id_nonzero (S i)
  rw [← IsIso.hom_inv_id (bA.ι i ≫ h ≫ bB.π j), ← h2, comp_zero]

section Multiplicity

variable {k : Type*} [Field k] [Linear k C]

/-- The dimension of the space of morphisms between two simple objects, the first with scalar
endomorphisms only: `1` if they are isomorphic and `0` otherwise. -/
theorem finrank_hom_simple_of_finrank_end (W T : C) [Simple W] [Simple T]
    (h : Module.finrank k (W ⟶ W) = 1) [Decidable (Nonempty (W ≅ T))] :
    Module.finrank k (W ⟶ T) = if Nonempty (W ≅ T) then 1 else 0 := by
  split_ifs with hi
  · obtain ⟨e⟩ := hi
    rw [← h]
    exact (Linear.homCongr k (Iso.refl W) e.symm).finrank_eq
  · have : Subsingleton (W ⟶ T) := ⟨fun f g => by
      have hz : ∀ f : W ⟶ T, f = 0 := fun f => by
        by_contra hf
        have := isIso_of_hom_simple hf
        exact hi ⟨asIso f⟩
      rw [hz f, hz g]⟩
    exact Module.finrank_zero_of_subsingleton

open scoped Classical in
/-- The dimension of the space of morphisms from a simple object `W` with scalar endomorphisms
only to a finite direct sum of simple objects is the number of summands isomorphic to `W`. -/
theorem finrank_hom_biproduct_of_finrank_end {ι : Type} [Fintype ι] (S : ι → C)
    [HasBiproduct S] [∀ i, Simple (S i)] (W : C) [Simple W]
    (h : Module.finrank k (W ⟶ W) = 1) :
    Module.finrank k (W ⟶ ⨁ S) = (Finset.univ.filter fun i => Nonempty (W ≅ S i)).card := by
  have hfin : ∀ i, Module.Finite k (W ⟶ S i) := fun i => by
    by_cases hi : Nonempty (W ≅ S i)
    · refine Module.finite_of_finrank_pos ?_
      rw [finrank_hom_simple_of_finrank_end W (S i) h, if_pos hi]
      exact Nat.one_pos
    · have : Subsingleton (W ⟶ S i) := ⟨fun f g => by
        have hz : ∀ f : W ⟶ S i, f = 0 := fun f => by
          by_contra hf
          have := isIso_of_hom_simple hf
          exact hi ⟨asIso f⟩
        rw [hz f, hz g]⟩
      infer_instance
  rw [(Semisimple.homBiproductEquiv (k := k) S W).finrank_eq, Module.finrank_pi_fintype,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => finrank_hom_simple_of_finrank_end W (S i) h

end Multiplicity

end TensorCat
