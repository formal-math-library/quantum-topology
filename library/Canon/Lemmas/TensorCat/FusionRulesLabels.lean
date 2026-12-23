/-
The labels that occur in an object of a fusion category realising fusion rules.
-/
import Canon.BraidRep.Basic
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Labels occurring in an object

Let a fusion category over an algebraically closed field realise the fusion rules `N` through
the labelling `L` (`TensorCat.RealisesFusionRules k N L`). Every object is a finite direct sum of
labelled objects, and the label `l` occurs in `A` when there is a nonzero morphism `L l ⟶ A`.

* `TensorCat.RealisesFusionRules.exists_decomposition`: every object `A` has inclusions
  `inc a : L (c a) ⟶ A` and projections `prj a : A ⟶ L (c a)` of finitely many labelled objects
  with `inc a ≫ prj a = 𝟙` and `∑ a, prj a ≫ inc a = 𝟙 A`.
* `TensorCat.RealisesFusionRules.hom_tensor_eq_zero`: the label `l` does not occur in
  `L i ⊗ A` if no label `a` with `N i a l ≠ 0` occurs in `A`.
* `TensorCat.RealisesFusionRules.hom_tensorPow_eq_zero`: the labels occurring in the tensor powers
  of `L i` lie in every set of labels that contains `0` and is closed under fusion with `i`.
-/

namespace TensorCat

namespace RealisesFusionRules

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {ι : Type t} [Zero ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

omit [IsAlgClosed k] in
/-- Every object of a fusion category that realises fusion rules is a finite direct sum of
labelled objects: there are finitely many inclusions `inc a : L (c a) ⟶ A` and projections
`prj a : A ⟶ L (c a)` with `inc a ≫ prj a = 𝟙` whose idempotents `prj a ≫ inc a` add up to the
identity of `A`. -/
theorem exists_decomposition (h : RealisesFusionRules k N L) (A : C) :
    ∃ (n : ℕ) (c : Fin n → ι) (inc : ∀ a, L (c a) ⟶ A) (prj : ∀ a, A ⟶ L (c a)),
      (∀ a, inc a ≫ prj a = 𝟙 (L (c a))) ∧ ∑ a, prj a ≫ inc a = 𝟙 A := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k A
  have hex : ∀ a, ∃ l, Nonempty (S a ≅ L l) := fun a => h.exists_iso (S a) (hX := hS a)
  choose c hc using hex
  let f : ∀ a, S a ≅ L (c a) := fun a => (hc a).some
  refine ⟨n, c, fun a => (f a).inv ≫ b.ι a ≫ e.inv, fun a => e.hom ≫ b.π a ≫ (f a).hom,
    fun a => ?_, ?_⟩
  · simp
  · have h1 : ∀ a, (e.hom ≫ b.π a ≫ (f a).hom) ≫ (f a).inv ≫ b.ι a ≫ e.inv =
        e.hom ≫ (b.π a ≫ b.ι a) ≫ e.inv := fun a => by simp
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb]
    simp

omit [IsAlgClosed k] in
/-- In a fusion category that realises the fusion rules `N`, the label `l` does not occur in
the product `L i ⊗ A` when no label `a` with `N i a l ≠ 0` occurs in `A`: every morphism
`L l ⟶ L i ⊗ A` is then zero. -/
theorem hom_tensor_eq_zero (h : RealisesFusionRules k N L) (i l : ι) (A : C)
    (hA : ∀ a, N i a l ≠ 0 → ∀ f : L a ⟶ A, f = 0) (f : L l ⟶ L i ⊗ A) : f = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, c, inc, prj, hip, hsum⟩ := h.exists_decomposition A
  have h1 : f = ∑ a, (f ≫ L i ◁ prj a) ≫ L i ◁ inc a := by
    have h2 : ∀ a, (f ≫ L i ◁ prj a) ≫ L i ◁ inc a = f ≫ L i ◁ (prj a ≫ inc a) := fun a => by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
    rw [Finset.sum_congr rfl fun a _ => h2 a, ← Preadditive.comp_sum, ← whiskerLeft_sum, hsum,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [h1]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h3 : N i (c a) l = 0 := by
    by_contra hne
    have h4 := hA (c a) hne (inc a)
    have h5 := hip a
    rw [h4, zero_comp] at h5
    have := h.simple (c a)
    exact id_nonzero (L (c a)) h5.symm
  have h6 : finrank k (L l ⟶ L i ⊗ L (c a)) = 0 := by
    have h7 := h.fusionCoeff_eq i (c a) l
    rw [h3] at h7
    exact h7
  have h8 : f ≫ L i ◁ prj a = 0 :=
    (finrank_zero_iff (R := k)).1 h6 |>.elim _ _
  rw [h8, zero_comp]

/-- In a fusion category that realises the fusion rules `N`, let `S` be a set of labels that
contains `0` and is closed under fusion with the label `i`: whenever `a ∈ S` and `N i a l ≠ 0`,
also `l ∈ S`. Then only labels of `S` occur in the tensor powers of `L i`: every morphism from
`L l` with `l ∉ S` to a tensor power of `L i` is zero. -/
theorem hom_tensorPow_eq_zero (h : RealisesFusionRules k N L) (i : ι) (S : Set ι)
    (h0 : (0 : ι) ∈ S) (hS : ∀ a ∈ S, ∀ l, N i a l ≠ 0 → l ∈ S) (n : ℕ) (l : ι) (hl : l ∉ S)
    (f : L l ⟶ BraidRep.tensorPow (L i) n) : f = 0 := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  induction n generalizing l with
  | zero =>
    obtain ⟨e⟩ := h.unit_iso
    have h1 : finrank k (L l ⟶ L 0) = 0 := by
      rw [h.finrank_hom, if_neg fun h2 : l = 0 => hl (h2 ▸ h0)]
    have key : ∀ g : L l ⟶ 𝟙_ C, g = 0 := fun g => by
      have h3 : g ≫ e.inv = 0 := (finrank_zero_iff (R := k)).1 h1 |>.elim _ _
      have h4 : g = (g ≫ e.inv) ≫ e.hom := by
        rw [Category.assoc, e.inv_hom_id]
        exact (Category.comp_id g).symm
      rw [h4, h3, zero_comp]
    exact key f
  | succ n ih =>
    exact h.hom_tensor_eq_zero i l (BraidRep.tensorPow (L i) n)
      (fun a ha g => ih a (fun haS => hl (hS a haS l ha)) g) f

end RealisesFusionRules

end TensorCat
