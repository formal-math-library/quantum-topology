import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.ObjectProperty.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counting morphisms in a class of semisimple objects

In a linear category with binary direct sums, a *Schur class* is a class of objects in which the
dimensions of the spaces of morphisms behave as they do between finite direct sums of simple
objects with scalar endomorphisms: they are finite, symmetric, and an object with one-dimensional
endomorphisms splits off from every member that it maps to. The dimensions alone then give
Schur's lemma and Parseval's identity for a family of pairwise non-isomorphic members with
one-dimensional endomorphisms, and a calculus of multiplicities.

## Main results

* `CategoryTheory.ObjectProperty.IsSchurClass.nonempty_iso_of_finrank_ne_zero`: Schur's lemma.
* `CategoryTheory.ObjectProperty.IsSchurClass.exists_remainder`: a member is, as seen by the
  dimensions of morphisms, the sum of the members of the family with their multiplicities and of
  a remainder that receives no morphism from the family.
* `CategoryTheory.ObjectProperty.IsSchurClass.finrank_hom_eq_sum_of_finrank_end_eq`: Parseval's
  identity.
* `CategoryTheory.ObjectProperty.HasMultiplicity`: multiplicities with respect to a family.
-/

open CategoryTheory Limits Module

universe v u

namespace CategoryTheory

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasBinaryBiproducts C]

/-- A class `K` of objects of a `k`-linear category with binary direct sums is a *Schur class*
when it is closed under isomorphisms and binary direct sums, the spaces of morphisms between its
members are finite dimensional, of the same dimension in both directions, and a member `T` with
one-dimensional endomorphisms is a direct summand, with complement in `K`, of every member `Z`
that receives a non-zero morphism from it. These are the properties of the finite direct sums
of simple objects with scalar endomorphisms that counting arguments use. -/
structure ObjectProperty.IsSchurClass (K : ObjectProperty C) : Prop where
  /-- The class is closed under isomorphisms. -/
  prop_of_iso : ∀ {A B : C}, (A ≅ B) → K A → K B
  /-- The class is closed under binary direct sums. -/
  prop_biprod : ∀ {A B : C}, K A → K B → K (A ⊞ B)
  /-- Spaces of morphisms are finite dimensional. -/
  finite : ∀ {A B : C}, K A → K B → Module.Finite k (A ⟶ B)
  /-- Morphisms in the two directions have the same dimension. -/
  finrank_comm : ∀ {A B : C}, K A → K B → finrank k (A ⟶ B) = finrank k (B ⟶ A)
  /-- An object with one-dimensional endomorphisms splits off. -/
  exists_iso_biprod : ∀ {T Z : C}, K T → K Z → finrank k (T ⟶ T) = 1 → finrank k (T ⟶ Z) ≠ 0 →
    ∃ Z' : C, K Z' ∧ Nonempty (Z ≅ T ⊞ Z')

/-- Morphisms out of a binary direct sum are the pairs of morphisms out of the summands. -/
noncomputable def homBiprodLeftEquiv (A B W : C) : (A ⊞ B ⟶ W) ≃ₗ[k] (A ⟶ W) × (B ⟶ W) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  map_add' f g := by
    simp only [Preadditive.comp_add, Prod.mk_add_mk]
  map_smul' c f := by
    simp only [Linear.comp_smul, RingHom.id_apply, Prod.smul_mk]
  invFun p := biprod.desc p.1 p.2
  left_inv f := by
    apply biprod.hom_ext' <;> simp
  right_inv p := by
    simp

/-- Morphisms into a binary direct sum are the pairs of morphisms into the summands. -/
noncomputable def homBiprodRightEquiv (W A B : C) : (W ⟶ A ⊞ B) ≃ₗ[k] (W ⟶ A) × (W ⟶ B) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  map_add' f g := by
    simp only [Preadditive.add_comp, Prod.mk_add_mk]
  map_smul' c f := by
    simp only [Linear.smul_comp, RingHom.id_apply, Prod.smul_mk]
  invFun p := biprod.lift p.1 p.2
  left_inv f := by
    apply biprod.hom_ext <;> simp
  right_inv p := by
    simp

namespace ObjectProperty.IsSchurClass

variable {k} {K : ObjectProperty C} (hK : K.IsSchurClass k)

include hK

/-- Morphisms out of a direct sum. -/
theorem finrank_biprod_hom {A B W : C} (hA : K A) (hB : K B) (hW : K W) :
    finrank k (A ⊞ B ⟶ W) = finrank k (A ⟶ W) + finrank k (B ⟶ W) := by
  have := hK.finite hA hW
  have := hK.finite hB hW
  rw [(homBiprodLeftEquiv k A B W).finrank_eq, Module.finrank_prod]

/-- Morphisms into a direct sum. -/
theorem finrank_hom_biprod {A B W : C} (hA : K A) (hB : K B) (hW : K W) :
    finrank k (W ⟶ A ⊞ B) = finrank k (W ⟶ A) + finrank k (W ⟶ B) := by
  have := hK.finite hW hA
  have := hK.finite hW hB
  rw [(homBiprodRightEquiv k W A B).finrank_eq, Module.finrank_prod]

omit hK [HasBinaryBiproducts C] in
/-- Isomorphic objects have spaces of morphisms of the same dimension. -/
theorem finrank_hom_congr {A A' B B' : C} (e : A ≅ A') (e' : B ≅ B') :
    finrank k (A ⟶ B) = finrank k (A' ⟶ B') :=
  (Linear.homCongr k e e').finrank_eq

/-- A member without non-zero endomorphisms is a zero object. -/
theorem isZero_of_finrank_end_eq_zero {Z : C} (hZ : K Z) (h : finrank k (Z ⟶ Z) = 0) :
    IsZero Z := by
  have := hK.finite hZ hZ
  have : Subsingleton (Z ⟶ Z) := Module.finrank_zero_iff.1 h
  exact (IsZero.iff_id_eq_zero Z).2 (Subsingleton.elim _ _)

/-- **Schur's lemma by counting.** Two members with one-dimensional endomorphisms and a
non-zero space of morphisms between them are isomorphic. -/
theorem nonempty_iso_of_finrank_ne_zero {T T' : C} (hT : K T) (hT' : K T')
    (h1 : finrank k (T ⟶ T) = 1) (h1' : finrank k (T' ⟶ T') = 1)
    (h : finrank k (T ⟶ T') ≠ 0) : Nonempty (T ≅ T') := by
  obtain ⟨Z', hZ', ⟨e⟩⟩ := hK.exists_iso_biprod hT hT' h1 h
  have h2 : finrank k (T' ⟶ T') =
      finrank k (T ⟶ T) + finrank k (T ⟶ Z') + (finrank k (Z' ⟶ T) + finrank k (Z' ⟶ Z')) := by
    rw [finrank_hom_congr e e, hK.finrank_biprod_hom hT hZ' (hK.prop_biprod hT hZ'),
      hK.finrank_hom_biprod hT hZ' hT, hK.finrank_hom_biprod hT hZ' hZ']
  have h3 : IsZero Z' := hK.isZero_of_finrank_end_eq_zero hZ' (by omega)
  exact ⟨(isoBiprodZero h3).trans e.symm⟩

/-- A member `Z` is, as seen by the dimensions of the spaces of morphisms, the direct sum of the
members `T a` of an orthonormal family, with the multiplicities `dim Hom (T a, Z)`, and of a
remainder `Z₀` that receives no non-zero morphism from the family. -/
theorem exists_remainder {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → C}
    (hT : ∀ a, K (T a)) (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0)
    {Z : C} (hZ : K Z) :
    ∃ Z₀ : C, K Z₀ ∧ (∀ a, finrank k (T a ⟶ Z₀) = 0) ∧
      ∀ W : C, K W → finrank k (Z ⟶ W) =
        ∑ a, finrank k (T a ⟶ Z) * finrank k (T a ⟶ W) + finrank k (Z₀ ⟶ W) := by
  obtain ⟨N, hN⟩ : ∃ N, ∑ a, finrank k (T a ⟶ Z) = N := ⟨_, rfl⟩
  induction N generalizing Z with
  | zero =>
    have h0 : ∀ a, finrank k (T a ⟶ Z) = 0 := fun a =>
      (Finset.sum_eq_zero_iff.1 hN) a (Finset.mem_univ a)
    refine ⟨Z, hZ, h0, fun W _ => ?_⟩
    simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]
  | succ N ih =>
    obtain ⟨a, ha⟩ : ∃ a, finrank k (T a ⟶ Z) ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      rw [Finset.sum_eq_zero fun a _ => hcon a] at hN
      exact absurd hN (Nat.succ_ne_zero N).symm
    obtain ⟨Z', hZ', ⟨e⟩⟩ :=
      hK.exists_iso_biprod (hT a) hZ (by rw [horth, if_pos rfl]) ha
    have hm : ∀ b, finrank k (T b ⟶ Z) = (if b = a then 1 else 0) + finrank k (T b ⟶ Z') := by
      intro b
      rw [finrank_hom_congr (Iso.refl (T b)) e, hK.finrank_hom_biprod (hT a) hZ' (hT b), horth]
    have hN' : ∑ b, finrank k (T b ⟶ Z') = N := by
      have h1 : ∑ b, finrank k (T b ⟶ Z) = 1 + ∑ b, finrank k (T b ⟶ Z') := by
        rw [Finset.sum_congr rfl fun b _ => hm b, Finset.sum_add_distrib,
          Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
      omega
    obtain ⟨Z₀, hZ₀, h0, hform⟩ := ih hZ' hN'
    refine ⟨Z₀, hZ₀, h0, fun W hW => ?_⟩
    have hsum : ∑ b, finrank k (T b ⟶ Z) * finrank k (T b ⟶ W) =
        finrank k (T a ⟶ W) + ∑ b, finrank k (T b ⟶ Z') * finrank k (T b ⟶ W) := by
      have hb : ∀ b, finrank k (T b ⟶ Z) * finrank k (T b ⟶ W) =
          (if b = a then finrank k (T b ⟶ W) else 0) +
            finrank k (T b ⟶ Z') * finrank k (T b ⟶ W) := by
        intro b
        rw [hm b, add_mul, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_congr rfl fun b _ => hb b, Finset.sum_add_distrib,
        Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ a)]
    rw [finrank_hom_congr e (Iso.refl W), hK.finrank_biprod_hom (hT a) hZ' hW, hform W hW, hsum,
      add_assoc]

/-- The endomorphisms of a member `Z` are counted by the squares of the multiplicities
`dim Hom (T a, Z)` of an orthonormal family and by the endomorphisms of the remainder. -/
theorem exists_remainder_finrank_end {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → C}
    (hT : ∀ a, K (T a)) (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0)
    {Z : C} (hZ : K Z) :
    ∃ Z₀ : C, K Z₀ ∧
      (∀ W : C, K W → finrank k (Z ⟶ W) =
        ∑ a, finrank k (T a ⟶ Z) * finrank k (T a ⟶ W) + finrank k (Z₀ ⟶ W)) ∧
      finrank k (Z ⟶ Z) = ∑ a, finrank k (T a ⟶ Z) ^ 2 + finrank k (Z₀ ⟶ Z₀) := by
  obtain ⟨Z₀, hZ₀, h0, hform⟩ := hK.exists_remainder hT horth hZ
  refine ⟨Z₀, hZ₀, hform, ?_⟩
  have h1 : finrank k (Z₀ ⟶ Z) = finrank k (Z₀ ⟶ Z₀) := by
    rw [hK.finrank_comm hZ₀ hZ, hform Z₀ hZ₀]
    simp only [h0, mul_zero, Finset.sum_const_zero, zero_add]
  rw [hform Z hZ, h1]
  simp only [sq]

/-- **Parseval's identity.** Let `T` be a family of pairwise non-isomorphic members with
one-dimensional endomorphisms. If `dim End Z` is the sum of the squares of the multiplicities
`dim Hom (T a, Z)`, then `Z` is the direct sum of the `T a` with these multiplicities, in the
sense that the morphisms out of it are counted so. -/
theorem finrank_hom_eq_sum_of_finrank_end_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → C}
    (hT : ∀ a, K (T a)) (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0)
    {Z : C} (hZ : K Z) (h : finrank k (Z ⟶ Z) = ∑ a, finrank k (T a ⟶ Z) ^ 2) {W : C}
    (hW : K W) : finrank k (Z ⟶ W) = ∑ a, finrank k (T a ⟶ Z) * finrank k (T a ⟶ W) := by
  obtain ⟨Z₀, hZ₀, hform, hend⟩ := hK.exists_remainder_finrank_end hT horth hZ
  have h0 : IsZero Z₀ := hK.isZero_of_finrank_end_eq_zero hZ₀ (by omega)
  have : Subsingleton (Z₀ ⟶ W) := ⟨fun f g => h0.eq_of_src f g⟩
  rw [hform W hW, Module.finrank_zero_of_subsingleton, add_zero]

/-- If equality holds in Bessel's inequality for `Z`, every member with one-dimensional
endomorphisms that receives a non-zero morphism from `Z` is isomorphic to some `T a`. -/
theorem exists_iso_of_finrank_end_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → C}
    (hT : ∀ a, K (T a)) (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0)
    {Z : C} (hZ : K Z) (h : finrank k (Z ⟶ Z) = ∑ a, finrank k (T a ⟶ Z) ^ 2) {W : C}
    (hW : K W) (hW1 : finrank k (W ⟶ W) = 1) (hne : finrank k (Z ⟶ W) ≠ 0) :
    ∃ a, Nonempty (W ≅ T a) := by
  rw [hK.finrank_hom_eq_sum_of_finrank_end_eq hT horth hZ h hW] at hne
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨e⟩ := hK.nonempty_iso_of_finrank_ne_zero (hT a) hW (by rw [horth, if_pos rfl]) hW1
    (right_ne_zero_of_mul ha)
  exact ⟨a, ⟨e.symm⟩⟩

end ObjectProperty.IsSchurClass

/-! ### Multiplicities with respect to a family -/

/-- The member `Z` of the class `K` is the direct sum of `n a` copies of `T a`, as seen by the
morphisms out of it: `dim Hom (Z, W) = ∑ a, n a * dim Hom (T a, W)` for every member `W`. -/
def ObjectProperty.HasMultiplicity (K : ObjectProperty C) {ι : Type*} [Fintype ι] (T : ι → C)
    (n : ι → ℕ) (Z : C) : Prop :=
  K Z ∧ ∀ W : C, K W → finrank k (Z ⟶ W) = ∑ a, n a * finrank k (T a ⟶ W)

namespace ObjectProperty.HasMultiplicity

variable {k} {K : ObjectProperty C} (hK : K.IsSchurClass k) {ι : Type*} [Fintype ι]
  [DecidableEq ι] {T : ι → C}

omit [HasBinaryBiproducts C] in
/-- A member of the family has multiplicity one in itself. -/
theorem single (hT : ∀ a, K (T a)) (a : ι) : K.HasMultiplicity k T (Pi.single a 1) (T a) := by
  refine ⟨hT a, fun W _ => ?_⟩
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

include hK

omit [DecidableEq ι] in
/-- Multiplicities add under direct sums. -/
theorem biprod {n n' : ι → ℕ} {Z Z' : C} (h : K.HasMultiplicity k T n Z)
    (h' : K.HasMultiplicity k T n' Z') : K.HasMultiplicity k T (n + n') (Z ⊞ Z') := by
  refine ⟨hK.prop_biprod h.1 h'.1, fun W hW => ?_⟩
  rw [hK.finrank_biprod_hom h.1 h'.1 hW, h.2 W hW, h'.2 W hW, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.add_apply, add_mul]

omit [DecidableEq ι] in
/-- Multiplicities are invariant under isomorphisms. -/
theorem of_iso {n : ι → ℕ} {Z Z' : C} (h : K.HasMultiplicity k T n Z) (e : Z ≅ Z') :
    K.HasMultiplicity k T n Z' :=
  ⟨hK.prop_of_iso e h.1, fun W hW => by
    rw [← IsSchurClass.finrank_hom_congr e (Iso.refl W), h.2 W hW]⟩

/-- The multiplicity is the dimension of the space of morphisms from the member. -/
theorem finrank_hom_left (hT : ∀ a, K (T a))
    (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0) {n : ι → ℕ} {Z : C}
    (h : K.HasMultiplicity k T n Z) (a : ι) : finrank k (T a ⟶ Z) = n a := by
  rw [hK.finrank_comm (hT a) h.1, h.2 (T a) (hT a)]
  simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Morphisms between two objects with multiplicities. -/
theorem finrank_hom (hT : ∀ a, K (T a))
    (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0) {n n' : ι → ℕ} {Z Z' : C}
    (h : K.HasMultiplicity k T n Z) (h' : K.HasMultiplicity k T n' Z') :
    finrank k (Z ⟶ Z') = ∑ a, n a * n' a := by
  rw [h.2 Z' h'.1]
  exact Finset.sum_congr rfl fun a _ => by rw [h'.finrank_hom_left hK hT horth a]

/-- A member with one-dimensional endomorphisms that receives a non-zero morphism from an object
with multiplicities is isomorphic to a member of the family that occurs in it. -/
theorem exists_iso (hT : ∀ a, K (T a))
    (horth : ∀ a b, finrank k (T a ⟶ T b) = if a = b then 1 else 0) {n : ι → ℕ} {Z : C}
    (h : K.HasMultiplicity k T n Z) {W : C} (hW : K W) (hW1 : finrank k (W ⟶ W) = 1)
    (hne : finrank k (Z ⟶ W) ≠ 0) : ∃ a, n a ≠ 0 ∧ Nonempty (W ≅ T a) := by
  rw [h.2 W hW] at hne
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨e⟩ := hK.nonempty_iso_of_finrank_ne_zero (hT a) hW (by rw [horth, if_pos rfl]) hW1
    (right_ne_zero_of_mul ha)
  exact ⟨a, left_ne_zero_of_mul ha, ⟨e.symm⟩⟩

end ObjectProperty.HasMultiplicity

end CategoryTheory
