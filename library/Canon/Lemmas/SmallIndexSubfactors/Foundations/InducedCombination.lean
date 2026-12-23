import Canon.Lemmas.Semisimple.SchurClass
import Mathlib.Analysis.Complex.Basic

/-!
# Orthonormal objects from the tables of the objects they combine

In a Schur class with a functor `S` that preserves it and its binary direct sums, let the objects
`W i` be integral combinations of objects `J a`, as seen by every additive count. Tables for the
morphisms between the `J a`, from `S (J a)` to `J a'` and between the `S (J a)` then decide
whether the `W i` are orthonormal, count the morphisms `S (W i) ⟶ W j` and show that the `S (W i)`
are sums of the `W j`.

## Main statement

* `SmallIndexSubfactors.orth_gram_closed_of_combination`
-/

open CategoryTheory Limits Module
open CategoryTheory.ObjectProperty.IsSchurClass (finrank_hom_congr)

universe v u

namespace SmallIndexSubfactors

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [HasBinaryBiproducts D]
  {L : ObjectProperty D}

/-- **A family from its combinations.** If the tables `A`, `B`, `C` of the objects `J a` give the
combinations with coefficients `coef` orthonormality, the numbers `Γ` and the squares of the
rows of `Γ`, then these are the numbers of the objects `W i`, and an object with one-dimensional
endomorphisms that receives a morphism from some `S (W i)` is one of them. -/
theorem orth_gram_closed_of_combination (hs : L.IsSchurClass ℂ) (S : D ⥤ D)
    (hS : ∀ {X : D}, L X → L (S.obj X))
    (hSb : ∀ X Y : D, Nonempty (S.obj (X ⊞ Y) ≅ S.obj X ⊞ S.obj Y))
    {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι] {J : κ → D} {W : ι → D}
    (hJ : ∀ a, L (J a)) (hW : ∀ i, L (W i)) (coef : ι → κ → ℤ)
    (hlin : ∀ φ : D → ℕ, (∀ {P Q B : D}, L P → L Q → (B ≅ P ⊞ Q) → φ B = φ P + φ Q) →
      ∀ i, (φ (W i) : ℤ) = ∑ a, coef i a * (φ (J a) : ℤ))
    {A B C : κ → κ → ℕ} {Γ : ι → ι → ℕ}
    (hA : ∀ a a', finrank ℂ (J a ⟶ J a') = A a a')
    (hB : ∀ a a', finrank ℂ (S.obj (J a) ⟶ J a') = B a a')
    (hC : ∀ a a', finrank ℂ (S.obj (J a) ⟶ S.obj (J a')) = C a a')
    (sA : ∀ i j, ∑ a, ∑ a', coef i a * coef j a' * (A a a' : ℤ) = if i = j then 1 else 0)
    (sB : ∀ i j, ∑ a, ∑ a', coef i a * coef j a' * (B a a' : ℤ) = (Γ i j : ℤ))
    (sC : ∀ i, ∑ a, ∑ a', coef i a * coef i a' * (C a a' : ℤ) = ((∑ j, Γ i j ^ 2 : ℕ) : ℤ)) :
    (∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0) ∧
      (∀ i j, finrank ℂ (S.obj (W i) ⟶ W j) = Γ i j) ∧
      ∀ i X, L X → finrank ℂ (X ⟶ X) = 1 → finrank ℂ (S.obj (W i) ⟶ X) ≠ 0 →
        ∃ j, Nonempty (X ≅ W j) := by
  have c1 : ∀ i X, L X → (finrank ℂ (W i ⟶ X) : ℤ) =
      ∑ a, coef i a * (finrank ℂ (J a ⟶ X) : ℤ) := fun i X hX =>
    hlin (fun Y => finrank ℂ (Y ⟶ X)) (fun hP hQ e => by
      rw [finrank_hom_congr (k := ℂ) e (Iso.refl X), hs.finrank_biprod_hom hP hQ hX]) i
  have c2 : ∀ i X, L X → (finrank ℂ (X ⟶ W i) : ℤ) =
      ∑ a, coef i a * (finrank ℂ (X ⟶ J a) : ℤ) := fun i X hX =>
    hlin (fun Y => finrank ℂ (X ⟶ Y)) (fun hP hQ e => by
      rw [finrank_hom_congr (k := ℂ) (Iso.refl X) e, hs.finrank_hom_biprod hP hQ hX]) i
  have c3 : ∀ i X, L X → (finrank ℂ (S.obj (W i) ⟶ X) : ℤ) =
      ∑ a, coef i a * (finrank ℂ (S.obj (J a) ⟶ X) : ℤ) := fun i X hX =>
    hlin (fun Y => finrank ℂ (S.obj Y ⟶ X)) (fun {P Q _} hP hQ e => by
      obtain ⟨e'⟩ := hSb P Q
      rw [finrank_hom_congr (k := ℂ) (S.mapIso e ≪≫ e') (Iso.refl X),
        hs.finrank_biprod_hom (hS hP) (hS hQ) hX]) i
  have c4 : ∀ i X, L X → (finrank ℂ (X ⟶ S.obj (W i)) : ℤ) =
      ∑ a, coef i a * (finrank ℂ (X ⟶ S.obj (J a)) : ℤ) := fun i X hX =>
    hlin (fun Y => finrank ℂ (X ⟶ S.obj Y)) (fun {P Q _} hP hQ e => by
      obtain ⟨e'⟩ := hSb P Q
      rw [finrank_hom_congr (k := ℂ) (Iso.refl X) (S.mapIso e ≪≫ e'),
        hs.finrank_hom_biprod (hS hP) (hS hQ) hX]) i
  have t1 : ∀ i j, finrank ℂ (W i ⟶ W j) = if i = j then 1 else 0 := by
    intro i j
    have h : (finrank ℂ (W i ⟶ W j) : ℤ) = if i = j then 1 else 0 := by
      rw [c1 i _ (hW j), ← sA i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hJ a), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [hA a a']; ring
    exact_mod_cast h
  have t2 : ∀ i j, finrank ℂ (S.obj (W i) ⟶ W j) = Γ i j := by
    intro i j
    have h : (finrank ℂ (S.obj (W i) ⟶ W j) : ℤ) = (Γ i j : ℤ) := by
      rw [c3 i _ (hW j), ← sB i j]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c2 j _ (hS (hJ a)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [hB a a']; ring
    exact_mod_cast h
  have t3 : ∀ i, finrank ℂ (S.obj (W i) ⟶ S.obj (W i)) = ∑ j, Γ i j ^ 2 := by
    intro i
    have h : (finrank ℂ (S.obj (W i) ⟶ S.obj (W i)) : ℤ) = ((∑ j, Γ i j ^ 2 : ℕ) : ℤ) := by
      rw [c3 i _ (hS (hW i)), ← sC i]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [c4 i _ (hS (hJ a)), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [hC a a']; ring
    exact_mod_cast h
  refine ⟨t1, t2, fun i X hX hX1 hne =>
    hs.exists_iso_of_finrank_end_eq hW t1 (hS (hW i)) ?_ hX hX1 hne⟩
  rw [t3 i]
  exact Finset.sum_congr rfl fun j _ => by rw [hs.finrank_comm (hW j) (hS (hW i)), t2 i j]

end SmallIndexSubfactors
