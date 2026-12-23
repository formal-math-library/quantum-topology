import Canon.Lemmas.TensorCat.CentralSeries
import Canon.Lemmas.TensorCat.NilpotentSequence

/-!
# Nilpotent tensor categories and chains of graded extensions

A semisimple tensor category over a field is nilpotent exactly when it arises from the vector spaces
by finitely many graded extensions (Etingof–Gelaki–Nikshych–Ostrik, Remark 4.14.16). A fusion
category over an algebraically closed field is nilpotent exactly when it has a central series.

## Main results

* `TensorCat.isNilpotent_iff_exists_sequence`
* `TensorCat.isNilpotent_iff_exists_isCentralSeries`
* `TensorCat.IsNilpotent.fullSubcategory_of_isThickMonoidal`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- **Nilpotent semisimple tensor categories.** A semisimple tensor category is nilpotent exactly
when there is a sequence of categories `E 0`, …, `E n` from one tensor equivalent to the vector
spaces up to one tensor equivalent to the given category, each `E (i + 1)` with a faithful grading
by a group whose component of degree `1` is tensor equivalent to `E i`. -/
theorem isNilpotent_iff_exists_sequence [IsTensor k C] [IsSemisimple C] :
    IsNilpotent k C ↔ ∃ (n : ℕ) (E : ℕ → Type u) (_ : ∀ i, Category.{v} (E i))
      (_ : ∀ i, Preadditive (E i)) (_ : ∀ i, Linear k (E i)) (_ : ∀ i, MonoidalCategory (E i)),
      IsTensorEquivalent k (E 0) (FGModuleCat.{w} k) ∧ IsTensorEquivalent k (E n) C ∧
      ∀ i < n, ∃ (G : Type u) (_ : Group G) (γ : Grading G (E (i + 1))),
        γ.IsFaithful ∧ IsTensorEquivalent k (E i) (γ.component 1).FullSubcategory := by
  refine ⟨fun h => h.exists_sequence, ?_⟩
  rintro ⟨n, E, _, _, _, _, h0, hn, hstep⟩
  have ht (i : ℕ) (hi : i ≤ n) : IsTensor k (E i) := by
    induction hi using Nat.decreasingInduction with
    | of_succ i hi ih =>
      obtain ⟨G, _, γ, -, he⟩ := hstep i hi
      have := FurtherNotions.UpperCentral.isTensor_component_one k γ
      exact he.symm.isTensor
    | self => exact hn.symm.isTensor
  have key (i : ℕ) (hi : i ≤ n) : IsNilpotent k (E i) := by
    induction i with
    | zero => exact .vec h0
    | succ i ih =>
      obtain ⟨G, _, γ, -, he⟩ := hstep i hi
      have := ht (i + 1) hi
      exact .of_grading γ he (ih (by omega))
  exact (key n le_rfl).of_isTensorEquivalent k hn

/-- A fusion category over an algebraically closed field is nilpotent exactly when it has a central
series. -/
theorem isNilpotent_iff_exists_isCentralSeries [IsAlgClosed k] [IsFusion k C] :
    IsNilpotent k C ↔ ∃ (Q : ℕ → ObjectProperty C) (n : ℕ), IsCentralSeries Q n :=
  let _ := IsLocallyFinite.toAbelian k C
  let _ := IsMultitensor.rigidCategory k C
  (isNilpotent_iff_isUpperCentralNilpotent k C).trans
    (isUpperCentralNilpotent_iff_exists_isCentralSeries k)

variable {k C} in
/-- Let `C` be a nilpotent fusion category over an algebraically closed field. Every full
subcategory of `C` that contains the unit object and is closed under tensor products, retracts and
direct sums is nilpotent. -/
theorem IsNilpotent.fullSubcategory_of_isThickMonoidal [IsAlgClosed k] [IsFusion k C]
    (h : IsNilpotent k C) (P : ObjectProperty C) [IsThickMonoidal P] :
    IsNilpotent k P.FullSubcategory :=
  let _ := IsLocallyFinite.toAbelian k C
  let _ := IsMultitensor.rigidCategory k C
  h.fullSubcategory P (IsThickMonoidal.isSerreTensorSubcategory k P)

end TensorCat
