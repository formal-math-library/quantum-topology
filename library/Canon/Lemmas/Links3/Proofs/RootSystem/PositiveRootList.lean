import Canon.Lemmas.LieAlgebra.Classification.ExceptionalF4
import Canon.RootSystem.Basic

/-!
# Lists of positive roots

The proofs about the exceptional Lie algebras write out the positive roots as lists of coefficients.
A list with the properties `CartanMatrix.IsPositiveRootList` consists of the official positive roots
of the Cartan datum.

## Main results

* `Published3.Links.PositiveRootList.positiveRoots_eq`: for any such list.
* `Published3.Links.PositiveRootList.positiveRoots_datumF₄`: the list of type `F₄`.
-/

open CartanMatrix QuantumGroup

namespace Published3.Links.PositiveRootList

variable {n : ℕ} (C : CartanDatum (Fin n))

/-- The simple reflections of the Cartan datum are those of its transposed matrix. -/
theorem isSimpleReflection_iff {β γ : Fin n → ℤ} :
    C.IsSimpleReflection β γ ↔ ∃ j, γ = simpleReflection C.cartan.transpose j β := by
  have h : ∀ j, C.toWeight β j = corootPairing C.cartan.transpose j β := fun j => by
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, corootPairing]
  refine exists_congr fun j => ⟨fun h' => funext fun i => ?_, ?_⟩
  · rw [simpleReflection]
    split_ifs with e
    · rw [e, h'.1, h]
    · exact h'.2 i e
  · rintro rfl
    exact ⟨by rw [simpleReflection, if_pos rfl, h], fun i hi => by rw [simpleReflection, if_neg hi]⟩

/-- A simple reflection is its own inverse. -/
theorem isSimpleReflection_symm {β γ : Fin n → ℤ} (h : C.IsSimpleReflection β γ) :
    C.IsSimpleReflection γ β := by
  obtain ⟨j, rfl⟩ := (isSimpleReflection_iff C).1 h
  refine (isSimpleReflection_iff C).2 ⟨j, ?_⟩
  have h2 : corootPairing C.cartan.transpose j (simpleReflection C.cartan.transpose j β) =
      -corootPairing C.cartan.transpose j β := by
    conv_lhs => rw [corootPairing, simpleReflection_eq]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.transpose_apply, C.cartan_diag]
    rw [corootPairing]
    simp only [Matrix.transpose_apply]
    ring
  rw [simpleReflection_eq _ _ (simpleReflection _ _ _), h2, simpleReflection_eq]
  simp

/-- **A list of positive roots consists of the official positive roots.** -/
theorem positiveRoots_eq {R : List (Fin n → ℤ)} (hR : IsPositiveRootList C.cartan.transpose R) :
    C.positiveRoots = {β | β ∈ R} := by
  ext β
  constructor
  · rintro ⟨⟨α, ⟨i, hi, hi'⟩, hαβ⟩, hβ⟩
    obtain rfl : α = Pi.single i 1 := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [hi, Pi.single_eq_same]
      · rw [hi' j hj, Pi.single_eq_of_ne hj]
    have key : β ∈ R ∨ -β ∈ R := by
      clear hβ
      induction hαβ with
      | refl => exact .inl (hR.single_mem i)
      | tail _ h ih =>
        obtain ⟨j, rfl⟩ := (isSimpleReflection_iff C).1 h
        exact hR.simpleReflection_mem ih j
    refine key.resolve_right fun h => ?_
    obtain rfl : β = 0 := le_antisymm (fun j => by simpa using hR.nonneg _ h j) hβ
    rcases hR.lower _ h with ⟨j, hj⟩ | ⟨j, hj, -⟩
    · simpa using congrFun hj j
    · simp [corootPairing] at hj
  · intro hβ
    refine ⟨?_, fun i => hR.nonneg β hβ i⟩
    induction hm : (∑ i, β i).toNat using Nat.strong_induction_on generalizing β with
    | _ m ih =>
      rcases hR.lower β hβ with ⟨j, rfl⟩ | ⟨j, hj, hj'⟩
      · exact ⟨_, ⟨j, Pi.single_eq_same _ _, fun i hi => Pi.single_eq_of_ne hi _⟩, .refl⟩
      · have h0 : 0 ≤ ∑ i, simpleReflection C.cartan.transpose j β i :=
          Finset.sum_nonneg fun i _ => hR.nonneg _ hj' i
        have h1 := sum_simpleReflection C.cartan.transpose j β
        obtain ⟨α, hα, hα'⟩ := ih _ (by omega) _ hj' rfl
        exact ⟨α, hα, hα'.tail
          (isSimpleReflection_symm C ((isSimpleReflection_iff C).2 ⟨j, rfl⟩))⟩

/-- The Cartan datum of type `F₄`. -/
def datumF₄ : CartanDatum (Fin 4) where
  cartan := F₄.transpose
  d := ![2, 2, 1, 1]
  cartan_diag := by decide
  cartan_nonpos i j h := F₄_off_diag_nonpos j i h.symm
  d_pos := by decide
  symm := by decide

/-- **The list of the positive roots of type `F₄`** consists of the official ones. -/
theorem positiveRoots_datumF₄ : datumF₄.positiveRoots = {β | β ∈ positiveRootsF₄} :=
  positiveRoots_eq datumF₄ isPositiveRootList_F₄

end Published3.Links.PositiveRootList
