/-
The signs of splitting the frames of configurations.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.UnitsSplitSign
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamKernels.Fibre

/-!
# The signs of split frames

The sign of the frames of two parts is that of their shuffles, bulk and boundary vertices moving
past one another for free because `n * (n + 1)` is even.  In particular the frame of seam points
in front of the other points is the standard frame.

## Main results

* `QuantisationTheory.BVBFV.splitSign_eq_sortingSign`
* `QuantisationTheory.BVBFV.frameConstant_eq_one`
-/

open Function Module
open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

/-- **The sign of the frames of two parts** is that of the shuffles of their points. -/
theorem splitSign_eq_sortingSign {n K₁ K₂ K m₁ m₂ m : ℕ} (σ : Fin K₁ ⊕ Fin K₂ ≃ Fin K)
    (ρ : Fin m₁ ⊕ Fin m₂ ≃ Fin m) :
    splitSign n σ ρ = signValue
      (sortingSign (((List.finRange K₁).map (σ ∘ Sum.inl) ++
          (List.finRange K₂).map (σ ∘ Sum.inr)).map fun v => ((n : ℤ) + 1, v.1)) *
        sortingSign (((List.finRange m₁).map (ρ ∘ Sum.inl) ++
          (List.finRange m₂).map (ρ ∘ Sum.inr)).map fun b => ((n : ℤ), b.1))) := by
  rw [Union.splitSign_eq_sortingSign]
  refine congrArg signValue ?_
  simp only [keyed, List.map_append, List.map_map, Function.comp_def, pointDimension, pointKey,
    List.append_assoc]
  rw [sortingSign_swap_blocks _ _ _ _ fun x hx y hy => ?_]
  · have he : Even ((n : ℤ) * (n + 1)) := Int.even_mul_succ_self n
    rw [Int.negOnePow_even, one_mul, ← List.append_assoc, sortingSign_append, crossParity_eq_zero,
      Int.negOnePow_zero, mul_one]
    · refine congrArg₂ (· * ·) rfl ?_
      have h := sortingSign_congr_key (fun _ : Fin m => (n : ℤ)) (f := fun b => K + b.1)
        (g := fun b => b.1) ((List.finRange m₁).map (fun b => ρ (Sum.inl b)) ++
          (List.finRange m₂).map fun b => ρ (Sum.inr b)) fun a _ b _ => by simp
      simpa only [keyed, List.map_append, List.map_map, Function.comp_def] using h
    · intro x hx y hy
      simp only [List.mem_append, List.mem_map] at hx hy
      rcases hx with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rcases hy with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
        simp only <;> omega
    · simp only [degreeTotal, List.map_map, Function.comp_def, List.map_const', List.sum_replicate,
        List.length_finRange, nsmul_eq_mul]
      rw [mul_mul_mul_comm]
      exact he.mul_left _
  · simp only [List.mem_map] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    simp only [ne_eq]
    omega

/-- **The frames of configurations and of their two parts agree.** -/
theorem frameConstant_eq_one (n k K m : ℕ) : frameConstant n k K m = 1 := by
  let σ : Fin 0 ⊕ Fin K ≃ Fin K := Equiv.emptySum _ _
  let ρ : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
  have h1 : splitSign n σ ρ = 1 := by
    rw [splitSign_eq_sortingSign, sortingSign_eq_one, sortingSign_eq_one]
    · simp [signValue]
    · simp only [List.pairwise_map, List.pairwise_append, List.mem_map]
      refine ⟨(List.pairwise_le_finRange k).imp fun h => by simpa [ρ] using h,
        (List.pairwise_le_finRange m).imp fun h => by simpa [ρ] using h, ?_⟩
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      simp [ρ]
      omega
    · simpa [σ, List.pairwise_map] using List.pairwise_le_finRange K
  have hv : splitVector n σ ρ ∘ pairedFrame n σ ρ (configurationBasis n 0 k)
      (configurationBasis n K m) = ⇑seamJoin ∘
        pairFrame (seamBasis n k) (configurationBasis n K m) ∘
          Fin.cast (splitDimension n k K m).symm := by
    funext i
    simp only [comp_apply, pairedFrame]
    generalize Fin.cast (splitVector_dimension n σ ρ) i = j
    induction j using Fin.addCases with
    | left a =>
      have hs : seamBasis n k a = (configurationBasis n 0 k a).2 := by
        rw [configurationBasis_apply, seamBasis, Basis.reindex_apply]
        simp only [Equiv.symm_symm, Equiv.trans_apply]
        rcases coordinateIndex n 0 k a with ⟨v, r⟩ | ⟨v, r⟩
        · exact v.elim0
        · simp [blockBasis_apply]
      simp only [pairFrame, Fin.append_left, hs, seamJoin_apply, splitVector_apply]
      refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · obtain ⟨e | w, rfl⟩ := σ.surjective w
        · exact e.elim0
        · simp [σ, splitFamily]
      · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;> simp [ρ, splitFamily]
    | right a =>
      simp only [pairFrame, Fin.append_right, seamJoin_apply, splitVector_apply]
      refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · obtain ⟨e | w, rfl⟩ := σ.surjective w
        · exact e.elim0
        · simp [σ, splitFamily]
      · obtain ⟨w | w, rfl⟩ := ρ.surjective w <;> simp [ρ, splitFamily]
  have h := apply_configurationBasis n k K m (configurationBasis n K (k + m)).det
  rw [Basis.det_self, ← hv, ← splitSign, h1, mul_one] at h
  exact h.symm

end QuantisationTheory.BVBFV
