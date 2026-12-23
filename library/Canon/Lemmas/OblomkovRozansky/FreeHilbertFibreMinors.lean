/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeHilbertFibreChart

/-!
# The minors of other tuples over a chart of one rank less

The minor of a tuple of `m + 1` words on an extended triple is linear in the first row and does
not change under translations.  Over a chart of the smaller triple it is thus a linear form in the
homogeneous coordinates, also on the universal first row.

## Main results

* `OblomkovRozansky.exists_det_extend_eq`: the linear form.
* `OblomkovRozansky.exists_det_universalRow_eq`: on the universal first row.
-/

open Matrix MvPolynomial

namespace OblomkovRozansky

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ} {Z : ι → Matrix (Fin m) (Fin m) R}
  {v : Fin m → R} {z : ι → R} {w : Fin m → List ι}

variable (Z v z w) in
/-- The first entry of a word vector, less the combination of those of `w` with the same lower
entries, as a linear function of the first row. -/
noncomputable def reducedHead (l : List ι) : FirstRow R ι m →ₗ[R] R :=
  headVal Z v z l - ∑ i, ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v l) i • headVal Z v z (w i)

theorem coordMap_snd_eq_reducedHead (f : FirstRow R ι m) (p : FreeWord w) :
    (coordMap Z v z w f).2 p = reducedHead Z v z w (p.1.1 :: w p.1.2) f :=
  rfl

theorem inv_wordMatrix_mulVec_wordVec (hw : IsUnit (wordMatrix Z v w).det) (i : Fin m) :
    (wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (w i) = Pi.single i 1 := by
  rw [show wordVec Z v (w i) = wordMatrix Z v w *ᵥ Pi.single i 1 from funext fun r => by simp
    [wordMatrix_apply], mulVec_mulVec, nonsing_inv_mul _ hw, one_mulVec]

theorem wordVec_eq_sum (hw : IsUnit (wordMatrix Z v w).det) (x : Fin m → R) :
    x = ∑ i, ((wordMatrix Z v w)⁻¹ *ᵥ x) i • wordVec Z v (w i) := by
  conv_lhs => rw [← one_mulVec x, ← mul_nonsing_inv _ hw, ← mulVec_mulVec]
  funext r
  simp [mulVec, dotProduct, wordMatrix_apply, mul_comm]

theorem reducedHead_word (hw : IsUnit (wordMatrix Z v w).det) (i : Fin m) :
    reducedHead Z v z w (w i) = 0 := by
  rw [reducedHead, inv_wordMatrix_mulVec_wordVec hw, Finset.sum_eq_single i
    (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem reducedHead_cons (hw : IsUnit (wordMatrix Z v w).det) (a : ι) (l : List ι) :
    reducedHead Z v z w (a :: l) = z a • reducedHead Z v z w l +
      ∑ k, ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v l) k • reducedHead Z v z w (a :: w k) := by
  refine LinearMap.ext fun f => ?_
  set c := (wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v l
  have hl : f.2 a ⬝ᵥ wordVec Z v l = ∑ k, c k * (f.2 a ⬝ᵥ wordVec Z v (w k)) := by
    conv_lhs => rw [wordVec_eq_sum hw (wordVec Z v l), dotProduct_sum]
    simp [c, dotProduct_smul]
  have hs : (wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (a :: l) =
      ∑ k, c k • ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (a :: w k)) := by
    conv_lhs => rw [wordVec, wordVec_eq_sum hw (wordVec Z v l), mulVec_sum, mulVec_sum]
    simp [c, wordVec, mulVec_smul]
  simp only [reducedHead, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, headVal_cons, hl, hs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_sub, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (γ := Fin m)]
  simp only [← mul_assoc, mul_comm (z a)]
  ring

/-- The reduced first entries are combinations of the homogeneous coordinates. -/
theorem reducedHead_mem_span (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (l : List ι) :
    reducedHead Z v z w l ∈ Submodule.span R
      (Set.range fun p : FreeWord w => reducedHead Z v z w (p.1.1 :: w p.1.2)) := by
  induction l with
  | nil =>
    obtain ⟨j, hj⟩ := hsuf.nil
    rw [← hj, reducedHead_word hw]
    exact Submodule.zero_mem _
  | cons a l ih =>
    rw [reducedHead_cons hw]
    refine add_mem (Submodule.smul_mem _ _ ih) (Submodule.sum_mem _ fun k _ => ?_)
    refine Submodule.smul_mem _ _ ?_
    by_cases h : a :: w k ∈ Set.range w
    · obtain ⟨i, hi⟩ := h
      rw [← hi, reducedHead_word hw]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨(a, k), h⟩, rfl⟩

variable (Z v) in
/-- The cofactor of the first row at a column, of the matrix of a tuple of words. -/
def rowCofactor (W : Fin (m + 1) → List ι) (j : Fin (m + 1)) : R :=
  (-1) ^ (j : ℕ) * (wordMatrix Z v (W ∘ j.succAbove)).det

/-- The minor is linear in the first row. -/
theorem det_extend_eq_sum (f : FirstRow R ι m) (W : Fin (m + 1) → List ι) :
    (wordMatrix (extendFamily Z z f) (extendVec v f) W).det =
      ∑ j, rowCofactor Z v W j * headVal Z v z (W j) f := by
  rw [det_succ_row_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (wordMatrix (extendFamily Z z f) (extendVec v f) W).submatrix Fin.succ j.succAbove =
      wordMatrix Z v (W ∘ j.succAbove) := by
    ext r i
    simp [wordMatrix_apply, wordVec_extend]
  rw [e, wordMatrix_apply, wordVec_extend, Fin.cons_zero, rowCofactor]
  ring

theorem sum_rowCofactor_smul_wordVec (W : Fin (m + 1) → List ι) :
    ∑ j, rowCofactor Z v W j • wordVec Z v (W j) = 0 := by
  funext r
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of (Fin.cons (fun j => wordVec Z v (W j) r) fun i j => wordVec Z v (W j) i)
  have h : M.det = 0 := det_zero_of_row_eq (Fin.succ_ne_zero r).symm (by funext j; simp [M])
  rw [det_succ_row_zero] at h
  rw [Finset.sum_apply, Pi.zero_apply, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : M.submatrix Fin.succ j.succAbove = wordMatrix Z v (W ∘ j.succAbove) := by
    ext i k
    simp [M, wordMatrix_apply]
  rw [e, Pi.smul_apply, smul_eq_mul, rowCofactor, show M 0 j = wordVec Z v (W j) r from rfl]
  ring

/-- **The minor of any tuple is a linear form in the homogeneous coordinates of a chart.** -/
theorem exists_det_extend_eq (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (W : Fin (m + 1) → List ι) [Fintype (FreeWord w)] :
    ∃ c : FreeWord w → R, ∀ f : FirstRow R ι m,
      (wordMatrix (extendFamily Z z f) (extendVec v f) W).det =
        ∑ p, c p * (coordMap Z v z w f).2 p := by
  have hmem : ∑ j, rowCofactor Z v W j • reducedHead Z v z w (W j) ∈ Submodule.span R
      (Set.range fun p : FreeWord w => reducedHead Z v z w (p.1.1 :: w p.1.2)) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (reducedHead_mem_span hw hsuf _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hmem
  refine ⟨c, fun f => ?_⟩
  have e := LinearMap.congr_fun hc f
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    ← coordMap_snd_eq_reducedHead] at e
  rw [e, det_extend_eq_sum]
  have h0 : ∑ j, rowCofactor Z v W j •
      ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (W j)) = 0 := by
    rw [show (fun j => rowCofactor Z v W j • ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (W j))) =
      fun j => (wordMatrix Z v w)⁻¹ *ᵥ (rowCofactor Z v W j • wordVec Z v (W j)) from
      funext fun j => (mulVec_smul _ _ _).symm, ← mulVec_sum, sum_rowCofactor_smul_wordVec,
      mulVec_zero]
  simp only [reducedHead, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [eq_comm, sub_eq_self, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [show ∑ j, rowCofactor Z v W j * ((wordMatrix Z v w)⁻¹ *ᵥ wordVec Z v (W j)) i = 0 by
    simpa using congrFun h0 i, zero_mul]

variable [Fintype ι] [DecidableEq ι] [DecidablePred (· ∈ Set.range w)]

/-- The first entry of a word vector on the universal first row. -/
theorem headVal_universalRow (l : List ι) :
    headVal (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ v) (C ∘ z) l
        (universalRow R ι m) =
      ∑ o, C (headVal Z v z l (rowEquiv (Pi.single o 1))) * X o := by
  rw [universalRow_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [map_smul, headVal_map, smul_eq_mul, mul_comm]

/-- **On the universal first row the minor of any tuple is a linear form in the homogeneous
coordinates.** -/
theorem exists_det_universalRow_eq (hw : IsUnit (wordMatrix Z v w).det) (hsuf : IsSuffixClosed w)
    (W : Fin (m + 1) → List ι) :
    ∃ c : FreeWord w → R,
      (wordMatrix
          (extendFamily (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ z)
            (universalRow R ι m))
          (extendVec (C ∘ v) (universalRow R ι m)) W).det =
        chartEquiv z hw hsuf (C (∑ p, C (c p) * X p)) := by
  obtain ⟨c, hc⟩ := exists_det_extend_eq (z := z) hw hsuf W
  refine ⟨c, ?_⟩
  have hcof : ∀ j, rowCofactor (fun a => (Z a).map (C (σ := Option (ι × Fin m)))) (C ∘ v) W j =
      C (rowCofactor Z v W j) := fun j => by
    rw [rowCofactor, rowCofactor, wordMatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  have hX : ∀ p, chartEquiv z hw hsuf (C (X p)) =
      ∑ o, C ((coordMap Z v z w (rowEquiv (Pi.single o 1))).2 p) *
        (X o : MvPolynomial (Option (ι × Fin m)) R) := fun p => by
    rw [chartEquiv, AlgEquiv.trans_apply,
      show (sumAlgEquiv R (Fin m) (FreeWord w)).symm (C (X p)) = X (Sum.inr p) by simp,
      fibreAlgEquiv_apply, linearSubst_X]
    simp [fibreEquiv_apply]
  have hC : ∀ r, chartEquiv z hw hsuf (C (C r)) = (C r : MvPolynomial (Option (ι × Fin m)) R) :=
    fun r => (chartEquiv z hw hsuf).commutes r
  simp only [det_extend_eq_sum, hcof, headVal_universalRow, map_sum, map_mul, hC, hX,
    Finset.mul_sum]
  simp only [← mul_assoc, ← C_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_sum, ← det_extend_eq_sum, hc]

end OblomkovRozansky
