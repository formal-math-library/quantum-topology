import Canon.Lemmas.MainEquivalence.Regular.Levels
import Canon.MainEquivalence.RegularityTest

/-!
# Rational coordinates of unipotent points

The row of the highest weight vector of a representation that tests regularity determines the
coordinates of a product of positive root points: among the coordinates that are not rational the
one of least height occurs in this row once, and alone.

## Main results

* `HopfAlgebra.WeightRep.mat_x_apply_of_sub_eq`: the first order terms of root points.
* `HopfAlgebra.RegularityTest.mem_range_of_mat_top_mem`: rational coordinates.
-/

noncomputable section

open Matrix

universe u

namespace HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {n : ℕ} [Fintype ι]

namespace WeightRep

variable (V : WeightRep D.torus n) {R : Type u} [CommRing R] [Algebra k R]

omit [Fintype ι] in
/-- Root points are the unit outside the weights that differ by multiples of the root. -/
theorem exists_sub_eq_smul_root [NeZero (2 : k)] {p : ι} {c : R} {r s : Fin n}
    (h : (V.mat (D.x p c) - 1) r s ≠ 0) : ∃ m : ℕ, 0 < m ∧ V.χ r - V.χ s = m • D.P.root p := by
  obtain ⟨P, hP, hχ, h0⟩ := V.exists_mat_x p r s
  by_contra! h1
  have h2 : P = Polynomial.C (P.coeff 0) := Polynomial.ext fun m ↦ by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · rw [Polynomial.coeff_C_of_ne_zero hm.ne']
      exact by_contra fun h3 ↦ h1 m hm (by simpa using hχ m h3)
  refine h ?_
  rw [Matrix.sub_apply, hP, h2, Polynomial.aeval_C, h0, one_apply]
  split_ifs <;> simp

/-- The entries of a root point at weights that differ by the root. -/
theorem mat_x_apply_of_sub_eq [NeZero (2 : k)] (b : D.P.Base) {p : ι} (c : R) {r s : Fin n}
    (h : V.χ r - V.χ s = D.P.root p) :
    V.mat (D.x p c) r s = algebraMap k R (V.rootMat p r s) * c := by
  obtain ⟨P, hP, hχ, h0⟩ := V.exists_mat_x p r s
  have h1 : D.root p (V.c r s) = P :=
    (Polynomial.aeval_X_left_apply _).symm.trans ((hP (Polynomial k) Polynomial.X).trans
      (Polynomial.aeval_X_left_apply P))
  have h2 : P = Polynomial.C (P.coeff 1) * Polynomial.X := Polynomial.ext fun m ↦ by
    by_cases hm : m = 1
    · simp [hm]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_of_ne_one hm, mul_zero]
      by_contra h3
      have h4 := congrArg (D.level b) (h.symm.trans (hχ m h3))
      rw [map_zsmul, D.level_root, smul_eq_mul, right_eq_mul₀
        (mul_ne_zero two_ne_zero (b.height_ne_zero p))] at h4
      omega
  rw [hP, h2, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, rootMat, of_apply, h1]

end WeightRep

variable {b : D.P.Base}

/-- **Rational coordinates**: the row of the highest weight vector determines the coordinates of a
product of positive root points. -/
theorem RegularityTest.mem_range_of_mat_top_mem [NeZero (2 : k)] (T : RegularityTest D b)
    {K L : Type u} [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K →ₐ[k] L) {l : List ι}
    (hl : l.Nodup) (hl' : ∀ i ∈ l, b.IsPos i) {a : ι → L}
    (ha : ∀ q, T.rep.mat (l.map fun i ↦ D.x i (a i)).prod T.top q ∈ j.range) :
    ∀ i ∈ l, a i ∈ j.range := by
  classical
  by_contra! h0
  let V := T.rep
  obtain ⟨i, ⟨hi, hai⟩, hmin⟩ := Set.exists_min_image {i | i ∈ l ∧ a i ∉ j.range} b.height
    (Set.toFinite _) h0
  let N (p : ι) : Matrix (Fin T.n) (Fin T.n) L :=
    if a p ∈ j.range then 0 else V.mat (D.x p (a p)) - 1
  have hN (p : ι) (hp : p ∈ l) : N p ∈ raising L (V.level b) (2 * b.height i) := by
    by_cases h1 : a p ∈ j.range
    · simp only [N, if_pos h1, zero_mem]
    · intro r s hrs
      simp only [N, if_neg h1] at hrs
      obtain ⟨m, hm, hrs⟩ := V.exists_sub_eq_smul_root hrs
      have h2 := hmin p ⟨hp, h1⟩
      have h3 : 0 < b.height p := hl' p hp
      rw [WeightRep.level, WeightRep.level, ← map_sub, hrs, map_nsmul, D.level_root, nsmul_eq_mul]
      have h4 : (1 : ℤ) ≤ m := by exact_mod_cast hm
      nlinarith
  have hpos : 0 < b.height i := hl' i hi
  have key (l' : List ι) (h : ∀ p ∈ l', p ∈ l) : ∃ Q : Matrix (Fin T.n) (Fin T.n) K,
      V.mat (l'.map fun p ↦ D.x p (a p)).prod - Q.map j - (l'.map N).sum ∈
        raising L (V.level b) (2 * b.height i + 1) := by
    induction l' with
    | nil => exact ⟨1, by simp [V.mat_one, Matrix.map_one]⟩
    | cons p l' ih =>
      obtain ⟨Q, hQ⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
      have hx := V.mat_x_sub_one_mem b (hl' p (h p List.mem_cons_self)) (a p)
      set M := V.mat (D.x p (a p))
      set A := V.mat (l'.map fun p ↦ D.x p (a p)).prod
      have hS : (l'.map N).sum ∈ raising L (V.level b) (2 * b.height i) :=
        list_sum_mem fun B hB ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hB
          exact hN q (h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons, List.prod_cons, List.sum_cons, V.mat_mul]
      by_cases h1 : a p ∈ j.range
      · obtain ⟨r, hr⟩ := h1
        have h2 : M = (V.mat (D.x p r)).map j := by
          rw [← V.map_mat, D.map_x]
          exact congrArg (fun c ↦ V.mat (D.x p c)) hr.symm
        refine ⟨V.mat (D.x p r) * Q, ?_⟩
        have h3 : M * A - (V.mat (D.x p r) * Q).map j - (N p + (l'.map N).sum) =
            (M - 1) * (A - Q.map j - (l'.map N).sum) + (A - Q.map j - (l'.map N).sum) +
              (M - 1) * (l'.map N).sum := by
          rw [Matrix.map_mul, ← h2, show N p = 0 from if_pos ⟨r, hr⟩]
          noncomm_ring
        rw [h3]
        exact add_mem (add_mem (raising_anti (by omega) (mul_mem_raising hx hQ)) hQ)
          (raising_anti (by omega) (mul_mem_raising hx hS))
      · refine ⟨Q, ?_⟩
        have h3 : M * A - Q.map j - (N p + (l'.map N).sum) =
            A - Q.map j - (l'.map N).sum + N p * (A - 1) := by
          rw [show N p = M - 1 from if_neg h1]
          noncomm_ring
        rw [h3]
        refine add_mem hQ (raising_anti (by omega) (mul_mem_raising (hN p (h p List.mem_cons_self))
          (V.mat_sub_one_mem b (list_prod_mem fun g hg ↦ ?_))))
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hg
        exact D.x_mem_rootSubgroup (hl' q (h q (List.mem_cons_of_mem _ hq))) _
  obtain ⟨Q, hQ⟩ := key l fun _ ↦ id
  obtain ⟨q, hq⟩ := T.exists_rootMat_top_ne_zero (hl' i hi)
  have hχ := V.sub_eq_root_of_rootMat_ne_zero hq
  have hne : T.top ≠ q := fun h1 ↦ D.P.ne_zero i (by rw [← hχ, h1, sub_self])
  have h1 : (l.map N).sum T.top q = algebraMap k L (V.rootMat i T.top q) * a i := by
    refine (map_list_sum (entryAddMonoidHom L T.top q) (l.map N)).trans ?_
    rw [List.map_map, ← List.sum_toFinset _ hl, Finset.sum_eq_single i]
    · change N i T.top q = _
      rw [show N i = _ from if_neg hai, Matrix.sub_apply, one_apply_ne hne, sub_zero,
        V.mat_x_apply_of_sub_eq b _ hχ]
    · intro p hp hpi
      change N p T.top q = 0
      by_contra h2
      have h3 : a p ∉ j.range := fun h4 ↦ h2 (by
        rw [show N p = 0 from if_pos h4, Matrix.zero_apply])
      rw [show N p = _ from if_neg h3] at h2
      obtain ⟨m, hm, h4⟩ := V.exists_sub_eq_smul_root h2
      have h5 := congrArg (D.level b) (hχ.symm.trans h4)
      have h6 := hmin p ⟨List.mem_toFinset.1 hp, h3⟩
      rw [map_nsmul, D.level_root, D.level_root, nsmul_eq_mul] at h5
      have h7 : m = 1 := by
        by_contra h8
        have h9 : (2 : ℤ) ≤ m := by omega
        nlinarith
      exact hpi (D.P.root.injective (by rw [← hχ, h4, h7, one_smul]))
    · exact fun h ↦ (h (List.mem_toFinset.2 hi)).elim
  have h2 : V.mat (l.map fun p ↦ D.x p (a p)).prod T.top q - j (Q T.top q) =
      algebraMap k L (V.rootMat i T.top q) * a i := by
    rw [← h1, ← sub_eq_zero]
    by_contra h3
    have h4 := hQ _ _ h3
    rw [V.level_sub_of_rootMat_ne_zero b hq] at h4
    omega
  refine hai ?_
  have h3 : a i = algebraMap k L (V.rootMat i T.top q)⁻¹ *
      (V.mat (l.map fun p ↦ D.x p (a p)).prod T.top q - j (Q T.top q)) := by
    rw [h2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul]
  rw [h3]
  exact mul_mem (j.range.algebraMap_mem _) (sub_mem (ha q) ⟨_, rfl⟩)

end HopfAlgebra
