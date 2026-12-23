/-
A standard form for integer matrices with unimodular skew part.
-/
import Canon.Lemmas.LinearAlgebra.IntSymplecticBasis
import Canon.RingTheory.ModuleOrder
import Mathlib.Data.Matrix.Basis

/-!
# A standard form for Seifert matrices

The strictly lower triangular matrix `T` of ones of even size has a skew part `T - Tᵀ` of unit
determinant, so every integer matrix `V` with `det (V - Vᵀ)` a unit is congruent to one with
`V - Vᵀ = T - Tᵀ`.  These are reached from `T` by changing a diagonal entry, or a symmetric pair
of entries, by one at a time.

## Main results

* `Matrix.strictLowerOnes`: the matrix `T`.
* `Matrix.isUnit_det_strictLowerOnes_sub_transpose`: its skew part is unimodular in even size.
* `Matrix.exists_congruent_strictLowerOnes`: congruence to the standard skew part.
* `Matrix.induction_of_sub_transpose_eq_strictLowerOnes`: the induction principle.
* `Module.IsPresentationMatrix.seifert_congr`: congruent matrices present the same module.
-/

open Matrix

namespace Matrix

variable {n : ℕ}

/-- The strictly lower triangular matrix of ones. -/
def strictLowerOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => if j < i then 1 else 0

/-- The entry at `(i, j)` of the strictly lower matrix of ones is one when `j < i` and zero
otherwise. -/
theorem strictLowerOnes_apply (i j : Fin n) :
    strictLowerOnes n i j = if j < i then 1 else 0 := rfl

/-- The skew part of the strictly lower triangular matrix of ones of even size is unimodular: its
inverse has the entries `± 1` with alternating signs. -/
theorem isUnit_det_strictLowerOnes_sub_transpose (hn : Even n) :
    IsUnit (strictLowerOnes n - (strictLowerOnes n)ᵀ).det := by
  set m : ℕ → ℕ → ℤ := fun j k =>
    (if j < k then -1 else if k < j then 1 else 0) * (-1) ^ (j + k) with hm
  refine isUnit_det_of_right_inverse (B := of fun j k : Fin n => m j k) ?_
  have key : ∀ k a, 2 * ∑ j ∈ Finset.range a, m j k =
      if a ≤ k then -(-1) ^ k * (1 - (-1) ^ a) else -(-1) ^ k * (1 + (-1) ^ a) := fun k a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      rcases lt_trichotomy a k with h | rfl | h
      · simp only [hm, if_pos h, if_pos h.le, if_pos (Nat.succ_le_of_lt h), pow_succ, pow_add]
        ring
      · simp [hm, pow_succ, sub_eq_add_neg]
      · simp only [hm, if_neg h.not_gt, if_pos h, if_neg h.not_ge,
          if_neg (show ¬ a + 1 ≤ k by omega), pow_succ, pow_add]
        ring
  ext i k
  set G : ℕ → ℤ := fun a => ∑ j ∈ Finset.range a, m j k with hG
  have key2 : ∀ a, ∑ j ∈ Finset.range a,
      (if j < (i : ℕ) then 1 else if (i : ℕ) < j then -1 else 0) * m j k =
        if a ≤ (i : ℕ) then G a else G i + G (i + 1) - G a := fun a => by
    induction a with
    | zero => simp [hG]
    | succ a ih =>
      rw [Finset.sum_range_succ, ih]
      have hs : G (a + 1) = G a + m a k := Finset.sum_range_succ _ _
      rcases lt_trichotomy a (i : ℕ) with h | h | h
      · simp only [if_pos h, if_pos h.le, if_pos (Nat.succ_le_of_lt h), hs, one_mul]
      · simp [h]
      · simp only [if_neg h.not_gt, if_pos h, if_neg h.not_ge,
          if_neg (show ¬ a + 1 ≤ (i : ℕ) by omega), hs]
        ring
  have hsum : ((strictLowerOnes n - (strictLowerOnes n)ᵀ) * of fun j k : Fin n => m j k) i k =
      G i + G (i + 1) - G n := by
    rw [← if_neg (c := n ≤ (i : ℕ)) (t := G n) (e := G i + G (i + 1) - G n)
      (not_le.2 i.isLt), ← key2, ← Fin.sum_univ_eq_sum_range, mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_apply, transpose_apply, strictLowerOnes_apply, strictLowerOnes_apply, of_apply]
    congr 1
    simp only [Fin.lt_def]
    split_ifs <;> omega
  rw [hsum, one_apply]
  have h1 := key k i
  have h2 := key k (i + 1)
  have h3 := key k n
  rw [pow_succ] at h2
  rw [if_neg (not_le.2 k.isLt), hn.neg_one_pow] at h3
  rcases eq_or_ne i k with rfl | hik
  · rw [if_pos le_rfl] at h1
    rw [if_neg (by omega)] at h2
    rw [if_pos rfl]
    have hs : ((-1 : ℤ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by simp [← mul_pow]
    simp only [hG]
    linarith
  · rw [if_neg hik]
    simp only [hG]
    rcases lt_or_gt_of_ne hik with h | h
    · rw [if_pos (by omega)] at h1 h2
      linarith
    · rw [if_neg (by omega)] at h1 h2
      linarith

/-- An integer matrix with unimodular skew part is congruent to one with the skew part of the
strictly lower triangular matrix of ones. -/
theorem exists_congruent_strictLowerOnes (V : Matrix (Fin n) (Fin n) ℤ)
    (hV : IsUnit (V - Vᵀ).det) :
    ∃ P : Matrix (Fin n) (Fin n) ℤ, IsUnit P.det ∧
      (Pᵀ * V * P) - (Pᵀ * V * P)ᵀ = strictLowerOnes n - (strictLowerOnes n)ᵀ := by
  have hskew : ∀ X : Matrix (Fin n) (Fin n) ℤ, (X - Xᵀ)ᵀ = -(X - Xᵀ) := fun X => by
    rw [transpose_sub, transpose_transpose, neg_sub]
  have hn := (exists_transpose_mul_mul_eq_pairsMatrix_int _ (hskew V) hV).1
  obtain ⟨P, hP, h⟩ := exists_transpose_mul_mul_eq_of_skew_unimodular (hskew V)
    (hskew (strictLowerOnes n)) hV (isUnit_det_strictLowerOnes_sub_transpose hn)
  refine ⟨P, hP, ?_⟩
  rw [← h]
  simp [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- **Induction on the matrices with a given skew part.**  Every matrix with the skew part of the
strictly lower triangular matrix `T` of ones is reached from `T` by changing a diagonal entry,
or a symmetric pair of entries, by one at a time. -/
theorem induction_of_sub_transpose_eq_strictLowerOnes
    {p : Matrix (Fin n) (Fin n) ℤ → Prop} (base : p (strictLowerOnes n))
    (diag : ∀ V (a : Fin n) (s : ℤ), (s = 1 ∨ s = -1) → p V → p (V + s • single a a 1))
    (offDiag : ∀ V (a b : Fin n) (s : ℤ), a < b → (s = 1 ∨ s = -1) → p V →
      p (V + s • (single a b 1 + single b a 1)))
    {V : Matrix (Fin n) (Fin n) ℤ}
    (hV : V - Vᵀ = strictLowerOnes n - (strictLowerOnes n)ᵀ) : p V := by
  let Q : Matrix (Fin n) (Fin n) ℤ → Prop := fun D => ∀ U, p U → p (U + D)
  have hzero : Q 0 := fun U h => by rwa [add_zero]
  have hadd : ∀ {D E}, Q D → Q E → Q (D + E) := fun hD hE U h => by
    rw [← add_assoc]
    exact hE _ (hD _ h)
  have hsmul : ∀ G, Q G → Q (-G) → ∀ z : ℤ, Q (z • G) := fun G h1 h2 z => by
    induction z with
    | zero => simpa using hzero
    | succ k ih =>
      rw [add_smul, one_smul]
      exact hadd ih h1
    | pred k ih =>
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact hadd ih h2
  set D := V - strictLowerOnes n with hD
  have hDt : ∀ a b, D b a = D a b := fun a b => by
    have := congrFun (congrFun hV a) b
    simp only [sub_apply, transpose_apply] at this
    simp only [hD, sub_apply]
    omega
  have hsum : D = ∑ a, ∑ b, if a < b then D a b • (single a b 1 + single b a 1)
      else if a = b then D a b • single a b 1 else 0 := by
    ext i j
    simp only [Matrix.sum_apply]
    have e : ∀ a b : Fin n, (if a < b then D a b • (single a b (1 : ℤ) + single b a 1)
        else if a = b then D a b • single a b 1 else 0) i j =
          (if a = i ∧ b = j ∧ i ≤ j then D i j else 0) +
            (if a = j ∧ b = i ∧ j < i then D i j else 0) := fun a b => by
      rcases lt_trichotomy a b with h | rfl | h
      · rw [if_pos h, smul_apply, add_apply, single_apply, single_apply]
        by_cases h1 : a = i ∧ b = j
        · obtain ⟨rfl, rfl⟩ := h1
          simp [h.ne, h.ne', h.le, h.not_gt]
        · by_cases h2 : a = j ∧ b = i
          · obtain ⟨rfl, rfl⟩ := h2
            simp [h.ne, h.ne', h.not_ge, h, hDt]
          · rw [if_neg h1, if_neg (show ¬(b = i ∧ a = j) from fun h => h2 ⟨h.2, h.1⟩),
              if_neg fun h => h1 ⟨h.1, h.2.1⟩, if_neg fun h => h2 ⟨h.1, h.2.1⟩]
            simp
      · rw [if_neg (lt_irrefl a), if_pos rfl, smul_apply, single_apply]
        by_cases h1 : a = i ∧ a = j
        · obtain ⟨rfl, rfl⟩ := h1
          simp
        · rw [if_neg h1, if_neg fun h => h1 ⟨h.1, h.2.1⟩, if_neg fun h => h1 ⟨h.2.1, h.1⟩]
          simp
      · rw [if_neg h.not_gt, if_neg h.ne', Matrix.zero_apply, if_neg, if_neg, add_zero]
        · rintro ⟨rfl, rfl, h'⟩
          exact lt_asymm h h'
        · rintro ⟨rfl, rfl, h'⟩
          exact h'.not_gt h
    simp only [e, Finset.sum_add_distrib]
    rcases le_or_gt i j with h | h
    · simp [h, h.not_gt, ite_and]
    · simp [h, h.not_ge, ite_and]
  have hQ : Q D := by
    rw [hsum]
    refine Finset.sum_induction _ Q (fun _ _ => hadd) hzero fun a _ =>
      Finset.sum_induction _ Q (fun _ _ => hadd) hzero fun b _ => ?_
    split_ifs with h h'
    · refine hsmul _ (fun U hU => ?_) (fun U hU => ?_) _
      · simpa using offDiag U a b 1 h (Or.inl rfl) hU
      · simpa only [neg_smul, one_smul] using offDiag U a b (-1) h (Or.inr rfl) hU
    · subst h'
      refine hsmul _ (fun U hU => ?_) (fun U hU => ?_) _
      · simpa using diag U a 1 (Or.inl rfl) hU
      · simpa only [neg_smul, one_smul] using diag U a (-1) (Or.inr rfl) hU
    · exact hzero
  have h := hQ _ base
  rwa [hD, add_sub_cancel] at h

end Matrix

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Congruent integer matrices give presentations of the same module. -/
theorem IsPresentationMatrix.seifert_congr (t : R) {n : ℕ} {V P : Matrix (Fin n) (Fin n) ℤ}
    (hP : IsUnit P.det)
    (h : IsPresentationMatrix R M (t • V.map Int.cast - Vᵀ.map Int.cast)) :
    IsPresentationMatrix R M
      (t • (Pᵀ * V * P).map Int.cast - (Pᵀ * V * P)ᵀ.map Int.cast) := by
  set c : ℤ →+* R := Int.castRingHom R
  set A : Matrix (Fin n) (Fin n) R := t • V.map c - Vᵀ.map c with hA
  have hB : t • (Pᵀ * V * P).map Int.cast - (Pᵀ * V * P)ᵀ.map Int.cast =
      (P.map c)ᵀ * A * P.map c := by
    show t • (Pᵀ * V * P).map c - (Pᵀ * V * P)ᵀ.map c = _
    rw [hA, ← transpose_map]
    simp only [Matrix.map_mul, transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hB]
  have hu : IsUnit (P.map c).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hP.map c
  have hut : IsUnit (P.map c)ᵀ.det := by rwa [det_transpose]
  obtain ⟨p, hp, hker⟩ : IsPresentationMatrix R M A := h
  refine ⟨p ∘ₗ (P.map c)ᵀ⁻¹.mulVecLin, fun y => ?_, Submodule.ext fun z => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    exact ⟨(P.map c)ᵀ *ᵥ x, by simp [mulVec_mulVec, nonsing_inv_mul _ hut]⟩
  · rw [LinearMap.ker_comp, Submodule.mem_comap, hker]
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨u, hu'⟩
      refine ⟨(P.map c)⁻¹ *ᵥ u, ?_⟩
      rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one,
        ← mulVec_mulVec, hu', mulVec_mulVec, mul_nonsing_inv _ hut, one_mulVec]
    · rintro ⟨u, rfl⟩
      exact ⟨P.map c *ᵥ u, by
        rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          nonsing_inv_mul _ hut, Matrix.one_mul]⟩

end Module
