/-
The hexagon form of three cosets in Ptolemy coordinates.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Quotient

/-!
# The hexagon form in Ptolemy coordinates

For corner frames of three cosets in general position, the pairing of logarithmic derivatives
summed round the hexagon is `-2` times the face form of the logarithmic derivatives of the minors
plus their side form.

Route: the source refines each face by diamond coordinates; here the identity is proved by
induction on the size, through the quotient by the first line of the first coset.

## Main results

* `Ptolemy.Hexagon.form_eq`.
-/

noncomputable section

open Matrix Finset

namespace Ptolemy.Hexagon

open Jet

variable {n m : ℕ}

/-- The logarithmic derivatives of a function on `Fin n`, continued by zero. -/
def extendDlog (d : Fin n → Jet) (k : ℕ) : Fin 2 → ℂ := if h : k < n then dlog (d ⟨k, h⟩) else 0

lemma sum_extendDlog (d : Fin n → Jet) {i : ℕ} (hi : i ≤ n) :
    ∑ k ∈ range i, extendDlog d k = ∑ k : Fin i, dlog (d (Fin.castLE hi k)) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => dif_pos (k.2.trans_le hi)

lemma sum_wedge_rev (d q : Fin n → Jet) :
    ∑ i, wedge (dlog (d i)) (dlog (q (Fin.rev i))) =
      diagonalPairing (extendDlog d) (extendDlog q) n := by
  rw [diagonalPairing, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [extendDlog, extendDlog, dif_pos i.2, dif_pos (show n - 1 - (i : ℕ) < n by omega)]
  congr 3
  exact Fin.ext (by simp only [Fin.val_rev]; omega)

lemma diagonalPairing_congr {D D' Q Q' : ℕ → Fin 2 → ℂ} {k : ℕ}
    (hD : ∀ i < k, D i = D' i) (hQ : ∀ i < k, Q i = Q' i) :
    diagonalPairing D Q k = diagonalPairing D' Q' k := by
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [hD i hi, hQ _ (by omega)]

/-- Translation to a normalised hexagon. -/
lemma exists_normalised {H : Hexagon (m + 1)} (hH : H.IsGeneric) :
    ∃ g : Matrix (Fin (m + 1)) (Fin (m + 1)) Jet, IsUnit g.det ∧
      ∃ d q : Fin (m + 1) → Jet, (H.translate g).A12 = diagonal d ∧
        (H.translate g).A21 = (diagonal q).submatrix Fin.rev id ∧
        ∀ r, (H.translate g).A01 r 0 = 1 := by
  have hu := hH.isUnit_det.2.2.1
  have hg : IsUnit H.A12⁻¹.det := isUnit_nonsing_inv_det _ hu
  set K := H.translate H.A12⁻¹
  have hK := hH.translate hg
  obtain ⟨Z, hZ, e⟩ := hH.side₁₂
  have k12 : K.A12 = diagonal fun _ => 1 := by
    show H.A12⁻¹ * H.A12 = _
    rw [nonsing_inv_mul _ hu, diagonal_one]
  have k21 : K.A21 = (diagonal fun k => Z (Fin.rev k) k).submatrix Fin.rev id := by
    show H.A12⁻¹ * H.A21 = _
    rw [e, nonsing_inv_mul_cancel_left _ _ hu]
    refine Matrix.ext fun i k => ?_
    rw [submatrix_apply, id_eq, diagonal_apply]
    split_ifs with h
    · rw [h, ← h, Fin.rev_rev]
    · refine hZ i k fun hik => h (Fin.ext ?_)
      simp only [Fin.val_rev]
      omega
  have hx : ∀ r, IsUnit (K.A01 r 0) := by
    intro r
    have hr := r.2
    obtain ⟨c, hc, hm⟩ := minor_one_eq_prod hK k12 k21 (i := r) (j := m - r) (by omega)
    have := hK.isUnit_minor 1 r (m - r) (by omega)
    rw [hm, IsUnit.mul_iff, IsUnit.mul_iff] at this
    exact this.2.1
  refine ⟨diagonal (fun r => Ring.inverse (K.A01 r 0)) * H.A12⁻¹, ?_,
    fun r => Ring.inverse (K.A01 r 0),
    fun k => Ring.inverse (K.A01 (Fin.rev k) 0) * Z (Fin.rev k) k, ?_, ?_, fun r => ?_⟩
  · rw [det_mul, det_diagonal]
    exact (IsUnit.prod_iff.2 fun r _ => (hx r).ringInverse).mul hg
  · show diagonal _ * H.A12⁻¹ * H.A12 = _
    rw [nonsing_inv_mul_cancel_right _ _ hu]
  · show diagonal _ * H.A12⁻¹ * H.A21 = _
    rw [Matrix.mul_assoc, show H.A12⁻¹ * H.A21 = _ from k21]
    refine Matrix.ext fun i k => ?_
    simp only [diagonal_mul, submatrix_apply, id_eq, diagonal_apply]
    split_ifs with h
    · subst h
      simp only [Fin.rev_rev]
    · rw [mul_zero]
  · show (diagonal _ * H.A12⁻¹ * H.A01 : Matrix _ _ Jet) r 0 = 1
    rw [Matrix.mul_assoc, diagonal_mul]
    exact Ring.inverse_mul_cancel _ (hx r)

section Normalised

variable {H : Hexagon (m + 1)} {d q : Fin (m + 1) → Jet} (hH : H.IsGeneric)
  (h12 : H.A12 = diagonal d) (h21 : H.A21 = (diagonal q).submatrix Fin.rev id)
  (hx : ∀ r, H.A01 r 0 = 1)

include hH h12 h21 in
lemma fst_prod_ne_zero {i : ℕ} (hi : i ≤ m + 1) :
    (∏ k : Fin i, d (Fin.castLE hi k)).fst ≠ 0 ∧ (∏ k : Fin i, q (Fin.castLE hi k)).fst ≠ 0 := by
  obtain ⟨hd, hq⟩ := isUnit_diag_entries hH h12 h21
  exact ⟨(TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (IsUnit.prod_iff.2 fun k _ => hd _)).ne_zero,
    (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (IsUnit.prod_iff.2 fun k _ => hq _)).ne_zero⟩

include hH h12 h21 in
lemma dlog_prod_mul_prod {i j : ℕ} (hi : i ≤ m + 1) (hj : j ≤ m + 1) :
    dlog ((∏ k : Fin i, d (Fin.castLE hi k)) * ∏ k : Fin j, q (Fin.castLE hj k)) =
      ∑ l ∈ range i, extendDlog d l + ∑ l ∈ range j, extendDlog q l := by
  obtain ⟨hd, hq⟩ := isUnit_diag_entries hH h12 h21
  rw [dlog_mul (fst_prod_ne_zero hH h12 h21 hi).1 (fst_prod_ne_zero hH h12 h21 hj).2,
    dlog_prod _ fun k _ => (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (hd _)).ne_zero,
    dlog_prod _ fun k _ => (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (hq _)).ne_zero,
    sum_extendDlog _ hi, sum_extendDlog _ hj]

include hH h12 h21 in
lemma logMinor_zero {i j : ℕ} (hij : i + j = m + 1) :
    H.logMinor 0 i j = ∑ l ∈ range i, extendDlog d l + ∑ l ∈ range j, extendDlog q l := by
  obtain ⟨c, hc, e⟩ := minor_eq_prod hH h12 h21 hij
  rw [logMinor, e, dlog_mul (by simpa using hc), dlog_inl, zero_add,
    dlog_prod_mul_prod hH h12 h21]
  rw [TrivSqZeroExt.fst_mul]
  exact mul_ne_zero (fst_prod_ne_zero hH h12 h21 _).1 (fst_prod_ne_zero hH h12 h21 _).2

include hH h12 h21 hx in
lemma logMinor_one {i j : ℕ} (hij : i + j = m) :
    H.logMinor 1 i j = ∑ l ∈ range i, extendDlog d l + ∑ l ∈ range j, extendDlog q l := by
  obtain ⟨c, hc, e⟩ := minor_one_eq_prod hH h12 h21 hij
  rw [logMinor, e, hx, one_mul, dlog_mul (by simpa using hc), dlog_inl, zero_add,
    dlog_prod_mul_prod hH h12 h21]
  rw [TrivSqZeroExt.fst_mul]
  exact mul_ne_zero (fst_prod_ne_zero hH h12 h21 _).1 (fst_prod_ne_zero hH h12 h21 _).2

end Normalised

/-- The hexagon form of corner frames of three cosets in general position is `-2` times the face
form plus the side form of the logarithmic derivatives of their minors. -/
theorem form_eq : ∀ {n : ℕ} {H : Hexagon n}, H.IsGeneric →
    H.form = -2 * faceForm H.logMinor n + sideForm H.logMinor n := by
  intro n
  induction n with
  | zero =>
    intro H _
    simp [form, traceWedge, faceForm, sideForm, Matrix.trace]
  | succ m ih =>
    intro H hH
    obtain ⟨g, hg, d, q, h12, h21, hx⟩ := exists_normalised hH
    rw [← form_translate hH hg]
    have e : ∀ a b c, a + b + c = m + 1 →
        (H.translate g).logMinor a b c = H.logMinor a b c + dlog g.det :=
      fun a b c h => logMinor_translate hH hg h
    have hF : faceForm H.logMinor (m + 1) = faceForm (H.translate g).logMinor (m + 1) := by
      rw [faceForm_congr _ e, faceForm_add]
    have hS : sideForm H.logMinor (m + 1) = sideForm (H.translate g).logMinor (m + 1) := by
      rw [sideForm_congr _ e, sideForm_add]
    rw [hF, hS]
    have hK := hH.translate hg
    set K := H.translate g
    rw [form_eq_quotient hK h12 h21 hx, ih (isGeneric_quotient hK h12 h21 hx),
      faceForm_congr _ fun a b c h => logMinor_quotient hK h12 h21 hx h,
      sideForm_congr _ fun a b c h => logMinor_quotient hK h12 h21 hx h,
      faceForm_succ_row (L := K.logMinor) (extendDlog d) (extendDlog q)
        (fun i j h => logMinor_zero hK h12 h21 h) fun i j h => logMinor_one hK h12 h21 hx h,
      sideForm_succ_row (L := K.logMinor) (extendDlog d) (extendDlog q)
        (fun i j h => logMinor_zero hK h12 h21 h) fun i j h => logMinor_one hK h12 h21 hx h,
      sum_wedge_rev d q, sum_wedge_rev (fun i : Fin m => d i.castSucc) fun i => q i.castSucc,
      diagonalPairing_congr (k := m) (D := extendDlog fun i : Fin m => d i.castSucc)
        (D' := extendDlog d) (Q := extendDlog fun i : Fin m => q i.castSucc) (Q' := extendDlog q)
        (fun i h => by simp [extendDlog, h, h.trans (Nat.lt_succ_self m)])
        (fun i h => by simp [extendDlog, h, h.trans (Nat.lt_succ_self m)])]
    ring

end Ptolemy.Hexagon
