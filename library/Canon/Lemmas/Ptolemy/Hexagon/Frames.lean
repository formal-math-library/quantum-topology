/-
Hexagons of corner frames, their minors, and the frames of the quotient by a line.
-/
import Canon.Lemmas.Ptolemy.BlockDeterminant
import Canon.Lemmas.Ptolemy.Hexagon.Combinatorics
import Canon.Lemmas.Ptolemy.Hexagon.Projection

/-!
# Hexagons of corner frames

Three cosets of unitriangular matrices in general position have six corner frames: at each
vertex one for each of the two sides at it, consecutive ones along a side differing by an
antidiagonal matrix. The pairing of logarithmic derivatives summed round the six is their form.

## Main definitions

* `Ptolemy.Hexagon`, `Ptolemy.Hexagon.form`, `Ptolemy.Hexagon.minor`.
* `Ptolemy.Hexagon.IsGeneric`: the relations between the six frames.

## Main results

* `Ptolemy.Hexagon.form_translate`: invariance under left translation.
* `Ptolemy.Hexagon.minor_eq_prod`, `Ptolemy.Hexagon.minor_one_eq_prod`: the minors of a normalised
  hexagon with no or one column at the first vertex.
-/

noncomputable section

open Matrix Finset

namespace Ptolemy

open Jet

variable {n m : ℕ}

/-- An antidiagonal matrix. -/
def IsAntiDiagonal {R : Type*} [Zero R] (Z : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i k : Fin n, (i : ℕ) + k + 1 ≠ n → Z i k = 0

/-- Six frames, two at each of three vertices. -/
structure Hexagon (n : ℕ) where
  /-- The frame at `0` towards `1`. -/
  A01 : Matrix (Fin n) (Fin n) Jet
  /-- The frame at `1` towards `0`. -/
  A10 : Matrix (Fin n) (Fin n) Jet
  /-- The frame at `1` towards `2`. -/
  A12 : Matrix (Fin n) (Fin n) Jet
  /-- The frame at `2` towards `1`. -/
  A21 : Matrix (Fin n) (Fin n) Jet
  /-- The frame at `2` towards `0`. -/
  A20 : Matrix (Fin n) (Fin n) Jet
  /-- The frame at `0` towards `2`. -/
  A02 : Matrix (Fin n) (Fin n) Jet

namespace Hexagon

variable (H : Hexagon n)

/-- The pairing of logarithmic derivatives summed round the hexagon. -/
def form : ℂ :=
  traceWedge H.A01 H.A10 + traceWedge H.A10 H.A12 + traceWedge H.A12 H.A21 +
    traceWedge H.A21 H.A20 + traceWedge H.A20 H.A02 + traceWedge H.A02 H.A01

/-- The determinant of the first `a`, `b`, `c` columns at the three vertices. -/
def minor (a b c : ℕ) : Jet :=
  blockDet ![colSeq H.A01, colSeq H.A12, colSeq H.A20, 0] ![a, b, c, 0]

/-- The logarithmic derivatives of the minors. -/
def logMinor (a b c : ℕ) : Fin 2 → ℂ := dlog (H.minor a b c)

/-- Corner frames of three cosets in general position. -/
structure IsGeneric : Prop where
  coset₀ : SameCoset H.A01 H.A02
  coset₁ : SameCoset H.A10 H.A12
  coset₂ : SameCoset H.A21 H.A20
  side₀₁ : ∃ Z, IsAntiDiagonal Z ∧ H.A10 = H.A01 * Z
  side₁₂ : ∃ Z, IsAntiDiagonal Z ∧ H.A21 = H.A12 * Z
  side₂₀ : ∃ Z, IsAntiDiagonal Z ∧ H.A02 = H.A20 * Z
  isUnit_minor : ∀ a b c, a + b + c = n → IsUnit (H.minor a b c)

variable {H}

lemma _root_.Ptolemy.Jet.SameCoset.det_eq {A B : Matrix (Fin n) (Fin n) Jet}
    (h : SameCoset A B) : B.det = A.det := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [det_mul, hU.det_eq_one, mul_one]

lemma IsGeneric.isUnit_det (h : H.IsGeneric) :
    IsUnit H.A01.det ∧ IsUnit H.A10.det ∧ IsUnit H.A12.det ∧ IsUnit H.A21.det ∧
      IsUnit H.A20.det ∧ IsUnit H.A02.det := by
  have e0 : H.minor n 0 0 = H.A01.det := by
    rw [← seqDet_colSeq]
    exact seqDet_congr fun k hk => by simp [blockCol, hk]
  have e1 : H.minor 0 n 0 = H.A12.det := by
    rw [← seqDet_colSeq]
    exact seqDet_congr fun k hk => by simp [blockCol, hk]
  have e2 : H.minor 0 0 n = H.A20.det := by
    rw [← seqDet_colSeq]
    exact seqDet_congr fun k hk => by simp [blockCol, hk]
  have h0 := e0 ▸ h.isUnit_minor n 0 0 (by simp)
  have h1 := e1 ▸ h.isUnit_minor 0 n 0 (by simp)
  have h2 := e2 ▸ h.isUnit_minor 0 0 n (by simp)
  exact ⟨h0, h.coset₁.det_eq ▸ h1, h1, h.coset₂.det_eq ▸ h2, h2, h.coset₀.det_eq ▸ h0⟩

/-- Left translation. -/
def translate (g : Matrix (Fin n) (Fin n) Jet) (H : Hexagon n) : Hexagon n :=
  ⟨g * H.A01, g * H.A10, g * H.A12, g * H.A21, g * H.A20, g * H.A02⟩

lemma minor_translate (g : Matrix (Fin n) (Fin n) Jet) {a b c : ℕ} (h : a + b + c = n) :
    (H.translate g).minor a b c = g.det * H.minor a b c := by
  rw [minor, minor, ← blockDet_map g _ (by simp [Fin.sum_univ_four]; omega)]
  refine blockDet_congr (by simp [Fin.sum_univ_four]; omega) fun i j hj => ?_
  fin_cases i <;> simp_all [translate, colSeq_mul]

lemma logMinor_translate (hH : H.IsGeneric) {g : Matrix (Fin n) (Fin n) Jet} (hg : IsUnit g.det)
    {a b c : ℕ} (h : a + b + c = n) :
    (H.translate g).logMinor a b c = H.logMinor a b c + dlog g.det := by
  rw [logMinor, logMinor, minor_translate g h, dlog_mul, add_comm]
  · exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 hg).ne_zero
  · exact (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (hH.isUnit_minor a b c h)).ne_zero

lemma IsGeneric.translate (h : H.IsGeneric) {g : Matrix (Fin n) (Fin n) Jet}
    (hg : IsUnit g.det) : (H.translate g).IsGeneric where
  coset₀ := by
    obtain ⟨U, hU, e⟩ := h.coset₀
    exact ⟨U, hU, by simp [Hexagon.translate, e, Matrix.mul_assoc]⟩
  coset₁ := by
    obtain ⟨U, hU, e⟩ := h.coset₁
    exact ⟨U, hU, by simp [Hexagon.translate, e, Matrix.mul_assoc]⟩
  coset₂ := by
    obtain ⟨U, hU, e⟩ := h.coset₂
    exact ⟨U, hU, by simp [Hexagon.translate, e, Matrix.mul_assoc]⟩
  side₀₁ := by
    obtain ⟨Z, hZ, e⟩ := h.side₀₁
    exact ⟨Z, hZ, by simp [Hexagon.translate, e, Matrix.mul_assoc]⟩
  side₁₂ := by
    obtain ⟨Z, hZ, e⟩ := h.side₁₂
    exact ⟨Z, hZ, by simp [Hexagon.translate, e, Matrix.mul_assoc]⟩
  side₂₀ := by
    obtain ⟨Z, hZ, e⟩ := h.side₂₀
    exact ⟨Z, hZ, by simp [Hexagon.translate, e, Matrix.mul_assoc]⟩
  isUnit_minor a b c habc := by
    rw [minor_translate g habc]
    exact hg.mul (h.isUnit_minor a b c habc)

theorem form_translate (h : H.IsGeneric) {g : Matrix (Fin n) (Fin n) Jet} (hg : IsUnit g.det) :
    (H.translate g).form = H.form := by
  obtain ⟨h01, h10, h12, h21, h20, h02⟩ := h.isUnit_det
  simp only [form, translate, traceWedge_mul hg h01 h10, traceWedge_mul hg h10 h12,
    traceWedge_mul hg h12 h21, traceWedge_mul hg h21 h20, traceWedge_mul hg h20 h02,
    traceWedge_mul hg h02 h01]
  ring

end Hexagon

/-- The columns of two representatives of a coset differ by combinations of the earlier ones. -/
lemma colSeq_sub_mem_span {R : Type*} [CommRing R] {A B : Matrix (Fin n) (Fin n) R}
    (h : SameCoset A B) {j : ℕ} (hj : j < n) :
    colSeq B j - colSeq A j ∈ Submodule.span R (colSeq A '' Set.Iio j) := by
  obtain ⟨U, hU, rfl⟩ := h
  have : colSeq (A * U) j = ∑ l : Fin n, U l ⟨j, hj⟩ • colSeq A l := by
    funext r
    simp [colSeq_apply _ hj, colSeq_apply, mul_apply, mul_comm]
  rw [this, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin n)), hU.2, one_smul,
    add_sub_cancel_left]
  refine Submodule.sum_mem _ fun l hl => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h | h
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h, rfl⟩)
  · rw [hU.1 h, zero_smul]
    exact Submodule.zero_mem _

/-- Minors depend on the cosets alone. -/
lemma blockDet_colSeq_congr {R : Type*} [CommRing R] {A A' B B' C C' : Matrix (Fin n) (Fin n) R}
    (hA : SameCoset A A') (hB : SameCoset B B') (hC : SameCoset C C') {a b c : ℕ}
    (h : a + b + c = n) :
    blockDet ![colSeq A', colSeq B', colSeq C', 0] ![a, b, c, 0] =
      blockDet ![colSeq A, colSeq B, colSeq C, 0] ![a, b, c, 0] := by
  refine blockDet_eq_of_sub_mem_span (by simp [Fin.sum_univ_four]; omega) fun i j hj => ?_
  fin_cases i <;> simp at hj ⊢
  · exact colSeq_sub_mem_span hA (by omega)
  · exact colSeq_sub_mem_span hB (by omega)
  · exact colSeq_sub_mem_span hC (by omega)

lemma Jet.sameCoset_refl {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    SameCoset A A :=
  ⟨1, ⟨blockTriangular_one, fun _ => one_apply_eq _⟩, (Matrix.mul_one A).symm⟩

/-- The determinant of multiples of different basis vectors. -/
lemma exists_seqDet_monomial {U : ℕ → Fin n → Jet} (σ : Fin n → Fin n) (hσ : Function.Injective σ)
    (v : Fin n → Jet) (hU : ∀ k : Fin n, U k = Pi.single (σ k) (v k)) :
    ∃ c : ℂ, c ≠ 0 ∧ seqDet U = TrivSqZeroExt.inl c * ∏ k, v k := by
  let e := Equiv.ofBijective σ ⟨hσ, Finite.injective_iff_surjective.1 hσ⟩
  have key : (Matrix.of fun r (k : Fin n) => U k r) =
      ((diagonal fun r => v (e.symm r)).submatrix id e) := by
    refine Matrix.ext fun r k => ?_
    rw [of_apply, hU k, submatrix_apply, id_eq, diagonal_apply, Pi.single_apply]
    by_cases h : r = σ k
    · rw [if_pos h, if_pos (show r = e k from h), h]
      simp [show e.symm (σ k) = k from e.symm_apply_apply k]
    · rw [if_neg h, if_neg (show r ≠ e k from h)]
  rw [seqDet, key, det_permute', det_diagonal, Equiv.prod_comp e.symm v]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h
  · exact ⟨1, one_ne_zero, by simp [h]⟩
  · exact ⟨-1, neg_ne_zero.2 one_ne_zero, by simp [h]⟩

section Normalised

variable {H : Hexagon (m + 1)} {d q : Fin (m + 1) → Jet} (hH : H.IsGeneric)
  (h12 : H.A12 = diagonal d) (h21 : H.A21 = (diagonal q).submatrix Fin.rev id)

include h12 in
lemma colSeq_A12 {k : ℕ} (hk : k < m + 1) :
    colSeq H.A12 k = Pi.single ⟨k, hk⟩ (d ⟨k, hk⟩) := by
  funext r
  rw [colSeq_apply _ hk, h12, diagonal_apply, Pi.single_apply]
  split_ifs with h <;> simp [h]

include h21 in
lemma colSeq_A21 {k : ℕ} (hk : k < m + 1) :
    colSeq H.A21 k = Pi.single (Fin.rev ⟨k, hk⟩) (q ⟨k, hk⟩) := by
  funext r
  rw [colSeq_apply _ hk, h21, submatrix_apply, id_eq, diagonal_apply, Pi.single_apply]
  by_cases h : r = Fin.rev ⟨k, hk⟩
  · simp [h]
  · rw [if_neg h, if_neg fun e => h (by rw [← e, Fin.rev_rev])]

include hH h12 h21 in
lemma isUnit_diag_entries : (∀ l, IsUnit (d l)) ∧ ∀ l, IsUnit (q l) := by
  obtain ⟨-, -, h₁, h₂, -, -⟩ := hH.isUnit_det
  rw [h12, det_diagonal] at h₁
  rw [h21, show (diagonal q).submatrix Fin.rev id =
    (diagonal q).submatrix (Fin.revPerm : Equiv.Perm (Fin (m + 1))) id from rfl,
    det_permute, det_diagonal] at h₂
  exact ⟨fun l => isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) h₁,
    fun l => isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
      (IsUnit.mul_iff.1 h₂).2⟩

include hH h12 h21 in
/-- The minors with no column at the first vertex. -/
lemma Hexagon.minor_eq_prod {i j : ℕ} (hij : i + j = m + 1) :
    ∃ c : ℂ, c ≠ 0 ∧ H.minor 0 i j = TrivSqZeroExt.inl c *
      ((∏ k : Fin i, d (Fin.castLE (by omega) k)) * ∏ k : Fin j, q (Fin.castLE (by omega) k)) := by
  have e : H.minor 0 i j = blockDet ![colSeq H.A01, colSeq H.A12, colSeq H.A21, 0] ![0, i, j, 0] :=
    blockDet_colSeq_congr (sameCoset_refl _) (sameCoset_refl _) hH.coset₂ (by omega)
  let σ : Fin (m + 1) → Fin (m + 1) := fun k =>
    if h : (k : ℕ) < i then k else ⟨m - (k - i), by omega⟩
  let v : Fin (m + 1) → Jet := fun k =>
    if h : (k : ℕ) < i then d k else q ⟨k - i, by omega⟩
  obtain ⟨c, hc, hdet⟩ := exists_seqDet_monomial
    (U := blockCol ![colSeq H.A01, colSeq H.A12, colSeq H.A21, 0] ![0, i, j, 0]) σ (by
      intro k l h
      simp only [σ] at h
      split_ifs at h with hk hl hl <;> simp [Fin.ext_iff] at h ⊢ <;> omega) v fun k => by
      have := k.2
      by_cases hk : (k : ℕ) < i
      · simp [blockCol, σ, v, hk, colSeq_A12 h12 k.2]
      · simp [blockCol, σ, v, hk, show (k : ℕ) < i + j by omega,
          colSeq_A21 h21 (show (k : ℕ) - i < m + 1 by omega), Fin.rev, show
          m + 1 - (k - i + 1) = m - (k - i) by omega]
  refine ⟨c, hc, ?_⟩
  rw [e, blockDet, hdet]
  congr 1
  rw [← Equiv.prod_comp (finCongr hij), Fin.prod_univ_add]
  congr 1 <;> refine prod_congr rfl fun k _ => ?_
  · have hc : ((finCongr hij (Fin.castAdd j k) : Fin (m + 1)) : ℕ) < i := k.2
    simp only [v, dif_pos hc]
    congr 1
  · have hc : ¬((finCongr hij (Fin.natAdd i k) : Fin (m + 1)) : ℕ) < i := by simp
    simp only [v, dif_neg hc]
    congr 1
    ext
    simp

include hH h12 h21 in
/-- The minors with one column at the first vertex. -/
lemma Hexagon.minor_one_eq_prod {i j : ℕ} (hij : i + j = m) :
    ∃ c : ℂ, c ≠ 0 ∧ H.minor 1 i j = TrivSqZeroExt.inl c * (H.A01 ⟨i, by omega⟩ 0 *
      ((∏ k : Fin i, d (Fin.castLE (by omega) k)) * ∏ k : Fin j, q (Fin.castLE (by omega) k))) := by
  have e : H.minor 1 i j = blockDet ![colSeq H.A01, colSeq H.A12, colSeq H.A21, 0] ![1, i, j, 0] :=
    blockDet_colSeq_congr (sameCoset_refl _) (sameCoset_refl _) hH.coset₂ (by omega)
  let c' : Fin 4 → ℕ → Fin (m + 1) → Jet := ![colSeq H.A01, colSeq H.A12, colSeq H.A21, 0]
  let U : ℕ → Fin (m + 1) → Jet := blockCol c' ![0, i, j, 0]
  have e1 : blockDet c' ![1, i, j, 0] = consDet (by omega) U (colSeq H.A01 0) := by
    rw [show (![1, i, j, 0] : Fin 4 → ℕ) = ![0, i, j, 0] + Pi.single 0 1 by
        funext l; fin_cases l <;> simp,
      blockDet_add_single (by omega) c' (by simp [Fin.sum_univ_four]; omega) 0]
    simp [blockStart, U, c']
  have hx : colSeq H.A01 0 = ∑ r, H.A01 r 0 • (Pi.single r 1 : Fin (m + 1) → Jet) := by
    funext r
    simp [colSeq_apply _ (Nat.succ_pos m), Pi.single_apply]
  have hzero : ∀ r : Fin (m + 1), (r : ℕ) ≠ i →
      seqDet (insertSeq 0 (Pi.single r (1 : Jet)) U) = 0 := by
    intro r hr
    have hr' := r.2
    obtain ⟨hdu, hqu⟩ := isUnit_diag_entries hH h12 h21
    obtain ⟨k, hk, s, hs', hs⟩ : ∃ k, k < m ∧ ∃ s, IsUnit s ∧
        U k = s • (Pi.single r (1 : Jet) : Fin (m + 1) → Jet) := by
      by_cases h : (r : ℕ) < i
      · exact ⟨r, by omega, d r, hdu r,
          by simp [U, c', blockCol, h, colSeq_A12 h12 hr', ← Pi.single_smul]⟩
      · refine ⟨i + (m - r), by omega, q ⟨m - r, by omega⟩, hqu _, ?_⟩
        simp [U, c', blockCol, show m - (r : ℕ) < j by omega,
          colSeq_A21 h21 (show m - (r : ℕ) < m + 1 by omega), Fin.rev,
          show m + 1 - (m - (r : ℕ) + 1) = r by omega, ← Pi.single_smul]
    have hlin : seqDet (insertSeq 0 (U k) U) =
        s * seqDet (insertSeq 0 (Pi.single r (1 : Jet)) U) := by
      rw [hs, ← consDet_apply (Nat.succ_pos m), map_smul, smul_eq_mul, consDet_apply]
    have hz : seqDet (insertSeq 0 (U k) U) = 0 :=
      seqDet_eq_zero (k := 0) (l := k + 1) (by omega) (by omega) (by omega) (by simp [insertSeq])
    exact hs'.mul_right_eq_zero.1 (hlin.symm.trans hz)
  rw [e, show blockDet ![colSeq H.A01, colSeq H.A12, colSeq H.A21, 0] ![1, i, j, 0] =
    blockDet c' ![1, i, j, 0] from rfl, e1, hx, map_sum,
    Finset.sum_eq_single (⟨i, by omega⟩ : Fin (m + 1)) (fun r _ hr => by
      rw [map_smul, consDet_apply, hzero r (fun h => hr (Fin.ext h)), smul_zero]) (by simp)]
  let σ : Fin (m + 1) → Fin (m + 1) := fun k =>
    if h0 : (k : ℕ) = 0 then ⟨i, by omega⟩
    else if h : (k : ℕ) - 1 < i then ⟨k - 1, by omega⟩ else ⟨m - (k - 1 - i), by omega⟩
  let v : Fin (m + 1) → Jet := fun k =>
    if h0 : (k : ℕ) = 0 then 1
    else if h : (k : ℕ) - 1 < i then d ⟨k - 1, by omega⟩ else q ⟨k - 1 - i, by omega⟩
  obtain ⟨c, hc, hdet⟩ := exists_seqDet_monomial
    (U := insertSeq 0 (Pi.single (⟨i, by omega⟩ : Fin (m + 1)) (1 : Jet)) U) σ (by
      intro k l h
      simp only [σ] at h
      split_ifs at h <;> simp [Fin.ext_iff] at h ⊢ <;> omega) v fun k => by
      have := k.2
      by_cases h0 : (k : ℕ) = 0
      · have : k = 0 := Fin.ext h0
        subst this
        simp [insertSeq, σ, v]
      have hk0 : k ≠ 0 := fun e => h0 (by simp [e])
      by_cases hk : (k : ℕ) - 1 < i
      · simp [insertSeq, U, c', blockCol, σ, v, h0, hk0, hk,
          colSeq_A12 h12 (show (k : ℕ) - 1 < m + 1 by omega)]
      · simp [insertSeq, U, c', blockCol, σ, v, h0, hk0, hk, show (k : ℕ) - 1 < i + j by omega,
          colSeq_A21 h21 (show (k : ℕ) - 1 - i < m + 1 by omega), Fin.rev, show
          m + 1 - ((k : ℕ) - 1 - i + 1) = m - (k - 1 - i) by omega]
  refine ⟨c, hc, ?_⟩
  have hv : ∏ k, v k =
      (∏ k : Fin i, d (Fin.castLE (by omega) k)) * ∏ k : Fin j, q (Fin.castLE (by omega) k) := by
    rw [Fin.prod_univ_succ, show v 0 = 1 from dif_pos rfl, one_mul,
      ← Equiv.prod_comp (finCongr hij), Fin.prod_univ_add]
    congr 1 <;> refine prod_congr rfl fun k _ => ?_
    · simp [v, Fin.castLE, finCongr]
    · simp [v, Fin.castLE, finCongr]
  rw [map_smul, consDet_apply, hdet, hv, smul_eq_mul]
  ring

end Normalised

end Ptolemy
