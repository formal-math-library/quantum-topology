import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# Pairs of matrices in `SL₂` and their three traces

A matrix of `SL₂` with trace other than `±2` is diagonalisable and commutes only with its torus.
Over an algebraically closed field a pair of matrices is determined up to conjugation by the three
traces `a, b, c` of the two matrices and their product, provided `a ≠ ±2` and Fricke's expression
`a² + b² + c² - abc - 2` is not `2`.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety.HandlebodyDensity

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The trace of an element of `SL₂`. -/
def sTr (A : SL(2, R)) : R := (A : Matrix (Fin 2) (Fin 2) R).trace

/-- The trace is the sum of the diagonal entries. -/
lemma sTr_eq (A : SL(2, R)) : sTr A = A.1 0 0 + A.1 1 1 := Matrix.trace_fin_two _

/-- The trace commutes with maps of rings. -/
lemma sTr_map (f : R →+* S) (A : SL(2, R)) :
    sTr (Matrix.SpecialLinearGroup.map f A) = f (sTr A) := by
  simp [sTr_eq]

/-- The trace is invariant under conjugation. -/
lemma sTr_conj (h A : SL(2, R)) : sTr (h * A * h⁻¹) = sTr A := by
  rw [sTr, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rfl

/-- The entries of a product in `SL₂`. -/
lemma mul_entry (A B : SL(2, R)) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The determinant equation, in entries. -/
lemma det_eq (A : SL(2, R)) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
  (Matrix.det_fin_two A.1).symm.trans A.2

/-- Fricke's expression, the trace of the commutator of two matrices in terms of the traces of
the matrices and of their product. -/
def fricke (a b c : R) : R := a ^ 2 + b ^ 2 + c ^ 2 - a * b * c - 2

/-- Fricke's expression commutes with maps of rings. -/
lemma map_fricke (f : R →+* S) (a b c : R) : f (fricke a b c) = fricke (f a) (f b) (f c) := by
  simp [fricke, map_ofNat]

/-- The diagonal torus of `SL₂`. -/
def diag : Rˣ →* SL(2, R) where
  toFun u := ⟨!![(u : R), 0; 0, (u⁻¹ : Rˣ)], by simp [Matrix.det_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := Subtype.ext <| show
      (!![((u * v : Rˣ) : R), 0; 0, ((u * v)⁻¹ : Rˣ)] : Matrix (Fin 2) (Fin 2) R) =
        (!![(u : R), 0; 0, (u⁻¹ : Rˣ)] : Matrix (Fin 2) (Fin 2) R) *
          (!![(v : R), 0; 0, (v⁻¹ : Rˣ)] : Matrix (Fin 2) (Fin 2) R) by
    simp [mul_comm]

/-- The matrix of an element of the torus. -/
lemma coe_diag (u : Rˣ) :
    (diag u : Matrix (Fin 2) (Fin 2) R) = !![(u : R), 0; 0, (u⁻¹ : Rˣ)] :=
  rfl

/-- The trace of an element of the torus. -/
lemma sTr_diag (u : Rˣ) : sTr (diag u) = u + (u⁻¹ : Rˣ) := by simp [sTr_eq, coe_diag]

/-- The trace of an element of the torus times a matrix. -/
lemma sTr_diag_mul (u : Rˣ) (C : SL(2, R)) :
    sTr (diag u * C) = u * C.1 0 0 + (u⁻¹ : Rˣ) * C.1 1 1 := by
  simp [sTr_eq, coe_diag, Matrix.mul_apply, Fin.sum_univ_two]

/-- The torus commutes with maps of rings. -/
lemma map_diag (f : R →+* S) (u : Rˣ) :
    Matrix.SpecialLinearGroup.map f (diag u) = diag (Units.map (f : R →* S) u) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_diag]

variable {K : Type*} [Field K]

/-- Off the traces `±2` the two eigenvalues differ. -/
lemma unit_ne_inv_of_sTr_sq_ne_four {u : Kˣ} (h : sTr (diag u) ^ 2 ≠ 4) :
    (u : K) ≠ (u⁻¹ : Kˣ) := fun e => h (by
  rw [sTr_diag, ← e]
  have : (u : K) * u = 1 := by nth_rw 2 [e]; simp
  linear_combination 4 * this)

/-- An element of `SL₂` commuting with a diagonal one other than `±1` is diagonal. -/
lemma exists_diag_of_commute {M : SL(2, K)} {u : Kˣ} (hu : (u : K) ≠ (u⁻¹ : Kˣ))
    (h : Commute M (diag u)) : ∃ v, M = diag v := by
  have e : ∀ i j, (M.1 * (diag u).1) i j = ((diag u).1 * M.1) i j := fun i j => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Matrix.SpecialLinearGroup.coe_mul, h.eq]
  have h01 := e 0 1
  have h10 := e 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, coe_diag] at h01 h10
  have hne : (u : K) - (u : K)⁻¹ ≠ 0 := sub_ne_zero.2 (by simpa using hu)
  have z01 : M.1 0 1 = 0 := (mul_eq_zero.1 (show M.1 0 1 * ((u : K) - (u : K)⁻¹) = 0 by
    linear_combination -h01)).resolve_right hne
  have z10 : M.1 1 0 = 0 := (mul_eq_zero.1 (show M.1 1 0 * ((u : K) - (u : K)⁻¹) = 0 by
    linear_combination h10)).resolve_right hne
  have hd := det_eq M
  rw [z01, zero_mul, sub_zero] at hd
  refine ⟨Units.mkOfMulEqOne _ _ hd, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_diag, z01, z10, inv_eq_of_mul_eq_one_right hd]

/-- The element of `SL₂` with two given columns of nonzero determinant, the first rescaled. -/
private lemma exists_conj_diag_of_eigenvectors {A : SL(2, K)} (u : Kˣ) {p q r s : K}
    (hd : p * s - q * r ≠ 0)
    (h1 : A.1 0 0 * p + A.1 0 1 * r = u * p ∧ A.1 1 0 * p + A.1 1 1 * r = u * r)
    (h2 : A.1 0 0 * q + A.1 0 1 * s = (u⁻¹ : Kˣ) * q ∧
      A.1 1 0 * q + A.1 1 1 * s = (u⁻¹ : Kˣ) * s) :
    ∃ (h : SL(2, K)) (v : Kˣ), A = h * diag v * h⁻¹ := by
  set D := p * s - q * r
  let h : SL(2, K) := ⟨!![p / D, q; r / D, s], by
    rw [Matrix.det_fin_two_of]; field_simp; ring⟩
  refine ⟨h, u, eq_mul_inv_of_mul_eq (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)⟩
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have hh : h.1 = !![p / D, q; r / D, s] := rfl
  simp only [Units.val_inv_eq_inv_val] at b1 b2
  rw [mul_entry, mul_entry, hh, coe_diag]
  fin_cases i <;> fin_cases j <;> simp [Units.val_inv_eq_inv_val] <;>
    field_simp at b1 b2 ⊢ <;>
    first
      | linear_combination a1
      | linear_combination a2
      | linear_combination b1
      | linear_combination b2

variable [IsAlgClosed K] [CharZero K]

/-- A matrix of `SL₂` with trace other than `±2` is diagonalisable. -/
lemma exists_eq_conj_diag {A : SL(2, K)} (hA : sTr A ^ 2 ≠ 4) :
    ∃ (h : SL(2, K)) (u : Kˣ), A = h * diag u * h⁻¹ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (sTr A ^ 2 - 4) two_pos
  have hz0 : z ≠ 0 := fun e => hA (by linear_combination -hz + z * e)
  have hd := det_eq A
  have ht := sTr_eq A
  set a := A.1 0 0
  set b := A.1 0 1
  set c := A.1 1 0
  set d := A.1 1 1
  by_cases hc : c = 0
  · have had : a * d = 1 := by linear_combination hd + b * hc
    have hne : d - a ≠ 0 := fun e => hA (by
      linear_combination (sTr A + a + d) * ht + (d - a) * e + 4 * had)
    refine exists_conj_diag_of_eigenvectors (Units.mkOfMulEqOne a d had)
      (p := 1) (r := 0) (q := b) (s := d - a) (by simpa using hne) ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      simp only [Units.val_mkOfMulEqOne, Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right had]
    · ring
    · linear_combination hc
    · ring
    · linear_combination b * hc
  · set l := (sTr A + z) / 2
    set l' := (sTr A - z) / 2
    have hl : l * l' = 1 := by linear_combination (-(1 : K) / 4) * hz
    have hsum : l + l' = a + d := by linear_combination ht
    refine exists_conj_diag_of_eigenvectors (Units.mkOfMulEqOne l l' hl)
      (p := l - d) (r := c) (q := l' - d) (s := c) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      try simp only [Units.val_mkOfMulEqOne, Units.val_inv_eq_inv_val,
        inv_eq_of_mul_eq_one_right hl]
    · exact fun e => mul_ne_zero hz0 hc (by linear_combination e)
    · linear_combination -hd + hl - l * hsum
    · ring
    · linear_combination -hd + hl - l' * hsum
    · ring

/-- Two matrices of `SL₂` with one trace other than `±2` are conjugate. -/
lemma exists_conj_of_sTr_eq {A B : SL(2, K)} (hA : sTr A ^ 2 ≠ 4) (h : sTr A = sTr B) :
    ∃ k : SL(2, K), k * A * k⁻¹ = B := by
  obtain ⟨p, u, rfl⟩ := exists_eq_conj_diag hA
  obtain ⟨q, v, rfl⟩ := exists_eq_conj_diag (h ▸ hA : sTr B ^ 2 ≠ 4)
  rw [sTr_conj, sTr_conj, sTr_diag, sTr_diag] at h
  have : ((u : K) - v) * ((u : K) - (v⁻¹ : Kˣ)) = 0 := by
    linear_combination (u : K) * h - Units.mul_inv u + Units.mul_inv v
  rcases mul_eq_zero.1 this with e | e <;> rw [sub_eq_zero] at e
  · refine ⟨q * p⁻¹, ?_⟩
    rw [Units.ext e]
    group
  · let w : SL(2, K) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩
    have hw : w * diag u * w⁻¹ = diag v := by
      rw [mul_inv_eq_iff_eq_mul, Units.ext e]
      ext i j
      have hw : w.1 = !![0, 1; -1, 0] := rfl
      rw [mul_entry, mul_entry, hw, coe_diag]
      fin_cases i <;> fin_cases j <;> simp [coe_diag]
    refine ⟨q * w * p⁻¹, ?_⟩
    rw [← hw]
    group

/-- Pairs with the same three traces, off the reducible locus, are simultaneously conjugate. -/
lemma exists_conj_pair {A B A' B' : SL(2, K)} (hA : sTr A ^ 2 ≠ 4)
    (hk : fricke (sTr A) (sTr B) (sTr (A * B)) ≠ 2) (ha : sTr A = sTr A') (hb : sTr B = sTr B')
    (hab : sTr (A * B) = sTr (A' * B')) :
    ∃ k : SL(2, K), k * A * k⁻¹ = A' ∧ k * B * k⁻¹ = B' := by
  obtain ⟨p, u, hp⟩ := exists_eq_conj_diag hA
  obtain ⟨q, hq⟩ := exists_conj_of_sTr_eq (A := A) (B := A') hA ha
  set C := p⁻¹ * B * p with hC
  set C' := p⁻¹ * (q⁻¹ * B' * q) * p with hC'
  have hu : (u : K) ≠ (u⁻¹ : Kˣ) := unit_ne_inv_of_sTr_sq_ne_four (by
    rwa [hp, sTr_conj] at hA)
  have eA : sTr A = (u : K) + (u⁻¹ : Kˣ) := by rw [hp, sTr_conj, sTr_diag]
  have eB : sTr B = sTr C := by rw [hC, ← sTr_conj p⁻¹ B, inv_inv]
  have eB' : sTr B = sTr C' := by
    rw [hb, hC', ← sTr_conj q⁻¹ B', inv_inv, ← sTr_conj p⁻¹ (q⁻¹ * B' * q), inv_inv]
  have eAB : sTr (A * B) = sTr (diag u * C) := by
    rw [← sTr_conj p (diag u * C), hC, hp]; congr 1; group
  have eAB' : sTr (A * B) = sTr (diag u * C') := by
    rw [hab, ← sTr_conj (q * p) (diag u * C'), hC', ← hq, hp]; congr 1; group
  rw [sTr_diag_mul] at eAB eAB'
  simp only [Units.val_inv_eq_inv_val] at eA hu eAB eAB'
  rw [sTr_eq C] at eB
  rw [sTr_eq C'] at eB'
  have hne : (u : K) - (u : K)⁻¹ ≠ 0 := sub_ne_zero.2 hu
  have h00 : C.1 0 0 = C'.1 0 0 := mul_left_cancel₀ hne (by
    linear_combination -eAB + eAB' + (u : K)⁻¹ * eB - (u : K)⁻¹ * eB')
  have h11 : C.1 1 1 = C'.1 1 1 := by linear_combination -eB + eB' - h00
  have hr : C.1 0 1 * C.1 1 0 = C'.1 0 1 * C'.1 1 0 := by
    linear_combination -det_eq C + det_eq C' + C.1 1 1 * h00 + C'.1 0 0 * h11
  have hr0 : C.1 0 1 * C.1 1 0 ≠ 0 := fun e => hk (by
    have hi : (u : K) * (u : K)⁻¹ = 1 := mul_inv_cancel₀ u.ne_zero
    rw [fricke, eA, eB, eAB]
    linear_combination (-((u : K) - (u : K)⁻¹) ^ 2) * det_eq C -
      ((u : K) - (u : K)⁻¹) ^ 2 * e +
      (4 - 2 * C.1 0 0 * C.1 1 1 - C.1 0 0 ^ 2 - C.1 1 1 ^ 2) * hi)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (C'.1 0 1 / C.1 0 1) two_pos
  have h01 : C.1 0 1 ≠ 0 := left_ne_zero_of_mul hr0
  have h01' : C'.1 0 1 ≠ 0 := left_ne_zero_of_mul (hr ▸ hr0)
  have hw0 : w ≠ 0 := fun e => h01' (by
    rw [e] at hw; simpa [zero_pow, h01, eq_div_iff] using hw.symm)
  have e01 : w ^ 2 * C.1 0 1 = C'.1 0 1 := by rw [hw]; field_simp
  have conjC : diag (Units.mk0 w hw0) * C = C' * diag (Units.mk0 w hw0) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, coe_diag]
    · linear_combination w * h00
    · field_simp
      linear_combination e01
    · field_simp
      apply mul_left_cancel₀ h01
      linear_combination hr - C'.1 1 0 * e01
    · linear_combination w⁻¹ * h11
  have hA' : A' = q * p * diag u * p⁻¹ * q⁻¹ := by rw [← hq, hp]; group
  have hB' : B' = q * p * C' * p⁻¹ * q⁻¹ := by rw [hC']; group
  refine ⟨q * p * diag (Units.mk0 w hw0) * p⁻¹, ?_, ?_⟩
  · rw [hA', hp]
    calc _ = q * p * (diag (Units.mk0 w hw0) * diag u * (diag (Units.mk0 w hw0))⁻¹) *
          p⁻¹ * q⁻¹ := by group
      _ = _ := by rw [← map_mul, ← map_inv, ← map_mul, mul_inv_cancel_comm]
  · rw [hB']
    calc _ = q * p * (diag (Units.mk0 w hw0) * C * (diag (Units.mk0 w hw0))⁻¹) *
          p⁻¹ * q⁻¹ := by rw [hC]; group
      _ = _ := by rw [conjC]; group

end Canon.CharacterVariety.HandlebodyDensity
