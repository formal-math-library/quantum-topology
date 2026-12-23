/-
From controlled hermitian homotopy pseudo-inverses to invertible local matrices.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Locality
import Canon.Lemmas.TopologicalFour.LTwoSignature.PoincareAlgebra

/-!
# Controlled forms

Let `d` be a differential on based cochains with positions and `φ` a hermitian pairing with a
hermitian local homotopy pseudo-inverse `ψ`.  On the doubled complex `d ⊕ d⋆` the pairing
`[[φ, 1 - φ ψ], [1 - ψ φ, ψ]]` is a hermitian homotopy equivalence, so the matrix
`[[φ⁺, d⁺⋆], [d⁺, 0]]` has a local pseudo-inverse, and its dilation is an invertible local matrix.

## Main definitions

* `TopologicalFour.LTwo.doubledPairing`, `TopologicalFour.LTwo.doubledDifferential`.
* `TopologicalFour.LTwo.chainForm`: the matrix `[[φ, d⋆], [d, 0]]`.

## Main results

* `TopologicalFour.LTwo.exists_controlledForm`: the pseudo-inverse and its radius.
* `TopologicalFour.LTwo.exists_isLocalPair_dilation`: the invertible local matrix.
-/

open Matrix

namespace TopologicalFour.LTwo

variable {X : Type*} [PseudoMetricSpace X] {R : Type*} [Ring R] [StarRing R]
  {J : Type} [Fintype J] [DecidableEq J]

/-- The pairing on a complex plus its dual: `[[φ, 1 - φ ψ], [1 - ψ φ, ψ]]`. -/
def doubledPairing (φ ψ : Matrix J J R) : Matrix (J ⊕ J) (J ⊕ J) R :=
  Matrix.fromBlocks φ (1 - φ * ψ) (1 - ψ * φ) ψ

/-- The differential of a complex plus its dual. -/
def doubledDifferential (d : Matrix J J R) : Matrix (J ⊕ J) (J ⊕ J) R :=
  Matrix.fromBlocks d 0 0 dᴴ

/-- The matrix `[[φ, d⋆], [d, 0]]` of a hermitian chain map to the dual. -/
def chainForm (φ d : Matrix J J R) : Matrix (J ⊕ J) (J ⊕ J) R :=
  Matrix.fromBlocks φ dᴴ d 0

omit [Fintype J] [StarRing R] in
/-- The projection on all points is local of radius zero, so the identity is. -/
theorem isLocal_one (p : J → X) : IsLocal p p 0 (1 : Matrix J J R) :=
  locus_univ (R := R) (p := p) ▸ isLocal_locus (R := R) (p := p) Set.univ

variable [Algebra ℚ R] {p : J → X} {r : ℝ} {d φ ψ : Matrix J J R}

omit [Algebra ℚ R] in
/-- The doubled data form a hermitian pair. -/
theorem hermitianPair_doubled (h : HermitianPair d φ ψ) :
    HermitianPair (doubledDifferential d) (doubledPairing φ ψ)
      (Matrix.fromBlocks ψ (1 - ψ * φ) (1 - φ * ψ) φ) := by
  have hφ : φᴴ = φ := h.star_φ
  have hψ : ψᴴ = ψ := h.star_ψ
  have hc1 : dᴴ * φ = φ * d := h.chain_φ
  have hc2 : d * ψ = ψ * dᴴ := h.chain_ψ
  have hdd : dᴴ * dᴴ = 0 := by rw [← conjTranspose_mul, h.mul_dd, conjTranspose_zero]
  have k1 : φ * d * ψ = φ * ψ * dᴴ := by rw [mul_assoc, hc2, mul_assoc]
  have k2 : ψ * dᴴ * φ = ψ * φ * d := by rw [mul_assoc, hc1, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [doubledDifferential, fromBlocks_multiply, h.mul_dd, hdd, mul_zero, zero_mul,
      add_zero, fromBlocks_zero]
  · simp only [doubledPairing, star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_sub,
      conjTranspose_one, conjTranspose_mul, hφ, hψ]
  · simp only [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_sub,
      conjTranspose_one, conjTranspose_mul, hφ, hψ]
  · simp only [doubledDifferential, doubledPairing, star_eq_conjTranspose,
      fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose,
      fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add, mul_sub, sub_mul, mul_one,
      one_mul]
    congr 1
    all_goals simp only [← mul_assoc, hc1, hc2, k1, k2, sub_zero, add_zero, zero_add]
  · simp only [doubledDifferential, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, conjTranspose_conjTranspose, fromBlocks_multiply, mul_zero, zero_mul,
      add_zero, zero_add, mul_sub, sub_mul, mul_one, one_mul]
    congr 1
    all_goals simp only [← mul_assoc, hc1, hc2, k1, k2, sub_zero, add_zero, zero_add]

omit [Algebra ℚ R] in
/-- With both homotopies `φ ψ φ ≃ φ`, `ψ φ ψ ≃ ψ` the doubled pairing is a hermitian homotopy
equivalence. -/
theorem hermitianEquiv_doubled (h : HermitianPair d φ ψ) {H G : Matrix J J R}
    (hH : φ * ψ * φ - φ = dᴴ * H + H * d) (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ) :
    HermitianEquiv (doubledDifferential d) (doubledPairing φ ψ)
      (Matrix.fromBlocks ψ (1 - ψ * φ) (1 - φ * ψ) φ)
      (Matrix.fromBlocks (-(G * φ)) (G + G) (H + H) (-(φ * G))) := by
  refine ⟨hermitianPair_doubled h, ?_⟩
  have hc1 : dᴴ * φ = φ * d := h.chain_φ
  have hc2 : d * ψ = ψ * dᴴ := h.chain_ψ
  simp only [doubledDifferential, doubledPairing, fromBlocks_multiply, fromBlocks_add, mul_zero,
    zero_mul, add_zero, zero_add, ← fromBlocks_one]
  congr 1
  · have e : ψ * φ * ψ * φ - ψ * φ = d * (G * φ) + G * φ * d := by
      calc ψ * φ * ψ * φ - ψ * φ = (ψ * φ * ψ - ψ) * φ := by rw [sub_mul]
        _ = _ := by rw [hG, add_mul, mul_assoc, mul_assoc G, hc1, ← mul_assoc G]
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_neg, neg_mul, ← mul_assoc] at e ⊢
    rw [sub_eq_iff_eq_add] at e
    rw [e]
    abel
  · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_add, add_mul, ← mul_assoc]
    rw [sub_eq_iff_eq_add] at hG
    rw [hG]
    abel
  · simp only [mul_sub, sub_mul, mul_one, one_mul, mul_add, add_mul, ← mul_assoc]
    rw [sub_eq_iff_eq_add] at hH
    rw [hH]
    abel
  · have e : φ * ψ * φ * ψ - φ * ψ = dᴴ * (φ * G) + φ * G * dᴴ := by
      calc φ * ψ * φ * ψ - φ * ψ = φ * (ψ * φ * ψ - ψ) := by
            simp only [mul_sub, mul_assoc]
        _ = _ := by rw [hG, mul_add, ← mul_assoc φ d, ← hc1, mul_assoc dᴴ, mul_assoc φ G]
    simp only [mul_sub, sub_mul, mul_one, one_mul, mul_neg, neg_mul, ← mul_assoc] at e ⊢
    rw [sub_eq_iff_eq_add] at e
    rw [e]
    abel

/-- The chain form of a hermitian homotopy equivalence has a pseudo-inverse which is local, with
a radius that is a multiple of that of the data. -/
theorem exists_controlledForm {h : Matrix J J R} (hh : HermitianEquiv d φ ψ h) (hr : 0 ≤ r)
    (hd : IsLocal p p r d) (hφ : IsLocal p p r φ) (hψ : IsLocal p p r ψ) (hhl : IsLocal p p r h) :
    ∃ B : Matrix (J ⊕ J) (J ⊕ J) R, star B = B ∧
      chainForm φ d * B * chainForm φ d = chainForm φ d ∧
      B * chainForm φ d * B = B ∧
      IsLocal (Sum.elim p p) (Sum.elim p p) (7 * r) B ∧
      IsLocal (Sum.elim p p) (Sum.elim p p) r (chainForm φ d) := by
  obtain ⟨h', x, hh', hx, hxs, hhom, hTL⟩ := hh.exists_correction
  have hg : IsLocal p p (2 * r) (φ * h - star h * φ) :=
    ((hφ.mul hhl).sub (hhl.conjTranspose.mul hφ)).mono (by linarith)
  have hh'l : IsLocal p p (3 * r) h' := by
    rw [hh']
    exact (hhl.mono (by linarith)).sub (((hψ.mul hg).mono (by linarith)).smul _)
  have hxl : IsLocal p p (3 * r) x := by
    rw [hx]
    exact ((((hhl.conjTranspose.mul hg).mono (by linarith)).sub
      ((hg.mul hhl).mono (by linarith))).smul _).neg
  set A := chainForm φ d with hA
  set B₀ := Matrix.fromBlocks ψ h' h'ᴴ x with hB₀
  have hφs : φᴴ = φ := hh.star_φ
  have hψs : ψᴴ = ψ := hh.star_ψ
  have hAs : star A = A := by
    simp only [hA, chainForm, star_eq_conjTranspose, fromBlocks_conjTranspose, hφs,
      conjTranspose_conjTranspose, conjTranspose_zero]
  have hB₀s : star B₀ = B₀ := by
    simp only [hB₀, star_eq_conjTranspose, fromBlocks_conjTranspose, hψs,
      conjTranspose_conjTranspose, (show xᴴ = x from hxs)]
  have hc1 : dᴴ * φ = φ * d := hh.chain_φ
  have hc2 : d * ψ = ψ * dᴴ := hh.chain_ψ
  have hadj : φ * ψ + h'ᴴ * dᴴ + dᴴ * h'ᴴ = 1 := by
    have := congrArg star hhom
    simpa only [star_add, star_mul, hh.star_φ, hh.star_ψ, star_one, star_eq_conjTranspose] using
      this
  have hABA : A * B₀ * A = A := by
    have f1 : (φ * ψ + dᴴ * h'ᴴ) * φ + (φ * h' + dᴴ * x) * d = φ := by
      have := hTL
      simp only [star_eq_conjTranspose] at this
      simp only [add_mul]
      rw [← add_assoc]
      exact this
    have f2 : (φ * ψ + dᴴ * h'ᴴ) * dᴴ = dᴴ := by
      have e1 : φ * ψ + dᴴ * h'ᴴ = 1 - h'ᴴ * dᴴ := by
        rw [← hadj]
        abel
      rw [e1, sub_mul, one_mul, mul_assoc, ← conjTranspose_mul, hh.mul_dd, conjTranspose_zero,
        mul_zero, sub_zero]
    have f3 : d * ψ * φ + d * h' * d = d := by
      rw [mul_assoc, mul_assoc, ← mul_add]
      have e1 : ψ * φ + h' * d = 1 - d * h' := by
        rw [← hhom]
        abel
      rw [e1, mul_sub, mul_one, ← mul_assoc, hh.mul_dd, zero_mul, sub_zero]
    have f4 : d * ψ * dᴴ = 0 := by rw [mul_assoc, ← hc2, ← mul_assoc, hh.mul_dd, zero_mul]
    simp only [hA, hB₀, chainForm, fromBlocks_multiply, mul_zero, zero_mul, add_zero, f1, f2, f3,
      f4]
  refine ⟨B₀ * A * B₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [star_mul, star_mul, hAs, hB₀s, mul_assoc]
  · calc A * (B₀ * A * B₀) * A = (A * B₀ * A) * B₀ * A := by simp only [mul_assoc]
      _ = A := by rw [hABA, hABA]
  · calc B₀ * A * B₀ * A * (B₀ * A * B₀)
          = B₀ * (A * B₀ * A) * B₀ * A * B₀ := by simp only [mul_assoc]
      _ = B₀ * A * B₀ * A * B₀ := by rw [hABA]
      _ = B₀ * (A * B₀ * A) * B₀ := by simp only [mul_assoc]
      _ = B₀ * A * B₀ := by rw [hABA]
  · have hAl : IsLocal (Sum.elim p p) (Sum.elim p p) r A :=
      isLocal_fromBlocks hφ hd.conjTranspose hd (isLocal_zero r)
    have hBl : IsLocal (Sum.elim p p) (Sum.elim p p) (3 * r) B₀ :=
      isLocal_fromBlocks (hψ.mono (by linarith)) hh'l hh'l.conjTranspose hxl
    exact ((hBl.mul hAl).mul hBl).mono (by linarith)
  · exact isLocal_fromBlocks hφ hd.conjTranspose hd (isLocal_zero r)

omit [Algebra ℚ R] in
/-- The dilation of a local pseudo-inverse pair is an invertible local matrix. -/
theorem exists_isLocalPair_dilation {A B : Matrix J J R} (hA : star A = A) (hB : star B = B)
    (h1 : A * B * A = A) (h2 : B * A * B = B) (hr : 0 ≤ r) (hAl : IsLocal p p r A)
    (hBl : IsLocal p p r B) :
    IsLocalPair (Sum.elim p p) Set.univ (2 * r)
      (Matrix.fromBlocks A (1 - A * B) (1 - B * A) B)
      (Matrix.fromBlocks B (1 - B * A) (1 - A * B) A) := by
  have hone := (isLocal_one (R := R) p).mono (show (0 : ℝ) ≤ 2 * r by linarith)
  have hK : IsLocal p p (2 * r) (1 - A * B) :=
    hone.sub ((hAl.mul hBl).mono (by linarith))
  have hK' : IsLocal p p (2 * r) (1 - B * A) :=
    hone.sub ((hBl.mul hAl).mono (by linarith))
  have hAs : Aᴴ = A := hA
  have hBs : Bᴴ = B := hB
  have e1 : A * (1 - B * A) + (1 - A * B) * A = 0 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h1, sub_self, add_zero]
  have e2 : (1 - B * A) * B + B * (1 - A * B) = 0 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h2, sub_self, add_zero]
  have e3 : A * B + (1 - A * B) * (1 - A * B) = 1 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h1]
    abel
  have e4 : (1 - B * A) * (1 - B * A) + B * A = 1 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, h2]
    abel
  refine ⟨?_, ?_, ?_, ?_, by rw [locus_univ, mul_one], by rw [locus_univ, mul_one],
    isLocal_fromBlocks (hAl.mono (by linarith)) hK hK' (hBl.mono (by linarith)),
    isLocal_fromBlocks (hBl.mono (by linarith)) hK' hK (hAl.mono (by linarith))⟩
  · simp only [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_sub,
      conjTranspose_one, conjTranspose_mul, hAs, hBs]
  · simp only [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_sub,
      conjTranspose_one, conjTranspose_mul, hAs, hBs]
  · rw [locus_univ, fromBlocks_multiply, ← fromBlocks_one, e1, e2, e3, e4]
  · rw [locus_univ, fromBlocks_multiply, ← fromBlocks_one]
    rw [add_comm (B * (1 - A * B)), e2, add_comm ((1 - A * B) * A), e1, add_comm (B * A), e4,
      add_comm ((1 - A * B) * (1 - A * B)), e3]

end TopologicalFour.LTwo
