import Canon.Lemmas.FurtherTheory.StarNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace

/-!
# Finite-dimensional star algebras with a positive involution

In a finite-dimensional complex star algebra in which `a* a = 0` only for `a = 0`, a self-adjoint
element has a spectral decomposition.  If sums of two elements `a* a` have the same property, then
the algebra has a C*-norm.

## Main results

* `TensorCat.exists_spectral_idempotents`: the spectral decomposition.
* `TensorCat.exists_mul_self_eq`: the square root.
* `TensorCat.exists_isCStarNorm`: the C*-norm.
-/

universe u

namespace TensorCat

open Module

variable {A : Type u} [Ring A] [StarRing A]

/-- In a star ring in which `a* a = 0` only for `a = 0`, a normal element `c` with
`c ^ (k + 1) x = 0` satisfies `c x = 0`. -/
theorem mul_eq_zero_of_pow_succ_mul_eq_zero (h : ∀ a : A, star a * a = 0 → a = 0) {c : A}
    (hc : star c * c = c * star c) {x : A} (k : ℕ) (hx : c ^ (k + 1) * x = 0) : c * x = 0 := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    refine ih ?_
    rw [pow_succ', mul_assoc]
    have h0 : c * (c * (c ^ k * x)) = 0 := by
      rw [← mul_assoc c (c ^ k), ← pow_succ', ← mul_assoc c, ← pow_succ', hx]
    generalize c ^ k * x = y at h0
    refine h _ ?_
    have h1 : star c * (c * y) = 0 := by
      refine h _ ?_
      rw [star_mul, star_star, mul_assoc, ← mul_assoc c (star c), ← hc, mul_assoc, h0, mul_zero,
        mul_zero]
    rw [star_mul, mul_assoc, h1, mul_zero]

variable [Algebra ℂ A] [StarModule ℂ A] [FiniteDimensional ℂ A]

/-- The spectral decomposition of the identity for a self-adjoint element `b` of a
finite-dimensional complex star algebra in which `a* a = 0` only for `a = 0`. -/
theorem exists_spectral_idempotents (h : ∀ a : A, star a * a = 0 → a = 0) {b : A}
    (hb : star b = b) :
    ∃ p : ℂ →₀ A, (∀ z, b * p z = z • p z) ∧ p.sum (fun _ x => x) = 1 ∧
      (∀ z, star (p z) = p z) ∧ (∀ z, p z * p z = p z) ∧ (∀ z w, z ≠ w → p z * p w = 0) ∧
      ∀ z, p z ≠ 0 → star z = z := by
  have h1 : (1 : A) ∈ ⨆ z : ℂ, End.eigenspace (LinearMap.mulLeft ℂ b) z := by
    have hle : ∀ z : ℂ, End.maxGenEigenspace (LinearMap.mulLeft ℂ b) z ≤
        End.eigenspace (LinearMap.mulLeft ℂ b) z := by
      intro z x hx
      obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx
      have hmul : LinearMap.mulLeft ℂ b - z • 1 = LinearMap.mulLeft ℂ (b - z • 1) := by
        ext y
        simp [sub_mul]
      rw [hmul, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply] at hk
      have hc : star (b - z • 1) * (b - z • 1) = (b - z • 1) * star (b - z • 1) := by
        rw [star_sub, star_smul, star_one, hb]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
          smul_comm (star z) z]
        abel
      have h2 := mul_eq_zero_of_pow_succ_mul_eq_zero h hc k (x := x) (by
        rw [pow_succ', mul_assoc, hk, mul_zero])
      rw [End.mem_eigenspace_iff, LinearMap.mulLeft_apply]
      rwa [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at h2
    have ht := End.iSup_maxGenEigenspace_eq_top (LinearMap.mulLeft ℂ b)
    exact iSup_mono hle (ht ▸ Submodule.mem_top)
  obtain ⟨p, hp, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  have hp' : ∀ z, b * p z = z • p z := fun z => End.mem_eigenspace_iff.1 (hp z)
  have hstar : ∀ z w, star (p z) * p w ≠ 0 → star z = w := by
    intro z w hzw
    have h2 : star z • (star (p z) * p w) = w • (star (p z) * p w) := by
      rw [← smul_mul_assoc, ← star_smul, ← hp', star_mul, hb, mul_assoc, hp', mul_smul_comm]
    exact smul_left_injective ℂ hzw h2
  have hreal : ∀ z, p z ≠ 0 → star z = z := fun z hz => hstar z z fun h0 => hz (h _ h0)
  have hself : ∀ z, star (p z) = star (p z) * p z := by
    intro z
    have h2 : star (p z) * p.sum (fun _ x => x) = star (p z) * p z := by
      rw [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_eq_single z (fun w _ hw => ?_) (fun hz => ?_)
      · by_contra h3
        refine hw ((hstar z w h3).symm.trans (hreal z fun h4 => h3 ?_))
        rw [h4, star_zero, zero_mul]
      · rw [Finsupp.notMem_support_iff.1 hz, mul_zero]
    rw [← h2, hsum, mul_one]
  have hadj : ∀ z, star (p z) = p z := fun z => by
    conv_rhs => rw [← star_star (p z), hself z, star_mul, star_star, ← hself z]
  refine ⟨p, hp', hsum, hadj, fun z => by simpa only [hadj] using (hself z).symm,
    fun z w hzw => ?_, hreal⟩
  by_contra h2
  refine hzw ((hreal z fun h3 => h2 (by rw [h3, zero_mul])).symm.trans (hstar z w ?_))
  rwa [hadj]

/-- In a finite-dimensional complex star algebra in which `a* a = 0` only for `a = 0`, a
self-adjoint element `b` without negative eigenvalues is the square of a self-adjoint element, and
the operator of multiplication by `b` has a positive sum of eigenvalues unless `b = 0`. -/
theorem exists_mul_self_eq (h : ∀ a : A, star a * a = 0 → a = 0) {b : A} (hb : star b = b)
    (hpos : ∀ (t : ℝ) (p : A), 0 < t → star p = p → p * b * p + (t : ℂ) • (p * p) = 0 → p = 0) :
    (∃ g : A, star g = g ∧ g * g = b) ∧
      ∃ r : ℝ, LinearMap.trace ℂ A (LinearMap.mul ℂ A b) = r ∧ 0 ≤ r ∧ (r = 0 → b = 0) := by
  obtain ⟨p, hp, hsum, hadj, hidem, horth, hreal⟩ := exists_spectral_idempotents h hb
  have hbsum : b = p.sum fun z x => z • x := by
    conv_lhs => rw [← mul_one b, ← hsum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => hp z
  have hre : ∀ z, p z ≠ 0 → (z.re : ℂ) = z := fun z hz => Complex.conj_eq_iff_re.1 (hreal z hz)
  have hnn : ∀ z, p z ≠ 0 → 0 ≤ z.re := by
    intro z hz
    by_contra hneg
    refine hz (hpos (-z.re) (p z) (by linarith) (hadj z) ?_)
    rw [mul_assoc, hp, mul_smul_comm, ← add_smul, Complex.ofReal_neg, hre z hz, add_neg_cancel,
      zero_smul]
  constructor
  · refine ⟨p.sum fun z x => ((√z.re : ℝ) : ℂ) • x, ?_, ?_⟩
    · rw [Finsupp.sum, star_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [star_smul, hadj, Complex.star_def, Complex.conj_ofReal]
    · conv_rhs => rw [hbsum]
      rw [Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single z (fun w _ hw => ?_) fun hz' => absurd hz hz']
      · rw [smul_mul_smul_comm, hidem, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hnn z (Finsupp.mem_support_iff.1 hz)),
          hre z (Finsupp.mem_support_iff.1 hz)]
      · rw [smul_mul_smul_comm, horth z w hw.symm, smul_zero]
  · have hrank : ∀ z, ∃ n : ℕ, LinearMap.trace ℂ A (LinearMap.mul ℂ A (p z)) = n ∧
        (n = 0 → p z = 0) := by
      intro z
      have hi : IsIdempotentElem (LinearMap.mul ℂ A (p z)) := by
        ext x
        simp [← mul_assoc, hidem]
      refine ⟨_, (LinearMap.IsIdempotentElem.isProj_range _ hi).trace, fun h0 => ?_⟩
      have h1 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi
        ((LinearMap.IsIdempotentElem.isProj_range _ hi).trace.trans (by rw [h0, Nat.cast_zero]))
      simpa using LinearMap.congr_fun h1 1
    choose n hn hn0 using hrank
    refine ⟨p.sum fun z _ => z.re * n z, ?_, ?_, fun h0 => ?_⟩
    · conv_lhs => rw [hbsum]
      rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [map_smul, map_smul, hn, Complex.ofReal_mul, hre z (Finsupp.mem_support_iff.1 hz),
        Complex.ofReal_natCast, smul_eq_mul]
    · exact Finset.sum_nonneg fun z hz =>
        mul_nonneg (hnn z (Finsupp.mem_support_iff.1 hz)) (Nat.cast_nonneg _)
    · rw [hbsum]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hz' := Finsupp.mem_support_iff.1 hz
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw =>
        mul_nonneg (hnn w (Finsupp.mem_support_iff.1 hw)) (Nat.cast_nonneg _)).1 h0 z hz
      rcases mul_eq_zero.1 h1 with h2 | h2
      · show z • p z = 0
        rw [← hre z hz', h2, Complex.ofReal_zero, zero_smul]
      · exact absurd (hn0 z (Nat.cast_eq_zero.1 h2)) hz'

/-- A finite-dimensional complex star algebra in which a sum of two squares `a* a + c* c` is zero
only for `a = c = 0` has a C*-norm. -/
theorem exists_isCStarNorm (h : ∀ a c : A, star a * a + star c * c = 0 → a = 0) :
    ∃ N : A → ℝ, FurtherTheory.IsCStarNorm ℂ N := by
  have h1 : ∀ a : A, star a * a = 0 → a = 0 := fun a ha => h a 0 (by rw [ha, mul_zero, add_zero])
  have hsq : ∀ x : A, ∃ r : ℝ, LinearMap.trace ℂ A (LinearMap.mul ℂ A (star x * x)) = r ∧ 0 ≤ r ∧
      (r = 0 → x = 0) := by
    intro x
    have hpos : ∀ (t : ℝ) (p : A), 0 < t → star p = p →
        p * (star x * x) * p + (t : ℂ) • (p * p) = 0 → p = 0 := by
      intro t p ht hp h2
      have h3 := h (((√t : ℝ) : ℂ) • p) (x * p) (by
        rw [star_smul, star_mul, hp, smul_mul_smul_comm, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt ht.le, add_comm, ← h2]
        simp only [mul_assoc])
      exact (smul_eq_zero.1 h3).resolve_left
        (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ht))
    obtain ⟨r, hr, h0, hx⟩ := (exists_mul_self_eq h1 (by rw [star_mul, star_star]) hpos).2
    exact ⟨r, hr, h0, fun h3 => h1 x (hx h3)⟩
  let B : A → A → ℂ := fun x y => LinearMap.trace ℂ A (LinearMap.mul ℂ A (star x * y))
  have hadd : ∀ x y z, B (x + y) z = B x z + B y z := fun x y z => by
    simp only [B, star_add, add_mul, map_add]
  have hadd' : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z => by
    simp only [B, mul_add, map_add]
  have hsmul : ∀ (c : ℂ) (x y : A), B (c • x) y = star c * B x y := fun c x y => by
    simp only [B, star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
  have hsmul' : ∀ (c : ℂ) (x y : A), B x (c • y) = c * B x y := fun c x y => by
    simp only [B, mul_smul_comm, map_smul, smul_eq_mul]
  have him : ∀ x, (B x x).im = 0 := fun x => by
    obtain ⟨r, hr, -⟩ := hsq x
    rw [show B x x = r from hr, Complex.ofReal_im]
  have hsymm : ∀ x y, star (B y x) = B x y := fun x y => by
    have e1 := him (x + y)
    have e2 := him (x + Complex.I • y)
    simp only [hadd, hadd', hsmul, hsmul', Complex.star_def, Complex.conj_I, Complex.add_im,
      Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      him] at e1 e2
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re]
      linarith
    · rw [Complex.star_def, Complex.conj_im]
      linarith
  refine (FurtherTheory.exists_cStarNorm_of_inner (𝕜 := ℂ) (A := A)
    { inner := B
      conj_inner_symm := hsymm
      re_inner_nonneg := fun x => ?_
      add_left := hadd
      smul_left := fun x y c => hsmul c x y
      definite := fun x hx => ?_ } fun a x y => ?_).exists
  · obtain ⟨r, hr, h0, -⟩ := hsq x
    rw [show B x x = r from hr]
    exact h0
  · obtain ⟨r, hr, -, h0⟩ := hsq x
    exact h0 (Complex.ofReal_eq_zero.1 (hr.symm.trans hx))
  · change LinearMap.trace ℂ A (LinearMap.mul ℂ A (star (star a * x) * y)) =
      LinearMap.trace ℂ A (LinearMap.mul ℂ A (star x * (a * y)))
    rw [star_mul, star_star, mul_assoc]

end TensorCat
