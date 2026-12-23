/-
The irreducible representations of SU(2).
-/
import Canon.Lemmas.WittenVolume.IrrepFamily
import Canon.Lemmas.SU2Rep.SU2
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The irreducible representations of `SU(2)`

The representations on binary forms of each degree `n` are irreducible, of degree `n + 1`, and
every irreducible representation of `SU(2)` is equivalent to one of them: the characters span
all powers of the Matrix.trace, and these are dense in the class functions.

* `WittenVolume.binaryForms n`: the representation on binary forms of degree `n`.
* `WittenVolume.isIrrepSystem_binaryForms`: these form a complete system.
-/

open Matrix MeasureTheory Polynomial
open scoped ComplexConjugate

noncomputable section

namespace WittenVolume


/-- The image of the `j`-th monomial of degree `n` under a substitution, dehomogenised. -/
def formPoly (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : ℕ) : ℂ[X] :=
  (C (A 0 0) * X + C (A 1 0)) ^ j * (C (A 0 1) * X + C (A 1 1)) ^ (n - j)

/-- The matrix of a substitution on binary forms of degree `n`. -/
def formMatrix (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun k j => (formPoly n A j).coeff k

/-- The image of a monomial has degree at most `n`. -/
theorem natDegree_formPoly_le (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) {j : ℕ} (hj : j ≤ n) :
    (formPoly n A j).natDegree ≤ n := by
  refine natDegree_mul_le.trans ?_
  have h1 : ∀ (a b : ℂ) (m : ℕ), ((C a * X + C b) ^ m).natDegree ≤ m := fun a b m => by
    refine natDegree_pow_le.trans ?_
    simpa using Nat.mul_le_mul_left m (natDegree_linear_le (a := a) (b := b))
  have := h1 (A 0 0) (A 1 0) j
  have := h1 (A 0 1) (A 1 1) (n - j)
  omega

/-- The image of a monomial is the sum of its coefficients times the monomials. -/
theorem eval_formPoly_eq_sum (n : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin (n + 1)) (t : ℂ) :
    (formPoly n A j).eval t = ∑ k, formMatrix n A k j * t ^ (k : ℕ) := by
  rw [eval_eq_sum_range' (n := n + 1)
    (Nat.lt_succ_of_le (natDegree_formPoly_le n A (Nat.le_of_lt_succ j.2))), Finset.sum_range]
  rfl

/-- Substitutions compose. -/
theorem formMatrix_mul (n : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A 0 1 ≠ 0 ∨ A 1 1 ≠ 0) :
    formMatrix n (A * B) = formMatrix n A * formMatrix n B := by
  ext k j
  have hpoly : formPoly n (A * B) j = ∑ l, C (formMatrix n B l j) * formPoly n A l := by
    refine eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := {t : ℂ | A 0 1 * t + A 1 1 ≠ 0}) ?_ ?_
    · intro t ht
      simp only [Set.mem_ofPred_eq] at ht ⊢
      set s := A 0 1 * t + A 1 1 with hs
      set u := (A 0 0 * t + A 1 0) / s with hu
      have hsu : s * u = A 0 0 * t + A 1 0 := mul_div_cancel₀ _ ht
      have hl : ∀ l : Fin (n + 1), (formPoly n A l).eval t = s ^ n * u ^ (l : ℕ) := fun l => by
        simp only [formPoly, eval_mul, eval_pow, eval_add, eval_C, eval_X]
        rw [← hsu, ← hs, mul_pow, mul_right_comm, ← pow_add,
          Nat.add_sub_cancel' (Nat.le_of_lt_succ l.2)]
      simp only [eval_finsetSum, eval_mul, eval_C, hl]
      have : ∑ l, formMatrix n B l j * (s ^ n * u ^ (l : ℕ)) =
          s ^ n * (formPoly n B j).eval u := by
        rw [eval_formPoly_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this]
      simp only [formPoly, eval_mul, eval_pow, eval_add, eval_C, eval_X, Matrix.mul_apply,
        Fin.sum_univ_two]
      rw [show s ^ n = s ^ (j : ℕ) * s ^ (n - j) by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)],
        mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
        mul_comm s (B 0 0), mul_comm s (B 0 1), mul_assoc, mul_assoc, hsu, hs]
      congr 1 <;> ring
    · refine (Set.Finite.infinite_compl (s := {t : ℂ | A 0 1 * t + A 1 1 = 0}) ?_)
      refine Set.Subsingleton.finite fun x hx y hy => ?_
      rcases eq_or_ne (A 0 1) 0 with h | h
      · simp only [Set.mem_ofPred_eq, h, zero_mul, zero_add] at hx
        exact absurd hx (hA.resolve_left (not_not.2 h))
      · simp only [Set.mem_ofPred_eq] at hx hy
        exact mul_left_cancel₀ h (by linear_combination hx - hy)
  show (formPoly n (A * B) j).coeff k = _
  rw [hpoly, finsetSum_coeff, Matrix.mul_apply]
  simp only [coeff_C_mul]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The identity substitution acts as the identity. -/
theorem formMatrix_one (n : ℕ) : formMatrix n 1 = 1 := by
  ext k j
  simp [formMatrix, formPoly, Matrix.one_apply, coeff_X_pow, Fin.ext_iff]

/-- The representation of `SU(2)` on binary forms of degree `n`. -/
def binaryForms (n : ℕ) : (specialUnitaryGroup (Fin 2) ℂ) →* Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
    where
  toFun A := formMatrix n A.1
  map_one' := formMatrix_one n
  map_mul' A B := by
    refine formMatrix_mul n A.1 B.1 ?_
    by_contra! h
    obtain ⟨h11, -, hn⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff A.1).1 A.2
    rw [h.2] at h11
    rw [h.1, (map_eq_zero (starRingEnd ℂ)).1 h11.symm] at hn
    simp at hn

/-- The representation on binary forms is continuous. -/
theorem continuous_binaryForms (n : ℕ) : Continuous (binaryForms n) := by
  refine continuous_matrix fun k j => ?_
  show Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => (formPoly n A.1 j).coeff k
  have hval : ∀ a b : Fin 2, Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => A.1 a b := fun a
      b =>
    continuous_subtype_val.matrix_elem a b
  have hlin : ∀ (a b c e : Fin 2) (i : ℕ),
      Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => (C (A.1 a b) * X + C (A.1 c e)).coeff i
          := fun a b c e i => by
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    refine Continuous.add ((hval a b).mul continuous_const) ?_
    split_ifs
    · exact hval c e
    · exact continuous_const
  have hmul : ∀ p q : (specialUnitaryGroup (Fin 2) ℂ) → ℂ[X], (∀ i, Continuous fun A => (p A).coeff
      i) →
      (∀ i, Continuous fun A => (q A).coeff i) → ∀ i, Continuous fun A => (p A * q A).coeff i := by
    intro p q hp hq i
    simp only [coeff_mul]
    exact continuous_finsetSum _ fun x _ => (hp _).mul (hq _)
  have hpow : ∀ p : (specialUnitaryGroup (Fin 2) ℂ) → ℂ[X], (∀ i, Continuous fun A => (p A).coeff
      i) →
      ∀ m i, Continuous fun A => ((p A) ^ m).coeff i := by
    intro p hp m
    induction m with
    | zero => intro i; simp only [pow_zero]; exact continuous_const
    | succ m ih =>
      intro i
      simp only [pow_succ]
      exact hmul _ _ ih hp i
  exact hmul _ _ (hpow _ (hlin 0 0 1 0) _) (hpow _ (hlin 0 1 1 1) _) _

/-- A diagonal element acts on the monomials by scalars. -/
theorem binaryForms_su2Diag (n : ℕ) (z : ℂ) (hz : Complex.normSq z = 1) :
    binaryForms n (SU2Rep.su2Diag z hz) =
      Matrix.diagonal fun j : Fin (n + 1) => z ^ (j : ℕ) * conj z ^ (n - j) := by
  ext k j
  have h : formPoly n (SU2Rep.su2Diag z hz).1 j =
      C (z ^ (j : ℕ) * conj z ^ (n - j)) * X ^ (j : ℕ) := by
    simp [formPoly, SU2Rep.su2Diag, SU2Rep.su2Mk, mul_pow]
    ring
  show (formPoly n (SU2Rep.su2Diag z hz).1 j).coeff k = _
  rw [h, coeff_C_mul, coeff_X_pow, Matrix.diagonal_apply]
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj, Fin.val_ne_of_ne hkj]

/-- The element of `SU(2)` rotating by an angle `θ` in the real plane. -/
def rotationElement (θ : ℝ) : (specialUnitaryGroup (Fin 2) ℂ) :=
  SU2Rep.su2Mk (Real.cos θ) (-Real.sin θ) (by
    rw [Complex.normSq_neg, Complex.normSq_ofReal, Complex.normSq_ofReal]
    exact_mod_cast (by rw [← sq, ← sq]; exact Real.cos_sq_add_sin_sq θ :
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1))

/-- The representation on binary forms is irreducible. -/
theorem matrixIrrep_binaryForms (n : ℕ) : MatrixIrrep (binaryForms n) := by
  refine ⟨n.succ_pos, continuous_binaryForms n, fun W hW => ?_⟩
  set z : ℂ := Complex.exp (Real.pi * Complex.I / (n + 1)) with hzdef
  have hz : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hzdef,
      show (Real.pi : ℂ) * Complex.I / (n + 1) = ((Real.pi / (n + 1) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]
  let w : Fin (n + 1) → ℂ := fun j => z ^ (j : ℕ) * conj z ^ (n - j)
  have hw : Function.Injective w := by
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hprim : IsPrimitiveRoot (z ^ 2) (n + 1) := by
      have h := Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
      rw [← Complex.exp_nat_mul]
      convert h using 2
      push_cast
      ring
    have hconj : z * conj z = 1 := by rw [Complex.mul_conj, hz, Complex.ofReal_one]
    have hform : ∀ j : Fin (n + 1), w j * z ^ n = (z ^ 2) ^ (j : ℕ) := fun j => by
      have hn : z ^ n = z ^ (j : ℕ) * z ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)]
      show z ^ (j : ℕ) * conj z ^ (n - j) * z ^ n = _
      rw [hn, show z ^ (j : ℕ) * conj z ^ (n - j) * (z ^ (j : ℕ) * z ^ (n - j)) =
        z ^ (j : ℕ) * z ^ (j : ℕ) * (z * conj z) ^ (n - j) by rw [mul_pow]; ring,
        hconj, one_pow, mul_one, ← pow_mul, ← pow_add, two_mul]
    intro i j hij
    have := congrArg (· * z ^ n) hij
    simp only [hform] at this
    exact Fin.ext (hprim.pow_inj i.2 j.2 this)
  have hproj : ∀ v ∈ W, ∀ k, Pi.single k (v k) ∈ W := by
    intro v hv k
    have hD : ∀ i : ℕ, (fun l => w l ^ i * v l) ∈ W := by
      intro i
      induction i with
      | zero => simpa using hv
      | succ i ih =>
        convert hW (SU2Rep.su2Diag z hz) _ ih using 1
        ext l
        rw [binaryForms_su2Diag, Matrix.mulVec_diagonal, pow_succ]
        simp only [w]
        ring
    let q : ℂ[X] := Lagrange.basis Finset.univ w k
    have hq : ∀ l, q.eval (w l) = if k = l then 1 else 0 := by
      intro l
      split_ifs with h
      · subst h
        exact Lagrange.eval_basis_self hw.injOn (Finset.mem_univ _)
      · exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)
    have : Pi.single k (v k) = ∑ i ∈ Finset.range (q.natDegree + 1),
        q.coeff i • fun l => w l ^ i * v l := by
      ext l
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
        ← eval_eq_sum_range, hq]
      by_cases h : k = l
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [this]
    exact W.sum_mem fun i _ => W.smul_mem _ (hD i)
  rcases eq_or_ne W ⊥ with h | h
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := W.ne_bot_iff.1 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
  have hbasis : ∀ k (a : ℂ), a ≠ 0 → Pi.single k a ∈ W → Pi.single k (1 : ℂ) ∈ W := fun k a ha h =>
      by
    have := W.smul_mem a⁻¹ h
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ ha] at this
  have hej : Pi.single j (1 : ℂ) ∈ W := hbasis j (v j) hj (hproj v hv j)
  set θ : ℝ := Real.pi / 4 with hθ
  have hc : (Real.cos θ : ℂ) ≠ 0 := by
    rw [hθ, Real.cos_pi_div_four, Complex.ofReal_ne_zero]; positivity
  have hs : (Real.sin θ : ℂ) ≠ 0 := by
    rw [hθ, Real.sin_pi_div_four, Complex.ofReal_ne_zero]; positivity
  have hrot : ∀ i k : Fin (n + 1), (binaryForms n (rotationElement θ) *ᵥ Pi.single i 1) k =
      ((C (Real.cos θ : ℂ) * X + C (Real.sin θ : ℂ)) ^ (i : ℕ) *
        (C (-(Real.sin θ : ℂ)) * X + C (Real.cos θ : ℂ)) ^ (n - i)).coeff k := by
    intro i k
    rw [Matrix.mulVec_single_one]
    simp [binaryForms, formMatrix, formPoly, rotationElement, SU2Rep.su2Mk, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
  have htop : Pi.single (Fin.last n) (1 : ℂ) ∈ W := by
    refine hbasis _ _ ?_ (hproj _ (hW (rotationElement θ) _ hej) (Fin.last n))
    rw [hrot, Fin.val_last]
    conv => arg 1; arg 2; rw [← Nat.add_sub_cancel' (Nat.le_of_lt_succ j.2)]
    have hdeg : ∀ (a b : ℂ) (m : ℕ), ((C a * X + C b) ^ m).natDegree ≤ m := fun a b m => by
      refine natDegree_pow_le.trans ?_
      simpa using Nat.mul_le_mul_left m (natDegree_linear_le (a := a) (b := b))
    have hlead : ∀ (a b : ℂ) (m : ℕ), ((C a * X + C b) ^ m).coeff m = a ^ m := fun a b m => by
      simpa using coeff_pow_of_natDegree_le (m := m) (n := 1)
        (natDegree_linear_le (a := a) (b := b))
    rw [coeff_mul_add_eq_of_natDegree_le (hdeg _ _ _) (hdeg _ _ _), hlead, hlead]
    exact mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ (neg_ne_zero.2 hs))
  have hall : ∀ k, Pi.single k (1 : ℂ) ∈ W := by
    intro k
    refine hbasis _ _ ?_ (hproj _ (hW (rotationElement θ) _ htop) k)
    rw [hrot, Fin.val_last, Nat.sub_self, pow_zero, mul_one, add_pow, finsetSum_coeff]
    have hterm : ∀ (c e : ℂ) (l m a : ℕ), ((C c * X) ^ l * C e ^ m * (a : ℂ[X])).coeff k =
        if (k : ℕ) = l then c ^ l * e ^ m * a else 0 := fun c e l m a => by
      rw [show (C c * X) ^ l * C e ^ m * (a : ℂ[X]) = C (c ^ l * e ^ m * a) * X ^ l by
        simp [mul_pow]; ring, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_range, k.2, if_true]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hs)) ?_
    exact Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_of_lt_succ k.2)).ne'
  refine eq_top_iff.2 fun u _ => ?_
  rw [← Finset.univ_sum_single u]
  refine W.sum_mem fun k _ => ?_
  have := W.smul_mem (u k) (hall k)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this

/-- The recursion of the characters on binary forms. -/
theorem trace_mul_trace_binaryForms (n : ℕ) (A : (specialUnitaryGroup (Fin 2) ℂ)) :
    A.1.trace * (binaryForms (n + 1) A).trace =
      (binaryForms (n + 2) A).trace + (binaryForms n A).trace := by
  obtain ⟨g, hg⟩ := SU2Rep.exists_conj_eq_su2Diag A
  set z := SU2Rep.upperEigenvalue A with hzdef
  have hz := SU2Rep.normSq_upperEigenvalue A
  rw [← hzdef] at hz
  have hA : A = g⁻¹ * SU2Rep.su2Diag z hz * g := by rw [← hg]; group
  have hfun : ∀ m, (binaryForms m A).trace =
      ∑ j ∈ Finset.range (m + 1), z ^ j * conj z ^ (m - j) := fun m => by
    rw [hA, map_mul, trace_mul_comm, ← map_mul, mul_inv_cancel_left, binaryForms_su2Diag,
      Matrix.trace_diagonal, Finset.sum_range]
  have htr : A.1.trace = z + conj z := by
    have := ((SU2Rep.isConj_iff_trace_eq A (SU2Rep.su2Diag z hz)).1 (isConj_iff.2 ⟨g, hg⟩))
    rw [this]
    simp [SU2Rep.su2Diag, SU2Rep.su2Mk, Matrix.trace_fin_two]
  rw [htr, hfun, hfun, hfun]
  have hconj : conj z * z = 1 := by rw [mul_comm, Complex.mul_conj, hz, Complex.ofReal_one]
  have hrec : ∀ m, ∑ j ∈ Finset.range (m + 2), z ^ j * conj z ^ (m + 1 - j) =
      z * ∑ j ∈ Finset.range (m + 1), z ^ j * conj z ^ (m - j) + conj z ^ (m + 1) := fun m => by
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, one_mul, Nat.sub_zero, add_left_inj]
    exact Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ, pow_succ]; ring
  rw [hrec (n + 1), hrec n, add_mul, mul_add, mul_add, ← mul_assoc (conj z), hconj, one_mul,
    ← pow_succ' (conj z)]
  ring

/-- Every power of the trace is a combination of characters on binary forms. -/
theorem trace_pow_mem_span (k : ℕ) :
    (fun A : (specialUnitaryGroup (Fin 2) ℂ) => A.1.trace ^ k) ∈
      Submodule.span ℂ (Set.range fun n => fun A : (specialUnitaryGroup (Fin 2) ℂ) => (binaryForms
          n A).trace) := by
  set S := Submodule.span ℂ (Set.range fun n => fun A : (specialUnitaryGroup (Fin 2) ℂ) =>
      (binaryForms n A).trace) with hS
  have h1 : ∀ n, (fun A : (specialUnitaryGroup (Fin 2) ℂ) => (binaryForms n A).trace) ∈ S := fun n
      =>
    Submodule.subset_span ⟨n, rfl⟩
  have hone : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), (binaryForms 1 A).trace = A.1.trace := fun A
      => by
    simp [binaryForms, formMatrix, formPoly, Matrix.trace, Fin.sum_univ_two, coeff_C, coeff_X,
      add_comm]
  have hzero : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), (binaryForms 0 A).trace = 1 := fun A => by
    simp [binaryForms, formMatrix, formPoly, Matrix.trace]
  have hstab : ∀ f ∈ S, (fun A : (specialUnitaryGroup (Fin 2) ℂ) => A.1.trace * f A) ∈ S := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      cases n with
      | zero => simpa [hzero, ← hone] using h1 1
      | succ n =>
        simp only [trace_mul_trace_binaryForms]
        exact S.add_mem (h1 (n + 2)) (h1 n)
    | zero => simp only [Pi.zero_apply, mul_zero]; exact S.zero_mem
    | add f g _ _ hf hg => simp only [Pi.add_apply, mul_add]; exact S.add_mem hf hg
    | smul c f _ hf =>
      convert S.smul_mem c hf using 1
      ext A
      simp [mul_left_comm]
  induction k with
  | zero => simpa [hzero] using h1 0
  | succ k ih =>
    convert hstab _ ih using 1
    ext A
    rw [pow_succ']

/-- A conjugation invariant continuous function on `SU(2)` is a continuous function of the
trace. -/
theorem exists_comp_trace {f : (specialUnitaryGroup (Fin 2) ℂ) → ℝ} (hf : Continuous f)
    (hinv : ∀ g A, f (g * A * g⁻¹) = f A) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ A : (specialUnitaryGroup (Fin 2) ℂ), f A = F A.1.trace.re := by
  let a : ℝ → ℂ := fun x => (max (-1) (min 1 (x / 2)) : ℝ) +
    Real.sqrt (1 - max (-1) (min 1 (x / 2)) ^ 2) * Complex.I
  have hsq : ∀ x : ℝ, 0 ≤ 1 - max (-1) (min 1 (x / 2)) ^ 2 := fun x => by
    have h1 : max (-1) (min 1 (x / 2)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have h2 : -1 ≤ max (-1) (min 1 (x / 2)) := le_max_left _ _
    nlinarith
  have ha : ∀ x, Complex.normSq (a x) = 1 := fun x => by
    rw [Complex.normSq_apply]
    simp [a, ← sq, Real.sq_sqrt (hsq x)]
  let R : ℝ → (specialUnitaryGroup (Fin 2) ℂ) := fun x => SU2Rep.su2Diag (a x) (ha x)
  have hac : Continuous a := by fun_prop
  have hR : Continuous R := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;> simp
    · exact hac
    all_goals first | exact continuous_const | exact Complex.continuous_conj.comp hac
  refine ⟨fun x => f (R x), hf.comp hR, fun A => ?_⟩
  have hc : IsConj A (R A.1.trace.re) := by
    rw [SU2Rep.isConj_iff_re_eq, SU2Rep.trace_su2, Complex.ofReal_re]
    have := SU2Rep.re_sq_le_one A
    simp only [R, SU2Rep.su2Diag, SU2Rep.su2Mk, a]
    simp
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  obtain ⟨g, hg⟩ := isConj_iff.1 hc
  show f A = f (R A.1.trace.re)
  rw [← hg, hinv]

variable [CompactSpace (specialUnitaryGroup (Fin 2) ℂ)] [IsTopologicalGroup
    (specialUnitaryGroup (Fin 2) ℂ)] [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)] [BorelSpace
    (specialUnitaryGroup (Fin 2) ℂ)]
  (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

include μ in
/-- The representations on binary forms are a complete system of irreducible representations of
`SU(2)`. -/
theorem isIrrepSystem_binaryForms : IsIrrepSystem (d := fun n => n + 1) binaryForms := by
  refine ⟨matrixIrrep_binaryForms, fun i j h => by simpa using h.degree_eq, fun k σ hσ => ?_⟩
  by_contra! hne
  let Φ : (specialUnitaryGroup (Fin 2) ℂ) → ℂ := fun A => (σ A).trace
  have hΦ : Continuous Φ := hσ.continuous.matrix_trace
  have horth : ∀ n, ∫ A, (binaryForms n A).trace * (σ A⁻¹).trace ∂μ = 0 := fun n =>
    (matrixIrrep_binaryForms n).integral_trace_mul_trace_inv_eq_zero μ hσ
      fun M hM hb => hne n ⟨M, hM, hb⟩
  have hΦi : Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => (σ A⁻¹).trace := hΦ.comp
      continuous_inv
  have hint : ∀ u : (specialUnitaryGroup (Fin 2) ℂ) → ℂ, Continuous u → Integrable (fun A => u A *
      (σ A⁻¹).trace) μ :=
    fun u hu => (hu.mul hΦi).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspan : ∀ f ∈ Submodule.span ℂ
      (Set.range fun n => fun A : (specialUnitaryGroup (Fin 2) ℂ) => (binaryForms n A).trace),
      Continuous f ∧ ∫ A, f A * (σ A⁻¹).trace ∂μ = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨n, rfl⟩ := hf
      exact ⟨(continuous_binaryForms n).matrix_trace, horth n⟩
    | zero => exact ⟨continuous_const, by simp⟩
    | add f g _ _ hf hg =>
      refine ⟨hf.1.add hg.1, ?_⟩
      simp only [Pi.add_apply, add_mul]
      rw [integral_add (hint f hf.1) (hint g hg.1), hf.2, hg.2, add_zero]
    | smul c f _ hf =>
      refine ⟨hf.1.const_smul c, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hf.2, mul_zero]
  have hpoly : ∀ p : ℝ[X], ∫ A, ((p.eval A.1.trace.re : ℝ) : ℂ) * (σ A⁻¹).trace ∂μ = 0 := by
    intro p
    have hexp : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), ((p.eval A.1.trace.re : ℝ) : ℂ) =
        ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * A.1.trace ^ i := fun A => by
      rw [eval_eq_sum_range, SU2Rep.trace_su2, Complex.ofReal_re]
      push_cast
      rfl
    have hc : ∀ i, Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => (p.coeff i : ℂ) *
        A.1.trace ^ i := fun i =>
      continuous_const.mul (continuous_subtype_val.matrix_trace.pow i)
    simp only [hexp, Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => hint _ (hc i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc]
    rw [integral_const_mul, (hspan _ (trace_pow_mem_span i)).2, mul_zero]
  have hclass : ∀ F : ℝ → ℝ, Continuous F →
      ∫ A, ((F A.1.trace.re : ℝ) : ℂ) * (σ A⁻¹).trace ∂μ = 0 := by
    intro F hF
    refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _))
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 F hF.continuousOn
      (ε / ((k : ℝ) + 1)) (by positivity)
    have hmem : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), A.1.trace.re ∈ Set.Icc (-2 : ℝ) 2 := fun A
        => by
      rw [SU2Rep.trace_su2, Complex.ofReal_re]
      have := SU2Rep.re_sq_le_one A
      constructor <;> nlinarith
    have hcF : Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => ((F A.1.trace.re : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.comp
        (Complex.continuous_re.comp continuous_subtype_val.matrix_trace))
    have hcp : Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => ((p.eval A.1.trace.re : ℝ) :
        ℂ) :=
      Complex.continuous_ofReal.comp (p.continuous.comp
        (Complex.continuous_re.comp continuous_subtype_val.matrix_trace))
    rw [← sub_zero (∫ A, _ ∂μ), ← hpoly p, ← integral_sub (hint _ hcF) (hint _ hcp), zero_add]
    refine (norm_integral_le_of_norm_le_const (C := ε) (.of_forall fun A => ?_)).trans (by simp)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_sub_comm]
    refine (mul_le_mul (hp _ (hmem A)).le (norm_trace_le hσ.continuous _) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hconj : ∀ g A : (specialUnitaryGroup (Fin 2) ℂ), Φ (g * A * g⁻¹) = Φ A := fun g A => by
    show (σ (g * A * g⁻¹)).trace = (σ A).trace
    rw [map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨F₁, hF₁, hre⟩ := exists_comp_trace (f := fun A => (Φ A).re)
    (Complex.continuous_re.comp hΦ) fun g A => by simp only [hconj]
  obtain ⟨F₂, hF₂, him⟩ := exists_comp_trace (f := fun A => (Φ A).im)
    (Complex.continuous_im.comp hΦ) fun g A => by simp only [hconj]
  have h1 := hσ.integral_trace_mul_trace_inv μ
  have hsplit : ∀ A : (specialUnitaryGroup (Fin 2) ℂ), (σ A).trace * (σ A⁻¹).trace =
      ((F₁ A.1.trace.re : ℝ) : ℂ) * (σ A⁻¹).trace +
        Complex.I * (((F₂ A.1.trace.re : ℝ) : ℂ) * (σ A⁻¹).trace) := fun A => by
    rw [← hre, ← him, ← mul_assoc, ← add_mul, mul_comm Complex.I, Complex.re_add_im]
  have hcF : ∀ F : ℝ → ℝ, Continuous F → Continuous fun A : (specialUnitaryGroup (Fin 2) ℂ) => ((F
      A.1.trace.re : ℝ) : ℂ) :=
    fun F hF => Complex.continuous_ofReal.comp (hF.comp
      (Complex.continuous_re.comp continuous_subtype_val.matrix_trace))
  simp only [hsplit] at h1
  rw [integral_add (hint _ (hcF _ hF₁)) ((hint _ (hcF _ hF₂)).const_mul _), integral_const_mul,
    hclass _ hF₁, hclass _ hF₂, mul_zero, add_zero] at h1
  exact zero_ne_one h1

end WittenVolume
