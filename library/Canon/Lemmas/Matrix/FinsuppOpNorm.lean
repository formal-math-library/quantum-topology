import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.Matrix.PerronSchur
import Canon.Lemmas.PerronFrobenius.Basic

/-!
# The `ℓ²` operator norm of a kernel, computed on finitely supported vectors

For a real kernel `A : V → V → ℝ` on an arbitrary index type, the least upper bound over all
finitely supported real vectors `x` with square sum at most `1` of the `ℓ²` length of `A x`,
taken in `[0, ∞]`, is the operator norm of `A` on `ℓ²(V)` when `A` is bounded there, and `∞`
otherwise. This file collects facts about that least upper bound. No name is given to it: every
statement takes an extended nonnegative real `N` together with a proof `hN` that `N` is the least
upper bound written out, so that the statements apply, by unfolding, to any definition of this
shape.

## Main results

* `FinsuppOpNorm.le_ofReal_iff`: `N ≤ ofReal c` exactly when `c` bounds `A` on finitely supported
  vectors; `FinsuppOpNorm.le_ofReal_iff_complex`: the same with complex vectors.
* `FinsuppOpNorm.ofReal_le`, `FinsuppOpNorm.ofReal_le_of_forall_lt`, `FinsuppOpNorm.eq_top_iff`:
  lower bounds.
* `FinsuppOpNorm.le_ofReal_of_pos`, `FinsuppOpNorm.eq_ofReal_of_pos_eigenvector`: Schur's test
  and the value at a strictly positive eigenvector.
* `FinsuppOpNorm.eq_ofReal_l2_opNorm`: on a finite index type, `N` is Mathlib's `ℓ²` operator
  norm of the matrix; `FinsuppOpNorm.exists_eq_ofReal_eigenvalues`: for a symmetric matrix with
  entries `≥ 0` it is the largest eigenvalue.
* `FinsuppOpNorm.eq_ofReal_opNorm_lp`: `N` is the norm of any bounded operator on `ℓ²(V)` whose
  matrix is `A`.
* `FinsuppOpNorm.le_of_embedding`: monotonicity along injections of index types.
-/

open scoped ENNReal
open Matrix

namespace FinsuppOpNorm

variable {V : Type*}

/-! ### Finite sums of real numbers -/

/-- A nonnegative power `S ^ (1 / 2)` is at most `ofReal c` exactly when `S ≤ ofReal (c ^ 2)`. -/
theorem rpow_half_le_ofReal_iff (S : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c) :
    S ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal c ↔ S ≤ ENNReal.ofReal (c ^ 2) := by
  have h2 : ENNReal.ofReal c = (ENNReal.ofReal (c ^ 2)) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hc]
  rw [h2, ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 1 / 2)]

/-- A sum of extended nonnegative reals of the form `ofReal (a w ^ 2)` is at most `ofReal b`
exactly when all its finite partial sums of real numbers are at most `b`. -/
theorem tsum_ofReal_sq_le_iff (a : V → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∑' w, ENNReal.ofReal (a w ^ 2) ≤ ENNReal.ofReal b ↔ ∀ t : Finset V, ∑ w ∈ t, a w ^ 2 ≤ b := by
  rw [ENNReal.tsum_eq_iSup_sum, iSup_le_iff]
  refine forall_congr' fun t => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ => sq_nonneg (a w), ENNReal.ofReal_le_ofReal_iff hb]

/-- Sums of a function over the support of a finitely supported vector that vanishes outside a
finite set `s` may be taken over `s`. -/
theorem sum_support_eq_sum (y : V →₀ ℝ) (s : Finset V) (hs : y.support ⊆ s) (g : V → ℝ → ℝ)
    (hg : ∀ v, g v 0 = 0) : ∑ v ∈ y.support, g v (y v) = ∑ v ∈ s, g v (y v) :=
  Finset.sum_subset hs fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, hg]

/-- The homogeneous form of a bound on the unit ball of finitely supported vectors. -/
theorem forall_unit_iff (A : V → V → ℝ) (c : ℝ) :
    (∀ x : V →₀ ℝ, ∑ v ∈ x.support, x v ^ 2 ≤ 1 →
      ∀ t : Finset V, ∑ w ∈ t, (∑ v ∈ x.support, A w v * x v) ^ 2 ≤ c ^ 2) ↔
    ∀ (s t : Finset V) (x : V → ℝ),
      ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2 := by
  classical
  constructor
  · intro h s t x
    set r : ℝ := ∑ v ∈ s, x v ^ 2 with hr
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun v _ => sq_nonneg (x v)
    rcases hr0.eq_or_lt with h0 | hpos
    · have hx : ∀ v ∈ s, x v = 0 := fun v hv => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (x v)).mp h0.symm v hv
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
      rw [← h0, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun w _ => ?_)
      rw [Finset.sum_eq_zero fun v hv => by rw [hx v hv, mul_zero]]
      norm_num
    · set y : V →₀ ℝ := Finsupp.onFinset s (fun v => if v ∈ s then x v / Real.sqrt r else 0)
        (fun v hv => by by_contra hvs; exact hv (if_neg hvs)) with hy
      have hys : y.support ⊆ s := Finsupp.support_onFinset_subset
      have hyv : ∀ v ∈ s, y v = x v / Real.sqrt r := fun v hv => by
        simp [hy, Finsupp.onFinset_apply, hv]
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
      have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have h1 : ∑ v ∈ y.support, y v ^ 2 ≤ 1 := by
        rw [sum_support_eq_sum y s hys (fun _ a => a ^ 2) (fun _ => by norm_num)]
        rw [Finset.sum_congr rfl fun v hv => by rw [hyv v hv, div_pow, hsq]]
        rw [← Finset.sum_div, ← hr, div_self hpos.ne']
      have h2 := h y h1 t
      have h3 : ∀ w, ∑ v ∈ y.support, A w v * y v = (∑ v ∈ s, A w v * x v) / Real.sqrt r := by
        intro w
        rw [sum_support_eq_sum y s hys (fun v a => A w v * a) (fun _ => mul_zero _)]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun v hv => by rw [hyv v hv, mul_div_assoc]
      simp only [h3, div_pow, hsq] at h2
      rw [← Finset.sum_div, div_le_iff₀ hpos] at h2
      exact h2
  · intro h x hx t
    calc ∑ w ∈ t, (∑ v ∈ x.support, A w v * x v) ^ 2
        ≤ c ^ 2 * ∑ v ∈ x.support, x v ^ 2 := h x.support t x
      _ ≤ c ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg c)
      _ = c ^ 2 := mul_one _

/-- A real kernel satisfies the finite-sum bounds with the constant `c` on real vectors exactly
when it satisfies them on complex vectors. -/
theorem forall_complex_iff (A : V → V → ℝ) (c : ℝ) :
    (∀ (s t : Finset V) (z : V → ℂ),
      ∑ w ∈ t, ‖∑ v ∈ s, (A w v : ℂ) * z v‖ ^ 2 ≤ c ^ 2 * ∑ v ∈ s, ‖z v‖ ^ 2) ↔
    ∀ (s t : Finset V) (x : V → ℝ),
      ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2 := by
  constructor
  · intro h s t x
    have := h s t fun v => (x v : ℂ)
    simpa [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real] using this
  · intro h s t z
    have h1 : ∀ w, ‖∑ v ∈ s, (A w v : ℂ) * z v‖ ^ 2
        = (∑ v ∈ s, A w v * (z v).re) ^ 2 + (∑ v ∈ s, A w v * (z v).im) ^ 2 := fun w => by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
      simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    have h2 : ∀ v, ‖z v‖ ^ 2 = (z v).re ^ 2 + (z v).im ^ 2 := fun v => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [h1, h2, Finset.sum_add_distrib, mul_add]
    exact add_le_add (h s t fun v => (z v).re) (h s t fun v => (z v).im)

/-- Bounds for a kernel `B` on `W` pass to a kernel `A` on `V` with entries `≥ 0` that is
dominated by `B` along an injection `f` of index types. -/
theorem forall_of_embedding {W : Type*} (A : V → V → ℝ) (B : W → W → ℝ) (f : V ↪ W)
    (hA : ∀ v w, 0 ≤ A v w) (hAB : ∀ v w, A v w ≤ B (f v) (f w)) (c : ℝ)
    (h : ∀ (s t : Finset W) (y : W → ℝ),
      ∑ w ∈ t, (∑ v ∈ s, B w v * y v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, y v ^ 2)
    (s t : Finset V) (x : V → ℝ) :
    ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2 := by
  classical
  set y : W → ℝ := Function.extend f (fun v => |x v|) 0 with hy
  have hyf : ∀ v, y (f v) = |x v| := fun v => f.injective.extend_apply _ _ v
  have h1 := h (s.map f) (t.map f) y
  simp only [Finset.sum_map, hyf, sq_abs] at h1
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) h1
  have h2 : |∑ v ∈ s, A w v * x v| ≤ ∑ v ∈ s, B (f w) (f v) * |x v| :=
    calc |∑ v ∈ s, A w v * x v| ≤ ∑ v ∈ s, |A w v * x v| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v ∈ s, A w v * |x v| :=
          Finset.sum_congr rfl fun v _ => by rw [abs_mul, abs_of_nonneg (hA w v)]
      _ ≤ ∑ v ∈ s, B (f w) (f v) * |x v| :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hAB w v) (abs_nonneg _)
  exact sq_le_sq' (neg_le_of_abs_le h2) (le_of_abs_le h2)

/-! ### Symmetric matrices with entries `≥ 0` -/

section Spectral

variable [Fintype V] [DecidableEq V]

open scoped Matrix.Norms.L2Operator

/-- A real symmetric matrix all of whose eigenvalues have absolute value at most `ρ` has `ℓ²`
operator norm at most `ρ`. -/
theorem l2_opNorm_le_of_abs_eigenvalues_le (B : Matrix V V ℝ) (hH : B.IsHermitian) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (h : ∀ i, |hH.eigenvalues i| ≤ ρ) : ‖B‖ ≤ ρ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hρ fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp ?_
  rw [mul_pow, ← hH.eigenvectorBasis.sum_sq_norm_inner_right,
    ← hH.eigenvectorBasis.sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hT : Bᵀ = B := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hH
  have key : inner ℝ (hH.eigenvectorBasis i) (toEuclideanCLM (n := V) (𝕜 := ℝ) B x)
      = hH.eigenvalues i * inner ℝ (hH.eigenvectorBasis i) x := by
    rw [Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT,
      hH.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [key, norm_mul, mul_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (sq_nonneg _)

/-- The `ℓ²` operator norm of a real matrix is at least the absolute value of any real
eigenvalue. -/
theorem abs_le_l2_opNorm (B : Matrix V V ℝ) (x : V → ℝ) (hx : x ≠ 0) (mu : ℝ)
    (h : B *ᵥ x = mu • x) : |mu| ≤ ‖B‖ := by
  have hx0 : (WithLp.toLp 2 x : EuclideanSpace ℝ V) ≠ 0 := by
    intro h0
    apply hx
    ext i
    simpa using congrArg (fun w : EuclideanSpace ℝ V => w i) h0
  have h1 := (toEuclideanCLM (n := V) (𝕜 := ℝ) B).le_opNorm (WithLp.toLp 2 x)
  rw [Matrix.toEuclideanCLM_toLp, h, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    Matrix.l2_opNorm_toEuclideanCLM] at h1
  exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr hx0)

/-- **Largest eigenvalue.** A real symmetric matrix `B` with entries `≥ 0` on a finite nonempty
index type has an eigenvalue, in Mathlib's enumeration, that is at least every other eigenvalue
and equals the `ℓ²` operator norm of `B`. -/
theorem exists_eigenvalues_eq_l2_opNorm [Nonempty V] (B : Matrix V V ℝ) (hB : ∀ i j, 0 ≤ B i j)
    (hH : B.IsHermitian) :
    ∃ i, hH.eigenvalues i = ‖B‖ ∧ ∀ j, hH.eigenvalues j ≤ hH.eigenvalues i := by
  obtain ⟨x, hx, hxeq⟩ := PerronFrobenius.exists_eigenvector_mem_stdSimplex hB
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hx.2
    simp at this
  obtain ⟨i, hi⟩ := PerronSchur.exists_eigenvalues_eq B hH x hx0 _ hxeq
  have hne : ∀ j, (⇑(hH.eigenvectorBasis j) : V → ℝ) ≠ 0 := fun j h0 => by
    apply (hH.eigenvectorBasis).orthonormal.ne_zero j
    ext k
    exact congrFun h0 k
  have hle : ∀ j, |hH.eigenvalues j| ≤ PerronFrobenius.perronRoot B := fun j =>
    PerronFrobenius.abs_le_perronRoot hB (hne j) (hH.mulVec_eigenvectorBasis j)
  refine ⟨i, ?_, fun j => hi ▸ (le_abs_self _).trans (hle j)⟩
  rw [hi]
  refine le_antisymm ?_ (l2_opNorm_le_of_abs_eigenvalues_le B hH
    (PerronFrobenius.perronRoot_nonneg hB) hle)
  exact (le_abs_self _).trans (abs_le_l2_opNorm B x hx0 _ hxeq)

end Spectral

/-! ### Bounded operators on `ℓ²` -/

section LpOp

variable (A : V → V → ℝ) [DecidableEq V]
    (T : lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2)
    (hT : ∀ v w, T (lp.single (E := fun _ : V => ℝ) 2 v (1 : ℝ)) w = A w v)
include hT

/-- An operator on `ℓ²` with matrix `A` acts on finite combinations of the unit vectors by the
finite sums `∑ v ∈ s, A w v * x v`. -/
theorem apply_sum_single (s : Finset V) (x : V → ℝ) (w : V) :
    T (∑ v ∈ s, lp.single (E := fun _ : V => ℝ) 2 v (x v)) w = ∑ v ∈ s, A w v * x v := by
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : lp.single (E := fun _ : V => ℝ) 2 v (x v) = x v • lp.single (E := fun _ : V => ℝ) 2 v (1 : ℝ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, hT, smul_eq_mul, mul_comm]

omit hT [DecidableEq V] in
/-- The square of the `ℓ²` norm is the real power with exponent `(2 : ℝ≥0∞).toReal`. -/
theorem norm_sq_eq_rpow (g : lp (fun _ : V => ℝ) 2) : ‖g‖ ^ 2 = ‖g‖ ^ (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat, Real.rpow_two]

omit hT in
/-- The square of the `ℓ²` norm of a finite combination of unit vectors. -/
theorem norm_sq_sum_single (s : Finset V) (x : V → ℝ) :
    ‖(∑ v ∈ s, lp.single (E := fun _ : V => ℝ) 2 v (x v) : lp (fun _ : V => ℝ) 2)‖ ^ 2 = ∑ v ∈ s, x v ^ 2 := by
  rw [norm_sq_eq_rpow, lp.norm_sum_single (by norm_num)]
  simp

/-- A bounded operator `T` on `ℓ²` with matrix `A` satisfies the finite-sum bounds with the
constant `‖T‖`. -/
theorem sum_sq_le_opNorm (s t : Finset V) (x : V → ℝ) :
    ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ ‖T‖ ^ 2 * ∑ v ∈ s, x v ^ 2 := by
  have h1 := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (T (∑ v ∈ s, lp.single (E := fun _ : V => ℝ) 2 v (x v))) t
  rw [← norm_sq_eq_rpow] at h1
  simp only [apply_sum_single A T hT, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
    sq_abs] at h1
  refine h1.trans ?_
  rw [← norm_sq_sum_single, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2

/-- If `c ≥ 0` bounds the kernel `A` on finitely supported vectors, then it bounds the norm of
any operator on `ℓ²` with matrix `A`. -/
theorem opNorm_le_of_forall {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (s t : Finset V) (x : V → ℝ),
      ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2) : ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun f => ?_
  have hlim := (continuous_norm.tendsto _).comp
    ((T.continuous.tendsto f).comp (lp.hasSum_single (by norm_num) f))
  refine le_of_tendsto hlim (Filter.Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  have h3 : ‖(∑ v ∈ s, lp.single (E := fun _ : V => ℝ) 2 v (f v) : lp (fun _ : V => ℝ) 2)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_sum_single, norm_sq_eq_rpow f]
    simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
  have h4 : ‖T (∑ v ∈ s, lp.single (E := fun _ : V => ℝ) 2 v (f v))‖ ^ 2 ≤ c ^ 2 * ∑ v ∈ s, f v ^ 2 := by
    rw [norm_sq_eq_rpow]
    refine hasSum_le_of_sum_le (lp.hasSum_norm (by norm_num) _) fun t => ?_
    simp only [apply_sum_single A T hT, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs,
      sq_abs]
    exact h s t f
  rw [mul_pow]
  exact h4.trans (mul_le_mul_of_nonneg_left (by rw [← norm_sq_sum_single]; exact h3)
    (sq_nonneg c))

end LpOp

/-! ### The least upper bound -/

section Bridge

variable (A : V → V → ℝ) (N : ℝ≥0∞)
  (hN : N = ⨆ x : {x : V →₀ ℝ // ∑ v ∈ x.support, x v ^ 2 ≤ 1},
    (∑' w, ENNReal.ofReal ((∑ v ∈ x.1.support, A w v * x.1 v) ^ 2)) ^ (1 / 2 : ℝ))
include hN

/-- The supremum `N` is at most `ofReal c` exactly when `c` bounds the kernel `A` on finitely
supported vectors: the square sum of `A x` over any finite set is at most `c ^ 2` times the
square sum of `x`. -/
theorem le_ofReal_iff {c : ℝ} (hc : 0 ≤ c) :
    N ≤ ENNReal.ofReal c ↔ ∀ (s t : Finset V) (x : V → ℝ),
      ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ c ^ 2 * ∑ v ∈ s, x v ^ 2 := by
  rw [← forall_unit_iff, hN, iSup_le_iff, Subtype.forall]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [rpow_half_le_ofReal_iff _ hc, tsum_ofReal_sq_le_iff _ (sq_nonneg c)]

/-- If the supremum `N` is not `∞`, it is the extended real of its own real value, which
bounds the kernel. -/
theorem forall_le_of_ne_top (h : N ≠ ⊤) (s t : Finset V) (x : V → ℝ) :
    ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 ≤ N.toReal ^ 2 * ∑ v ∈ s, x v ^ 2 :=
  (le_ofReal_iff A N hN ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal h).ge s t x

/-- A lower bound for the supremum `N`: it is at least `ofReal c` as soon as every smaller
constant `c' ≥ 0` fails to bound the kernel `A` on some finitely supported vector. -/
theorem ofReal_le_of_forall_lt {c : ℝ}
    (h : ∀ c' : ℝ, 0 ≤ c' → c' < c → ∃ (s t : Finset V) (x : V → ℝ),
      c' ^ 2 * ∑ v ∈ s, x v ^ 2 < ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2) :
    ENNReal.ofReal c ≤ N := by
  by_contra hlt
  rw [not_le] at hlt
  have htop : N ≠ ⊤ := ne_top_of_lt hlt
  have hc' : N.toReal < c := by
    rw [← ENNReal.ofReal_toReal htop] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hlt
  obtain ⟨s, t, x, hx⟩ := h N.toReal ENNReal.toReal_nonneg hc'
  exact absurd (forall_le_of_ne_top A N hN htop s t x) (not_le.mpr hx)

/-- A lower bound for the supremum `N` from one vector `x` on a finite set `s` with square sum
at most `1`: the length of `A x`, measured on any finite set `t`. -/
theorem ofReal_le {c : ℝ} (s t : Finset V) (x : V → ℝ) (hx : ∑ v ∈ s, x v ^ 2 ≤ 1)
    (h : c ^ 2 ≤ ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2) : ENNReal.ofReal c ≤ N := by
  refine ofReal_le_of_forall_lt A N hN fun c' h0 hlt => ⟨s, t, x, ?_⟩
  calc c' ^ 2 * ∑ v ∈ s, x v ^ 2 ≤ c' ^ 2 * 1 := mul_le_mul_of_nonneg_left hx (sq_nonneg c')
    _ = c' ^ 2 := mul_one _
    _ < c ^ 2 := pow_lt_pow_left₀ hlt h0 two_ne_zero
    _ ≤ _ := h

/-- The supremum `N` is `∞` exactly when no real constant bounds the kernel `A` on finitely
supported vectors. -/
theorem eq_top_iff :
    N = ⊤ ↔ ∀ c : ℝ, ∃ (s t : Finset V) (x : V → ℝ),
      c ^ 2 * ∑ v ∈ s, x v ^ 2 < ∑ w ∈ t, (∑ v ∈ s, A w v * x v) ^ 2 := by
  constructor
  · intro htop c
    by_contra hcon
    push Not at hcon
    have : N ≤ ENNReal.ofReal |c| :=
      (le_ofReal_iff A N hN (abs_nonneg c)).mpr fun s t x => by simpa using hcon s t x
    rw [htop] at this
    exact ENNReal.ofReal_ne_top (top_le_iff.mp this)
  · intro h
    by_contra htop
    obtain ⟨s, t, x, hx⟩ := h N.toReal
    exact absurd (forall_le_of_ne_top A N hN htop s t x) (not_le.mpr hx)

/-- **Schur's test** for the supremum `N`: a symmetric kernel with entries `≥ 0` that has a
strictly positive function `d` with all finite partial row sums `∑ j ∈ u, A i j * d j` at most
`lam * d i` has `N ≤ ofReal lam`. The index type may be infinite. -/
theorem le_ofReal_of_pos (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i) (d : V → ℝ)
    (hd : ∀ i, 0 < d i) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrow : ∀ (i : V) (u : Finset V), ∑ j ∈ u, A i j * d j ≤ lam * d i) :
    N ≤ ENNReal.ofReal lam :=
  (le_ofReal_iff A N hN hlam).mpr fun s t x =>
    PerronSchur.sum_sq_sum_mul_le A hA hs d hd lam hrow s t x

/-- On a finite nonempty index type, a symmetric kernel with entries `≥ 0` and a strictly
positive eigenvector `d` of eigenvalue `lam` has `N = ofReal lam`. -/
theorem eq_ofReal_of_pos_eigenvector [Fintype V] [Nonempty V] (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∀ i j, A i j = A j i) (d : V → ℝ) (hd : ∀ i, 0 < d i) {lam : ℝ}
    (hrow : ∀ i, ∑ j, A i j * d j = lam * d i) : N = ENNReal.ofReal lam := by
  have hlam : 0 ≤ lam := by
    obtain ⟨i⟩ := ‹Nonempty V›
    have h2 : 0 ≤ ∑ j, A i j * d j := Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (hd j).le
    rw [hrow i] at h2
    exact nonneg_of_mul_nonneg_left h2 (hd i)
  set r : ℝ := ∑ v, d v ^ 2 with hr
  have hr0 : 0 < r := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos (hd i) 2⟩
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
  refine le_antisymm ?_ ?_
  · refine le_ofReal_of_pos A N hN hA hs d hd hlam fun i u => ?_
    rw [← hrow i]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ u)
      fun j _ _ => mul_nonneg (hA i j) (hd j).le
  · refine ofReal_le A N hN Finset.univ Finset.univ (fun v => d v / Real.sqrt r) ?_ ?_
    · simp only [div_pow, hsq]
      rw [← Finset.sum_div, ← hr, div_self hr0.ne']
    · have h3 : ∀ w, ∑ v, A w v * (d v / Real.sqrt r) = lam * d w / Real.sqrt r := fun w => by
        rw [← hrow w, Finset.sum_div]
        exact Finset.sum_congr rfl fun v _ => by rw [mul_div_assoc]
      simp only [h3, div_pow, hsq, mul_pow]
      rw [← Finset.sum_div, ← Finset.mul_sum, ← hr, mul_div_assoc, div_self hr0.ne', mul_one]

open scoped Matrix.Norms.L2Operator in
/-- On a finite index type the supremum `N` is the `ℓ²` operator norm, in Mathlib's sense, of the
matrix `A`. -/
theorem eq_ofReal_l2_opNorm [Fintype V] [DecidableEq V] :
    N = ENNReal.ofReal ‖(Matrix.of A : Matrix V V ℝ)‖ := by
  have hle : N ≤ ENNReal.ofReal ‖(Matrix.of A : Matrix V V ℝ)‖ := by
    refine (le_ofReal_iff A N hN (norm_nonneg _)).mpr fun s t x => ?_
    set y : V → ℝ := fun v => if v ∈ s then x v else 0 with hy
    have h1 : ∀ w, ∑ v ∈ s, A w v * x v = (Matrix.of A *ᵥ y) w := fun w => by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hy, mul_ite, mul_zero]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∑ v ∈ s, x v ^ 2 = ∑ v, y v ^ 2 := by
      simp only [hy, ite_pow]
      rw [zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have h3 := (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (Matrix.of A)).le_opNorm (WithLp.toLp 2 y)
    rw [Matrix.toEuclideanCLM_toLp, Matrix.l2_opNorm_toEuclideanCLM] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h4
    simp only [Real.norm_eq_abs, sq_abs] at h4
    rw [h2]
    simp only [h1]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ t)
      fun w _ _ => sq_nonneg _).trans h4
  refine le_antisymm hle ?_
  have htop : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [← ENNReal.ofReal_toReal htop]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Matrix.mulVec, dotProduct] using
    forall_le_of_ne_top A N hN htop Finset.univ Finset.univ x.ofLp

/-- The supremum `N`, taken over real vectors, is at most `ofReal c` exactly when `c` bounds the
kernel on finitely supported complex vectors. -/
theorem le_ofReal_iff_complex {c : ℝ} (hc : 0 ≤ c) :
    N ≤ ENNReal.ofReal c ↔ ∀ (s t : Finset V) (z : V → ℂ),
      ∑ w ∈ t, ‖∑ v ∈ s, (A w v : ℂ) * z v‖ ^ 2 ≤ c ^ 2 * ∑ v ∈ s, ‖z v‖ ^ 2 := by
  rw [forall_complex_iff]
  exact le_ofReal_iff A N hN hc

open scoped Matrix.Norms.L2Operator in
/-- **Largest eigenvalue.** On a finite nonempty index type, for a symmetric kernel with entries
`≥ 0`, the supremum `N` is an eigenvalue of the matrix, in Mathlib's enumeration, that is at
least every other eigenvalue. -/
theorem exists_eq_ofReal_eigenvalues [Fintype V] [DecidableEq V] [Nonempty V]
    (hA : ∀ i j, 0 ≤ A i j) (hH : (Matrix.of A : Matrix V V ℝ).IsHermitian) :
    ∃ i, N = ENNReal.ofReal (hH.eigenvalues i) ∧ ∀ j, hH.eigenvalues j ≤ hH.eigenvalues i := by
  obtain ⟨i, hi, hmax⟩ := exists_eigenvalues_eq_l2_opNorm (Matrix.of A) hA hH
  exact ⟨i, by rw [hi]; exact eq_ofReal_l2_opNorm A N hN, hmax⟩

/-- The supremum `N` is the norm of every bounded operator on `ℓ²(V)` whose matrix, in the
unit vectors, is `A`. -/
theorem eq_ofReal_opNorm_lp [DecidableEq V]
    (T : lp (fun _ : V => ℝ) 2 →L[ℝ] lp (fun _ : V => ℝ) 2)
    (hT : ∀ v w, T (lp.single (E := fun _ : V => ℝ) 2 v (1 : ℝ)) w = A w v) :
    N = ENNReal.ofReal ‖T‖ := by
  have hle : N ≤ ENNReal.ofReal ‖T‖ :=
    (le_ofReal_iff A N hN (norm_nonneg T)).mpr (sum_sq_le_opNorm A T hT)
  refine le_antisymm hle ?_
  have htop : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [← ENNReal.ofReal_toReal htop]
  exact ENNReal.ofReal_le_ofReal (opNorm_le_of_forall A T hT ENNReal.toReal_nonneg
    (forall_le_of_ne_top A N hN htop))

/-- Monotonicity: if a kernel `A` on `V` with entries `≥ 0` is dominated along an injection
`f : V ↪ W` by a kernel `B` on `W`, then the supremum for `A` is at most the supremum for `B`. -/
theorem le_of_embedding {W : Type*} (B : W → W → ℝ) (M : ℝ≥0∞)
    (hM : M = ⨆ y : {y : W →₀ ℝ // ∑ v ∈ y.support, y v ^ 2 ≤ 1},
      (∑' w, ENNReal.ofReal ((∑ v ∈ y.1.support, B w v * y.1 v) ^ 2)) ^ (1 / 2 : ℝ))
    (f : V ↪ W) (hA : ∀ v w, 0 ≤ A v w) (hAB : ∀ v w, A v w ≤ B (f v) (f w)) : N ≤ M := by
  rcases eq_or_ne M ⊤ with htop | htop
  · rw [htop]
    exact le_top
  rw [← ENNReal.ofReal_toReal htop]
  exact (le_ofReal_iff A N hN ENNReal.toReal_nonneg).mpr
    (forall_of_embedding A B f hA hAB _ (forall_le_of_ne_top B M hM htop))

/-- The supremum `N` is at least the length of every column of the kernel, measured on any
finite set of rows. -/
theorem ofReal_sqrt_sum_sq_le (v : V) (t : Finset V) :
    ENNReal.ofReal (Real.sqrt (∑ w ∈ t, A w v ^ 2)) ≤ N := by
  refine ofReal_le A N hN {v} t (fun _ => 1) (by simp) ?_
  rw [Real.sq_sqrt (Finset.sum_nonneg fun w _ => sq_nonneg _)]
  simp

/-- The supremum `N` is at least the absolute value of every entry of the kernel. -/
theorem ofReal_abs_le (w v : V) : ENNReal.ofReal |A w v| ≤ N := by
  have h := ofReal_sqrt_sum_sq_le A N hN v {w}
  rwa [Finset.sum_singleton, Real.sqrt_sq_eq_abs] at h

/-- If some column of the kernel has infinitely many entries of absolute value at least `1`,
the supremum `N` is `∞`. -/
theorem eq_top_of_infinite (v : V) (h : {w | 1 ≤ |A w v|}.Infinite) : N = ⊤ := by
  rw [eq_top_iff A N hN]
  intro c
  obtain ⟨n, hn⟩ := exists_nat_gt (c ^ 2)
  obtain ⟨t, ht, hcard⟩ := h.exists_subset_card_eq n
  refine ⟨{v}, t, fun _ => 1, ?_⟩
  simp only [Finset.sum_singleton, one_pow, mul_one]
  calc c ^ 2 < n := hn
    _ = ∑ w ∈ t, (1 : ℝ) := by simp [hcard]
    _ ≤ ∑ w ∈ t, A w v ^ 2 := Finset.sum_le_sum fun w hw => by
        have h1 : 1 ≤ |A w v| := ht hw
        calc (1 : ℝ) = 1 ^ 2 := by norm_num
          _ ≤ |A w v| ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
          _ = A w v ^ 2 := sq_abs _

/-- The supremum `N` vanishes exactly when the kernel does. -/
theorem eq_zero_iff : N = 0 ↔ ∀ w v, A w v = 0 := by
  constructor
  · intro h w v
    have h1 := ofReal_abs_le A N hN w v
    rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  · intro h
    rw [← nonpos_iff_eq_zero, ← ENNReal.ofReal_zero]
    refine (le_ofReal_iff A N hN le_rfl).mpr fun s t x => ?_
    simp [h]

end Bridge

end FinsuppOpNorm
