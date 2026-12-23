import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Orthonormal bases of common kernels of matrices

The common kernel of finitely many complex matrices has an isometric parametrisation `W` whose
range projection `W * Wᴴ` is a polynomial in `∑ i, (C i)ᴴ * C i`. Hence it lies in every algebra
that contains this sum. The file also contains the two counting and scaling facts on isometries
that go with it.

## Main results

* `FreeOrth.exists_commonKernel`: the isometric parametrisation of a common kernel.
* `FreeOrth.exists_smul_isometry`: a matrix `M` with `Mᴴ * M` a nonzero scalar is a multiple of
  an isometry.
* `FreeOrth.card_add_card_eq`: two complementary isometries count the dimension.
-/

open Matrix Polynomial

namespace FreeOrth

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The projection onto the kernel of a Hermitian matrix `X` is a polynomial in `X`, and it is
`W * Wᴴ` for an isometry `W` whose range is that kernel. -/
theorem exists_kernel_of_isHermitian {X : Matrix m m ℂ} (hX : X.IsHermitian) :
    ∃ (d : ℕ) (W : Matrix m (Fin d) ℂ) (p : ℂ[X]),
      Wᴴ * W = 1 ∧ X * W = 0 ∧ W * Wᴴ = aeval X p ∧
        ∀ v : m → ℂ, X *ᵥ v = 0 → (W * Wᴴ) *ᵥ v = v := by
  classical
  set U : Matrix m m ℂ := (hX.eigenvectorUnitary : Matrix m m ℂ) with hU
  set e : m → ℂ := fun i => (hX.eigenvalues i : ℂ) with he
  set Z := {i : m // e i = 0}
  let σ : Fin (Fintype.card Z) ≃ Z := (Fintype.equivFin Z).symm
  let W : Matrix m (Fin (Fintype.card Z)) ℂ := Matrix.of fun i j => U i (σ j).1
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hX.eigenvectorUnitary.2
  have hspec : X = U * diagonal e * Uᴴ := by
    have h := hX.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  set s : Finset ℂ := insert 0 (Finset.univ.image e)
  set p : ℂ[X] := Lagrange.interpolate s id (fun z => if z = 0 then 1 else 0) with hp
  have hval : ∀ i, p.eval (e i) = if e i = 0 then 1 else 0 := fun i => by
    have h := Lagrange.eval_interpolate_at_node (s := s) (v := id) (i := e i)
      (fun z => if z = 0 then (1 : ℂ) else 0) (fun a _ b _ h => h) (by simp [s])
    simpa [hp] using h
  have hpow : ∀ k : ℕ, X ^ k = U * diagonal (fun i => e i ^ k) * Uᴴ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, diagonal_one, mul_one]
      exact (Matrix.mem_unitaryGroup_iff.1 hX.eigenvectorUnitary.2).symm
    | succ k ih =>
      rw [pow_succ, ih, hspec]
      calc U * diagonal (fun i => e i ^ k) * Uᴴ * (U * diagonal e * Uᴴ)
          = U * (diagonal (fun i => e i ^ k) * (Uᴴ * U) * diagonal e) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]; simp [pow_succ]
  have haev : aeval X p = U * diagonal (fun i => p.eval (e i)) * Uᴴ := by
    rw [aeval_eq_sum_range]
    ext v w
    simp only [hpow, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply,
      diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      eval_eq_sum_range, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hWU : ∀ v w : m, (W * Wᴴ) v w = ∑ i, U v i * (if e i = 0 then 1 else 0) * star (U w i) := by
    intro v w
    rw [Matrix.mul_apply]
    trans ∑ z : Z, U v z.1 * star (U w z.1)
    · exact σ.sum_comp (fun z : Z => U v z.1 * star (U w z.1))
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => e i = 0) (by simp)
      (fun i => U v i * star (U w i)), Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  have hWWp : W * Wᴴ = aeval X p := by
    ext v w
    rw [haev, hWU, Matrix.mul_apply]
    simp [mul_diagonal, hval]
  refine ⟨_, W, p, ?_, ?_, hWWp, ?_⟩
  · ext a b
    have := congrFun (congrFun hUU (σ a).1) (σ b).1
    simpa [Matrix.mul_apply, W, one_apply, Subtype.val_inj] using this
  · ext v a
    have : X * U = U * diagonal e := by
      rw [hspec, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have h := congrFun (congrFun this v) (σ a).1
    rw [mul_diagonal, (σ a).2, mul_zero] at h
    exact h
  · intro v hv
    set y := Uᴴ *ᵥ v with hy
    have hy0 : ∀ i, e i * y i = 0 := by
      intro i
      have h := congrArg (Uᴴ *ᵥ ·) hv
      simp only [mulVec_zero] at h
      rw [hspec, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
        ← mulVec_mulVec] at h
      simpa [mulVec_diagonal, hy] using congrFun h i
    have hd : diagonal (fun i => p.eval (e i)) *ᵥ y = y := by
      ext i
      rw [mulVec_diagonal, hval]
      split
      · simp
      · next hne => simp [(mul_eq_zero.1 (hy0 i)).resolve_left hne]
    rw [hWWp, haev, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, hd, hy, mulVec_mulVec]
    rw [show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hX.eigenvectorUnitary.2, one_mulVec]

/-- Finitely many matrices with the same columns have an isometry `W` onto their common kernel,
with range projection `W * Wᴴ` a polynomial in the sum of the `(C i)ᴴ * C i`. -/
theorem exists_commonKernel {ι : Type*} [Fintype ι] {r : ι → Type*} [∀ i, Fintype (r i)]
    (C : ∀ i, Matrix (r i) m ℂ) :
    ∃ (d : ℕ) (W : Matrix m (Fin d) ℂ) (p : ℂ[X]),
      Wᴴ * W = 1 ∧ (∀ i, C i * W = 0) ∧ W * Wᴴ = aeval (∑ i, (C i)ᴴ * C i) p ∧
        ∀ v : m → ℂ, (∀ i, C i *ᵥ v = 0) → (W * Wᴴ) *ᵥ v = v := by
  have hX : (∑ i, (C i)ᴴ * C i).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_sum]
  obtain ⟨d, W, p, hW, hXW, hp, hker⟩ := exists_kernel_of_isHermitian hX
  refine ⟨d, W, p, hW, fun i => ?_, hp, fun v hv => hker v ?_⟩
  · open scoped ComplexOrder in
    have h0 : ∑ j, (C j * W)ᴴ * (C j * W) = 0 := by
      have := congrArg (Wᴴ * ·) hXW
      simpa [Matrix.mul_assoc, Matrix.sum_mul, Matrix.mul_sum, conjTranspose_mul] using this
    ext a b
    have h1 : ∑ j, ∑ c, star ((C j * W) c b) * (C j * W) c b = 0 := by
      have key : ∀ D : ∀ j, Matrix (r j) (Fin d) ℂ, ∑ j, (D j)ᴴ * D j = 0 →
          ∑ j, ∑ c, star (D j c b) * D j c b = 0 := fun D hD => by
        simpa [Matrix.sum_apply, Matrix.mul_apply] using congrFun (congrFun hD b) b
      exact key _ h0
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun c _ =>
      star_mul_self_nonneg ((C j * W) c b)).1 h1 i (Finset.mem_univ i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      star_mul_self_nonneg ((C i * W) c b)).1 h2 a (Finset.mem_univ a)
    simpa using h3
  · rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun i _ => by rw [← mulVec_mulVec, hv i, mulVec_zero]

omit [DecidableEq m] in
/-- A matrix `M` with `Mᴴ * M = lam • 1` for a nonzero `lam` becomes an isometry after scaling. -/
theorem exists_smul_isometry {k : Type*} [Fintype k] [DecidableEq k] {M : Matrix m k ℂ} {lam : ℂ}
    (h : Mᴴ * M = lam • 1) (hlam : lam ≠ 0) :
    ∃ μ : ℂ, μ ≠ 0 ∧ (μ • M)ᴴ * (μ • M) = 1 := by
  cases isEmpty_or_nonempty k
  · exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  obtain ⟨j⟩ := ‹Nonempty k›
  set r : ℝ := ∑ i, Complex.normSq (M i j) with hr
  have hlr : lam = (r : ℂ) := by
    have := congrFun (congrFun h j) j
    simp [Matrix.mul_apply, Complex.normSq_eq_conj_mul_self, hr] at this ⊢
    exact this.symm
  have hr0 : 0 < r := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _)
    fun h0 => hlam (by rw [hlr, ← h0]; simp)
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
  refine ⟨((Real.sqrt r)⁻¹ : ℝ), by simpa using hs, ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, smul_smul]
  conv_rhs => rw [← one_smul ℂ (1 : Matrix k k ℂ)]
  congr 1
  simp only [Complex.star_def, Complex.conj_ofReal, hlr]
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']

/-- Two isometries whose range projections add up to the identity count the dimension. -/
theorem card_add_card_eq {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {V : Matrix m a ℂ} {W : Matrix m b ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (h : V * Vᴴ + W * Wᴴ = 1) : Fintype.card a + Fintype.card b = Fintype.card m := by
  have := congrArg Matrix.trace h
  rw [trace_add, trace_mul_comm V, trace_mul_comm W, hV, hW] at this
  simp only [trace_one] at this
  exact_mod_cast this

end FreeOrth
