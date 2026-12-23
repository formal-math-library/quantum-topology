/-
The hexagon identities for the R-matrix of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledRMatrix
import Canon.Lemmas.QuantumGroup.UnrolledRMatrix
import Canon.QuantumGroup.UnrolledTensor
import Canon.Lemmas.QuantumGroup.QBinomialTheorem

/-!
# The hexagon identities for the R-matrix of `U_q^H sl(2)`

The R-matrix `R = q ^ (H ⊗ H / 2) ∑ a_n E ^ n ⊗ F ^ n` of the unrolled quantum group satisfies
`(Δ ⊗ 1) R = R₁₃ R₂₃` and `(1 ⊗ Δ) R = R₁₃ R₁₂`. On weight modules this says that the maps
`τ ∘ R` satisfy the two hexagon identities of a braiding, which are proved here as identities of
linear maps between threefold tensor products, by evaluating both sides on tensors of weight
vectors.

The powers of `Δ(E) = 1 ⊗ E + E ⊗ K` and of `Δ(F) = K⁻¹ ⊗ F + F ⊗ 1` are given by the quantum
binomial theorem, and the coefficients of the R-matrix satisfy
`a_(m + l) [m + l choose l] = a_m a_l q ^ (m l)`.

## Main results

* `QuantumGroup.UnrolledSl2.WeightModuleB.tensorRep_E_pow_apply_tmul`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.tensorRep_F_pow_apply_tmul`: the powers of `Δ(E)` and
  `Δ(F)` on tensors of weight vectors.
* `QuantumGroup.UnrolledSl2.WeightModuleB.rMatrix_tensor_left_apply`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.rMatrix_tensor_right_apply`: the R-matrices of
  `(X ⊗ Y) ⊗ Z` and of `X ⊗ (Y ⊗ Z)` on tensors of weight vectors.
* `QuantumGroup.UnrolledSl2.WeightModuleB.hexagon_forward_linear`,
  `QuantumGroup.UnrolledSl2.WeightModuleB.hexagon_reverse_linear`: the hexagon identities.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace UnrolledSl2

/-- `{j} = {1} [j]` for an integer `j`. -/
theorem qBrace_intCast_eq (r : ℕ) (j : ℤ) :
    CGP.qBrace r j = CGP.qBrace r 1 * qInt (rootQ r) j := by
  rw [← val_rootQ_sub_inv, sub_inv_mul_qInt, val_rootQ_zpow, val_rootQ_zpow]
  unfold CGP.qBrace
  push_cast
  rfl

/-- `{n}! = {1} ^ n [n]!`. -/
theorem qBraceFactorial_eq (r n : ℕ) :
    CGP.qBraceFactorial r n = CGP.qBrace r 1 ^ n * qFactorial (rootQ r) n := by
  induction n with
  | zero => simp [CGP.QBraceFactorial.zero]
  | succ n ih =>
    have h := qBrace_intCast_eq r ((n : ℤ) + 1)
    push_cast at h
    rw [CGP.QBraceFactorial.succ, ih, qFactorial_succ, pow_succ, h]
    ring

/-- A sum over a triangle of indices, rewritten as a sum over a square when the summand vanishes
outside the triangle. -/
theorem sum_range_sum_range_succ_eq {M : Type*} [AddCommMonoid M] (r : ℕ) (G : ℕ → ℕ → M)
    (hG : ∀ m l, r ≤ m + l → G m l = 0) :
    ∑ n ∈ Finset.range r, ∑ s ∈ Finset.range (n + 1), G (n - s) s =
      ∑ l ∈ Finset.range r, ∑ m ∈ Finset.range r, G m l := by
  rw [Finset.sum_comm' (s' := fun s => Finset.Ico s r) (t' := Finset.range r)
    (h := fun n s => by
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m _ hm => ?_
  rw [Finset.mem_range] at hm
  exact hG m s (by omega)

namespace WeightModuleB

variable {r : ℕ}

/-! ### The R-matrix as the product of its two factors -/

section

variable {V W : WeightModuleB r}

/-- The R-matrix on the tensor product of two weight vectors of weights `μ` and `ν`:
`R (v ⊗ w) = ∑ ({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) q ^ ((μ + 2 n) (ν - 2 n) / 2)
  E ^ n v ⊗ F ^ n w`. -/
theorem rMatrix_apply_tmul {μ ν : ℂ} {v : V.obj.V} {w : W.obj.V}
    (hv : V.obj.ρ H v = μ • v) (hw : W.obj.ρ H w = ν • w) :
    rMatrix V W (v ⊗ₜ[ℂ] w) = ∑ n ∈ Finset.range r,
      (rCoeff r n * CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
        ((V.obj.ρ E ^ n) v ⊗ₜ[ℂ] (W.obj.ρ F ^ n) w) :=
  rOperator_apply_tmul hv hw

variable (V W)

/-- The R-matrix followed by the flip intertwines the actions on `V ⊗ W` and on `W ⊗ V`. -/
theorem isRepHom_comm_comp_rMatrix :
    Hopf.IsRepHom (Hopf.tensorRep V.obj.ρ W.obj.ρ) (Hopf.tensorRep W.obj.ρ V.obj.ρ)
      ((TensorProduct.comm ℂ V.obj.V W.obj.V).toLinearMap ∘ₗ rMatrix V W) :=
  isRepHom_comm_comp_rOperator V W

variable {V W}

/-- The R-matrix is natural: it commutes with tensor products of morphisms. -/
theorem map_comp_rMatrix {V' W' : WeightModuleB r} {g : V.obj.V →ₗ[ℂ] V'.obj.V}
    {f : W.obj.V →ₗ[ℂ] W'.obj.V} (hg : Hopf.IsRepHom V.obj.ρ V'.obj.ρ g)
    (hf : Hopf.IsRepHom W.obj.ρ W'.obj.ρ f) :
    TensorProduct.map g f ∘ₗ rMatrix V W = rMatrix V' W' ∘ₗ TensorProduct.map g f :=
  map_comp_rOperator hg hf

variable (V W)

/-- The R-matrix is invertible. -/
theorem isUnit_rMatrix [NeZero r] : IsUnit (rMatrix V W) :=
  isUnit_rOperator V W

end

/-! ### The hexagon identities -/

/-- The coefficients of the R-matrix and the Gaussian binomial coefficients:
`a_(m + l) [m + l choose l] = a_m a_l q ^ (m l)` for `m + l < r`. -/
theorem rCoeff_add_mul_qBinomial {m l : ℕ} (h : m + l < r) :
    rCoeff r (m + l) * qBinomial (rootQ r) (m + l) l =
      rCoeff r m * rCoeff r l * CGP.qPow r (m * l) := by
  rcases Nat.lt_or_ge 1 r with hr | hr
  · have hb : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero hr
    have hf := qBinomial_mul_qFactorial (rootQ r) (Nat.le_add_left l m)
    rw [Nat.add_sub_cancel] at hf
    have hm := qBraceFactorial_eq r m
    have hl := qBraceFactorial_eq r l
    have hml := qBraceFactorial_eq r (m + l)
    have hm0 : CGP.qBraceFactorial r m ≠ 0 := CGP.QBraceFactorial.ne_zero (by omega)
    have hl0 : CGP.qBraceFactorial r l ≠ 0 := CGP.QBraceFactorial.ne_zero (by omega)
    have hml0 : CGP.qBraceFactorial r (m + l) ≠ 0 := CGP.QBraceFactorial.ne_zero h
    have hFm : qFactorial (rootQ r) m ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm
      exact hm0 hm
    have hFl : qFactorial (rootQ r) l ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hl
      exact hl0 hl
    have hFml : qFactorial (rootQ r) (m + l) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hml
      exact hml0 hml
    have hq : CGP.qPow r (((m + l : ℕ) : ℂ) * (((m + l : ℕ) : ℂ) - 1) / 2) =
        CGP.qPow r ((m : ℂ) * ((m : ℂ) - 1) / 2) * CGP.qPow r ((l : ℂ) * ((l : ℂ) - 1) / 2) *
          CGP.qPow r (m * l) := by
      rw [← CGP.QPow.add, ← CGP.QPow.add]
      congr 1
      push_cast
      ring
    unfold rCoeff
    rw [hq, hm, hl, hml]
    field_simp
    linear_combination (CGP.qBrace r 1 ^ (m * 3) * CGP.qBrace r 1 ^ (l * 3) *
      CGP.qPow r ((m : ℂ) * ((m : ℂ) - 1) / 2) * CGP.qPow r ((l : ℂ) * ((l : ℂ) - 1) / 2) *
      CGP.qPow r (m * l)) * hf
  · have hm : m = 0 := by omega
    have hl : l = 0 := by omega
    subst hm hl
    simp [rCoeff_zero, CGP.QPow.zero]

section

variable {V : WeightModuleB r}

/-- `K ^ k` acts on a vector of weight `μ` as `q ^ (μ k)`. -/
theorem K_pow_apply {μ : ℂ} {v : V.obj.V} (h : V.obj.ρ H v = μ • v) (k : ℕ) :
    (V.obj.ρ K ^ k) v = CGP.qPow r (μ * k) • v := by
  induction k with
  | zero => simp [CGP.QPow.zero]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, V.K_apply h, smul_smul, ← CGP.QPow.add]
    congr 2
    push_cast
    ring

/-- `K⁻¹ ^ k` acts on a vector of weight `μ` as `q ^ (-μ k)`. -/
theorem Kinv_pow_apply {μ : ℂ} {v : V.obj.V} (h : V.obj.ρ H v = μ • v) (k : ℕ) :
    (V.obj.ρ Kinv ^ k) v = CGP.qPow r (-(μ * k)) • v := by
  induction k with
  | zero => simp [CGP.QPow.zero]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, V.Kinv_apply h, smul_smul, ← CGP.QPow.add]
    congr 2
    push_cast
    ring

/-- The powers of `Δ(E) = 1 ⊗ E + E ⊗ K` on the tensor product of a vector and a weight vector,
by the quantum binomial theorem. -/
theorem tensorRep_E_pow_apply_tmul (X Y : WeightModuleB r) {μ : ℂ} (x : X.obj.V) {y : Y.obj.V}
    (hy : Y.obj.ρ H y = μ • y) (n : ℕ) :
    (Hopf.tensorRep X.obj.ρ Y.obj.ρ E ^ n) (x ⊗ₜ[ℂ] y) = ∑ s ∈ Finset.range (n + 1),
      (CGP.qPow r (s * (n - s : ℕ)) * qBinomial (rootQ r) n s * CGP.qPow r (μ * (n - s : ℕ))) •
        ((X.obj.ρ E ^ (n - s)) x ⊗ₜ[ℂ] (Y.obj.ρ E ^ s) y) := by
  have hq : TensorProduct.map (X.obj.ρ E) (Y.obj.ρ K) *
        TensorProduct.map (1 : Module.End ℂ X.obj.V) (Y.obj.ρ E) =
      (((rootQ r : ℂˣ) : ℂ) ^ 2) •
        (TensorProduct.map 1 (Y.obj.ρ E) * TensorProduct.map (X.obj.ρ E) (Y.obj.ρ K)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, rho_K_mul_E,
      rootQ_sq_eq_qPow, TensorProduct.map_smul_right]
  rw [tensorRep_E, ← Module.End.one_eq_id, add_pow_of_qcomm (rootQ r) hq n, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.smul_apply, TensorProduct.map_pow, TensorProduct.map_pow, ← TensorProduct.map_mul,
    one_pow, one_mul, TensorProduct.map_tmul, Module.End.mul_apply, K_pow_apply hy, map_smul,
    TensorProduct.tmul_smul, smul_smul, val_rootQ_pow]
  push_cast
  rfl

/-- The powers of `Δ(F) = K⁻¹ ⊗ F + F ⊗ 1` on the tensor product of a weight vector and a
vector, by the quantum binomial theorem. -/
theorem tensorRep_F_pow_apply_tmul (X Y : WeightModuleB r) {μ : ℂ} {x : X.obj.V} (y : Y.obj.V)
    (hx : X.obj.ρ H x = μ • x) (n : ℕ) :
    (Hopf.tensorRep X.obj.ρ Y.obj.ρ F ^ n) (x ⊗ₜ[ℂ] y) = ∑ s ∈ Finset.range (n + 1),
      (CGP.qPow r (s * (n - s : ℕ)) * qBinomial (rootQ r) n s * CGP.qPow r (-(μ * (n - s : ℕ)))) •
        ((X.obj.ρ F ^ s) x ⊗ₜ[ℂ] (Y.obj.ρ F ^ (n - s)) y) := by
  have hq : TensorProduct.map (X.obj.ρ Kinv) (Y.obj.ρ F) *
        TensorProduct.map (X.obj.ρ F) (1 : Module.End ℂ Y.obj.V) =
      (((rootQ r : ℂˣ) : ℂ) ^ 2) •
        (TensorProduct.map (X.obj.ρ F) 1 * TensorProduct.map (X.obj.ρ Kinv) (Y.obj.ρ F)) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, mul_one, one_mul, rho_Kinv_mul_F,
      rootQ_sq_eq_qPow, TensorProduct.map_smul_left]
  rw [tensorRep_F, ← Module.End.one_eq_id, add_pow_of_qcomm' (rootQ r) hq n, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.smul_apply, TensorProduct.map_pow, TensorProduct.map_pow, ← TensorProduct.map_mul,
    one_pow, one_mul, TensorProduct.map_tmul, Module.End.mul_apply, Kinv_pow_apply hx, map_smul,
    TensorProduct.smul_tmul', smul_smul, val_rootQ_pow]
  push_cast
  rfl

end

variable [NeZero r] (X Y Z : WeightModuleB r)

/-- The tensor product of weight vectors of weights `lam` and `μ` has weight `lam + μ`. -/
theorem H_apply_tmul {lam μ : ℂ} {x : X.obj.V} {y : Y.obj.V}
    (hx : X.obj.ρ H x = lam • x) (hy : Y.obj.ρ H y = μ • y) :
    (X ⊗ Y).obj.ρ H (x ⊗ₜ[ℂ] y) = (lam + μ) • (x ⊗ₜ[ℂ] y) := by
  change Hopf.tensorRep X.obj.ρ Y.obj.ρ H (x ⊗ₜ[ℂ] y) = _
  rw [tensorRep_H, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.id_apply, hx, hy, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, add_smul]

/-- The R-matrix of `(X ⊗ Y) ⊗ Z` on weight vectors, in the form of the product of the
R-matrices of `Y ⊗ Z` and of `X ⊗ Z`. -/
theorem rMatrix_tensor_left_apply {lam μ ν : ℂ} {x : X.obj.V} {y : Y.obj.V} {z : Z.obj.V}
    (hx : X.obj.ρ H x = lam • x) (hy : Y.obj.ρ H y = μ • y) (hz : Z.obj.ρ H z = ν • z) :
    rMatrix (X ⊗ Y) Z ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) = ∑ l ∈ Finset.range r, ∑ m ∈ Finset.range r,
      (rCoeff r l * CGP.qPow r ((μ + 2 * l) * (ν - 2 * l) / 2) *
        (rCoeff r m * CGP.qPow r ((lam + 2 * m) * (ν - 2 * l - 2 * m) / 2))) •
        (((X.obj.ρ E ^ m) x ⊗ₜ[ℂ] (Y.obj.ρ E ^ l) y) ⊗ₜ[ℂ] (Z.obj.ρ F ^ (m + l)) z) := by
  have hE : ∀ n : ℕ, ((X ⊗ Y).obj.ρ E ^ n) (x ⊗ₜ[ℂ] y) = ∑ s ∈ Finset.range (n + 1),
      (CGP.qPow r (s * (n - s : ℕ)) * qBinomial (rootQ r) n s * CGP.qPow r (μ * (n - s : ℕ))) •
        ((X.obj.ρ E ^ (n - s)) x ⊗ₜ[ℂ] (Y.obj.ρ E ^ s) y) :=
    fun n => tensorRep_E_pow_apply_tmul X Y x hy n
  rw [rMatrix_apply_tmul (H_apply_tmul X Y hx hy) hz]
  rw [← sum_range_sum_range_succ_eq r (fun m l =>
    (rCoeff r l * CGP.qPow r ((μ + 2 * l) * (ν - 2 * l) / 2) *
        (rCoeff r m * CGP.qPow r ((lam + 2 * m) * (ν - 2 * l - 2 * m) / 2))) •
        (((X.obj.ρ E ^ m) x ⊗ₜ[ℂ] (Y.obj.ρ E ^ l) y) ⊗ₜ[ℂ] (Z.obj.ρ F ^ (m + l)) z))
    (fun m l h => by
      rw [pow_eq_zero_of_le h Z.F_pow, LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero])]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hE n, TensorProduct.sum_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hn hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + s := ⟨n - s, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← TensorProduct.smul_tmul', smul_smul]
  congr 1
  have hbin := rCoeff_add_mul_qBinomial hn
  have e : CGP.qPow r (m * s) * CGP.qPow r ((lam + μ + 2 * ((m + s : ℕ) : ℂ)) *
      (ν - 2 * ((m + s : ℕ) : ℂ)) / 2) * CGP.qPow r (s * m) * CGP.qPow r (μ * m) =
      CGP.qPow r ((μ + 2 * s) * (ν - 2 * s) / 2) *
        CGP.qPow r ((lam + 2 * m) * (ν - 2 * s - 2 * m) / 2) := by
    rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
    congr 1
    push_cast
    ring
  linear_combination (CGP.qPow r ((lam + μ + 2 * ((m + s : ℕ) : ℂ)) *
      (ν - 2 * ((m + s : ℕ) : ℂ)) / 2) * CGP.qPow r (s * m) * CGP.qPow r (μ * m)) * hbin +
    (rCoeff r m * rCoeff r s) * e


/-- The R-matrix of `X ⊗ (Y ⊗ Z)` on weight vectors, in the form of the product of the
R-matrices of `X ⊗ Y` and of `X ⊗ Z`. -/
theorem rMatrix_tensor_right_apply {lam μ ν : ℂ} {x : X.obj.V} {y : Y.obj.V} {z : Z.obj.V}
    (hx : X.obj.ρ H x = lam • x) (hy : Y.obj.ρ H y = μ • y) (hz : Z.obj.ρ H z = ν • z) :
    rMatrix X (Y ⊗ Z) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = ∑ l ∈ Finset.range r, ∑ m ∈ Finset.range r,
      (rCoeff r l * CGP.qPow r ((lam + 2 * l) * (μ - 2 * l) / 2) *
        (rCoeff r m * CGP.qPow r ((lam + 2 * l + 2 * m) * (ν - 2 * m) / 2))) •
        ((X.obj.ρ E ^ (m + l)) x ⊗ₜ[ℂ] ((Y.obj.ρ F ^ l) y ⊗ₜ[ℂ] (Z.obj.ρ F ^ m) z)) := by
  have hF : ∀ n : ℕ, ((Y ⊗ Z).obj.ρ F ^ n) (y ⊗ₜ[ℂ] z) = ∑ s ∈ Finset.range (n + 1),
      (CGP.qPow r (s * (n - s : ℕ)) * qBinomial (rootQ r) n s *
        CGP.qPow r (-(μ * (n - s : ℕ)))) •
        ((Y.obj.ρ F ^ s) y ⊗ₜ[ℂ] (Z.obj.ρ F ^ (n - s)) z) :=
    fun n => tensorRep_F_pow_apply_tmul Y Z z hy n
  rw [rMatrix_apply_tmul hx (H_apply_tmul Y Z hy hz)]
  rw [← sum_range_sum_range_succ_eq r (fun m l =>
    (rCoeff r l * CGP.qPow r ((lam + 2 * l) * (μ - 2 * l) / 2) *
        (rCoeff r m * CGP.qPow r ((lam + 2 * l + 2 * m) * (ν - 2 * m) / 2))) •
        ((X.obj.ρ E ^ (m + l)) x ⊗ₜ[ℂ] ((Y.obj.ρ F ^ l) y ⊗ₜ[ℂ] (Z.obj.ρ F ^ m) z)))
    (fun m l h => by
      rw [pow_eq_zero_of_le h X.E_pow, LinearMap.zero_apply, TensorProduct.zero_tmul, smul_zero])]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [hF n, TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hn hs
  obtain ⟨m, rfl⟩ : ∃ m, n = m + s := ⟨n - s, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [TensorProduct.tmul_smul, smul_smul]
  congr 1
  have hbin := rCoeff_add_mul_qBinomial hn
  have e : CGP.qPow r (m * s) * CGP.qPow r ((lam + 2 * ((m + s : ℕ) : ℂ)) *
      (μ + ν - 2 * ((m + s : ℕ) : ℂ)) / 2) * CGP.qPow r (s * m) * CGP.qPow r (-(μ * m)) =
      CGP.qPow r ((lam + 2 * s) * (μ - 2 * s) / 2) *
        CGP.qPow r ((lam + 2 * s + 2 * m) * (ν - 2 * m) / 2) := by
    rw [← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add, ← CGP.QPow.add]
    congr 1
    push_cast
    ring
  linear_combination (CGP.qPow r ((lam + 2 * ((m + s : ℕ) : ℂ)) *
      (μ + ν - 2 * ((m + s : ℕ) : ℂ)) / 2) * CGP.qPow r (s * m) * CGP.qPow r (-(μ * m))) * hbin +
    (rCoeff r m * rCoeff r s) * e

/-- The second hexagon identity for the R-matrix, as an identity of linear maps: the braiding of
`X ⊗ Y` with `Z` is the braiding of `Y` with `Z` followed by the braiding of `X` with `Z`. -/
theorem hexagon_reverse_linear :
    (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        ((TensorProduct.comm ℂ (X.obj.V ⊗[ℂ] Y.obj.V) Z.obj.V).toLinearMap ∘ₗ
          rMatrix (X ⊗ Y) Z) ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Y.obj.V Z.obj.V).symm.toLinearMap =
      TensorProduct.map ((TensorProduct.comm ℂ X.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix X Z)
          LinearMap.id ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id
          ((TensorProduct.comm ℂ Y.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix Y Z) := by
  refine Module.End.ext_tmul_tmul_of_iSup_eigenspace' X.iSup_eigenspace Y.iSup_eigenspace
    Z.iSup_eigenspace fun lam μ ν x y z hx hy hz => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rw [rMatrix_tensor_left_apply X Y Z hx hy hz, rMatrix_apply_tmul hy hz]
  simp only [map_sum, map_smul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.tmul_sum, TensorProduct.tmul_smul, TensorProduct.map_tmul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rMatrix_apply_tmul hx (H_apply_F_pow hz l), map_sum, TensorProduct.sum_tmul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, TensorProduct.comm_tmul, ← TensorProduct.smul_tmul', smul_smul,
    ← Module.End.mul_apply, ← pow_add]

/-- The first hexagon identity for the R-matrix, as an identity of linear maps: the braiding of
`X` with `Y ⊗ Z` is the braiding of `X` with `Y` followed by the braiding of `X` with `Z`. -/
theorem hexagon_forward_linear :
    (TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V).toLinearMap ∘ₗ
        ((TensorProduct.comm ℂ X.obj.V (Y.obj.V ⊗[ℂ] Z.obj.V)).toLinearMap ∘ₗ
          rMatrix X (Y ⊗ Z)) ∘ₗ
        (TensorProduct.assoc ℂ X.obj.V Y.obj.V Z.obj.V).toLinearMap =
      TensorProduct.map LinearMap.id
          ((TensorProduct.comm ℂ X.obj.V Z.obj.V).toLinearMap ∘ₗ rMatrix X Z) ∘ₗ
        (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V).toLinearMap ∘ₗ
        TensorProduct.map ((TensorProduct.comm ℂ X.obj.V Y.obj.V).toLinearMap ∘ₗ rMatrix X Y)
          LinearMap.id := by
  refine Module.End.ext_tmul_tmul_of_iSup_eigenspace X.iSup_eigenspace Y.iSup_eigenspace
    Z.iSup_eigenspace fun lam μ ν x y z hx hy hz => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply]
  rw [rMatrix_tensor_right_apply X Y Z hx hy hz, rMatrix_apply_tmul hx hy]
  simp only [map_sum, map_smul, TensorProduct.comm_tmul, TensorProduct.assoc_tmul,
    TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', TensorProduct.map_tmul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [rMatrix_apply_tmul (H_apply_E_pow hx l) hz, map_sum, TensorProduct.tmul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, TensorProduct.comm_tmul, TensorProduct.tmul_smul, smul_smul,
    ← Module.End.mul_apply, ← pow_add]

end WeightModuleB

end UnrolledSl2

end QuantumGroup
