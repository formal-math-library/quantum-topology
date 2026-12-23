/-
The orthogonal projector on the kernel of a matrix as a rational function of the matrix.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Projectors on kernels

The Gram matrix `S = Mᴴ M` has characteristic polynomial `X ^ e h` with `e` the nullity of `M`
and `h 0 ≠ 0`, so `h(S) / h(0)` is the orthogonal projector on the kernel of `M`.  Its entries
are rational in those of `M` as long as the rank is constant.

## Main definitions

* `SkeinStructure.Constructible.kernelProjector`: the orthogonal projector on the kernel.

## Main results

* `SkeinStructure.Constructible.kernelProjector_mulVec_eq_self_iff`: it fixes exactly the kernel.
* `SkeinStructure.Constructible.isRationalOn_kernelProjector`: it is rational at constant rank.
-/

open Set Matrix Polynomial
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.Constructible

variable {σ : Type} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The orthogonal projector on the kernel of `M`, read off the characteristic polynomial of the
Gram matrix. -/
def kernelProjector (M : Matrix κ ι ℂ) : Matrix ι ι ℂ :=
  let S := Mᴴ * M
  let e := Fintype.card ι - M.rank
  (S.charpoly.coeff e)⁻¹ • ∑ k ∈ Finset.range (M.rank + 1), S.charpoly.coeff (e + k) • S ^ k

/-- The characteristic polynomial of the Gram matrix splits off the power of `X` of the nullity,
and what is left has real coefficients and no root at zero. -/
theorem exists_charpoly_gram_eq (M : Matrix κ ι ℂ) :
    ∃ h : ℂ[X], (Mᴴ * M).charpoly = X ^ (Fintype.card ι - M.rank) * h ∧ h.natDegree = M.rank ∧
      h.coeff 0 ≠ 0 ∧ ∀ k, star (h.coeff k) = h.coeff k := by
  classical
  have hS := Matrix.isHermitian_conjTranspose_mul_self M
  set l := hS.eigenvalues with hl
  set T := Finset.univ.filter fun i => l i ≠ 0 with hT
  have hr : T.card = M.rank := by
    rw [← Matrix.rank_conjTranspose_mul_self, hS.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  refine ⟨∏ i ∈ T, (X - C (l i : ℂ)), ?_, ?_, ?_, fun k => ?_⟩
  · rw [hS.charpoly_eq, ← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => l i = 0]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => X) fun i hi => by
      simp [(Finset.mem_filter.1 hi).2, hl.symm], Finset.prod_const, ← hr]
    congr 1
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => l i = 0
    simp only [Finset.card_univ] at this
    simp only [hT, ne_eq]
    omega
  · rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [hr]
  · rw [coeff_zero_eq_eval_zero, eval_prod, Finset.prod_ne_zero_iff]
    intro i hi
    simpa using (Finset.mem_filter.1 hi).2
  · have he : ∏ i ∈ T, (X - C (l i : ℂ)) =
        (∏ i ∈ T, (X - C (l i))).map (algebraMap ℝ ℂ) := by
      simp [Polynomial.map_prod]
    rw [he, coeff_map]
    simp

/-- The kernel projector is the value at the Gram matrix of a polynomial with real coefficients
and value one at zero, whose product with `X` kills it. -/
theorem exists_kernelProjector_eq_aeval (M : Matrix κ ι ℂ) :
    ∃ h : ℂ[X], kernelProjector M = aeval (Mᴴ * M) h ∧ h.coeff 0 = 1 ∧
      (∀ k, star (h.coeff k) = h.coeff k) ∧ ∀ v, M *ᵥ (aeval (Mᴴ * M) h *ᵥ v) = 0 := by
  classical
  obtain ⟨h, hc, hdeg, h0, hreal⟩ := exists_charpoly_gram_eq M
  set S := Mᴴ * M with hS
  set e := Fintype.card ι - M.rank
  have hcoeff : ∀ k, S.charpoly.coeff (e + k) = h.coeff k := fun k => by
    rw [hc, add_comm, coeff_X_pow_mul]
  refine ⟨C (h.coeff 0)⁻¹ * h, ?_, ?_, fun k => ?_, fun v => ?_⟩
  · rw [kernelProjector]
    simp only [← hS]
    rw [show S.charpoly.coeff e = h.coeff 0 from hcoeff 0, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul, one_mul, aeval_eq_sum_range' (n := M.rank + 1)
        (by omega)]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [hcoeff])
  · simp [h0]
  · simp [hreal]
  · have hkill : ∀ j, ∀ w : ι → ℂ, S ^ (j + 1) *ᵥ w = 0 → M *ᵥ w = 0 := fun j => by
      induction j with
      | zero => intro w hw; simpa [hS, Matrix.conjTranspose_mul_self_mulVec_eq_zero] using hw
      | succ j ih =>
        intro w hw
        refine ih w ?_
        have h1 : S *ᵥ (S *ᵥ (S ^ j *ᵥ w)) = 0 := by
          rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc, ← pow_succ', ← pow_succ']
        have h2 := (Matrix.conjTranspose_mul_self_mulVec_eq_zero M _).1 (hS ▸ h1)
        have h3 : (M * Mᴴ) *ᵥ (M *ᵥ (S ^ j *ᵥ w)) = 0 := by
          rwa [hS, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← hS]
        rw [pow_succ', ← Matrix.mulVec_mulVec, hS, ← Matrix.mulVec_mulVec, ← hS]
        exact (Matrix.self_mul_conjTranspose_mulVec_eq_zero M _).1 h3
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul, one_mul, smul_mulVec,
      mulVec_smul]
    have hz : S ^ e * aeval S h = 0 := by
      rw [← aeval_self_charpoly S, hc, map_mul, map_pow, aeval_X]
    refine smul_eq_zero.2 (Or.inr ?_)
    rcases Nat.eq_zero_or_eq_succ_pred e with he | he
    · rw [he, pow_zero, one_mul] at hz
      simp [hz]
    · refine hkill (e - 1) _ ?_
      rw [Matrix.mulVec_mulVec, show e - 1 + 1 = e by omega, hz, zero_mulVec]

/-- The image of the kernel projector is killed by the matrix. -/
theorem mulVec_kernelProjector_mulVec (M : Matrix κ ι ℂ) (v : ι → ℂ) :
    M *ᵥ (kernelProjector M *ᵥ v) = 0 := by
  obtain ⟨h, hq, -, -, hker⟩ := exists_kernelProjector_eq_aeval M
  exact hq ▸ hker v

/-- The kernel projector fixes exactly the kernel. -/
theorem kernelProjector_mulVec_eq_self_iff (M : Matrix κ ι ℂ) (v : ι → ℂ) :
    kernelProjector M *ᵥ v = v ↔ M *ᵥ v = 0 := by
  refine ⟨fun h => h ▸ mulVec_kernelProjector_mulVec M v, fun hv => ?_⟩
  obtain ⟨h, hq, h0, -, -⟩ := exists_kernelProjector_eq_aeval M
  rw [hq, ← divX_mul_X_add h, map_add, map_mul, aeval_X, aeval_C, h0, map_one, add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, mulVec_zero, mulVec_zero, zero_add,
    one_mulVec]

/-- The kernel projector is idempotent. -/
theorem kernelProjector_mul_self (M : Matrix κ ι ℂ) :
    kernelProjector M * kernelProjector M = kernelProjector M :=
  Matrix.toLin'.injective <| LinearMap.ext fun v => by
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    exact (kernelProjector_mulVec_eq_self_iff M _).2 (mulVec_kernelProjector_mulVec M v)

/-- The kernel projector is self-adjoint. -/
theorem conjTranspose_kernelProjector (M : Matrix κ ι ℂ) :
    (kernelProjector M)ᴴ = kernelProjector M := by
  obtain ⟨h, hq, -, hreal, -⟩ := exists_kernelProjector_eq_aeval M
  rw [hq, aeval_eq_sum_range, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, conjTranspose_pow, conjTranspose_mul, conjTranspose_conjTranspose,
    hreal]

/-- **The kernel projector is rational** where the rank is constant. -/
theorem isRationalOn_kernelProjector {M : (σ → ℝ) → Matrix κ ι ℂ} {X : Set (σ → ℝ)} {d : ℕ}
    (hM : ∀ a b, IsRationalOn (fun x => M x a b) X) (hd : ∀ x ∈ X, (M x).rank = d) (a b : ι) :
    IsRationalOn (fun x => kernelProjector (M x) a b) X := by
  classical
  set S : (σ → ℝ) → Matrix ι ι ℂ := fun x => (M x)ᴴ * M x with hS
  have hS' : ∀ a b, IsRationalOn (fun x => S x a b) X := fun a b => by
    simp only [hS, Matrix.mul_apply]
    exact IsRationalOn.sum _ fun i _ => (hM i a).conj.mul (hM i b)
  have hpow : ∀ k a b, IsRationalOn (fun x => (S x ^ k) a b) X := fun k => by
    induction k with
    | zero => exact fun a b => by simpa [pow_zero] using IsRationalOn.const _ X
    | succ k ih =>
      intro a b
      simp only [pow_succ, Matrix.mul_apply]
      exact IsRationalOn.sum _ fun i _ => (ih a i).mul (hS' i b)
  have hc : ∀ k, IsRationalOn (fun x => (S x).charpoly.coeff k) X := fun k => by
    have := IsRationalOn.eval (f := fun x (p : ι × ι) => S x p.1 p.2) (X := X)
      (fun p => hS' p.1 p.2) ((Matrix.charpoly.univ ℂ ι).coeff k)
    refine this.congr fun x _ => ?_
    show _ = MvPolynomial.eval₂Hom (RingHom.id ℂ) _ _
    rw [Matrix.charpoly.univ_coeff_eval₂Hom]
    rfl
  set e := Fintype.card ι - d
  have h0 : ∀ x ∈ X, (S x).charpoly.coeff e ≠ 0 := fun x hx => by
    obtain ⟨h, hch, -, h0, -⟩ := exists_charpoly_gram_eq (M x)
    rw [hd x hx] at hch
    rw [hS, hch, ← zero_add e, coeff_X_pow_mul]
    exact h0
  refine IsRationalOn.congr (φ := fun x => ((S x).charpoly.coeff e)⁻¹ *
    ∑ k ∈ Finset.range (d + 1), (S x).charpoly.coeff (e + k) * (S x ^ k) a b)
    (((hc e).inv h0).mul (IsRationalOn.sum _ fun k _ => (hc _).mul (hpow k a b))) fun x hx => ?_
  simp [kernelProjector, hd x hx, Matrix.sum_apply, S, e]

end SkeinStructure.Constructible

end
