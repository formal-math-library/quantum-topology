import Canon.Lemmas.NoncommutativeTorus.LaurentRegular
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Rieffel's operators dominate every Weyl system

Let `θ` be real and `z = exp (π i θ)`.  A *Weyl system* at `θ` on an inner product space `H` is a
family of norm preserving operators `W a`, `a ∈ ℤ × ℤ`, with
`W a * W b = z ^ (a.1 * b.2 - a.2 * b.1) • W (a + b)`.  Rieffel's operators
`RotationAlgebra.regularUnitary θ p q` on `ℓ²(ℤ × ℤ)` form such a system.  This file proves that they
dominate every other one: for finitely many coefficients `c a`,
`‖∑ c a • W a‖ ≤ ‖∑ c a • regularUnitary θ a.1 a.2‖`.

This is the amenability of the group `ℤ × ℤ` in the form needed for the rotation algebra: the
squares `[-n, n] × [-n, n]` are almost invariant under translation, and a vector `v` of `H`
spread over such a square by `x ↦ W (-x) v` is moved by `∑ c a • regularUnitary θ a.1 a.2`, acting
coordinatewise in an orthonormal basis, as `v` is moved by `∑ c a • W a`, except near the boundary
of the square.

## Main results

* `RotationAlgebra.norm_sum_smul_le_norm_sum_smul_regularUnitary`: the inequality.
-/

namespace RotationAlgebra

open scoped lp
open NoncommutativeTorus.LaurentAlgebra

/-- The square `[-M, M] × [-M, M]` of the lattice `ℤ × ℤ`. -/
noncomputable def latticeBox (M : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M

/-- Membership in the square `[-M, M] × [-M, M]`. -/
theorem mem_latticeBox {M : ℕ} {x : ℤ × ℤ} :
    x ∈ latticeBox M ↔ (-(M : ℤ) ≤ x.1 ∧ x.1 ≤ M) ∧ (-(M : ℤ) ≤ x.2 ∧ x.2 ≤ M) := by
  rw [latticeBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]

/-- The square `[-M, M] × [-M, M]` has `(2 * M + 1) ^ 2` points. -/
theorem card_latticeBox (M : ℕ) : (latticeBox M).card = (2 * M + 1) ^ 2 := by
  rw [latticeBox, Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- The difference of a point of the square of size `n` and a point of the square of size `N`
lies in the square of size `n + N`. -/
theorem sub_mem_latticeBox {n N : ℕ} {x a : ℤ × ℤ} (hx : x ∈ latticeBox n)
    (ha : a ∈ latticeBox N) : x - a ∈ latticeBox (n + N) := by
  rw [mem_latticeBox] at hx ha ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Nat.cast_add]
  omega

/-- A finite subset of the lattice `ℤ × ℤ` lies in a square `[-N, N] × [-N, N]`. -/
theorem exists_subset_latticeBox (s : Finset (ℤ × ℤ)) : ∃ N : ℕ, s ⊆ latticeBox N := by
  refine ⟨s.sup fun a => a.1.natAbs + a.2.natAbs, fun a ha => ?_⟩
  have h : a.1.natAbs + a.2.natAbs ≤ s.sup fun a => a.1.natAbs + a.2.natAbs :=
    Finset.le_sup (f := fun a : ℤ × ℤ => a.1.natAbs + a.2.natAbs) ha
  rw [mem_latticeBox]
  omega

/-- The square of the norm of a finite combination of basis vectors of `ℓ²`. -/
theorem norm_sq_sum_single {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ s, lp.single (E := fun _ : ι => ℂ) 2 x (f x)‖ ^ 2 = ∑ x ∈ s, ‖f x‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_sum_single (E := fun _ : ι => ℂ) hp f s
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

/-- Finitely many squared absolute values of a square summable function add up to at most the
square of its norm. -/
theorem sum_sq_le_norm_sq {ι : Type*} (f : ℓ²(ι, ℂ)) (s : Finset ι) :
    ∑ x ∈ s, ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.sum_rpow_le_norm_rpow hp f s
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Parseval's identity for a vector of a finite dimensional subspace and an orthonormal basis
of the subspace. -/
theorem sum_sq_norm_inner_stdOrthonormalBasis (K : Submodule ℂ H) [FiniteDimensional ℂ K] {w : H}
    (hw : w ∈ K) :
    ∑ i, ‖inner ℂ ((stdOrthonormalBasis ℂ K i : K) : H) w‖ ^ 2 = ‖w‖ ^ 2 := by
  have h := (stdOrthonormalBasis ℂ K).sum_sq_norm_inner_right ⟨w, hw⟩
  simpa only [Submodule.coe_inner, Submodule.coe_norm] using h

/-- The value at a point of a finite combination of Rieffel's operators applied to a square
summable function. -/
theorem sum_smul_regularUnitary_apply (θ : ℝ) (c : ℤ × ℤ →₀ ℂ) (η : ℓ²(ℤ × ℤ, ℂ)) (y : ℤ × ℤ) :
    (∑ a ∈ c.support, c a • regularUnitary θ a.1 a.2) η y =
      ∑ a ∈ c.support, c a *
        ((Circle.exp (Real.pi * θ) ^ (a.1 * y.2 - a.2 * y.1) : Circle) : ℂ) * η (y - a) := by
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [_root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rfl

/-- Rieffel's operators dominate every Weyl system: if the operators `W a`, `a ∈ ℤ × ℤ`, of an
inner product space preserve the norm and multiply by Rieffel's rule
`W a * W b = z ^ (a.1 * b.2 - a.2 * b.1) • W (a + b)`, `z = exp (π i θ)`, then the norm of a
finite combination `∑ c a • W a` is at most the norm of the same combination of Rieffel's
operators on `ℓ²(ℤ × ℤ)`. -/
theorem norm_sum_smul_le_norm_sum_smul_regularUnitary (θ : ℝ) {W : ℤ × ℤ → H →L[ℂ] H}
    (hW : ∀ a v, ‖W a v‖ = ‖v‖)
    (hmul : ∀ a b, W a * W b =
      ((Circle.exp (Real.pi * θ) ^ (a.1 * b.2 - a.2 * b.1) : Circle) : ℂ) • W (a + b))
    (c : ℤ × ℤ →₀ ℂ) :
    ‖∑ a ∈ c.support, c a • W a‖ ≤ ‖∑ a ∈ c.support, c a • regularUnitary θ a.1 a.2‖ := by
  classical
  set z : Circle := Circle.exp (Real.pi * θ) with hz
  set T : H →L[ℂ] H := ∑ a ∈ c.support, c a • W a with hT
  set R : ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ) := ∑ a ∈ c.support, c a • regularUnitary θ a.1 a.2 with hR
  obtain ⟨N, hN⟩ := exists_subset_latticeBox c.support
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  -- the image of `T v` under `W (-y)` as a combination of the vectors `W (-x) v`
  have hWT : ∀ y, W (-y) (T v) = ∑ a ∈ c.support,
      (c a * ((z ^ (a.1 * y.2 - a.2 * y.1) : Circle) : ℂ)) • W (-(y - a)) v := by
    intro y
    rw [hT, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [_root_.smul_apply, map_smul, ← mul_apply_eq_comp, hmul,
      _root_.smul_apply, smul_smul]
    have h1 : (-y).1 * a.2 - (-y).2 * a.1 = a.1 * y.2 - a.2 * y.1 := by
      simp only [Prod.fst_neg, Prod.snd_neg]; ring
    have h2 : -y + a = -(y - a) := by abel
    rw [h1, h2]
  -- the estimate on the square of size `n`
  have key : ∀ n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * ‖T v‖ ≤
      ((2 * (n + N) + 1 : ℕ) : ℝ) * (‖R‖ * ‖v‖) := by
    intro n
    let K : Submodule ℂ H :=
      Submodule.span ℂ ((fun x => W (-x) v) '' (latticeBox (n + N) : Set (ℤ × ℤ)))
    have : FiniteDimensional ℂ K :=
      FiniteDimensional.span_of_finite ℂ ((latticeBox (n + N)).finite_toSet.image _)
    let b := stdOrthonormalBasis ℂ K
    let ξ : Fin (Module.finrank ℂ K) → ℓ²(ℤ × ℤ, ℂ) := fun i =>
      ∑ x ∈ latticeBox (n + N), lp.single 2 x (inner ℂ ((b i : K) : H) (W (-x) v))
    have hξ_apply : ∀ i, ∀ y ∈ latticeBox (n + N),
        ξ i y = inner ℂ ((b i : K) : H) (W (-y) v) := by
      intro i y hy
      simp only [ξ, lp.coeFn_sum, Finset.sum_apply, lp.single_apply, Pi.single_apply]
      rw [Finset.sum_eq_single y (fun x _ hxy => if_neg (Ne.symm hxy))
        (fun h => absurd hy h), if_pos rfl]
    have hξ_norm : ∀ i, ‖ξ i‖ ^ 2 =
        ∑ x ∈ latticeBox (n + N), ‖inner ℂ ((b i : K) : H) (W (-x) v)‖ ^ 2 := fun i =>
      norm_sq_sum_single _ _
    have hmemK : ∀ x ∈ latticeBox (n + N), W (-x) v ∈ K := fun x hx =>
      Submodule.subset_span ⟨x, hx, rfl⟩
    have hsumξ : ∑ i, ‖ξ i‖ ^ 2 = ((latticeBox (n + N)).card : ℝ) * ‖v‖ ^ 2 := by
      simp_rw [hξ_norm]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun x hx => by
        rw [sum_sq_norm_inner_stdOrthonormalBasis K (hmemK x hx), hW]]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hval : ∀ i, ∀ y ∈ latticeBox n, R (ξ i) y = inner ℂ ((b i : K) : H) (W (-y) (T v)) := by
      intro i y hy
      rw [hR, sum_smul_regularUnitary_apply, hWT, inner_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hξ_apply i _ (sub_mem_latticeBox hy (hN ha)), inner_smul_right]
    have hmemK' : ∀ y ∈ latticeBox n, W (-y) (T v) ∈ K := by
      intro y hy
      rw [hWT]
      exact Submodule.sum_mem _ fun a ha =>
        Submodule.smul_mem _ _ (hmemK _ (sub_mem_latticeBox hy (hN ha)))
    have hlow : ∀ y ∈ latticeBox n, ∑ i, ‖R (ξ i) y‖ ^ 2 = ‖T v‖ ^ 2 := by
      intro y hy
      rw [Finset.sum_congr rfl fun i _ => by rw [hval i y hy],
        sum_sq_norm_inner_stdOrthonormalBasis K (hmemK' y hy), hW]
    have h1 : ((latticeBox n).card : ℝ) * ‖T v‖ ^ 2 ≤ ∑ i, ‖R (ξ i)‖ ^ 2 := by
      calc ((latticeBox n).card : ℝ) * ‖T v‖ ^ 2
          = ∑ y ∈ latticeBox n, ∑ i, ‖R (ξ i) y‖ ^ 2 := by
            rw [Finset.sum_congr rfl hlow, Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i, ∑ y ∈ latticeBox n, ‖R (ξ i) y‖ ^ 2 := Finset.sum_comm
        _ ≤ ∑ i, ‖R (ξ i)‖ ^ 2 := Finset.sum_le_sum fun i _ => sum_sq_le_norm_sq _ _
    have h2 : ∑ i, ‖R (ξ i)‖ ^ 2 ≤ ‖R‖ ^ 2 * (((latticeBox (n + N)).card : ℝ) * ‖v‖ ^ 2) := by
      rw [← hsumξ, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
    have h3 : (((2 * n + 1 : ℕ) : ℝ) * ‖T v‖) ^ 2 ≤
        (((2 * (n + N) + 1 : ℕ) : ℝ) * (‖R‖ * ‖v‖)) ^ 2 := by
      have h12 := h1.trans h2
      rw [card_latticeBox, card_latticeBox] at h12
      calc (((2 * n + 1 : ℕ) : ℝ) * ‖T v‖) ^ 2
          = (((2 * n + 1) ^ 2 : ℕ) : ℝ) * ‖T v‖ ^ 2 := by push_cast; ring
        _ ≤ ‖R‖ ^ 2 * ((((2 * (n + N) + 1) ^ 2 : ℕ) : ℝ) * ‖v‖ ^ 2) := h12
        _ = (((2 * (n + N) + 1 : ℕ) : ℝ) * (‖R‖ * ‖v‖)) ^ 2 := by push_cast; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h3
  -- let `n` tend to infinity
  by_contra hlt
  rw [not_le] at hlt
  have hpos : 0 < ‖T v‖ - ‖R‖ * ‖v‖ := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) * (‖R‖ * ‖v‖) / (‖T v‖ - ‖R‖ * ‖v‖))
  rw [div_lt_iff₀ hpos] at hn
  have hk := key n
  push_cast at hk
  nlinarith [hk, hn, hpos]

end RotationAlgebra
