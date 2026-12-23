/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Seifert forms with trivial Alexander polynomial

An integer matrix `V` whose skew part `A = V - Vᵀ` is unimodular gives the endomorphism `N` with
`V = A N`.  If `det (T V - Vᵀ)` is a unit of `ℤ[T;T⁻¹]`, the characteristic polynomial of `N` has no
roots but `0` and `1`, so the lattice is the sum of the kernels of high powers of `N` and of
`1 - N`.  The form of `V` vanishes on each of them and its skew part pairs them perfectly.  For a
Seifert matrix of a knot with Alexander polynomial one this gives half a symplectic basis on which
all the linking numbers vanish.

## Main results

* `TopologicalFour.InfiniteCyclic.exists_charpoly_dvd`: the characteristic polynomial of `N`
  divides a power of `X (X - 1)`.
* `TopologicalFour.InfiniteCyclic.exists_seifertForm_basis`: the symplectic basis of two halves on which
  the form vanishes.
-/

open Matrix LaurentPolynomial

namespace TopologicalFour.InfiniteCyclic

variable {n : ℕ}

/-- If `A N = V` with `A = V - Vᵀ` and `det (T V - Vᵀ)` is a unit, the characteristic
polynomial of `N` divides a power of `X (X - 1)`. -/
theorem exists_charpoly_dvd {V N : Matrix (Fin n) (Fin n) ℤ} (hN : (V - Vᵀ) * N = V)
    (hΔ : IsUnit ((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det) :
    ∃ j : ℕ, N.charpoly ∣ (Polynomial.X * (Polynomial.X - 1)) ^ j := by
  classical
  let K := FractionRing (Polynomial ℤ)
  let ι : Polynomial ℤ →+* K := algebraMap _ _
  have hinj : Function.Injective ι := IsFractionRing.injective (Polynomial ℤ) K
  set x : K := ι Polynomial.X with hx
  have hx0 : x ≠ 0 := fun e => Polynomial.X_ne_zero (hinj (e.trans (map_zero ι).symm))
  have hx1 : x - 1 ≠ 0 := fun e => by
    rw [hx, ← map_one ι, ← map_sub] at e
    exact Polynomial.X_sub_C_ne_zero (1 : ℤ) (by simpa using hinj (e.trans (map_zero ι).symm))
  set τ : Kˣ := Units.mk0 ((x - 1) / x) (div_ne_zero hx1 hx0) with hτ
  let ev : ℤ[T;T⁻¹] →+* K := eval₂ (Int.castRingHom K) τ
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hΔ
  obtain ⟨m, w₀, hw₀⟩ : ∃ (m : ℕ) (w₀ : Polynomial ℤ), w * T (m : ℤ) = Polynomial.toLaurent w₀ :=
    let ⟨m, w₀, h⟩ := exists_T_pow w
    ⟨m, w₀, h.symm⟩
  have hevT : ∀ e : ℕ, ev (T (e : ℤ)) = ((x - 1) / x) ^ e := fun e => by
    simp [ev, eval₂_T, hτ]
  -- the determinant at `T = (X - 1) / X` is the characteristic polynomial up to a scalar
  have hM : (((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).map ev) =
      x⁻¹ • ((((V - Vᵀ).map Polynomial.C) * N.charmatrix).map ι) := by
    have e : ((V - Vᵀ).map Polynomial.C) * N.charmatrix =
        (Polynomial.X : Polynomial ℤ) • (V - Vᵀ).map Polynomial.C - V.map Polynomial.C := by
      rw [Matrix.charmatrix, mul_sub, RingHom.mapMatrix_apply, ← Matrix.map_mul, hN]
      congr 1
      ext i k
      simp [Matrix.scalar_apply, Matrix.mul_diagonal, mul_comm]
    rw [e]
    ext i k
    have hC : ∀ a : ℤ, ι (Polynomial.C a) = (a : K) := fun a => by simp
    have hev : ∀ a : ℤ, ev (C a) = (a : K) := fun a => by simp [ev]
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
      map_mul, hC, hev, transpose_apply, hevT 1 |> fun h => (by simpa using h :
        ev (T 1) = (x - 1) / x), ← hx]
    have hi : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
    rw [sub_div, div_self hx0, one_div]
    linear_combination (-((V i k : K) - (V k i : K))) * hi
  have hdet : ev (((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det) * x ^ n =
      ι (Polynomial.C (V - Vᵀ).det * N.charpoly) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hM, det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, det_mul, RingHom.map_mul, inv_pow]
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul, Matrix.charpoly,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_mul]
  -- homogenise the cofactor
  obtain ⟨d, hd⟩ : ∃ d, w₀.natDegree = d := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial ℤ, ι W = ev (Polynomial.toLaurent w₀) * x ^ d := by
    refine ⟨∑ i ∈ Finset.range (d + 1), Polynomial.C (w₀.coeff i) *
      (Polynomial.X - 1) ^ i * Polynomial.X ^ (d - i), ?_⟩
    conv_rhs => rw [w₀.as_sum_range_C_mul_X_pow, hd]
    rw [map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [Polynomial.toLaurent_C_mul_X_pow, map_mul, map_mul, map_mul ev, hevT, map_pow, map_pow,
      map_sub, map_one, ← hx, div_pow]
    have hsplit : x ^ d = x ^ (d - i) * x ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit]
    have hxi : x ^ i ≠ 0 := pow_ne_zero _ hx0
    have hCi : ev (C (w₀.coeff i)) = ι (Polynomial.C (w₀.coeff i)) := by simp [ev]
    rw [hCi]
    linear_combination (-(ι (Polynomial.C (w₀.coeff i)) * x ^ (d - i))) * div_mul_cancel₀ ((x - 1) ^ i) hxi
  have key : Polynomial.C (V - Vᵀ).det * N.charpoly * W * Polynomial.X ^ m =
      (Polynomial.X - 1) ^ m * Polynomial.X ^ (n + d) := by
    refine hinj ?_
    have h1 : ev (((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det) *
        ev (Polynomial.toLaurent w₀) = ((x - 1) / x) ^ m := by
      rw [← map_mul, ← hw₀, ← mul_assoc, hw, one_mul, hevT]
    rw [map_mul ι, map_mul ι, ← hdet, hW, map_mul, map_pow, map_pow, map_pow, map_sub, map_one,
      ← hx, pow_add]
    calc _ = ev (((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det) *
            ev (Polynomial.toLaurent w₀) * x ^ m * (x ^ n * x ^ d) := by ring
      _ = _ := by rw [h1, ← mul_pow, div_mul_cancel₀ _ hx0]
  refine ⟨m + (n + d), dvd_trans (b := (Polynomial.X - 1) ^ m *
    Polynomial.X ^ (n + d)) ⟨Polynomial.C (V - Vᵀ).det * W * Polynomial.X ^ m,
      key.symm.trans (by ring)⟩ ?_⟩
  rw [mul_pow, mul_comm (Polynomial.X ^ _)]
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega))

/-- **A Seifert form with trivial Alexander polynomial vanishes on two complementary halves of a
symplectic basis.** -/
theorem exists_seifertForm_basis {V : Matrix (Fin n) (Fin n) ℤ} (hA : IsUnit (V - Vᵀ).det)
    (hΔ : IsUnit ((T 1 : ℤ[T;T⁻¹]) • V.map C - Vᵀ.map C).det) :
    ∃ (g : ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ (Fin n → ℤ)),
      (∀ i k, b (.inl i) ⬝ᵥ V *ᵥ b (.inl k) = 0) ∧ (∀ i k, b (.inr i) ⬝ᵥ V *ᵥ b (.inr k) = 0) ∧
        ∀ i k, b (.inl i) ⬝ᵥ (V - Vᵀ) *ᵥ b (.inr k) = if i = k then 1 else 0 := by
  classical
  set A := V - Vᵀ with hAdef
  set N := A⁻¹ * V with hNdef
  have hN : A * N = V := by rw [hNdef, ← mul_assoc, Matrix.mul_nonsing_inv _ hA, one_mul]
  obtain ⟨j, hj⟩ := exists_charpoly_dvd hN hΔ
  let ω : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) →ₗ[ℤ] ℤ := Matrix.toLinearMap₂' ℤ A
  have hω : ∀ u v, ω u v = u ⬝ᵥ A *ᵥ v := fun u v => Matrix.toLinearMap₂'_apply' A u v
  let f : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := N.mulVecLin
  have hf : ∀ u, f u = N *ᵥ u := fun _ => rfl
  -- the form of `V` through `N`
  have hθ : ∀ u v, u ⬝ᵥ V *ᵥ v = ω u (f v) := fun u v => by rw [hω, hf, mulVec_mulVec, hN]
  have hadj : ∀ u v, ω u (f v) = ω ((LinearMap.id - f : (Fin n → ℤ) →ₗ[ℤ] _) u) v := fun u v => by
    have h1 : ω (f u) v = -(v ⬝ᵥ V *ᵥ u) := by
      rw [hθ v u, hω, hω, dotProduct_mulVec v A, ← mulVec_transpose, dotProduct_comm (Aᵀ *ᵥ v),
        show Aᵀ = -A by rw [hAdef, transpose_sub, transpose_transpose, neg_sub], neg_mulVec,
        dotProduct_neg, neg_neg]
    rw [LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.sub_apply, h1, ← hθ, hω, hAdef, sub_mulVec,
      dotProduct_sub, sub_neg_eq_add, dotProduct_mulVec v V u, ← mulVec_transpose,
      dotProduct_comm (Vᵀ *ᵥ v), sub_add_cancel]
  -- the two halves
  set P : Polynomial ℤ := Polynomial.X ^ j with hP
  set Q : Polynomial ℤ := (Polynomial.X - 1) ^ j with hQ
  have hPQ : IsCoprime P Q := by
    refine IsCoprime.pow ⟨1, -1, ?_⟩
    ring
  have hzero : Polynomial.aeval f (P * Q) = 0 := by
    have hf' : f = Matrix.toLinAlgEquiv' N := rfl
    obtain ⟨R, hR⟩ := hj
    rw [hP, hQ, ← mul_pow, hR, map_mul, hf', Polynomial.aeval_algHom_apply,
      Matrix.aeval_self_charpoly, map_zero, zero_mul]
  set L := LinearMap.ker (Polynomial.aeval f P)
  set L' := LinearMap.ker (Polynomial.aeval f Q)
  have hcompl : IsCompl L L' := by
    refine ⟨Polynomial.disjoint_ker_aeval_of_isCoprime f hPQ, codisjoint_iff.2 ?_⟩
    rw [Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime f hPQ, hzero, LinearMap.ker_zero]
  -- the skew part vanishes on each half
  set g' : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ) := LinearMap.id - f with hg'
  have hpow : ∀ (i : ℕ) u v, ω u ((f ^ i) v) = ω ((g' ^ i) u) v := fun i => by
    induction i with
    | zero => intro u v; rfl
    | succ i ih =>
      intro u v
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, hadj, ih]
  have hQf : ∀ u, Polynomial.aeval f Q u = (-1 : ℤ) ^ j • (g' ^ j) u := fun u => by
    rw [hQ, map_pow, map_sub, Polynomial.aeval_X, map_one, hg',
      show f - 1 = (-1 : ℤ) • (LinearMap.id - f : (Fin n → ℤ) →ₗ[ℤ] _) by
        rw [neg_one_smul, neg_sub, Module.End.one_eq_id], smul_pow, LinearMap.smul_apply]
  have hLmem : ∀ u, u ∈ L ↔ (f ^ j) u = 0 := fun u => by
    rw [LinearMap.mem_ker, hP, map_pow, Polynomial.aeval_X]
  have hL'mem : ∀ u, u ∈ L' ↔ (g' ^ j) u = 0 := fun u => by
    rw [LinearMap.mem_ker, hQf, smul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num))]
  obtain ⟨a, c, hac⟩ := hPQ
  have hsol : ∀ v, v = Polynomial.aeval f a (Polynomial.aeval f P v) +
      Polynomial.aeval f c (Polynomial.aeval f Q v) := fun v => by
    have h := congrArg (fun q => Polynomial.aeval f q v) hac
    simpa [map_add, map_mul, Module.End.mul_apply] using h.symm
  have hcomm : ∀ (p q : Polynomial ℤ) v,
      Polynomial.aeval f p (Polynomial.aeval f q v) = Polynomial.aeval f q (Polynomial.aeval f p v) :=
    fun p q v => by rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
  have hLL : ∀ u ∈ L, ∀ v ∈ L, ω u v = 0 := fun u hu v hv => by
    have hu' : ∃ z, u = (g' ^ j) z := ⟨(-1 : ℤ) ^ j • Polynomial.aeval f c u, by
      rw [map_smul, ← hQf, hcomm]
      simpa [LinearMap.mem_ker.1 hu] using hsol u⟩
    obtain ⟨z, rfl⟩ := hu'
    rw [← hpow, (hLmem v).1 hv, map_zero]
  have hL'L' : ∀ u ∈ L', ∀ v ∈ L', ω u v = 0 := fun u hu v hv => by
    have hv' : ∃ z, v = (f ^ j) z := ⟨Polynomial.aeval f a v, by
      rw [show (f ^ j) (Polynomial.aeval f a v) = Polynomial.aeval f P (Polynomial.aeval f a v) by
        rw [hP, map_pow, Polynomial.aeval_X], hcomm]
      simpa [LinearMap.mem_ker.1 hv] using hsol v⟩
    obtain ⟨z, rfl⟩ := hv'
    rw [hpow, (hL'mem u).1 hu, map_zero, LinearMap.zero_apply]
  -- each half is stable under the endomorphism, so the form of `V` vanishes there
  have hstab : ∀ (p : Polynomial ℤ) v, v ∈ LinearMap.ker (Polynomial.aeval f p) →
      f v ∈ LinearMap.ker (Polynomial.aeval f p) := fun p v hv => by
    have h := hcomm p Polynomial.X v
    rw [Polynomial.aeval_X, LinearMap.mem_ker.1 hv, map_zero] at h
    exact LinearMap.mem_ker.2 h
  -- the skew part pairs the halves perfectly
  have hωinj : Function.Injective fun v => ω.flip v := fun v v' e => by
    have h : A *ᵥ v = A *ᵥ v' := funext fun i => by
      have := LinearMap.congr_fun e (Pi.single i 1)
      simpa [hω] using this
    simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hA] using congrArg (A⁻¹ *ᵥ ·) h
  have hωsurj : ∀ φ : (Fin n → ℤ) →ₗ[ℤ] ℤ, ∃ v, ∀ u, ω u v = φ u := fun φ =>
    ⟨A⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun u => by
      rw [hω, mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, one_mulVec]
      rw [LinearMap.pi_apply_eq_sum_univ φ u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul]
      congr 1
      exact congrArg φ (funext fun k => by simp [Pi.single_apply, eq_comm])⟩
  let pairing : L' →ₗ[ℤ] Module.Dual ℤ L := (ω.compl₁₂ L.subtype L'.subtype).flip
  have hbij : Function.Bijective pairing := by
    refine ⟨fun y y' e => Subtype.ext (hωinj (LinearMap.ext fun u => ?_)), fun φ => ?_⟩
    · obtain ⟨l, l', rfl⟩ : ∃ (l : L) (l' : L'), (l : Fin n → ℤ) + l' = u :=
        ⟨(Submodule.prodEquivOfIsCompl _ _ hcompl).symm u |>.1,
          (Submodule.prodEquivOfIsCompl _ _ hcompl).symm u |>.2,
          (Submodule.prodEquivOfIsCompl _ _ hcompl).apply_symm_apply u⟩
      have h1 : ω l y = ω l y' := LinearMap.congr_fun e l
      simp [h1, hL'L' _ l'.2 _ y.2, hL'L' _ l'.2 _ y'.2]
    · obtain ⟨v, hv⟩ := hωsurj (φ.comp ((LinearMap.fst ℤ L L').comp
        (Submodule.prodEquivOfIsCompl _ _ hcompl).symm.toLinearMap))
      obtain ⟨l, l', rfl⟩ : ∃ (l : L) (l' : L'), (l : Fin n → ℤ) + l' = v :=
        ⟨(Submodule.prodEquivOfIsCompl _ _ hcompl).symm v |>.1,
          (Submodule.prodEquivOfIsCompl _ _ hcompl).symm v |>.2,
          (Submodule.prodEquivOfIsCompl _ _ hcompl).apply_symm_apply v⟩
      refine ⟨l', LinearMap.ext fun u => ?_⟩
      have := hv u
      simpa [pairing, hLL _ u.2 _ l.2] using this
  obtain ⟨g, bL⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
  let bL' : Module.Basis (Fin g) ℤ L' := bL.dualBasis.map (LinearEquiv.ofBijective pairing hbij).symm
  refine ⟨g, (bL.prod bL').map (Submodule.prodEquivOfIsCompl _ _ hcompl), fun i k => ?_,
    fun i k => ?_, fun i k => ?_⟩
  · simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    rw [hθ]
    exact hLL _ (bL i).2 _ (hstab P _ (bL k).2)
  · simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
    rw [hθ]
    exact hL'L' _ (bL' i).2 _ (hstab Q _ (bL' k).2)
  · simp only [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Sum.elim_inr,
      Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero, zero_add]
    rw [← hω]
    have h : pairing (bL' k) = bL.dualBasis k := by
      simp [bL']
    have h2 := LinearMap.congr_fun h (bL i)
    rw [Module.Basis.dualBasis_apply_self] at h2
    exact h2.trans (by simp)

end TopologicalFour.InfiniteCyclic
