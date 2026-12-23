/-
Two horizontal Gaussian components of a seam cluster multiply to zero.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaussianSector.Determinant
import Canon.Lemmas.QuantisationTheory.BVBFV.GaussianSector.Moments
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamVanishing.SquareOfOddMatrix
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Two horizontal components of a seam cluster

A cluster at a seam has, in each horizontal direction, the same Gaussian integrand: the incidence
matrix `B`, weights `s` on the edges, and one one-form `θ_j = ∑ C_{ej} (B u)_e ω_e / s_e` for each
cycle in a basis `C`, the `ω_e` anticommuting.  The integral of the product of the `θ_j` is an
element `Φ`.  Two such components contract to the determinant of `Y N Y`, with
`Y = Cᵀ (ω / s²) C` and `N = (Cᵀ s⁻¹ C)⁻¹`, and `(Y N)²` is the square of a matrix with
anticommuting entries.  Hence `Φ * Φ = 0` as soon as there is a cycle.

## Main definitions

* `QuantisationTheory.BVBFV.GaussianSector.horizontalSector L η`: the moments of `L` contracted with
  the coefficients `η` of one one-form for each cycle.
* `QuantisationTheory.BVBFV.GaussianSector.clusterForm B C s ω`: these coefficients for a cluster.

## Main results

* `QuantisationTheory.BVBFV.GaussianSector.apply_horizontalSector`: it is the Gaussian integral.
* `QuantisationTheory.BVBFV.GaussianSector.horizontalSector_cluster_mul_self`: `Φ * Φ = 0`.

This file contains lemmas and auxiliary definitions only.
-/

open MvPolynomial Matrix MeasureTheory

noncomputable section

namespace QuantisationTheory.BVBFV.GaussianSector

variable {ι E : Type*} [Ring E] [Algebra ℝ E]

/-- The moments of `L` contracted with the ordered products of the coefficients `η`. -/
def horizontalSector [Fintype ι] {l : ℕ} (L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ) (η : Fin l → ι → E) : E :=
  ∑ a : Fin l → ι, L (∏ i, X (a i)) • (List.ofFn fun i => η i (a i)).prod

/-- An ordered product of sums is the sum over choices of the ordered products. -/
theorem prod_ofFn_sum_smul [Fintype ι] (u : ι → ℝ) {l : ℕ} (η : Fin l → ι → E) :
    (List.ofFn fun i => ∑ a, u a • η i a).prod =
      ∑ a : Fin l → ι, (∏ i, u (a i)) • (List.ofFn fun i => η i (a i)).prod := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i => η i.succ, Finset.sum_mul,
      ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [List.ofFn_succ, Fin.prod_univ_succ, smul_smul, mul_comm]

/-- The contraction is the Gaussian integral of the product of the one-forms `∑ u_a η_{ja}`,
tested against a linear functional. -/
theorem apply_horizontalSector [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) {l : ℕ}
    (η : Fin l → ι → E) (φ : E →ₗ[ℝ] ℝ) :
    φ (horizontalSector (gaussianFunctional hA) η) = ∫ u : ι → ℝ,
      φ (List.ofFn fun i => ∑ a, u a • η i a).prod * Real.exp (-(u ⬝ᵥ A *ᵥ u)) := by
  set p : MvPolynomial ι ℝ :=
    ∑ a : Fin l → ι, φ (List.ofFn fun i => η i (a i)).prod • ∏ i, X (a i) with hp
  have h : φ (horizontalSector (gaussianFunctional hA) η) = gaussianFunctional hA p := by
    simp only [horizontalSector, hp, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [h, gaussianFunctional_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp [hp, prod_ofFn_sum_smul, map_sum, map_smul, smul_eq_mul, map_prod, mul_comm]

/-- An odd element passes an ordered product with the sign of its length. -/
theorem prod_ofFn_mul {l : ℕ} {x : Fin l → E} {y : E} (h : ∀ i, x i * y = -(y * x i)) :
    (List.ofFn x).prod * y = (-1 : ℝ) ^ l • (y * (List.ofFn x).prod) := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih fun i => h i.succ, mul_smul_comm,
      ← mul_assoc, h 0, neg_mul, mul_assoc, pow_succ, mul_smul, neg_one_smul]

/-- Two ordered products of odd elements interleave into pairs. -/
theorem prod_ofFn_mul_prod_ofFn {l : ℕ} {x y : Fin l → E}
    (h : ∀ i j, x i * y j = -(y j * x i)) :
    (List.ofFn x).prod * (List.ofFn y).prod =
      (-1 : ℝ) ^ l.choose 2 • (List.ofFn fun i => x i * y i).prod := by
  induction l with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    rw [mul_assoc, ← mul_assoc _ (y 0), prod_ofFn_mul fun i => h i.succ 0, smul_mul_assoc,
      mul_smul_comm, mul_assoc (y 0), ih fun i j => h i.succ j.succ, mul_smul_comm,
      mul_smul_comm, smul_smul, ← pow_add, ← mul_assoc, Nat.choose_succ_succ, Nat.choose_one_right]

/-- **Two components and a determinant.**  For odd coefficients `η`, with their products of two
realised in a commutative algebra, two components are a determinant. -/
theorem horizontalSector_mul_self [Fintype ι] {L : MvPolynomial ι ℝ →ₗ[ℝ] ℝ} {K : ι → ι → ℝ}
    (hL : ∀ a p, L (X a * p) = ∑ b, K a b * L (pderiv b p)) {l : ℕ} {η : Fin l → ι → E}
    (hη : ∀ i a j b, η i a * η j b = -(η j b * η i a)) {R : Type*} [CommRing R] [Algebra ℝ R]
    {f : R →ₐ[ℝ] E} (hf : Function.Injective f) {P : Fin l × ι → Fin l × ι → R}
    (hP : ∀ x y, f (P x y) = η x.1 x.2 * η y.1 y.2) :
    horizontalSector L η * horizontalSector L η =
      ((-1) ^ (l.choose 2) * ((-1) ^ (l + l / 2) * L 1 ^ 2) : ℝ) •
        f (Matrix.det (Matrix.of fun i j => ∑ c, ∑ e, K c e • P (i, c) (j, e))) := by
  have hanti : ∀ x y, P x y = -P y x := fun x y => hf <| by rw [map_neg, hP, hP, hη]
  have hswap : ∀ x y z w, P x y * P z w = -(P x w * P z y) := fun x y z w => hf <| by
    simp only [map_neg, map_mul, hP, mul_assoc]
    rw [hη z.1 z.2 w.1 w.2, mul_neg, mul_neg, ← mul_assoc (η y.1 y.2), hη y.1 y.2 w.1 w.2,
      neg_mul, mul_neg, neg_neg, mul_assoc (η w.1 w.2), hη y.1 y.2 z.1 z.2, mul_neg, mul_neg]
  rw [mul_smul, ← map_smul, ← sum_moment_mul_moment_smul_prod hL hanti hswap, map_sum,
    Finset.smul_sum, horizontalSector, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hprod : f (∏ i, P (i, a i) (i, b i)) =
      (List.ofFn fun i => η i (a i) * η i (b i)).prod := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    simp [Function.comp_def, hP]
  rw [smul_mul_smul_comm, prod_ofFn_mul_prod_ofFn fun i j => hη i (a i) j (b j), smul_comm,
    map_smul, hprod]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {l : ℕ}

/-- The coefficient of `u_a` in the one-form of the cycle `j` of a cluster. -/
def clusterForm (B : Matrix κ ι ℝ) (C : Matrix κ (Fin l) ℝ) (s : κ → ℝ) (ω : κ → E) (j : Fin l)
    (a : ι) : E :=
  ∑ e, (C e j * B e a / s e) • ω e

omit [DecidableEq κ] in
/-- A combination of anticommuting elements anticommutes with another. -/
theorem sum_smul_mul_sum_smul {ω : κ → E} (hω : ∀ e e', ω e * ω e' = -(ω e' * ω e))
    (x y : κ → ℝ) :
    (∑ e, x e • ω e) * ∑ e, y e • ω e = -((∑ e, y e • ω e) * ∑ e, x e • ω e) := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
  rw [hω, smul_neg, mul_comm]

/-- The covariance seen by the edges is the inverse weight minus its part along the cycles. -/
theorem projection_identity [Fintype ι] [DecidableEq ι] {B : Matrix κ ι ℝ}
    {C : Matrix κ (Fin l) ℝ} {s : κ → ℝ} (hs : ∀ e, 0 < s e) (hB : Function.Injective B.mulVec)
    (hC : Function.Injective C.mulVec) (hBC : Bᵀ * C = 0)
    (hspan : ∀ y, Bᵀ *ᵥ y = 0 → ∃ x, C *ᵥ x = y) :
    B * (Bᵀ * diagonal s * B)⁻¹ * Bᵀ = diagonal s⁻¹ -
      diagonal s⁻¹ * C * (Cᵀ * diagonal s⁻¹ * C)⁻¹ * Cᵀ * diagonal s⁻¹ := by
  have hA : (Bᵀ * diagonal s * B).PosDef := by
    simpa using (PosDef.diagonal hs).conjTranspose_mul_mul_same hB
  have hN : (Cᵀ * diagonal s⁻¹ * C).PosDef := by
    simpa using (PosDef.diagonal (d := s⁻¹) fun e => inv_pos.2 (hs e)).conjTranspose_mul_mul_same hC
  have hSS : diagonal s * diagonal s⁻¹ = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun e => mul_inv_cancel₀ (hs e).ne')
  have hCB : Cᵀ * B = 0 := by simpa [transpose_mul] using congrArg transpose hBC
  set D := diagonal s⁻¹ - diagonal s⁻¹ * C * (Cᵀ * diagonal s⁻¹ * C)⁻¹ * Cᵀ * diagonal s⁻¹ -
    B * (Bᵀ * diagonal s * B)⁻¹ * Bᵀ with hD
  have hleft : Bᵀ * (diagonal s * D) = 0 := by
    simp only [hD, Matrix.mul_sub, ← Matrix.mul_assoc, hSS, Matrix.mul_one, Matrix.one_mul]
    rw [hBC,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA.isUnit)]
    simp
  choose x hx using fun e => hspan ((diagonal s * D).col e) <| by
    ext a
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hleft a) e
  have hX : diagonal s * D = C * (of x)ᵀ := by
    ext k e
    simpa [Matrix.mul_apply, mulVec, dotProduct] using (congrFun (hx e) k).symm
  have hDX : D = diagonal s⁻¹ * C * (of x)ᵀ := by
    rw [Matrix.mul_assoc, ← hX, ← Matrix.mul_assoc,
      show diagonal s⁻¹ * diagonal s = 1 by rw [← hSS, diagonal_mul_diagonal, diagonal_mul_diagonal]
                                            simp [mul_comm],
      Matrix.one_mul]
  have hzero : Cᵀ * D = 0 := by
    simp only [hD, Matrix.mul_sub, ← Matrix.mul_assoc, hCB, Matrix.zero_mul,
      sub_zero]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hN.isUnit), Matrix.one_mul,
      sub_self]
  rw [hDX, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hzero
  have hx0 : (of x)ᵀ = 0 := by
    rw [← Matrix.one_mul (of x)ᵀ, ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hN.isUnit), Matrix.mul_assoc,
      hzero, Matrix.mul_zero]
  rw [hx0, Matrix.mul_zero, hD, sub_eq_zero] at hDX
  exact hDX.symm

/-- **Two horizontal components of a seam cluster multiply to zero.**  `B` is the incidence matrix
with one vertex fixed, `C` a basis of cycles, `s` the weights and `ω` anticommuting. -/
theorem horizontalSector_cluster_mul_self [Fintype ι] [DecidableEq ι] {B : Matrix κ ι ℝ}
    {C : Matrix κ (Fin l) ℝ} {s : κ → ℝ} (hs : ∀ e, 0 < s e) (hB : Function.Injective B.mulVec)
    (hC : Function.Injective C.mulVec) (hBC : Bᵀ * C = 0)
    (hspan : ∀ y, Bᵀ *ᵥ y = 0 → ∃ x, C *ᵥ x = y) (hl : 0 < l)
    {ω : κ → E} (hω : ∀ e e', ω e * ω e' = -(ω e' * ω e)) (hA : (Bᵀ * diagonal s * B).PosDef) :
    horizontalSector (gaussianFunctional hA) (clusterForm B C s ω) *
      horizontalSector (gaussianFunctional hA) (clusterForm B C s ω) = 0 := by
  have : IsAddTorsionFree E := IsAddTorsionFree.of_isTorsionFree ℝ E
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  set η := clusterForm B C s ω with hηdef
  set N : Matrix (Fin l) (Fin l) ℝ := (Cᵀ * diagonal s⁻¹ * C)⁻¹ with hNdef
  set K : ι → ι → ℝ := fun a b => (Bᵀ * diagonal s * B)⁻¹ a b / 2 with hKdef
  have hη : ∀ i a j b, η i a * η j b = -(η j b * η i a) := fun i a j b =>
    sum_smul_mul_sum_smul hω _ _
  let S : Set E := Set.range fun p : (Fin l × ι) × Fin l × ι => η p.1.1 p.1.2 * η p.2.1 p.2.2
  have : IsMulCommutative (Algebra.adjoin ℝ S) := Algebra.isMulCommutative_adjoin ℝ fun u hu v hv => by
    obtain ⟨⟨⟨i, a⟩, j, b⟩, rfl⟩ := hu
    obtain ⟨⟨⟨i', a'⟩, j', b'⟩, rfl⟩ := hv
    simp only [mul_assoc]
    rw [← mul_assoc (η j b), hη j b i' a', neg_mul, mul_neg, mul_assoc, hη j b j' b', mul_neg,
      mul_neg, neg_neg, ← mul_assoc, hη i a i' a', neg_mul, mul_assoc, ← mul_assoc (η i a),
      hη i a j' b', neg_mul, mul_neg, neg_neg, mul_assoc]
  open scoped IsMulCommutative in
  let P : Fin l × ι → Fin l × ι → Algebra.adjoin ℝ S := fun x y =>
    ⟨η x.1 x.2 * η y.1 y.2, Algebra.subset_adjoin ⟨(x, y), rfl⟩⟩
  open scoped IsMulCommutative in
  rw [horizontalSector_mul_self (K := K) (gaussianFunctional_X_mul hA) hη
    (f := (Algebra.adjoin ℝ S).val) Subtype.val_injective (P := P) fun x y => rfl]
  set M : Matrix (Fin l) (Fin l) (Algebra.adjoin ℝ S) :=
    Matrix.of fun i j => ∑ c, ∑ e, K c e • P (i, c) (j, e) with hM
  -- the matrix with anticommuting entries
  let Z : Matrix (Fin l) (Fin l) E := Matrix.of fun i q =>
    ∑ e, (C e i * (C * N) e q / s e ^ 2) • ω e
  let T : Matrix (Fin l) (Fin l) (Algebra.adjoin ℝ S) :=
    M * ((-2 : ℝ) • N).map (algebraMap ℝ (Algebra.adjoin ℝ S))
  have hproj : ∀ k m, ∑ c, ∑ e, B k c * K c e * B m e = 2⁻¹ * ((diagonal s⁻¹ : Matrix κ κ ℝ) k m -
      (C * N * Cᵀ) k m / (s k * s m)) := fun k m => by
    have h := congrFun (congrFun (projection_identity hs hB hC hBC hspan) k) m
    rw [← hNdef, show diagonal s⁻¹ * C * N * Cᵀ * diagonal s⁻¹ =
        diagonal s⁻¹ * (C * N * Cᵀ) * diagonal s⁻¹ by simp only [Matrix.mul_assoc],
      Matrix.sub_apply, mul_diagonal, diagonal_mul] at h
    calc ∑ c, ∑ e, B k c * K c e * B m e = 2⁻¹ * (B * (Bᵀ * diagonal s * B)⁻¹ * Bᵀ) k m := by
          simp only [Matrix.mul_apply (N := Bᵀ), Matrix.mul_apply (M := B), transpose_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by
            simp only [hKdef]; ring
      _ = _ := by rw [h, Pi.inv_apply, Pi.inv_apply]; ring
  have hMval : ∀ i j, ((M i j : Algebra.adjoin ℝ S) : E) = ∑ k, ∑ m,
      (-(2 : ℝ)⁻¹ * (C k i * C m j * (C * N * Cᵀ) k m / (s k ^ 2 * s m ^ 2))) • (ω k * ω m) := by
    intro i j
    simp only [hM, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, P, hηdef,
      clusterForm, Finset.sum_mul_sum, smul_mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← Finset.sum_smul]
    rcases eq_or_ne k m with rfl | hne
    · have h0 : ω k * ω k = 0 := by
        have := hω k k
        rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at this
        exact this.resolve_left two_ne_zero
      simp [h0]
    · congr 1
      have h := hproj k m
      rw [diagonal_apply_ne _ hne, zero_sub] at h
      calc _ = C k i / s k * (C m j / s m) * ∑ c, ∑ e, B k c * K c e * B m e := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
        _ = _ := by rw [h]; ring
  have hT : T.map (Algebra.adjoin ℝ S).val = Z * Z := by
    ext i j
    simp only [T, Z, Matrix.map_apply, Matrix.mul_apply (M := M), Matrix.mul_apply (M := Z),
      map_mul, Subalgebra.coe_val, Matrix.smul_apply, smul_eq_mul,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SetLike.val_smul,
      Subalgebra.coe_algebraMap, hMval, Matrix.of_apply, mul_smul_comm,
      ← Algebra.commutes (R := ℝ) (A := E), ← Algebra.smul_def,
      Finset.sum_mul_sum, smul_mul_assoc, Finset.smul_sum, smul_smul]
    refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun k _ => ?_) Finset.sum_comm)
    refine Finset.sum_comm.trans (Eq.trans (Finset.sum_congr rfl fun m _ => ?_) Finset.sum_comm)
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    calc ∑ q, -2 * (N q j * (-2⁻¹ * (C k i * C m q * (C * N * Cᵀ) k m / (s k ^ 2 * s m ^ 2))))
        = C k i * (C * N * Cᵀ) k m / (s k ^ 2 * s m ^ 2) * (C * N) m j := by
          rw [Matrix.mul_apply (M := C) (N := N), Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
      _ = _ := by
          rw [Matrix.mul_apply (M := C * N) (N := Cᵀ), Finset.mul_sum, Finset.sum_div,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun q _ => by rw [transpose_apply]; ring
  have hdet : T.det = 0 := det_eq_zero_of_square (Algebra.adjoin ℝ S).val.toRingHom
    Subtype.val_injective (fun a b c d => sum_smul_mul_sum_smul hω _ _) hT
  have hN : IsUnit ((-2 : ℝ) • N).det := by
    rw [det_smul]
    refine (IsUnit.pow _ (isUnit_iff_ne_zero.2 (by norm_num))).mul ?_
    exact Matrix.isUnit_nonsing_inv_det _ ((Matrix.isUnit_iff_isUnit_det _).1
      ((PosDef.diagonal (d := s⁻¹) fun e => inv_pos.2 (hs e)).conjTranspose_mul_mul_same hC).isUnit)
  have hdet0 : M.det = 0 := by
    rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hdet
    exact (hN.map (algebraMap ℝ (Algebra.adjoin ℝ S))).mul_left_eq_zero.1 hdet
  rw [hdet0, map_zero, smul_zero]

end QuantisationTheory.BVBFV.GaussianSector

end
