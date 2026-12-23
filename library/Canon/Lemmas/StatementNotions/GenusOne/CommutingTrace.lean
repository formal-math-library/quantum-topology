/-
Traces over commuting pairs of points of an affine group.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.InvariantTheory.Restriction.Image
import Canon.Lemmas.RingTheory.RegularLocal.SmoothDimension
import Canon.Lemmas.StatementNotions.CommutingPairs.PointMatrix
import Canon.Lemmas.StatementNotions.GenusOne.ProjectiveTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Traces over commuting pairs

Let `H` be the ring of functions on a complex affine group `G`, and let `B` be a matrix of functions
that conjugation by `G` carries to conjugate matrices in a representation `ρ`.  If `B / D`, for an
invariant function `D`, is a root of a monic polynomial over `H`, then `tr (B (x) ρ (y)) / D (x)` is
the value of a function on `G × G` at all commuting pairs `(x, y)` with `D (x) ≠ 0`.  Indeed `B / D`
acts on the module that its powers generate, and this module has a finite projective dimension, as
`G` is smooth.

## Main definitions

* `StatementNotions.GenusOne.conjugate`: the functions `a (y⁻¹ * x * y)` of two points.
* `StatementNotions.GenusOne.powers`: the multiples of the powers of a matrix.

## Main results

* `StatementNotions.GenusOne.exists_trace_eq`: the theorem.
-/

noncomputable section

open AffineGroup Matrix StatementNotions.CommutingPairs Submodule TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
open Polynomial (aeval)
open scoped Kronecker Polynomial

namespace StatementNotions.GenusOne

/-- If `B / D` is a root of a monic polynomial, then multiplication by it is given, in the multiples
of its powers, by a matrix. -/
theorem exists_companion {H A : Type*} [CommRing H] [Ring A] [Algebra H A] {B : A} {D : H}
    {p : H[X]} (hp : p.Monic) {e : ℕ} (he : p.natDegree = e + 1)
    (h0 : aeval B (p.scaleRoots D) = 0) :
    ∃ C : Matrix (Fin (e + 1)) (Fin (e + 1)) H, ∀ j,
      D • ∑ i, C i j • D ^ (e - i : ℕ) • B ^ (i : ℕ) = D ^ (e - j : ℕ) • B ^ (j + 1 : ℕ) := by
  have h (j : Fin (e + 1)) : ∃ u : Fin (e + 1) → H,
      D • ∑ i, u i • D ^ (e - i : ℕ) • B ^ (i : ℕ) = D ^ (e - j : ℕ) • B ^ (j + 1 : ℕ) := by
    obtain hj | hj := (Nat.le_of_lt_succ j.2).lt_or_eq
    · refine ⟨Pi.single ⟨j + 1, Nat.succ_lt_succ hj⟩ 1, ?_⟩
      rw [Fintype.sum_eq_single ⟨j + 1, Nat.succ_lt_succ hj⟩ fun i hi => by
        rw [Pi.single_eq_of_ne hi, zero_smul], Pi.single_eq_same, one_smul, smul_smul, ← pow_succ']
      congr 2
      lia
    · refine ⟨fun i => -p.coeff i, ?_⟩
      rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_scaleRoots, he,
        Finset.sum_range_succ, Finset.sum_range, ← he, Polynomial.coeff_scaleRoots_natDegree,
        hp.leadingCoeff, one_smul, he, add_comm, add_eq_zero_iff_eq_neg] at h0
      rw [hj, tsub_self, pow_zero, one_smul, h0, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_scaleRoots, he, smul_smul, smul_smul, ← neg_smul]
      congr 1
      rw [Nat.succ_sub (Nat.le_of_lt_succ i.2), pow_succ]
      ring
  choose u hu using h
  exact ⟨.of fun i j => u j i, hu⟩

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H]

/-- The function `a (y⁻¹ * x * y)` of two points `x` and `y`. -/
def conjugate : H →ₐ[ℂ] H ⊗[ℂ] H :=
  ((.of includeRight : Points ℂ H (H ⊗[ℂ] H))⁻¹ * .of includeLeft * .of includeRight).hom

theorem productMap_conjugate (x y : Points ℂ H ℂ) (a : H) :
    productMap x.hom y.hom (conjugate a) = (y⁻¹ * x * y).hom a := by
  have hx : Points.map (productMap x.hom y.hom) (.of includeLeft) = x :=
    congrArg Points.of (Algebra.TensorProduct.productMap_left _ _)
  have hy : Points.map (productMap x.hom y.hom) (.of includeRight) = y :=
    congrArg Points.of (Algebra.TensorProduct.productMap_right _ _)
  have h : Points.map (productMap x.hom y.hom) (.of conjugate) = y⁻¹ * x * y := by
    rw [conjugate, Points.of_hom, map_mul, map_mul, map_inv, hx, hy]
  exact congrArg (fun z : Points ℂ H ℂ => z.hom a) h

variable {N : ℕ} {c : Fin N → Fin N → H} {B : Matrix (Fin N) (Fin N) H} {D : H}

/-- The multiples `D ^ (e - i) * B ^ i` of the powers of a matrix, side by side. -/
def powers (B : Matrix (Fin N) (Fin N) H) (D : H) (e : ℕ) :
    Matrix (Fin N) (Fin (e + 1) × Fin N) H :=
  .of fun k s => (D ^ (e - s.1 : ℕ) • B ^ (s.1 : ℕ)) k s.2

/-- Multiplication by `B / D` on the multiples of the powers of `B`, at two points. -/
theorem powers_mul_kronecker (hc : FDComod.IsComatrix (k := ℂ) c)
    (hB : ∀ x y : Points ℂ H ℂ,
      B.map (y * x * y⁻¹).hom = pointMatrix c y * B.map x.hom * pointMatrix c y⁻¹)
    (hD : ∀ x y : Points ℂ H ℂ, (y * x * y⁻¹).hom D = x.hom D) {e : ℕ}
    {C : Matrix (Fin (e + 1)) (Fin (e + 1)) H}
    (hC : ∀ j, D • ∑ i, C i j • D ^ (e - i : ℕ) • B ^ (i : ℕ) = D ^ (e - j : ℕ) • B ^ (j + 1 : ℕ))
    (x y : Points ℂ H ℂ) :
    (D • powers B D e).map x.hom * (C.map x.hom ⊗ₖ pointMatrix c y) =
      pointMatrix c y * B.map (y⁻¹ * x * y).hom * (powers B D e).map (y⁻¹ * x * y).hom := by
  have hx : y * (y⁻¹ * x * y) * y⁻¹ = x := by group
  have h1 : SemiconjBy (pointMatrix c y) (B.map (y⁻¹ * x * y).hom) (B.map x.hom) := by
    have h := hB (y⁻¹ * x * y) y
    rw [hx] at h
    rw [SemiconjBy, h, Matrix.mul_assoc _ _ (pointMatrix c y), ← pointMatrix_mul hc,
      inv_mul_cancel, pointMatrix_one hc, mul_one]
  have h2 : (y⁻¹ * x * y).hom D = x.hom D := by rw [← hD _ y, hx]
  have hm (z : Points ℂ H ℂ) (m n : ℕ) :
      (D ^ m • B ^ n).map z.hom = z.hom D ^ m • B.map z.hom ^ n := by
    rw [Matrix.map_smul' _ _ _ (map_mul _), map_pow]
    exact congrArg _ (map_pow z.hom.mapMatrix B n)
  ext k ⟨j, l⟩
  have h3 : (D ^ (e - j : ℕ) • B ^ (j + 1 : ℕ)).map x.hom * pointMatrix c y =
      pointMatrix c y * B.map (y⁻¹ * x * y).hom *
        (D ^ (e - j : ℕ) • B ^ (j : ℕ)).map (y⁻¹ * x * y).hom := by
    rw [hm, hm, smul_mul_assoc, mul_smul_comm, ← (h1.pow_right _).eq, h2, pow_succ', ← mul_assoc]
  refine Eq.trans ?_ (congrFun (congrFun h3 k) l)
  rw [← hC]
  simp only [mul_apply, Fintype.sum_prod_type_right, map_apply, kroneckerMap_apply, powers,
    Matrix.smul_apply, of_apply, Matrix.sum_apply, smul_eq_mul, map_mul, map_sum, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The matrix of multiplication by `B / D` at two points keeps the relations between the multiples
of the powers of `B`. -/
theorem mulVec_kronecker_eq_zero (hc : FDComod.IsComatrix (k := ℂ) c)
    (hB : ∀ x y : Points ℂ H ℂ,
      B.map (y * x * y⁻¹).hom = pointMatrix c y * B.map x.hom * pointMatrix c y⁻¹)
    (hD : ∀ x y : Points ℂ H ℂ, (y * x * y⁻¹).hom D = x.hom D) {e : ℕ}
    {C : Matrix (Fin (e + 1)) (Fin (e + 1)) H}
    (hC : ∀ j, D • ∑ i, C i j • D ^ (e - i : ℕ) • B ^ (i : ℕ) = D ^ (e - j : ℕ) • B ^ (j + 1 : ℕ))
    {v : Fin (e + 1) × Fin N → H} (hv : (D • powers B D e) *ᵥ v = 0) (x y : Points ℂ H ℂ) :
    (D • powers B D e).map x.hom *ᵥ (C.map x.hom ⊗ₖ pointMatrix c y) *ᵥ
      ((y⁻¹ * x * y).hom ∘ v) = 0 := by
  by_cases hx : x.hom D = 0
  · have h : (D • powers B D e).map x.hom = 0 := by
      ext k s
      simp [hx]
    rw [h, zero_mulVec]
  have h2 : (y⁻¹ * x * y).hom D = x.hom D := by
    rw [← hD _ y]
    group
  rw [mulVec_mulVec, powers_mul_kronecker hc hB hD hC, ← mulVec_mulVec]
  have h3 : (powers B D e).map (y⁻¹ * x * y).hom *ᵥ ((y⁻¹ * x * y).hom ∘ v) = 0 := by
    ext k
    have h := congrArg (y⁻¹ * x * y).hom (congrFun hv k)
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, h2, Pi.zero_apply, map_zero] at h
    exact (RingHom.map_mulVec (y⁻¹ * x * y).hom.toRingHom _ v k).symm.trans
      ((mul_eq_zero.1 h).resolve_left hx)
  rw [h3, mulVec_zero]

/-- **The trace of a root times a point, over commuting pairs.**  An equivariant matrix that is, up
to an invariant factor `D`, integral over the functions gives a function whose values at commuting
pairs are the traces of the quotient by `D` times the matrix of the second point. -/
theorem exists_trace_eq [Algebra.FiniteType ℂ H] (hc : FDComod.IsComatrix (k := ℂ) c)
    (B : Matrix (Fin N) (Fin N) H)
    (hB : ∀ x y : Points ℂ H ℂ,
      B.map (y * x * y⁻¹).hom = pointMatrix c y * B.map x.hom * pointMatrix c y⁻¹)
    (hD : ∀ x y : Points ℂ H ℂ, (y * x * y⁻¹).hom D = x.hom D) {p : H[X]} (hp : p.Monic)
    (h0 : aeval B (p.scaleRoots D) = 0) :
    ∃ F : H ⊗[ℂ] H, ∀ x y : Points ℂ H ℂ, Commute x y → x.hom D ≠ 0 →
      x.hom D * productMap x.hom y.hom F = (B.map x.hom * pointMatrix c y).trace := by
  rcases he : p.natDegree with _ | e
  · rw [Polynomial.Monic.natDegree_eq_zero hp |>.1 he, Polynomial.one_scaleRoots, map_one] at h0
    have hB0 : B = 0 := by rw [← mul_one B, h0, mul_zero]
    exact ⟨0, fun x y _ _ => by simp [hB0]⟩
  obtain ⟨C, hC⟩ := exists_companion hp he h0
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing ℂ H
  have : Algebra.Smooth ℂ H := HopfAlgebra.smooth_of_finiteType_of_charZero ℂ H
  obtain ⟨n, hn⟩ := Algebra.Smooth.exists_hasProjectiveDimensionLE ℂ H
  have : Algebra.FiniteType ℂ (H ⊗[ℂ] H) := .trans (S := H) inferInstance inferInstance
  have : IsReduced (H ⊗[ℂ] H) := HopfAlgebra.isReduced_of_charZero (k := ℂ)
  let E := D • powers B D e
  let S : Matrix (Fin (e + 1) × Fin N) (Fin N) H :=
    (1 : Matrix (Fin (e + 1) × Fin N) (Fin (e + 1) × Fin N) H).submatrix id (Prod.mk 0)
  have hS : powers B D e * S = D ^ e • 1 := by
    refine (mul_submatrix_one (Equiv.refl _) (Prod.mk 0) _).trans ?_
    ext k l
    simp [powers]
  have hES : E * S = D ^ (e + 1) • 1 := by rw [smul_mul, hS, smul_smul, ← pow_succ']
  have hk (v) : v ∈ E.mulVecLin.ker ↔ E *ᵥ v = 0 := LinearMap.mem_ker
  have h1 (v) : (D ^ (e + 1) • 1 - S * E) *ᵥ v ∈ E.mulVecLin.ker := by
    rw [hk, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      hES, smul_mul, Matrix.one_mul, sub_self, zero_mulVec]
  have h2 (v) (hv : v ∈ E.mulVecLin.ker) :
      (D ^ (e + 1) • 1 - S * E) *ᵥ v = D ^ (e + 1) • v := by
    rw [sub_mulVec, ← mulVec_mulVec, (hk v).1 hv, mulVec_zero, sub_zero, smul_mulVec, one_mulVec]
  have h3 (v) (hv : v ∈ E.mulVecLin.ker) : (C ⊗ₖₜ[ℂ] Matrix.of c) *ᵥ (conjugate ∘ v) ∈
      span (H ⊗[ℂ] H) ((fun v => algebraMap H (H ⊗[ℂ] H) ∘ v) ''
        (E.mulVecLin.ker : Set (Fin (e + 1) × Fin N → H))) := by
    rw [Set.ext hk]
    refine mem_span_of_mulVec_eq_zero E (funext fun k => ?_)
    refine MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := ℂ) fun χ => ?_
    obtain ⟨x, y, rfl⟩ : ∃ x y : Points ℂ H ℂ, productMap x.hom y.hom = χ :=
      ⟨.of (χ.comp includeLeft), .of (χ.comp includeRight),
        Algebra.TensorProduct.ext' fun a b => (map_mul χ _ _).symm.trans (by simp)⟩
    have hm {κ κ' : Type} [Fintype κ] (M : Matrix κ' κ (H ⊗[ℂ] H)) (w : κ → H ⊗[ℂ] H) (i : κ') :
        productMap x.hom y.hom ((M *ᵥ w) i) =
          (M.map (productMap x.hom y.hom) *ᵥ (productMap x.hom y.hom ∘ w)) i :=
      RingHom.map_mulVec (productMap x.hom y.hom).toRingHom M w i
    have h := congrFun (mulVec_kronecker_eq_zero hc hB hD hC ((hk v).1 hv) x y) k
    have e1 : (E.map (algebraMap H (H ⊗[ℂ] H))).map (productMap x.hom y.hom) = E.map x.hom := by
      ext i s
      exact Algebra.TensorProduct.productMap_left_apply _ _ _
    have e2 : (y⁻¹ * x * y).hom ∘ v = productMap x.hom y.hom ∘ conjugate ∘ v :=
      funext fun s => (productMap_conjugate x y (v s)).symm
    rw [e2] at h
    rw [hm, e1]
    exact (congrFun (congrArg _ (funext (hm _ _))) k).trans h
  have := hn (.of H E.mulVecLin.ker) inferInstance
  obtain ⟨F, hF⟩ := exists_trace_eq_of_hasProjectiveDimensionLE (conjugate (H := H)).toRingHom
    (Ideal.Quotient.mk (.span (Set.range fun a : H => conjugate a - a ⊗ₜ 1)))
    (fun a => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨a, rfl⟩)) (D ^ (e + 1)) n _ h1 h2 h3
  refine ⟨(C ⊗ₖₜ[ℂ] Matrix.of c).trace - F, fun x y hxy hx => ?_⟩
  have hx' : y⁻¹ * x * y = x := by rw [mul_assoc, hxy.eq, inv_mul_cancel_left]
  let χ : H ⊗[ℂ] H →+* ℂ := (productMap x.hom y.hom).toRingHom
  let ξ : H →+* ℂ := x.hom.toRingHom
  have e0 (a : H) : χ (algebraMap H (H ⊗[ℂ] H) a) = ξ a :=
    Algebra.TensorProduct.productMap_left_apply _ _ _
  have e1 {κ κ' : Type} (M : Matrix κ κ' H) :
      (M.map (algebraMap H (H ⊗[ℂ] H))).map χ = M.map ξ := by
    ext i j
    exact e0 _
  have e2 : E.map ξ * (C ⊗ₖₜ[ℂ] Matrix.of c).map χ * S.map ξ =
      ξ D ^ e • (pointMatrix c y * B.map ξ) := by
    have h := powers_mul_kronecker hc hB hD hC x y
    rw [hx'] at h
    have h5 : (powers B D e).map ξ * S.map ξ = ξ D ^ e • 1 := by
      rw [← Matrix.map_mul, hS, Matrix.map_smul' _ _ _ (map_mul _),
        Matrix.map_one _ (map_zero _) (map_one _), map_pow]
    refine (congrArg (· * S.map ξ) h).trans ?_
    rw [Matrix.mul_assoc]
    refine (congrArg _ h5).trans ?_
    rw [mul_smul_comm, mul_one]
    rfl
  have hI : Ideal.span (Set.range fun a : H => conjugate a - a ⊗ₜ 1) ≤ RingHom.ker χ := by
    rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    refine (map_sub χ _ _).trans (sub_eq_zero.2 ((productMap_conjugate x y a).trans ?_))
    rw [hx']
    exact (e0 a).symm
  have h := hI (Ideal.Quotient.eq.1 hF)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, e0, map_pow, AddMonoidHom.map_trace,
    Matrix.map_mul, e1, Matrix.map_sub _ (map_sub _), Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.map_one _ (map_zero _) (map_one _), map_pow, Matrix.map_mul, mul_sub, trace_sub,
    ← Matrix.mul_assoc, trace_mul_cycle, e2, trace_smul, mul_smul_comm, mul_one, trace_smul] at h
  refine mul_left_cancel₀ (pow_ne_zero e hx) ?_
  have e3 : productMap x.hom y.hom ((C ⊗ₖₜ[ℂ] Matrix.of c).trace - F) =
      ((C ⊗ₖₜ[ℂ] Matrix.of c).map χ).trace - χ F :=
    (map_sub χ _ _).trans (congrArg (· - χ F) (AddMonoidHom.map_trace χ _))
  rw [e3, trace_mul_comm]
  simp only [smul_eq_mul] at h
  change x.hom D ^ (e + 1) * χ F = x.hom D ^ (e + 1) * _ - x.hom D ^ e *
    (pointMatrix c y * B.map x.hom).trace at h
  linear_combination -h

end StatementNotions.GenusOne
