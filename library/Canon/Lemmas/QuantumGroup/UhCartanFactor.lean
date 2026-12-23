/-
The Cartan factor of the universal R-matrix of the h-adic quantum group, and the reduction of
the R-matrix axioms for the product of a quasi-R-matrix and the Cartan factor.
-/
import Canon.QuantumGroup.UhRMatrix
import Canon.QuantumGroup.UhHopf
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Bicharacter
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.RootSystem.FiniteType

/-!
# The Cartan factor of the universal R-matrix of `U_h(𝔤)`

Let `κ = ∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j`, with `(c_ij)` the inverse of the matrix `(d_i a_ij)`,
be the exponent of the Cartan factor `QuantumGroup.UhB.rMatrix.cartan k C t s = exp (s h κ)` of
the universal R-matrix of `QuantumGroup.UhB k C t`.  This file proves what the theorem of
Drinfeld and Jimbo needs from this factor and reduces the theorem to identities for the other
factor.

* `QuantumGroup.CartanDatum.IsFiniteType.isUnit_det_pairing`: in finite type the matrix
  `(d_i a_ij)` is invertible over the rationals.
* `QuantumGroup.UhB.cartan_mul_tmul_one_of_weight`, `QuantumGroup.UhB.cartan_mul_one_tmul_of_weight`:
  if `[H_i, a] = ε a_il a` for all `i` then
  `exp (s h κ) (a ⊗̂ 1) = (a ⊗̂ exp (s h ε d_l H_l)) exp (s h κ)`,
  and the same in the second factor; for `s = -t` these are
  `QuantumGroup.UhB.cartan_mul_tmul_E_one`, `cartan_mul_tmul_one_E`, `cartan_mul_tmul_F_one` and
  `cartan_mul_tmul_one_F`, with `K_l^{∓1}` in the other factor.
* `QuantumGroup.UhB.isUnit_cartan`, `QuantumGroup.UhB.cartan_commute_tmul`,
  `QuantumGroup.UhB.completedTensorComm_cartan`, `QuantumGroup.UhB.isBicharacter_cartan`: the
  Cartan factor is invertible, commutes with the tensors of elements commuting with the `H_i`,
  is symmetric under the flip, and satisfies `(Δ ⊗̂ id) D = D₁₃ D₂₃`, `(id ⊗̂ Δ) D = D₁₃ D₁₂`.
* `QuantumGroup.UhB.isUniversalRMatrix_mul_cartan`: for the Cartan factor `D` at `s = -t`, an
  invertible element `Θ` gives a universal R-matrix `Θ D` as soon as it intertwines the values
  of the coproduct on the generators, conjugated by `D`, with those of the opposite coproduct
  and satisfies the hexagon identities twisted by `D`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

section Bridge

variable {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

variable {I : Type*} (k) (C : CartanDatum I) (t : k⟦X⟧)

/-- `exp (-t h (ε d_l H_l)) = K_l⁻¹` for `ε = 1`, the weight of `E_l`. -/
theorem exp_neg_smul_H (l : I) :
    Hadic.exp k ((X * -t : k⟦X⟧) • (((1 : ℤ) * C.d l : ℤ) • H k C t l)) =
      (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  rw [K_inv_eq_exp, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
  congr 2
  push_cast
  rw [nsmul_eq_mul]
  ring

/-- `exp (-t h (ε d_l H_l)) = K_l` for `ε = -1`, the weight of `F_l`. -/
theorem exp_neg_smul_neg_H (l : I) :
    Hadic.exp k ((X * -t : k⟦X⟧) • (((-1 : ℤ) * C.d l : ℤ) • H k C t l)) =
      (K k C t l : UhB k C t) := by
  rw [K_eq_exp, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul]
  congr 2
  push_cast
  rw [nsmul_eq_mul]
  ring

end Bridge

section Generators

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] {C : CartanDatum I} (t : k⟦X⟧)

/-- An element `R` of the completed tensor square with `R Δ(x) = Δᵒᵖ(x) R` for the generators
`x = E_i, F_i, H_i` satisfies this identity for all `x`. -/
theorem mul_comul_of_generators {R : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hE : ∀ i, R * comul k C t (E k C t i) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (E k C t i)) * R)
    (hF : ∀ i, R * comul k C t (F k C t i) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (F k C t i)) * R)
    (hH : ∀ i, R * comul k C t (H k C t i) =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t (H k C t i)) * R)
    (x : UhB k C t) :
    R * comul k C t x =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t x) * R := by
  have happ : ∀ y, (LinearMap.mulLeft k⟦X⟧ R ∘ₗ (comul k C t).toLinearMap -
      LinearMap.mulRight k⟦X⟧ R ∘ₗ ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp
        (comul k C t)).toLinearMap) y =
      R * comul k C t y -
        Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t y) * R := fun _ => rfl
  have step : ∀ y g : UhB k C t, R * comul k C t g =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t g) * R →
      (LinearMap.mulLeft k⟦X⟧ R ∘ₗ (comul k C t).toLinearMap -
        LinearMap.mulRight k⟦X⟧ R ∘ₗ ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp
          (comul k C t)).toLinearMap) y = 0 →
      (LinearMap.mulLeft k⟦X⟧ R ∘ₗ (comul k C t).toLinearMap -
        LinearMap.mulRight k⟦X⟧ R ∘ₗ ((Hadic.completedTensorComm k (UhB k C t) (UhB k C t)).comp
          (comul k C t)).toLinearMap) (y * g) = 0 := by
    intro y g hg hy
    rw [happ, sub_eq_zero] at hy ⊢
    rw [map_mul, map_mul, ← mul_assoc, hy, mul_assoc, hg, mul_assoc]
  have key := linearMap_eq_zero_of_mul_right _
    (by rw [happ, map_one, map_one, mul_one, one_mul, sub_self])
    (fun y i hy => step y _ (hE i) hy) (fun y i hy => step y _ (hF i) hy)
    fun y i hy => step y _ (hH i) hy
  have h := happ x
  rw [key, LinearMap.zero_apply] at h
  exact sub_eq_zero.1 h.symm

end Generators

section Cartan

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- In finite type the matrix `(d_i a_ij)` is invertible over the rationals. -/
theorem _root_.QuantumGroup.CartanDatum.IsFiniteType.isUnit_det_pairing (hC : C.IsFiniteType) :
    IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det := by
  have hM : ∀ (v : I → ℤ) (i : I),
      (Matrix.of C.pairing).mulVec v i = C.d i * C.toWeight v i := by
    intro v i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, CartanDatum.pairing,
      CartanDatum.toWeight_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hdet : (Matrix.of C.pairing).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine hv (hC.eq_zero_of_rootNorm_eq_zero ?_)
    have h0 : C.toWeight v = 0 := by
      funext i
      have h1 := congrFun hMv i
      rw [hM, Pi.zero_apply] at h1
      have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
      exact (mul_eq_zero.mp h1).resolve_left hd
    rw [CartanDatum.rootNorm, h0, CartanDatum.form_zero_right]
  have hmap : (Matrix.of fun i j => (C.pairing i j : ℚ)) =
      (Matrix.of C.pairing).map (Int.cast : ℤ → ℚ) := rfl
  rw [hmap, ← Int.cast_det]
  exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hdet)

/-- The inverse of the matrix `(d_i a_ij)` is symmetric. -/
theorem rMatrix.invPairing_symm (i j : I) :
    rMatrix.invPairing C i j = rMatrix.invPairing C j i := by
  have hP : (Matrix.of fun i j => (C.pairing i j : ℚ)).transpose =
      Matrix.of fun i j => (C.pairing i j : ℚ) := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply, CartanDatum.pairing]
    exact_mod_cast C.symm b a
  have h := congrFun (congrFun
    (Matrix.transpose_nonsing_inv (Matrix.of fun i j => (C.pairing i j : ℚ))) i) j
  rw [hP, Matrix.transpose_apply] at h
  exact h.symm

variable {C} in
/-- `∑ i, d_i c_ij a_il = δ_jl` when the matrix `(d_i a_ij)` is invertible. -/
theorem rMatrix.sum_invPairing_mul_cartan
    (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det) (j l : I) :
    ∑ i, (C.d i : ℚ) * rMatrix.invPairing C i j * (C.cartan i l : ℚ) =
      if j = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ hC) j) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rMatrix.invPairing_symm C i j, rMatrix.invPairing, Matrix.of_apply, CartanDatum.pairing]
  push_cast
  ring

/-- The exponent `∑_{i,j} d_i c_ij d_j • H_i ⊗̂ H_j` of the Cartan factor of the universal
R-matrix, where `(c_ij)` is the inverse of the matrix `(d_i a_ij)`. -/
noncomputable def rMatrix.cartanExponent : Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  ∑ i, ∑ j,
    (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
      Hadic.tmul k (H k C t i) (H k C t j)

/-- The Cartan factor is the exponential of `s h` times its exponent. -/
theorem rMatrix.cartan_eq (s : k⟦X⟧) :
    rMatrix.cartan k C t s = Hadic.exp k ((X * s : k⟦X⟧) • rMatrix.cartanExponent k C t) :=
  rfl

/-- The Cartan factor `exp (s h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` is invertible. -/
theorem isUnit_cartan (s : k⟦X⟧) : IsUnit (rMatrix.cartan k C t s) := by
  rw [rMatrix.cartan_eq, mul_smul]
  exact Hadic.isUnit_exp_smul k _

/-- The exponent of the Cartan factor commutes with `x ⊗̂ y` for `x`, `y` commuting with the
`H_i`. -/
theorem rMatrix.cartanExponent_commute_tmul {x y : UhB k C t}
    (hx : ∀ i, Commute (H k C t i) x) (hy : ∀ i, Commute (H k C t i) y) :
    Commute (rMatrix.cartanExponent k C t) (Hadic.tmul k x y) := by
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ =>
    Commute.smul_left ?_ _
  rw [commute_iff_eq, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, (hx i).eq, (hy j).eq]

/-- If `[H_i, a] = ν_i a` for all `i`, then
`κ (a ⊗̂ 1) = (a ⊗̂ 1) (κ + 1 ⊗̂ ∑_j (∑_i d_i c_ij d_j ν_i) H_j)` for the exponent `κ` of the Cartan
factor. -/
theorem rMatrix.cartanExponent_mul_tmul_one {a : UhB k C t} {ν : I → ℤ}
    (ha : ∀ i, H k C t i * a - a * H k C t i = ν i • a) :
    rMatrix.cartanExponent k C t * Hadic.tmul k a 1 =
      Hadic.tmul k a 1 * (rMatrix.cartanExponent k C t +
        Hadic.tmul k 1 (∑ j, (PowerSeries.C (algebraMap ℚ k
          (∑ i, C.d i * rMatrix.invPairing C i j * C.d j * ν i)) : k⟦X⟧) • H k C t j)) := by
  have hterm : ∀ i j, Hadic.tmul k (H k C t i) (H k C t j) * Hadic.tmul k a 1 =
      Hadic.tmul k a 1 * Hadic.tmul k (H k C t i) (H k C t j) +
        (PowerSeries.C (algebraMap ℚ k (ν i)) : k⟦X⟧) •
          (Hadic.tmul k a 1 * Hadic.tmul k 1 (H k C t j)) := fun i j => by
    have e : H k C t i * a =
        a * H k C t i + (PowerSeries.C (algebraMap ℚ k (ν i)) : k⟦X⟧) • a := by
      rw [← sub_eq_iff_eq_add', ha, map_intCast, map_intCast, Int.cast_smul_eq_zsmul]
    rw [Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul, e, Hadic.add_tmul,
      Hadic.smul_tmul, mul_one, one_mul, mul_one]
  have hL : rMatrix.cartanExponent k C t * Hadic.tmul k a 1 =
      ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (Hadic.tmul k a 1 * Hadic.tmul k (H k C t i) (H k C t j)) +
      ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j * ν i)) :
          k⟦X⟧) • (Hadic.tmul k a 1 * Hadic.tmul k 1 (H k C t j)) := by
    rw [← Finset.sum_add_distrib, rMatrix.cartanExponent, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, hterm, smul_add, smul_smul, ← map_mul, ← map_mul]
  have hR : Hadic.tmul k a 1 * Hadic.tmul k 1 (∑ j, (PowerSeries.C (algebraMap ℚ k
        (∑ i, C.d i * rMatrix.invPairing C i j * C.d j * ν i)) : k⟦X⟧) • H k C t j) =
      ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j * ν i)) :
          k⟦X⟧) • (Hadic.tmul k a 1 * Hadic.tmul k 1 (H k C t j)) := by
    rw [Finset.sum_comm, ← Hadic.inr_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Hadic.inr_apply, mul_smul_comm, map_sum, map_sum, Finset.sum_smul]
  have hM : Hadic.tmul k a 1 * rMatrix.cartanExponent k C t =
      ∑ i, ∑ j,
        (PowerSeries.C (algebraMap ℚ k (C.d i * rMatrix.invPairing C i j * C.d j)) : k⟦X⟧) •
          (Hadic.tmul k a 1 * Hadic.tmul k (H k C t i) (H k C t j)) := by
    rw [rMatrix.cartanExponent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  rw [hL, mul_add, hR, hM]

/-- If `κ (a ⊗̂ 1) = (a ⊗̂ 1) (κ + 1 ⊗̂ y)` for the exponent `κ` of the Cartan factor and an
element `y` commuting with the `H_i`, then
`exp (s h κ) (a ⊗̂ 1) = (a ⊗̂ exp (s h y)) exp (s h κ)`. -/
theorem cartan_mul_tmul_one_of_cartanExponent (s : k⟦X⟧) {a y : UhB k C t}
    (hy : ∀ i, Commute (H k C t i) y)
    (h : rMatrix.cartanExponent k C t * Hadic.tmul k a 1 =
      Hadic.tmul k a 1 * (rMatrix.cartanExponent k C t + Hadic.tmul k 1 y)) :
    rMatrix.cartan k C t s * Hadic.tmul k a 1 =
      Hadic.tmul k a (Hadic.exp k ((X * s : k⟦X⟧) • y)) * rMatrix.cartan k C t s := by
  have h1 : ((X * s : k⟦X⟧) • rMatrix.cartanExponent k C t) * Hadic.tmul k a 1 =
      Hadic.tmul k a 1 * ((X * s : k⟦X⟧) • Hadic.tmul k 1 y +
        (X * s : k⟦X⟧) • rMatrix.cartanExponent k C t) := by
    rw [smul_mul_assoc, h, ← smul_add, mul_smul_comm, add_comm]
  have hc : Commute ((X * s : k⟦X⟧) • Hadic.tmul k 1 y)
      ((X * s : k⟦X⟧) • rMatrix.cartanExponent k C t) :=
    ((rMatrix.cartanExponent_commute_tmul k C t (fun i => Commute.one_right _)
      hy).symm.smul_left _).smul_right _
  have hy' : Hadic.tmul k a 1 * Hadic.exp k ((X * s : k⟦X⟧) • Hadic.tmul k 1 y) =
      Hadic.tmul k a (Hadic.exp k ((X * s : k⟦X⟧) • y)) := by
    rw [← Hadic.inr_apply, ← map_smul, ← Hadic.map_exp k (Hadic.inr k (UhB k C t) (UhB k C t))
      ⟨s • y, mul_smul _ _ _⟩, Hadic.inr_apply, Hadic.tmul_mul_tmul, mul_one, one_mul]
  rw [rMatrix.cartan_eq, Hadic.exp_mul_of_mul_eq k ⟨s • rMatrix.cartanExponent k C t,
      mul_smul _ _ _⟩ ⟨s • Hadic.tmul k 1 y + s • rMatrix.cartanExponent k C t, by
        rw [smul_add, ← mul_smul, ← mul_smul]⟩ h1,
    Hadic.exp_add k ⟨s • Hadic.tmul k 1 y, mul_smul _ _ _⟩
      ⟨s • rMatrix.cartanExponent k C t, mul_smul _ _ _⟩ hc, ← mul_assoc, hy']

variable {C} in
/-- For the weight `ν_i = ε a_il` of `E_l` (`ε = 1`) or `F_l` (`ε = -1`), the Cartan element
`∑_j (∑_i d_i c_ij d_j ν_i) H_j` is `ε d_l H_l`, when the matrix `(d_i a_ij)` is invertible. -/
theorem rMatrix.sum_smul_H_eq (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (ε : ℤ) (l : I) :
    ∑ j, (PowerSeries.C (algebraMap ℚ k (∑ i, C.d i * rMatrix.invPairing C i j * C.d j *
      ((ε * C.cartan i l : ℤ) : ℚ))) : k⟦X⟧) • H k C t j = (ε * C.d l : ℤ) • H k C t l := by
  have hsum : ∀ j, ∑ i, (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j *
      ((ε * C.cartan i l : ℤ) : ℚ) = if j = l then ((ε * C.d l : ℤ) : ℚ) else 0 := fun j => by
    have h := rMatrix.sum_invPairing_mul_cartan hC j l
    have e : ∑ i, (C.d i : ℚ) * rMatrix.invPairing C i j * C.d j * ((ε * C.cartan i l : ℤ) : ℚ) =
        (ε * C.d j : ℚ) * ∑ i, (C.d i : ℚ) * rMatrix.invPairing C i j * (C.cartan i l : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [e, h]
    split_ifs with hjl
    · subst hjl
      push_cast
      ring
    · rw [mul_zero]
  rw [Finset.sum_eq_single l (fun j _ hj => by rw [hsum, if_neg hj, map_zero, map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ l) h), hsum, if_pos rfl, map_intCast, map_intCast,
    Int.cast_smul_eq_zsmul]

variable {C} in
/-- If `[H_i, a] = ε a_il a` for all `i`, as for `a = E_l` (`ε = 1`) and `a = F_l` (`ε = -1`),
then `exp (s h κ) (a ⊗̂ 1) = (a ⊗̂ exp (s h ε d_l H_l)) exp (s h κ)` for the Cartan factor, when
the matrix `(d_i a_ij)` is invertible. -/
theorem cartan_mul_tmul_one_of_weight
    (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det) (s : k⟦X⟧) {a : UhB k C t}
    {ε : ℤ} {l : I} (ha : ∀ i, H k C t i * a - a * H k C t i = (ε * C.cartan i l) • a) :
    rMatrix.cartan k C t s * Hadic.tmul k a 1 =
      Hadic.tmul k a (Hadic.exp k ((X * s : k⟦X⟧) • ((ε * C.d l : ℤ) • H k C t l))) *
        rMatrix.cartan k C t s := by
  have h := rMatrix.cartanExponent_mul_tmul_one k C t ha
  rw [rMatrix.sum_smul_H_eq k t hC ε l] at h
  exact cartan_mul_tmul_one_of_cartanExponent k C t s
    (fun i => Commute.smul_right (H_mul_H k C t i l) _) h

/-- The Cartan factor commutes with `x ⊗̂ y` for `x`, `y` commuting with the `H_i`. -/
theorem cartan_commute_tmul (s : k⟦X⟧) {x y : UhB k C t}
    (hx : ∀ i, Commute (H k C t i) x) (hy : ∀ i, Commute (H k C t i) y) :
    Commute (rMatrix.cartan k C t s) (Hadic.tmul k x y) :=
  Hadic.exp_mul_of_mul_eq k ⟨s • rMatrix.cartanExponent k C t, mul_smul _ _ _⟩
    ⟨s • rMatrix.cartanExponent k C t, mul_smul _ _ _⟩
    (((rMatrix.cartanExponent_commute_tmul k C t hx hy).smul_left _).eq)

/-- The Cartan factor commutes with `H_l ⊗̂ 1`. -/
theorem cartan_commute_tmul_H_one (s : k⟦X⟧) (l : I) :
    Commute (rMatrix.cartan k C t s) (Hadic.tmul k (H k C t l) 1) :=
  cartan_commute_tmul k C t s (fun i => H_mul_H k C t i l) fun _ => Commute.one_right _

/-- The Cartan factor commutes with `1 ⊗̂ H_l`. -/
theorem cartan_commute_tmul_one_H (s : k⟦X⟧) (l : I) :
    Commute (rMatrix.cartan k C t s) (Hadic.tmul k 1 (H k C t l)) :=
  cartan_commute_tmul k C t s (fun _ => Commute.one_right _) fun i => H_mul_H k C t i l

/-- The exponent of the Cartan factor is symmetric under the flip. -/
theorem rMatrix.completedTensorComm_cartanExponent :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix.cartanExponent k C t) =
      rMatrix.cartanExponent k C t := by
  rw [rMatrix.cartanExponent, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Hadic.completedTensorComm_tmul, rMatrix.invPairing_symm C j i]
  congr 3
  ring

/-- The Cartan factor is symmetric under the flip. -/
theorem completedTensorComm_cartan (s : k⟦X⟧) :
    Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (rMatrix.cartan k C t s) =
      rMatrix.cartan k C t s := by
  rw [rMatrix.cartan_eq, Hadic.map_exp k _ ⟨s • rMatrix.cartanExponent k C t, mul_smul _ _ _⟩,
    map_smul, rMatrix.completedTensorComm_cartanExponent]

variable {C} in
/-- The form of `cartan_mul_tmul_one_of_weight` in the second tensor factor:
`exp (s h κ) (1 ⊗̂ a) = (exp (s h ε d_l H_l) ⊗̂ a) exp (s h κ)`. -/
theorem cartan_mul_one_tmul_of_weight
    (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det) (s : k⟦X⟧) {a : UhB k C t}
    {ε : ℤ} {l : I} (ha : ∀ i, H k C t i * a - a * H k C t i = (ε * C.cartan i l) • a) :
    rMatrix.cartan k C t s * Hadic.tmul k 1 a =
      Hadic.tmul k (Hadic.exp k ((X * s : k⟦X⟧) • ((ε * C.d l : ℤ) • H k C t l))) a *
        rMatrix.cartan k C t s := by
  have h := congrArg (Hadic.completedTensorComm k (UhB k C t) (UhB k C t))
    (cartan_mul_tmul_one_of_weight k t hC s ha)
  rwa [map_mul, map_mul, completedTensorComm_cartan, Hadic.completedTensorComm_tmul,
    Hadic.completedTensorComm_tmul] at h

/-- The exponent of the Cartan factor is a combination of the `H_i ⊗̂ H_j`. -/
theorem rMatrix.cartanExponent_mem_span :
    rMatrix.cartanExponent k C t ∈ Submodule.span k⟦X⟧
      {z | ∃ a ∈ Set.range (H k C t), ∃ b ∈ Set.range (H k C t), z = Hadic.tmul k a b} :=
  Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩)

/-- The Cartan factor satisfies the hexagon identities `(Δ ⊗̂ id) D = D₁₃ D₂₃` and
`(id ⊗̂ Δ) D = D₁₃ D₁₂`, at every `s`. -/
theorem isBicharacter_cartan (s : k⟦X⟧) :
    Hadic.IsBicharacter k (comul k C t) (rMatrix.cartan k C t s) :=
  Hadic.isBicharacter_exp_mul_smul k
    (by
      rintro _ ⟨i, rfl⟩
      exact comul_H k C t i)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact H_mul_H k C t i j)
    (rMatrix.cartanExponent_mem_span k C t) s

variable {C}

/-- `R̊ (E_l ⊗̂ 1) = (E_l ⊗̂ K_l⁻¹) R̊` for the Cartan factor
`R̊ = exp (-t h ∑ d_i c_ij d_j H_i ⊗̂ H_j)`, when the matrix `(d_i a_ij)` is invertible. -/
theorem cartan_mul_tmul_E_one (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (l : I) :
    rMatrix.cartan k C t (-t) * Hadic.tmul k (E k C t l) 1 =
      Hadic.tmul k (E k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) *
        rMatrix.cartan k C t (-t) := by
  rw [← exp_neg_smul_H]
  exact cartan_mul_tmul_one_of_weight k t hC (-t) fun i => by rw [one_mul, H_mul_E_sub]

/-- `R̊ (1 ⊗̂ E_l) = (K_l⁻¹ ⊗̂ E_l) R̊`. -/
theorem cartan_mul_tmul_one_E (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (l : I) :
    rMatrix.cartan k C t (-t) * Hadic.tmul k 1 (E k C t l) =
      Hadic.tmul k (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (E k C t l) *
        rMatrix.cartan k C t (-t) := by
  rw [← exp_neg_smul_H]
  exact cartan_mul_one_tmul_of_weight k t hC (-t) fun i => by rw [one_mul, H_mul_E_sub]

/-- `R̊ (F_l ⊗̂ 1) = (F_l ⊗̂ K_l) R̊`. -/
theorem cartan_mul_tmul_F_one (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (l : I) :
    rMatrix.cartan k C t (-t) * Hadic.tmul k (F k C t l) 1 =
      Hadic.tmul k (F k C t l) (K k C t l : UhB k C t) * rMatrix.cartan k C t (-t) := by
  rw [← exp_neg_smul_neg_H]
  exact cartan_mul_tmul_one_of_weight k t hC (-t) fun i => by
    rw [neg_one_mul, neg_smul, H_mul_F_sub]

/-- `R̊ (1 ⊗̂ F_l) = (K_l ⊗̂ F_l) R̊`. -/
theorem cartan_mul_tmul_one_F (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (l : I) :
    rMatrix.cartan k C t (-t) * Hadic.tmul k 1 (F k C t l) =
      Hadic.tmul k (K k C t l : UhB k C t) (F k C t l) * rMatrix.cartan k C t (-t) := by
  rw [← exp_neg_smul_neg_H]
  exact cartan_mul_one_tmul_of_weight k t hC (-t) fun i => by
    rw [neg_one_mul, neg_smul, H_mul_F_sub]

/-- `R̊ Δ(E_l) = (E_l ⊗̂ K_l⁻¹ + 1 ⊗̂ E_l) R̊`. -/
theorem cartan_mul_comul_E (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (l : I) :
    rMatrix.cartan k C t (-t) * comul k C t (E k C t l) =
      (Hadic.tmul k (E k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (E k C t l)) * rMatrix.cartan k C t (-t) := by
  have hK : Commute (rMatrix.cartan k C t (-t)) (Hadic.tmul k (K k C t l : UhB k C t) 1) :=
    cartan_commute_tmul k C t (-t) (fun i => (K_commute_H k C t l i).symm)
      fun _ => Commute.one_right _
  have e : rMatrix.cartan k C t (-t) * Hadic.tmul k (K k C t l : UhB k C t) (E k C t l) =
      Hadic.tmul k 1 (E k C t l) * rMatrix.cartan k C t (-t) := by
    have e1 : Hadic.tmul k (K k C t l : UhB k C t) (E k C t l) =
        Hadic.tmul k (K k C t l : UhB k C t) 1 * Hadic.tmul k 1 (E k C t l) := by
      rw [Hadic.tmul_mul_tmul, mul_one, one_mul]
    rw [e1, ← mul_assoc, hK.eq, mul_assoc, cartan_mul_tmul_one_E k t hC l, ← mul_assoc,
      Hadic.tmul_mul_tmul, one_mul, Units.mul_inv]
  rw [comul_E, mul_add, cartan_mul_tmul_E_one k t hC l, e, add_mul]

/-- `R̊ Δ(F_l) = (F_l ⊗̂ 1 + K_l ⊗̂ F_l) R̊`. -/
theorem cartan_mul_comul_F (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    (l : I) :
    rMatrix.cartan k C t (-t) * comul k C t (F k C t l) =
      (Hadic.tmul k (F k C t l) 1 + Hadic.tmul k (K k C t l : UhB k C t) (F k C t l)) *
        rMatrix.cartan k C t (-t) := by
  have hK : Commute (rMatrix.cartan k C t (-t))
      (Hadic.tmul k 1 (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) :=
    cartan_commute_tmul k C t (-t) (fun _ => Commute.one_right _)
      fun i => ((K_commute_H k C t l i).units_inv_left).symm
  have e : rMatrix.cartan k C t (-t) *
      Hadic.tmul k (F k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      Hadic.tmul k (F k C t l) 1 * rMatrix.cartan k C t (-t) := by
    have e1 : Hadic.tmul k (F k C t l) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
        Hadic.tmul k (F k C t l) 1 *
          Hadic.tmul k 1 (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
      rw [Hadic.tmul_mul_tmul, mul_one, one_mul]
    rw [e1, ← mul_assoc, cartan_mul_tmul_F_one k t hC l, mul_assoc, hK.eq, ← mul_assoc,
      Hadic.tmul_mul_tmul, mul_one, Units.mul_inv]
  rw [comul_F, mul_add, e, cartan_mul_tmul_one_F k t hC l, add_mul]

/-- `R̊ Δ(H_l) = Δ(H_l) R̊`. -/
theorem cartan_mul_comul_H (l : I) :
    rMatrix.cartan k C t (-t) * comul k C t (H k C t l) =
      comul k C t (H k C t l) * rMatrix.cartan k C t (-t) := by
  rw [comul_H]
  exact ((cartan_commute_tmul_H_one k C t (-t) l).add_right
    (cartan_commute_tmul_one_H k C t (-t) l)).eq

/-- If `Θ` intertwines the values of the coproduct on the generators, conjugated by the Cartan
factor `R̊ = exp (-t h ∑ d_i c_ij d_j H_i ⊗̂ H_j)`, with those of the opposite coproduct, then
`Θ R̊ Δ(x) = Δᵒᵖ(x) Θ R̊` for all `x`, when the matrix `(d_i a_ij)` is invertible. -/
theorem mul_cartan_mul_comul (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    {Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t)}
    (hH : ∀ i, Θ * (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) =
      (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) * Θ)
    (hE : ∀ i, Θ * (Hadic.tmul k (E k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (E k C t i)) =
      (Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i)) * Θ)
    (hF : ∀ i, Θ * (Hadic.tmul k (F k C t i) 1 +
        Hadic.tmul k (K k C t i : UhB k C t) (F k C t i)) =
      (Hadic.tmul k (F k C t i) 1 +
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i)) * Θ)
    (x : UhB k C t) :
    Θ * rMatrix.cartan k C t (-t) * comul k C t x =
      Hadic.completedTensorComm k (UhB k C t) (UhB k C t) (comul k C t x) *
        (Θ * rMatrix.cartan k C t (-t)) := by
  refine mul_comul_of_generators k t (fun l => ?_) (fun l => ?_) (fun l => ?_) x
  · rw [mul_assoc, cartan_mul_comul_E k t hC l, ← mul_assoc, hE l, mul_assoc, comul_E, map_add,
      Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, add_comm]
  · rw [mul_assoc, cartan_mul_comul_F k t hC l, ← mul_assoc, hF l, mul_assoc, comul_F, map_add,
      Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, add_comm]
  · rw [mul_assoc, cartan_mul_comul_H k t l, ← mul_assoc, comul_H, hH l, mul_assoc, map_add,
      Hadic.completedTensorComm_tmul, Hadic.completedTensorComm_tmul, add_comm]

/-- **Reduction of the R-matrix axioms to the quasi-R-matrix.**  Let the matrix `(d_i a_ij)` be
invertible and `R̊ = exp (-t h ∑ d_i c_ij d_j H_i ⊗̂ H_j)` the Cartan factor.  An invertible
element `Θ` of the completed tensor square of `U_h(𝔤)` gives a universal R-matrix `Θ R̊` for the
coproduct `Δ E_i = E_i ⊗̂ 1 + K_i ⊗̂ E_i`, `Δ F_i = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` as soon as

* `Θ` commutes with the `H_i ⊗̂ 1 + 1 ⊗̂ H_i`;
* `Θ (E_i ⊗̂ K_i⁻¹ + 1 ⊗̂ E_i) = (E_i ⊗̂ K_i + 1 ⊗̂ E_i) Θ`;
* `Θ (F_i ⊗̂ 1 + K_i ⊗̂ F_i) = (F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i) Θ`;
* `(Δ ⊗̂ id) Θ · R̊₁₃ = Θ₁₃ R̊₁₃ Θ₂₃` and `(id ⊗̂ Δ) Θ · R̊₁₃ = Θ₁₃ R̊₁₃ Θ₁₂`, the hexagon
  identities twisted by `R̊` of `Hadic.IsTwistedBicharacter`. -/
theorem isUniversalRMatrix_mul_cartan
    (hC : IsUnit (Matrix.of fun i j => (C.pairing i j : ℚ)).det)
    {Θ : Hadic.completedTensor k (UhB k C t) (UhB k C t)} (hu : IsUnit Θ)
    (hH : ∀ i, Θ * (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) =
      (Hadic.tmul k (H k C t i) 1 + Hadic.tmul k 1 (H k C t i)) * Θ)
    (hE : ∀ i, Θ * (Hadic.tmul k (E k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
        Hadic.tmul k 1 (E k C t i)) =
      (Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) + Hadic.tmul k 1 (E k C t i)) * Θ)
    (hF : ∀ i, Θ * (Hadic.tmul k (F k C t i) 1 +
        Hadic.tmul k (K k C t i : UhB k C t) (F k C t i)) =
      (Hadic.tmul k (F k C t i) 1 +
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i)) * Θ)
    (hΘ : Hadic.IsTwistedBicharacter k (comul k C t) (rMatrix.cartan k C t (-t)) Θ) :
    Hadic.IsUniversalRMatrix k (comul k C t) (Θ * rMatrix.cartan k C t (-t)) :=
  Hadic.isUniversalRMatrix_of_isBicharacter (hu.mul (isUnit_cartan k C t (-t)))
    (mul_cartan_mul_comul k t hC hH hE hF) ((isBicharacter_cartan k C t (-t)).mul hΘ)

end Cartan

end UhB

end QuantumGroup
