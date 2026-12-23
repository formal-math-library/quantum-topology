/-
Eigenvectors of the elements `K_i` in finite free modules of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.UhExp
import Canon.Lemmas.QuantumGroup.UhHopfLinkValue

/-!
# Eigenvectors of the `K_i` in finite free modules of `U_h(𝔤)`

Let `U_h(𝔤)` act on a module that is free of finite rank over `k⟦X⟧`, where `k` is a field of
characteristic zero.  A weight vector for `H_i` is an eigenvector of `K_i = e^{t h d_i H_i}`.  This
file gives the converse, and excludes the eigenvalues with the wrong sign.

* `QuantumGroup.UhB.map_H_mulVec_of_map_K_mulVec`: a vector on which `K_i` acts as `q_i ^ n` has
  weight `n` for `H_i`.
* `QuantumGroup.UhB.eq_zero_of_map_K_mulVec_eq_neg`: no other vector than zero is multiplied by
  `-q_i ^ n` under `K_i`.
-/

open PowerSeries Matrix

namespace QuantumGroup

namespace UhB

section Expansion

variable {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The exponential of `X • s • b` differs from `1` by `X • s • b` times a unit. -/
theorem exists_isUnit_cartanEval_exp_sub_one (s : k⟦X⟧) (b : B) :
    ∃ u : B, IsUnit u ∧
      cartanEval k b ((exp (Polynomial k)).subst (cartanArg k s)) - 1 =
        u * ((X * s : k⟦X⟧) • b) := by
  obtain ⟨u, hu⟩ := exists_exp_eq_one_add_X_add (Polynomial k)
  have hsub : HasSubst (cartanArg k s) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_cartanArg k s)
  refine ⟨1 + cartanEval k b (u.subst (cartanArg k s)) * ((X * s : k⟦X⟧) • b), ?_, ?_⟩
  · have h := Hadic.isUnit_one_sub_smul (k := k)
      (-(cartanEval k b (u.subst (cartanArg k s)) * (s • b)))
    rwa [smul_neg, sub_neg_eq_add, ← mul_smul_comm, smul_smul] at h
  · rw [hu, subst_add hsub, subst_add hsub, subst_mul hsub, subst_pow hsub, subst_X hsub,
      ← coe_substAlgHom hsub, map_one, coe_substAlgHom hsub, map_add, map_add, map_one,
      mul_comm (cartanArg k s ^ 2), map_mul, map_pow, cartanEval_cartanArg, add_assoc,
      add_sub_cancel_left, pow_two, add_mul, one_mul, mul_assoc]

end Expansion

section Field

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix ι ι k⟦X⟧)

/-- A vector of a finite free module of `U_h(𝔤)` on which `K_i` acts as `q_i ^ n`, for an integer
`n`, is a weight vector of weight `n` for `H_i`. -/
theorem map_H_mulVec_of_map_K_mulVec (ht : constantCoeff t ≠ 0) {i : I} {n : ℤ} {m : ι → k⟦X⟧}
    (h : Φ (K k C t i : UhB k C t) *ᵥ m = (((q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧) • m) :
    Φ (H k C t i) *ᵥ m = (n : k⟦X⟧) • m := by
  have := algebraRat.charZero k
  rw [K_val, map_cartan] at h
  generalize Φ (H k C t i) = A at h ⊢
  obtain ⟨b, rfl⟩ : ∃ b, b + algebraMap k⟦X⟧ (Matrix ι ι k⟦X⟧) (PowerSeries.C (n : k)) = A :=
    ⟨_, sub_add_cancel _ _⟩
  have hq : (((q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧) =
      (exp k).subst (PowerSeries.C (n : k) * (X * (C.d i • t))) := by
    rw [← zpow_natCast, ← zpow_mul, q_zpow_val, Int.cast_mul, map_mul, Int.cast_natCast,
      map_natCast, nsmul_eq_mul]
    congr 1
    ring
  -- the exponential of `b` fixes the vector
  rw [cartanEval_add_exp _ (Algebra.commutes _ b).symm, cartanEval_algebraMap_exp, ← hq,
    ← Algebra.commutes, ← Algebra.smul_def, Matrix.smul_mulVec] at h
  have hfix := smul_right_injective (ι → k⟦X⟧) (Units.ne_zero ((q k t ^ C.d i) ^ n)) h
  obtain ⟨u, hu, hb⟩ := exists_isUnit_cartanEval_exp_sub_one (C.d i • t) b
  have h0 := congrArg (· *ᵥ m) hb
  simp only [sub_mulVec, hfix, one_mulVec, sub_self, ← mulVec_mulVec, smul_mulVec] at h0
  have h1 : (X * (C.d i • t) : k⟦X⟧) • b *ᵥ m = 0 :=
    (Matrix.mulVec_injective_of_isUnit hu) (h0.symm.trans (mulVec_zero u).symm)
  have hX : (X * (C.d i • t) : k⟦X⟧) ≠ 0 := mul_ne_zero X_ne_zero fun h2 => by
    have h3 := congrArg constantCoeff h2
    simp [ht, (C.d_pos i).ne'] at h3
  rw [add_mulVec, (smul_eq_zero_iff_right hX).1 h1, zero_add, ← mul_one (algebraMap _ _ _),
    ← Algebra.smul_def, Matrix.smul_mulVec, one_mulVec, map_intCast]

/-- No vector of a finite free module of `U_h(𝔤)` but zero is multiplied by `-q_i ^ n` under
`K_i`. -/
theorem eq_zero_of_map_K_mulVec_eq_neg {i : I} {n : ℤ} {m : ι → k⟦X⟧}
    (h : Φ (K k C t i : UhB k C t) *ᵥ m = -(((q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧) • m) :
    m = 0 := by
  have := algebraRat.charZero k
  have hc : IsUnit (1 + (((q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧)) := by
    have hq : Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k) (q k t) = 1 :=
      Units.ext (by simpa using q_coeff_zero k t)
    have h1 : constantCoeff (((q k t ^ C.d i) ^ n : k⟦X⟧ˣ) : k⟦X⟧) = 1 := by
      have h2 := congrArg Units.val (map_zpow
        (Units.map ((constantCoeff : k⟦X⟧ →+* k) : k⟦X⟧ →* k)) (q k t ^ C.d i) n)
      rwa [map_pow, hq, one_pow, one_zpow] at h2
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, h1, one_add_one_eq_two]
    exact isUnit_iff_ne_zero.2 two_ne_zero
  obtain ⟨c, hc⟩ := hc
  obtain ⟨u, -, hu⟩ := exists_isUnit_cartanEval_exp_sub_one (C.d i • t) (Φ (H k C t i))
  rw [← map_cartan, ← K_val] at hu
  have h1 := congrArg (· *ᵥ m) hu
  simp only [sub_mulVec, h, one_mulVec] at h1
  have h2 : (c : k⟦X⟧) • m = -((u * ((X * (C.d i • t) : k⟦X⟧) • Φ (H k C t i))) *ᵥ m) := by
    rw [← h1, hc, add_smul, one_smul, neg_smul]
    abel
  refine (Matrix.mulVec_injective_of_isUnit (Hadic.isUnit_one_sub_smul (k := k)
    (-((c⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (u * ((C.d i • t) • Φ (H k C t i)))))) ?_
  rw [mulVec_zero, sub_mulVec, one_mulVec, sub_eq_zero]
  calc m = ((c⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) • (c : k⟦X⟧) • m := by
        rw [smul_smul, Units.inv_mul, one_smul]
    _ = _ := by
        rw [h2, mul_smul, mul_smul_comm, smul_comm (X : k⟦X⟧), smul_mulVec, neg_smul, smul_neg,
          neg_mulVec, smul_mulVec, smul_mulVec]

end Field

end UhB

end QuantumGroup
