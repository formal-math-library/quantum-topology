/-
Two-dimensional representations of the h-adic quantum group of rank one.
-/
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The two-dimensional representations of `U_h(sl₂)`

A representation of the h-adic quantum group of rank one on a free module of rank two over
`k⟦X⟧` in which `E` is not zero modulo `h` is conjugate to the vector representation
`QuantumGroup.UhB.rankOneRep`: there is only one deformation of the vector representation.

* `QuantumGroup.UhB.cartanEval_cartanSeries_injective`: `x ↦ [x]` is injective on `k⟦X⟧`.
* `QuantumGroup.UhB.exists_rankOneRep_conj`: the representation is conjugate to `rankOneRep`.
-/

open PowerSeries

namespace Matrix

variable {R : Type*} [CommRing R]

/-- In size two, the anticommutator in terms of the traces. -/
theorem mul_add_mul_eq_trace_smul (A B : Matrix (Fin 2) (Fin 2) R) :
    A * B + B * A = A.trace • B + B.trace • A +
      ((A * B).trace - A.trace * B.trace) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two] <;> ring

end Matrix

noncomputable section

namespace QuantumGroup

namespace UhB

variable (k : Type*) [Field k] [CharZero k] [Algebra ℚ k]

omit [CharZero k] in
/-- The quantum integer of a series, `x ↦ [x]`, is injective: it is `x` plus a multiple of `X`. -/
theorem cartanEval_cartanSeries_injective (s : k⟦X⟧) :
    Function.Injective fun x : k⟦X⟧ => cartanEval k x (cartanSeries k s) := by
  intro x y hxy
  obtain ⟨Q, hQ⟩ : (X : (Polynomial k)⟦X⟧) ∣ cartanSeries k s - PowerSeries.C Polynomial.X := by
    rw [X_dvd_iff, map_sub, constantCoeff_cartanSeries, constantCoeff_C, sub_self]
  have he : ∀ z : k⟦X⟧, cartanEval k z (cartanSeries k s) = z + X * cartanEval k z Q := by
    intro z
    rw [show cartanSeries k s = PowerSeries.C Polynomial.X + X * Q by rw [← hQ, add_sub_cancel],
      map_add, map_mul, cartanEval, Hadic.seriesEval_C, Hadic.seriesEval_X, polyHom_X]
    simp
  have hN : ∀ N : ℕ, (X : k⟦X⟧) ^ N ∣ x - y := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hQN : (X : k⟦X⟧) ^ N ∣ cartanEval k x Q - cartanEval k y Q := by
        obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : (Polynomial k)⟦X⟧, Q = (∑ m ∈ Finset.range N,
            PowerSeries.C (coeff m Q) * X ^ m) + X ^ N * Q₀ := by
          refine ⟨PowerSeries.mk fun m => coeff (m + N) Q, ?_⟩
          ext1 d
          simp only [map_add, map_sum, coeff_X_pow_mul', coeff_mk, coeff_C_mul, coeff_X_pow]
          by_cases hd : N ≤ d
          · rw [if_pos hd, Nat.sub_add_cancel hd, Finset.sum_eq_zero, zero_add]
            intro m hm
            rw [Finset.mem_range] at hm
            rw [if_neg (by omega), mul_zero]
          · rw [if_neg hd, add_zero, Finset.sum_eq_single d (fun m _ hm => by
              rw [if_neg (fun h => hm h.symm), mul_zero]) (fun h => absurd
              (Finset.mem_range.2 (by omega)) h), if_pos rfl, mul_one]
        rw [hQ₀]
        simp only [map_add, map_mul, map_sum, map_pow, cartanEval, Hadic.seriesEval_C,
          Hadic.seriesEval_X]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← mul_sub]
        refine dvd_add (Finset.dvd_sum fun m _ => ?_) ?_
        swap
        · rw [smul_eq_mul, mul_one]; exact dvd_mul_right _ _
        rw [← sub_mul]
        refine Dvd.dvd.mul_right ?_ _
        have : x - y ∣ polyHom k x (coeff m Q) - polyHom k y (coeff m Q) := by
          induction coeff m Q using Polynomial.induction_on' with
          | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
          | monomial l a =>
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
              polyHom_C, polyHom_C, polyHom_X, polyHom_X, ← mul_sub]
            exact (sub_dvd_pow_sub_pow x y l).mul_left _
        exact ih.trans this
      obtain ⟨c, hc⟩ := hQN
      refine ⟨-c, ?_⟩
      have h1 := hxy
      simp only [he] at h1
      rw [pow_succ]
      linear_combination h1 - X * hc
  refine sub_eq_zero.1 (PowerSeries.ext fun d => ?_)
  obtain ⟨c, hc⟩ := hN (d + 1)
  rw [hc, coeff_X_pow_mul', if_neg (by omega), map_zero]

variable {k} {I : Type*} [Subsingleton I] {C : CartanDatum I}
  {t : k⟦X⟧}

/-- A representation of rank two in which `E` is not zero modulo `h` is conjugate to the vector
representation. -/
theorem exists_rankOneRep_conj (i : I) (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧)
    (hE₀ : (Φ (E k C t i)).map constantCoeff ≠ 0) :
    ∃ T : (Matrix (Fin 2) (Fin 2) k⟦X⟧)ˣ, ∀ u, Φ u = T.val * rankOneRep k C t u * T.inv := by
  set M := Φ (H k C t i) with hM
  set A := Φ (E k C t i) with hA
  set B := Φ (F k C t i) with hB
  have h2 : IsUnit (2 : k⟦X⟧) := isUnit_iff_constantCoeff.2 (by
    rw [map_ofNat]; exact (two_ne_zero (α := k)).isUnit)
  have hMA : M * A - A * M = (2 : k⟦X⟧) • A := by
    rw [hM, hA, ← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, C.cartan_diag, map_zsmul,
      two_zsmul, two_smul]
  have hMB : M * B - B * M = -((2 : k⟦X⟧) • B) := by
    rw [hM, hB, ← map_mul, ← map_mul, ← map_sub, H_mul_F_sub, C.cartan_diag, map_neg, map_zsmul,
      two_zsmul, two_smul]
  have hAB : A * B - B * A = cartanEval k M (cartanSeries k (C.d i • t)) := by
    rw [hM, hA, hB, ← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_cartan]
  have htr : ∀ Y : Matrix (Fin 2) (Fin 2) k⟦X⟧, ∀ a : k⟦X⟧, IsUnit a → M * Y - Y * M = a • Y →
      Y.trace = 0 ∧ M * Y + Y * M = M.trace • Y := by
    intro Y a ha hY
    have h0 : Y.trace = 0 := by
      have h := congrArg Matrix.trace hY
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, smul_eq_mul] at h
      exact (ha.mul_right_eq_zero).1 h.symm
    refine ⟨h0, ?_⟩
    have h1 : (M * Y).trace = 0 := by
      have h := congrArg (fun Z => (M * Z).trace) hY
      simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul] at h
      have e : (M * (Y * M)).trace = (M * (M * Y)).trace := by
        rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      rw [e, sub_self] at h
      exact (ha.mul_right_eq_zero).1 h.symm
    rw [Matrix.mul_add_mul_eq_trace_smul, h0, h1]
    simp
  obtain ⟨hA0, hMA'⟩ := htr A 2 h2 hMA
  obtain ⟨hB0, hMB'⟩ := htr B (-2) h2.neg (by rw [hMB, neg_smul])
  set τ := M.trace
  obtain ⟨a, ha⟩ : ∃ a : k⟦X⟧, 2 * a = τ + 2 := ⟨h2.unit⁻¹.val * (τ + 2), by
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]⟩
  have key : ∀ {Y Z : Matrix (Fin 2) (Fin 2) k⟦X⟧} {c : k⟦X⟧},
      (2 : k⟦X⟧) • Y = c • Z → ∀ d, 2 * d = c → Y = d • Z := by
    intro Y Z c h d hd
    rw [← hd, mul_smul] at h
    exact (IsUnit.smul_left_cancel h2).1 h
  have eMA : M * A = a • A := key (by
    rw [add_smul, ← hMA', ← hMA, two_smul]; abel) a ha
  have eAM : A * M = (a - 2) • A := key (c := τ - 2) (by
    rw [sub_smul, ← hMA', ← hMA, two_smul]; abel) (a - 2) (by linear_combination ha)
  have eMB : M * B = (a - 2) • B := key (c := τ - 2) (by
    rw [sub_smul, ← hMB', show (2 : k⟦X⟧) • B = -(M * B - B * M) by rw [hMB, neg_neg],
      two_smul]; abel) (a - 2) (by linear_combination ha)
  have eBM : B * M = a • B := key (by
    rw [add_smul, ← hMB', show (2 : k⟦X⟧) • B = -(M * B - B * M) by rw [hMB, neg_neg],
      two_smul]; abel) a ha
  have hAA : A * A = 0 := by
    have h : (a - 2) • (A * A) = a • (A * A) := by
      rw [← Matrix.smul_mul, ← eAM, Matrix.mul_assoc, eMA, Matrix.mul_smul]
    rw [sub_smul, sub_eq_self] at h
    exact (IsUnit.smul_eq_zero h2).1 h
  have hBB : B * B = 0 := by
    have h : a • (B * B) = (a - 2) • (B * B) := by
      rw [← Matrix.smul_mul, ← eBM, Matrix.mul_assoc, eMB, Matrix.mul_smul]
    rw [sub_smul, eq_comm, sub_eq_self] at h
    exact (IsUnit.smul_eq_zero h2).1 h
  set c := (A * B).trace with hc
  have hsum : A * B + B * A = c • 1 := by
    rw [Matrix.mul_add_mul_eq_trace_smul, hA0, hB0, hc]; simp
  -- the constant term of `c` is not zero
  let π : Matrix (Fin 2) (Fin 2) k⟦X⟧ →+* Matrix (Fin 2) (Fin 2) k := constantCoeff.mapMatrix
  have hπ : ∀ (r : k⟦X⟧) (Y : Matrix (Fin 2) (Fin 2) k⟦X⟧),
      π (r • Y) = constantCoeff r • π Y := fun r Y => by ext; simp [π]
  have hπev : π (cartanEval k M (cartanSeries k (C.d i • t))) = π M := by
    obtain ⟨Q, hQ⟩ : (X : (Polynomial k)⟦X⟧) ∣
        cartanSeries k (C.d i • t) - PowerSeries.C Polynomial.X := by
      rw [X_dvd_iff, map_sub, constantCoeff_cartanSeries, constantCoeff_C, sub_self]
    rw [show cartanSeries k (C.d i • t) = PowerSeries.C Polynomial.X + X * Q by
      rw [← hQ, add_sub_cancel], map_add, map_mul, cartanEval, Hadic.seriesEval_C,
      Hadic.seriesEval_X, polyHom_X, smul_one_mul, map_add, hπ, constantCoeff_X, zero_smul,
      add_zero]
  have hc0 : constantCoeff c ≠ 0 := by
    intro h0
    have e1 : π A * π B + π B * π A = 0 := by
      rw [← map_mul π A B, ← map_mul π B A, ← map_add π, hsum, hπ, h0, zero_smul]
    have e2 : π A * π B - π B * π A = π M := by
      rw [← map_mul π A B, ← map_mul π B A, ← map_sub π, hAB, hπev]
    have e3 : π M * π A = 0 ∧ π A * π M = 0 := by
      have hBA : π B * π A = -(π A * π B) := eq_neg_of_add_eq_zero_right e1
      have hAA' : π A * π A = 0 := by rw [← map_mul π A A, hAA, map_zero]
      rw [← e2, hBA, sub_neg_eq_add]
      constructor
      · rw [add_mul, Matrix.mul_assoc, hBA, Matrix.mul_neg, ← Matrix.mul_assoc, hAA']; simp
      · rw [mul_add, ← Matrix.mul_assoc, hAA']; simp
    apply hE₀
    have e4 := congrArg π hMA
    rw [map_sub, map_mul, map_mul, e3.1, e3.2, sub_zero, hπ] at e4
    exact (smul_eq_zero.1 e4.symm).resolve_left (by rw [map_ofNat]; exact two_ne_zero)
  have hcu : IsUnit c := isUnit_iff_constantCoeff.2 hc0.isUnit
  -- the basis `A e, B A e`
  obtain ⟨j, hj⟩ : ∃ j, ∃ l, constantCoeff (A l j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hE₀ (by ext l j; exact h j l)
  set u : Fin 2 → k⟦X⟧ := fun l => A l j with hu
  set v : Fin 2 → k⟦X⟧ := B.mulVec u with hv
  have hAu : A.mulVec u = 0 := by
    funext l
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hu] using
      congrArg (fun Y => Y l j) hAA
  have hAv : A.mulVec v = c • u := by
    funext l
    have h : A * B * A = c • A := by
      rw [show A * B = c • 1 - B * A from eq_sub_of_add_eq hsum, sub_mul, Matrix.mul_assoc B, hAA,
        Matrix.mul_zero, sub_zero, Matrix.smul_mul, Matrix.one_mul]
    have h' := congrArg (fun Y => Y l j) h
    rw [hv, Matrix.mulVec_mulVec]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hu] using h'
  have hMu : M.mulVec u = a • u := by
    funext l
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, hu] using
      congrArg (fun Y => Y l j) eMA
  have hMv : M.mulVec v = (a - 2) • v := by
    rw [hv, Matrix.mulVec_mulVec, eMB, Matrix.smul_mulVec]
  have hBv : B.mulVec v = 0 := by rw [hv, Matrix.mulVec_mulVec, hBB, Matrix.zero_mulVec]
  set T : Matrix (Fin 2) (Fin 2) k⟦X⟧ := Matrix.of fun l x => if x = 0 then u l else v l with hT
  have hTdet : IsUnit T.det := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨z, hz0, hzT⟩ := Matrix.exists_mulVec_eq_zero_iff.2
      (show (π T).det = 0 by rw [← h0, RingHom.map_det])
    have hcol : π A * π T = Matrix.of fun l x =>
        if x = 0 then 0 else constantCoeff c * constantCoeff (u l) := by
      rw [← map_mul]
      ext l x
      have hx : (A * T) l x = A.mulVec (fun m => T m x) l := rfl
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hx, Matrix.of_apply]
      by_cases hx0 : x = 0
      · rw [if_pos hx0, show (fun m => T m x) = u by funext m; simp [hT, hx0], hAu]; simp
      · rw [if_neg hx0, show (fun m => T m x) = v by funext m; simp [hT, hx0], hAv]; simp
    have h1 : (π A * π T).mulVec z = 0 := by
      rw [← Matrix.mulVec_mulVec, hzT, Matrix.mulVec_zero]
    obtain ⟨l, hl⟩ := hj
    have hz1 : z 1 = 0 := by
      have h := congrFun h1 l
      rw [hcol] at h
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0, hl, hu] using h
    have hz2 : z 0 = 0 := by
      have h := congrFun hzT l
      simpa [π, hT, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hz1, hl, hu] using h
    exact hz0 (by funext x; fin_cases x; exacts [hz2, hz1])
  have hcolA : ∀ (Y : Matrix (Fin 2) (Fin 2) k⟦X⟧) (p q r s : k⟦X⟧),
      Y.mulVec u = p • u + r • v → Y.mulVec v = q • u + s • v →
        Y * T = T * !![p, q; r, s] := by
    intro Y p q r s h1 h2
    ext l x : 2
    have hx : (Y * T) l x = Y.mulVec (fun m => T m x) l := rfl
    rw [hx]
    fin_cases x <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [show (fun m => T m 0) = u by funext m; simp [hT], h1]
      simp [hT, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    · rw [show (fun m => T m 1) = v by funext m; simp [hT], h2]
      simp [hT, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hMT : M * T = T * !![a, 0; 0, a - 2] := hcolA M _ _ _ _ (by simp [hMu]) (by simp [hMv])
  have hAT : A * T = T * !![0, c; 0, 0] := hcolA A _ _ _ _ (by simp [hAu]) (by simp [hAv])
  have hBT : B * T = T * !![0, 0; 1, 0] := hcolA B _ _ _ _ (by simp [hv]) (by simp [hBv])
  let Tu : (Matrix (Fin 2) (Fin 2) k⟦X⟧)ˣ := T.nonsingInvUnit hTdet
  let conj : Matrix (Fin 2) (Fin 2) k⟦X⟧ →ₐ[k⟦X⟧] Matrix (Fin 2) (Fin 2) k⟦X⟧ :=
    { toFun := fun Y => Tu.inv * Y * Tu.val
      map_one' := by simp
      map_mul' := fun Y Z => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Tu.val Tu.inv, Tu.val_inv, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Tu.inv_val] }
  have hconj : ∀ {Y Z : Matrix (Fin 2) (Fin 2) k⟦X⟧}, Y * T = T * Z → conj Y = Z := by
    intro Y Z h
    change Tu.inv * Y * Tu.val = Z
    rw [show Tu.val = T from rfl, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
      show Tu.inv * T = 1 from Tu.inv_val, Matrix.one_mul]
  have hdiag : !![a, 0; 0, a - 2] = Matrix.diagonal ![a, a - 2] := by
    ext x y; fin_cases x <;> fin_cases y <;> simp
  have hev := congrArg conj hAB
  rw [map_sub, map_mul, map_mul, hconj hAT, hconj hBT, map_cartanEval, hconj hMT, hdiag] at hev
  have hpoly : ∀ p : Polynomial k, polyHom k (Matrix.diagonal ![a, a - 2]) p =
      Matrix.diagonal fun x => polyHom k (![a, a - 2] x) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq, Matrix.diagonal_add]
    | monomial l r =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, polyHom_C, polyHom_X, Matrix.diagonal_pow,
        Matrix.algebraMap_eq_diagonal]
  have hevd : ∀ x : Fin 2, cartanEval k (Matrix.diagonal ![a, a - 2])
      (cartanSeries k (C.d i • t)) x x =
        cartanEval k (![a, a - 2] x) (cartanSeries k (C.d i • t)) := by
    intro x
    rw [cartanEval, Hadic.seriesEval_matrix_apply, cartanEval, Hadic.seriesEval_apply]
    exact Hadic.hsum_congr _ fun m => by rw [hpoly, Matrix.diagonal_apply_eq]
  have e0 : c = cartanEval k a (cartanSeries k (C.d i • t)) := by
    have h := congrFun (congrFun hev 0) 0
    rw [hevd] at h
    simpa using h
  have e1 : -c = cartanEval k (a - 2) (cartanSeries k (C.d i • t)) := by
    have h := congrFun (congrFun hev 1) 1
    rw [hevd] at h
    simpa using h
  have hodd : ∀ z : k⟦X⟧, cartanEval k (-z) (cartanSeries k (C.d i • t)) =
      -cartanEval k z (cartanSeries k (C.d i • t)) := by
    intro z
    let neg : (Polynomial k)⟦X⟧ →+* (Polynomial k)⟦X⟧ :=
      PowerSeries.map (Polynomial.aeval (-Polynomial.X : Polynomial k)).toRingHom
    have h1 : (cartanEval k z).comp neg = cartanEval k (-z) := by
      refine Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) _ _ ?_ (Hadic.seriesEval_X _ _)
        fun p => ?_
      · simp [neg, cartanEval]
      · simp only [neg, RingHom.comp_apply, PowerSeries.map_C, cartanEval, Hadic.seriesEval_C]
        induction p using Polynomial.induction_on' with
        | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
        | monomial l r =>
          simp [← Polynomial.C_mul_X_pow_eq_monomial, polyHom_C, polyHom_X]
    have h2 : neg (cartanSeries k (C.d i • t)) = -cartanSeries k (C.d i • t) := by
      have h3 := map_cartanSeries_neg (k := k) (s := C.d i • t)
        (ψ := RingHom.id (Polynomial k))
        (ψ₁ := (Polynomial.aeval (-Polynomial.X : Polynomial k)).toRingHom)
        (by ext r; simp) (by simp)
      rw [PowerSeries.map_id, id_eq] at h3
      exact neg_eq_iff_eq_neg.mp h3.symm
    rw [← h1, RingHom.comp_apply, h2, map_neg]
  have ha1 : a = 1 := by
    have h := cartanEval_cartanSeries_injective k (C.d i • t)
      (show (fun x : k⟦X⟧ => cartanEval k x (cartanSeries k (C.d i • t))) (-(a - 2)) =
          (fun x : k⟦X⟧ => cartanEval k x (cartanSeries k (C.d i • t))) a by
        simp only; rw [hodd, ← e1, neg_neg, e0])
    have h' : (2 : k⟦X⟧) * a = 2 * 1 := by linear_combination -h
    exact h2.mul_left_cancel h'
  have hc1 : c = 1 := by
    rw [e0, ha1]
    have h := congrFun (congrFun (cartanEval_diagonal (k := k) (fun _ : Fin 1 => (1 : k))
      (cartanSeries k (C.d i • t))) 0) 0
    rw [Matrix.diagonal_apply_eq, map_eval_one_cartanSeries, cartanEval,
      Hadic.seriesEval_matrix_apply] at h
    rw [cartanEval, Hadic.seriesEval_apply]
    refine Eq.trans (Hadic.hsum_congr _ fun m => ?_) h
    rw [polyHom_diagonal, Matrix.diagonal_apply_eq]
    induction coeff m (cartanSeries k (C.d i • t)) using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial l r =>
      simp [← Polynomial.C_mul_X_pow_eq_monomial, polyHom_C, polyHom_X]
  refine ⟨Tu, fun x => ?_⟩
  have hext : conj.comp Φ = rankOneRep k C t := by
    refine hom_ext (fun m => ?_) (fun m => ?_) fun m => ?_ <;> rw [Subsingleton.elim m i]
    · rw [AlgHom.comp_apply, rankOneRep_E, hconj hAT, hc1]
    · rw [AlgHom.comp_apply, rankOneRep_F, hconj hBT]
    · rw [AlgHom.comp_apply, rankOneRep_H, hconj hMT, ha1]; norm_num
  rw [← hext]
  change Φ x = Tu.val * (Tu.inv * Φ x * Tu.val) * Tu.inv
  simp only [← Matrix.mul_assoc]
  rw [Tu.val_inv, Matrix.one_mul, Matrix.mul_assoc, Tu.val_inv, Matrix.mul_one]

end UhB

end QuantumGroup

end
