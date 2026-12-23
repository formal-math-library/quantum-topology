/-
Deformations of the irreducible representations of sl₂.
-/
import Canon.Lemmas.QuantumGroup.UhStandardRep
import Canon.Lemmas.QuantumGroup.UhWeightVector
import Canon.Lemmas.Hadic.Eigen
import Canon.Lemmas.QuantumGroup.HadicPBW.ClassicalLimit

/-!
# The deformations of the irreducible representations of `sl₂`

A representation of the h-adic quantum group of rank one on `k⟦X⟧ ^ (n + 1)` that is, modulo `h`,
the irreducible representation of highest weight `n` in a basis `f ^ b v / b!` is conjugate to
the standard representation `QuantumGroup.UhB.stdRep`: the irreducible representation has only
one deformation.

* `QuantumGroup.UhB.exists_highestWeight_vector`: the highest weight vector survives.
* `QuantumGroup.UhB.eq_stdE_of_commutators`: `E` is determined by `F` and `H`.
* `QuantumGroup.UhB.exists_stdRep_conj`: the conjugating matrix.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup

namespace UhB

variable {k : Type*} [Field k] {n : ℕ}

/-- A vector of series divisible by `X` in every coordinate is a multiple of `X`. -/
theorem exists_eq_X_smul_of_constantCoeff {ι : Type*} (w : ι → k⟦X⟧)
    (h : ∀ a, constantCoeff (w a) = 0) : ∃ y : ι → k⟦X⟧, w = (X : k⟦X⟧) • y := by
  choose y hy using fun a => X_dvd_iff.2 (h a)
  exact ⟨y, funext fun a => hy a⟩

/-- The constant coefficient of a matrix applied to a vector. -/
theorem constantCoeff_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι k⟦X⟧) (v : ι → k⟦X⟧)
    (a : ι) :
    constantCoeff (M.mulVec v a) = (M.map constantCoeff).mulVec (constantCoeff ∘ v) a := by
  simp [Matrix.mulVec, dotProduct]

/-- Modulo `h`, `H` of the standard representation is the diagonal of the weights `n - 2 b`. -/
theorem map_constantCoeff_stdH :
    (stdH k n).map constantCoeff =
      Matrix.diagonal fun a : Fin (n + 1) => (n : k) - 2 * ((a : ℕ) : k) := by
  rw [stdH, Matrix.diagonal_map (map_zero _)]
  congr 1
  funext a
  simp

variable [CharZero k] {I : Type*} {C : CartanDatum I} {t : k⟦X⟧}

/-- Modulo `h`, a quantum integer is the integer. -/
theorem constantCoeff_qInt_q_pow (d : ℕ) (m : ℤ) :
    constantCoeff (qInt (q k t ^ d) m) = (m : k) := by
  rw [map_qInt, units_map_constantCoeff_q_pow, qInt_one_unit]

variable [Subsingleton I]

omit [Subsingleton I] in
/-- A matrix with the commutators of `E` with `H` and with `F` of the standard representation
is the matrix of `E`. -/
theorem eq_stdE_of_commutators (i : I) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧)
    (h1 : stdH k n * A - A * stdH k n = (2 : k⟦X⟧) • A)
    (h2 : A * stdF k C t n i - stdF k C t n i * A =
      stdE k C t n i * stdF k C t n i - stdF k C t n i * stdE k C t n i) :
    A = stdE k C t n i := by
  have hband : ∀ a b : Fin (n + 1), (a : ℕ) + 1 ≠ b → A a b = 0 := by
    intro a b hab
    have h := congrFun (congrFun h1 a) b
    rw [Matrix.sub_apply, stdH, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul] at h
    have h' : (2 : k⟦X⟧) * ((((b : ℕ) : ℤ) - (a : ℕ) - 1 : ℤ) : k⟦X⟧) * A a b = 0 := by
      simp only [map_intCast] at h
      push_cast at h ⊢
      linear_combination h
    refine (mul_eq_zero.1 h').resolve_left (mul_ne_zero (fun h2 => ?_) ?_)
    · exact two_ne_zero (α := k) (by simpa [map_ofNat] using congrArg constantCoeff h2)
    intro h0
    have h1 := congrArg constantCoeff h0
    rw [map_intCast, map_zero, Int.cast_eq_zero] at h1
    omega
  have hentry : ∀ a b : Fin (n + 1), (a : ℕ) + 1 = b →
      (A * stdF k C t n i) a a = A a b * qInt (q k t ^ C.d i) ((b : ℕ) : ℤ) := fun a b hb => by
    rw [Matrix.mul_apply, Finset.sum_eq_single b (fun c _ hc => by
      rw [stdF_apply, if_neg (fun h => hc (Fin.ext (by omega))), mul_zero]) (by simp),
      stdF_apply, if_pos hb.symm]
  have hzero : ∀ a : ℕ, ∀ a' b : Fin (n + 1), (a' : ℕ) = a → (b : ℕ) = a + 1 →
      A a' b = stdE k C t n i a' b := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro a' b ha' hb
      have hq : qInt (q k t ^ C.d i) ((b : ℕ) : ℤ) ≠ 0 := by
        intro h0
        have h1 := congrArg constantCoeff h0
        rw [constantCoeff_qInt_q_pow, map_zero, Int.cast_eq_zero] at h1
        omega
      have h := congrFun (congrFun h2 a') a'
      have hfe : (stdF k C t n i * A) a' a' = (stdF k C t n i * stdE k C t n i) a' a' := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [stdF_apply]
        split_ifs with hc
        · rw [ih c (by omega) c a' rfl (by omega)]
        · rw [zero_mul, zero_mul]
      rw [Matrix.sub_apply, Matrix.sub_apply, hfe, sub_left_inj, hentry a' b (by omega)] at h
      rw [stdE_mul_stdF_apply, if_pos rfl] at h
      rw [stdE_apply, if_pos (by omega)]
      refine mul_right_cancel₀ hq (h.trans ?_)
      rw [hb, ha']
      push_cast
      rfl
  ext1 a b
  by_cases hab : (a : ℕ) + 1 = b
  · exact hzero a a b rfl hab.symm
  · rw [hband a b hab, stdE_apply, if_neg hab]

omit [Subsingleton I] in
/-- **The highest weight vector survives deformation**: if, modulo `h`, `H` acts by the diagonal of
the weights `n - 2 b`, some vector congruent to `e₀` has weight exactly `n`, is killed by `E` and
has a string of length `n + 1` under `F`. -/
theorem exists_highestWeight_vector (ht : constantCoeff t ≠ 0) (i : I)
    (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧)
    (hH₀ : (Φ (H k C t i)).map constantCoeff = (stdH k n).map constantCoeff) :
    ∃ m : Fin (n + 1) → k⟦X⟧, (∀ a, constantCoeff (m a) = if (a : ℕ) = 0 then 1 else 0) ∧
      (∀ l : ℕ, (Φ (H k C t i)).mulVec ((Φ (F k C t i ^ l)).mulVec m) =
        ((((n : ℤ) - 2 * l : ℤ) : k⟦X⟧)) • (Φ (F k C t i ^ l)).mulVec m) ∧
      (Φ (F k C t i ^ (n + 1))).mulVec m = 0 := by
  classical
  let act : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ (Fin (n + 1) → k⟦X⟧) :=
    (Matrix.toLinAlgEquiv' :
      Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ ≃ₐ[k⟦X⟧] _).toAlgHom.comp Φ
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (Fin (n + 1) → k⟦X⟧) :=
    Hadic.isAdicComplete_pi (X : k⟦X⟧) (M := k⟦X⟧) (Fin (n + 1))
  have hact : ∀ u w, act u w = (Φ u).mulVec w := fun _ _ => rfl
  have hH0 : ∀ (v : Fin (n + 1) → k⟦X⟧) a, constantCoeff (act (H k C t i) v a) =
      ((n : k) - 2 * ((a : ℕ) : k)) * constantCoeff (v a) := fun v a => by
    rw [hact, constantCoeff_mulVec, hH₀, map_constantCoeff_stdH, Matrix.mulVec_diagonal]
    rfl
  obtain ⟨μ, m, hμ, ⟨y, hy⟩, hm⟩ := Hadic.exists_eigenvector_lift (act (H k C t i)) (n : k)
    (stdVec k n 0)
    (exists_eq_X_smul_of_constantCoeff _ fun a => by
      rw [Pi.sub_apply, map_sub, hH0, Pi.smul_apply, smul_eq_mul, map_mul, constantCoeff_C,
        stdVec]
      split_ifs with h <;> simp [h])
    (fun r => by
      let v : Fin (n + 1) → k⟦X⟧ :=
        fun a => PowerSeries.C (constantCoeff (r a) / (-2 * ((a : ℕ) : k)))
      obtain ⟨y, hy⟩ := exists_eq_X_smul_of_constantCoeff
        (r - ((PowerSeries.C (constantCoeff (r 0)) : k⟦X⟧) • stdVec k n 0 +
          (act (H k C t i) v - (PowerSeries.C (n : k) : k⟦X⟧) • v))) fun a => by
        rw [Pi.sub_apply, map_sub, Pi.add_apply, map_add, Pi.smul_apply, Pi.sub_apply, map_sub,
          hH0, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, constantCoeff_C,
          constantCoeff_C, stdVec]
        simp only [constantCoeff_C]
        split_ifs with h
        · obtain rfl : a = 0 := Fin.ext h
          simp
        · have h' : ((a : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 h
          rw [map_zero]
          field_simp
          ring
      exact ⟨constantCoeff (r 0), v, y, by rw [← hy]; abel⟩)
  have hm0 : ∀ a, constantCoeff (m a) = if (a : ℕ) = 0 then 1 else 0 := fun a => by
    have h := congrArg constantCoeff (congrFun hy a)
    rw [Pi.sub_apply, map_sub, Pi.smul_apply, smul_eq_mul, map_mul, constantCoeff_X, zero_mul,
      sub_eq_zero] at h
    rw [h, stdVec, apply_ite constantCoeff, map_one, map_zero]
  have hmne : m ≠ 0 := fun h => by simpa [h] using hm0 0
  -- no eigenvectors of weight outside the string
  have hgap : ∀ (v : Fin (n + 1) → k⟦X⟧) (ν : k⟦X⟧), act (H k C t i) v = ν • v →
      (∀ a : Fin (n + 1), (n : k) - 2 * ((a : ℕ) : k) ≠ constantCoeff ν) → v = 0 := by
    intro v ν hv hν
    refine Hadic.eq_zero_of_map_eq_smul _ _ hv fun w hw => ?_
    obtain ⟨z, hz⟩ := hw
    refine exists_eq_X_smul_of_constantCoeff w fun a => ?_
    have h := congrArg constantCoeff (congrFun hz a)
    rw [Pi.sub_apply, map_sub, hH0, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, constantCoeff_C, constantCoeff_X, zero_mul, ← sub_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (hν a))
  have hHE : H k C t i * E k C t i = E k C t i * H k C t i + (2 : k⟦X⟧) • E k C t i := by
    rw [← sub_eq_iff_eq_add', H_mul_E_sub, C.cartan_diag, two_zsmul, two_smul]
  have hHF : H k C t i * F k C t i = F k C t i * H k C t i - (2 : k⟦X⟧) • F k C t i := by
    rw [sub_eq_add_neg, ← sub_eq_iff_eq_add', H_mul_F_sub, C.cartan_diag, two_zsmul, two_smul]
  have hEm : act (E k C t i) m = 0 := by
    refine hgap _ (μ + 2) ?_ fun a h => ?_
    · rw [← Module.End.mul_apply, ← map_mul, hHE, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, map_mul, Module.End.mul_apply, hm, map_smul, add_smul]
    · rw [map_add, hμ, map_ofNat] at h
      have h1 : (2 : k) * (((a : ℕ) + 1 : ℕ) : k) = 0 := by
        push_cast
        linear_combination -h
      exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left two_ne_zero))
  have hHFl : ∀ l : ℕ, act (H k C t i) (act (F k C t i ^ l) m) =
      (μ - 2 * (l : k⟦X⟧)) • act (F k C t i ^ l) m := by
    intro l
    induction l with
    | zero => simpa using hm
    | succ l ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ← Module.End.mul_apply (act (H k C t i)),
        ← map_mul, hHF, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_mul,
        Module.End.mul_apply, ih, map_smul, ← sub_smul]
      congr 1
      push_cast
      ring
  have hFtop : act (F k C t i ^ (n + 1)) m = 0 := by
    refine hgap _ _ (hHFl (n + 1)) fun a h => ?_
    rw [map_sub, map_mul, hμ, map_natCast, map_ofNat] at h
    have h1 : (((a : ℕ) : k)) = ((n + 1 : ℕ) : k) := by
      refine mul_left_cancel₀ (two_ne_zero' k) ?_
      linear_combination -h
    have := a.isLt
    have := Nat.cast_injective h1
    omega
  obtain ⟨l, rfl⟩ := exists_natCast_eq_of_highestWeight C t (AlgHom.id k⟦X⟧ (UhB k C t)) act ht i
    hmne hEm hm ⟨n + 1, by rw [← map_pow]; exact hFtop⟩
  rw [map_natCast] at hμ
  obtain rfl := Nat.cast_injective hμ
  refine ⟨m, hm0, fun j => ?_, hFtop⟩
  rw [← hact, ← hact, hHFl]
  push_cast
  rfl

/-- **A deformation of the irreducible representation of highest weight `n` is the standard
one**: a representation of `U_h` of rank one in which, modulo `h`, `H` and `F` are those of the
standard representation is conjugate to it. -/
theorem exists_stdRep_conj (ht : constantCoeff t ≠ 0) (i : I)
    (Φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧)
    (hH₀ : (Φ (H k C t i)).map constantCoeff = (stdH k n).map constantCoeff)
    (hF₀ : (Φ (F k C t i)).map constantCoeff = (stdF k C t n i).map constantCoeff) :
    ∃ T : (Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧)ˣ,
      ∀ u, Φ u = T.val * stdRep k C t n ht u * T.inv := by
  classical
  obtain ⟨m, hm0, hHm, hFtop⟩ := exists_highestWeight_vector ht i Φ hH₀
  set Q := q k t ^ C.d i
  let v : ℕ → Fin (n + 1) → k⟦X⟧ := fun b =>
    Ring.inverse (qFactorial Q b) • (Φ (F k C t i ^ b)).mulVec m
  have hvtop : v (n + 1) = 0 := by simp only [v]; rw [hFtop, smul_zero]
  have hHv : ∀ b, (Φ (H k C t i)).mulVec (v b) =
      ((((n : ℤ) - 2 * b : ℤ) : k⟦X⟧)) • v b := fun b => by
    simp only [v, Matrix.mulVec_smul, hHm]
    rw [smul_comm]
  have hFv : ∀ b : ℕ, (Φ (F k C t i)).mulVec (v b) = qInt Q ((b : ℤ) + 1) • v (b + 1) :=
    fun b => by
    simp only [v, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, ← pow_succ', smul_smul]
    congr 1
    have h1 := isUnit_qFactorial_q_pow k t (C.d i) b
    have h2 := isUnit_qFactorial_q_pow k t (C.d i) (b + 1)
    refine h2.mul_left_cancel ?_
    rw [mul_left_comm, Ring.mul_inverse_cancel _ h2, mul_one, qFactorial_succ, mul_assoc,
      mul_left_comm, Ring.mul_inverse_cancel _ h1, mul_one]
  have hv0 : ∀ b, ∀ a : Fin (n + 1), constantCoeff (v b a) = if (a : ℕ) = b then 1 else 0 := by
    intro b
    induction b with
    | zero => intro a; simpa [v, qFactorial_zero] using hm0 a
    | succ b ih =>
      intro a
      have h := congrArg constantCoeff (congrFun (hFv b) a)
      rw [constantCoeff_mulVec, hF₀, Pi.smul_apply, smul_eq_mul, map_mul,
        constantCoeff_qInt_q_pow] at h
      push_cast at h
      refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero (R := k) b) (h.symm.trans ?_)
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, stdF_apply,
        apply_ite (constantCoeff : k⟦X⟧ →+* k), constantCoeff_qInt_q_pow, map_zero, ih]
      by_cases ha : (a : ℕ) = b + 1
      · have hb : b < n + 1 := by have := a.isLt; omega
        rw [Finset.sum_eq_single ⟨b, hb⟩ (fun c _ hc => by
          rw [if_neg (c := (c : ℕ) = b) (fun h => hc (Fin.ext h)), mul_zero]) (by simp)]
        simp [ha]
      · rw [if_neg ha, mul_zero]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases hc : (c : ℕ) = b
        · rw [if_neg (by omega), zero_mul]
        · rw [if_neg hc, mul_zero]
  -- the change of basis
  let T₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ := Matrix.of fun a b => v b a
  obtain ⟨T, hT⟩ : IsUnit T₀ := by
    rw [Matrix.isUnit_iff_isUnit_det, PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det,
      show constantCoeff.mapMatrix T₀ = 1 from Matrix.ext fun a b => by
        simp [T₀, hv0, Matrix.one_apply, Fin.ext_iff], Matrix.det_one]
    exact isUnit_one
  have hHT : Φ (H k C t i) * T.val = T.val * stdH k n := Matrix.ext fun a b => by
    rw [hT, stdH, Matrix.mul_diagonal]
    refine (congrFun (hHv b) a).trans ?_
    simp only [T₀, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, map_intCast]
    ring
  have hFT : Φ (F k C t i) * T.val = T.val * stdF k C t n i := Matrix.ext fun a b => by
    rw [hT]
    refine (congrFun (hFv b) a).trans ?_
    simp only [T₀, Matrix.mul_apply, Matrix.of_apply, stdF_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hb : (b : ℕ) + 1 < n + 1
    · rw [Finset.sum_eq_single ⟨(b : ℕ) + 1, hb⟩ (fun c _ hc => by
        rw [if_neg (fun h => hc (Fin.ext h)), mul_zero]) (by simp), if_pos rfl]
      push_cast
      ring
    · have hb' : (b : ℕ) = n := by have := b.isLt; omega
      rw [hb', hvtop, Pi.zero_apply, mul_zero]
      exact (Finset.sum_eq_zero fun c _ => by
        rw [if_neg (by have := c.isLt; omega), mul_zero]).symm
  refine ⟨T, ?_⟩
  have hconj : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧,
      A * T.val = T.val * B → T.inv * A * T.val = B := fun A B h => by
    rw [mul_assoc, h, ← mul_assoc, T.inv_val, one_mul]
  let Ψ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧ :=
    AlgHom.ofLinearMap ((LinearMap.mulRight k⟦X⟧ T.val).comp
      ((LinearMap.mulLeft k⟦X⟧ T.inv).comp Φ.toLinearMap))
      (by simp) (fun x y => by
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
          LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mul_assoc]
        rw [← mul_assoc T.val T.inv, T.val_inv, one_mul])
  have hΨH : Ψ (H k C t i) = stdH k n := hconj _ _ hHT
  have hΨF : Ψ (F k C t i) = stdF k C t n i := hconj _ _ hFT
  have hcomm : ∀ φ : UhB k C t →ₐ[k⟦X⟧] Matrix (Fin (n + 1)) (Fin (n + 1)) k⟦X⟧,
      φ (E k C t i) * φ (F k C t i) - φ (F k C t i) * φ (E k C t i) =
        cartanEval k (φ (H k C t i)) (cartanSeries k (C.d i • t)) ∧
      φ (H k C t i) * φ (E k C t i) - φ (E k C t i) * φ (H k C t i) =
        (2 : k⟦X⟧) • φ (E k C t i) := fun φ => by
    constructor
    · rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_cartan]
    · rw [← map_mul, ← map_mul, ← map_sub, H_mul_E_sub, C.cartan_diag, two_zsmul, map_add,
        two_smul]
  have hΨE : Ψ (E k C t i) = stdE k C t n i := by
    obtain ⟨h1, h2⟩ := hcomm Ψ
    obtain ⟨h1', -⟩ := hcomm (stdRep k C t n ht)
    rw [stdRep_E, stdRep_F, stdRep_H] at h1'
    rw [hΨF, hΨH] at h1
    rw [hΨH] at h2
    exact eq_stdE_of_commutators i _ h2 (h1.trans h1'.symm)
  have hΨ : Ψ = stdRep k C t n ht := by
    refine hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_ <;> rw [Subsingleton.elim j i]
    · rw [hΨE, stdRep_E]
    · rw [hΨF, stdRep_F]
    · rw [hΨH, stdRep_H]
  intro u
  rw [← hΨ]
  change Φ u = T.val * (T.inv * Φ u * T.val) * T.inv
  simp only [mul_assoc]
  rw [T.val_inv, mul_one, ← mul_assoc, T.val_inv, one_mul]

end UhB

end QuantumGroup

end
