import Canon.Lemmas.QuantumAffine.RankOne.Modules
import Canon.Lemmas.QuantumGroup.QuantumAffine.CartanAction
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumLoop.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Modules over the quantum affine algebra as actions of loop operators

On a module over the quantum affine algebra on which `c^{1/2}` is the identity the generators act
as a `LoopAction` with the full commutator, and at each node as operators with the relations of
the quantum loop algebra of `sl₂`. On a type 1 module the zero modes have integral eigenvalues.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

variable (C q V) in
/-- The operator of `h_{i,r}`, and zero for `r = 0`. -/
noncomputable def imagMode (i : I) (r : ℤ) : End ℂ V :=
  if hr : r = 0 then 0 else Algebra.lsmul ℂ ℂ V (h C q i ⟨r, hr⟩)

variable (C q V) in
/-- The operator of `φ^s_{i,sm}`. -/
noncomputable def phiMode (s : ℤˣ) (i : I) (m : ℕ) : End ℂ V :=
  Algebra.lsmul ℂ ℂ V (phi C q s i ((s : ℤ) * m))

/-- The value of `φ^s_{i,n}` in terms of `phiMode`. -/
theorem lsmul_phi (s : ℤˣ) (i : I) (n : ℤ) :
    Algebra.lsmul ℂ ℂ V (phi C q s i n) =
      if 0 ≤ (s : ℤ) * n then phiMode C q V s i ((s : ℤ) * n).toNat else 0 := by
  split_ifs with hn
  · rw [phiMode, Int.toNat_of_nonneg hn, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]
  · simp [phi, freePhi, hn]

/-- The operators of the `h_{i,r}` commute. -/
theorem commute_imagMode (hc : ∀ v : V, cHalf C q 1 • v = v) (i j : I) (r t : ℤ) :
    Commute (imagMode C q V i r) (imagMode C q V j t) := by
  unfold imagMode
  split_ifs <;> first | exact Commute.zero_left _ | exact Commute.zero_right _ |
    exact LinearMap.ext fun v => h_smul_comm hc i j _ _ v

/-- The operators of `h_{i,r}` and `φ^s_{j,n}` commute. -/
theorem commute_imagMode_phiMode (hc : ∀ v : V, cHalf C q 1 • v = v) (i j : I) (r : ℤ) (s : ℤˣ)
    (m : ℕ) : Commute (imagMode C q V i r) (phiMode C q V s j m) := by
  unfold imagMode
  split_ifs
  · exact Commute.zero_left _
  · exact commute_lsmul_of_mem_adjoin hc (Algebra.subset_adjoin (.inr ⟨(i, ⟨r, _⟩), rfl⟩))
      (freePhi_mem_adjoin s j _)

/-- The operators of the `φ^s_{i,n}` commute. -/
theorem commute_phiMode (hc : ∀ v : V, cHalf C q 1 • v = v) (s t : ℤˣ) (i j : I) (m n : ℕ) :
    Commute (phiMode C q V s i m) (phiMode C q V t j n) :=
  commute_lsmul_phi_phi hc s t i j _ _

/-- The zero modes are inverse to each other. -/
theorem phiMode_zero_mul (s : ℤˣ) (i : I) :
    phiMode C q V s i 0 * phiMode C q V (-s) i 0 = 1 := by
  simp only [phiMode, Nat.cast_zero, mul_zero, phi_zero, ← map_mul, k_mul_k_neg, map_one]

/-- `φ^s_i` is `k_i^s` times an exponential: the recursion of its coefficients. -/
theorem natCast_smul_phiMode (hc : ∀ v : V, cHalf C q 1 • v = v) (s : ℤˣ) (i : I) (m : ℕ) :
    (m : ℂ) • phiMode C q V s i m = ∑ t ∈ Finset.range m,
      (((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) * (t + 1 : ℕ)) •
        (imagMode C q V i ((s : ℤ) * (t + 1 : ℕ)) * phiMode C q V s i (m - 1 - t)) := by
  set w : ℂ := ((s : ℤ) : ℂ) * ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) with hw
  set a : ℕ → End ℂ V := fun t => w • imagMode C q V i ((s : ℤ) * t) with ha
  set G : PowerSeries (End ℂ V) := PowerSeries.mk fun t => if t = 0 then 0 else a t with hG
  have hmode : ∀ t, phiMode C q V s i t =
      Algebra.lsmul ℂ ℂ V (k C q s i) * QuantumLoop.expCoeff ℂ G t := by
    intro t
    have ht : (s : ℤ) * ((s : ℤ) * t) = t := by
      rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    rw [phiMode, phi, freePhi, if_pos (by rw [ht]; positivity), ht, Int.toNat_natCast, map_mul,
      map_mul]
    congr 1
    rw [← AlgHom.comp_apply, map_expCoeff]
    refine congrArg (fun G => QuantumLoop.expCoeff ℂ G t) (PowerSeries.ext fun l => ?_)
    by_cases hl : l = 0
    · simp [G, hl]
    · simp [G, a, hl, imagMode, s.ne_zero, h, w, Units.val_inv_eq_inv_val]
  have hcomm : ∀ t, Commute (Algebra.lsmul ℂ ℂ V (k C q s i)) (a t) := fun t => by
    have := commute_imagMode_phiMode (V := V) hc i i ((s : ℤ) * t) s 0
    rw [phiMode, Nat.cast_zero, mul_zero, phi_zero] at this
    exact this.symm.smul_right w
  have hrec := QuantumLoop.natCast_smul_expCoeff (K := ℂ) (G := G) (by simp [G]) (fun l l' => by
    simp only [G, PowerSeries.coeff_mk]
    split_ifs <;> first | exact Commute.zero_left _ | exact Commute.zero_right _ |
      exact ((commute_imagMode hc i i _ _).smul_left w).smul_right w) m
  rw [hmode m, ← mul_smul_comm, hrec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hmode, mul_smul_comm, ← mul_assoc, PowerSeries.coeff_mk, if_neg t.succ_ne_zero,
    (hcomm _).eq, mul_assoc]
  simp only [a, smul_mul_assoc, smul_smul]
  rw [mul_comm ((t + 1 : ℕ) : ℂ) w]

/-- The scalar `w r [r a]_{v} / r` of the relation between `h` and a current. -/
theorem sub_inv_mul_qInt_eq (v : ℂˣ) (a r : ℤ) :
    ((v : ℂ) - (v : ℂ)⁻¹) * qInt v (r * a) =
      ((v ^ a : ℂˣ) : ℂ) ^ r - ((v ^ a : ℂˣ) : ℂ)⁻¹ ^ r := by
  have := sub_inv_mul_qInt v (r * a)
  rw [Units.val_inv_eq_inv_val] at this
  rw [this]
  simp only [Units.val_zpow_eq_zpow_val, ← zpow_neg, ← zpow_mul, neg_mul, mul_comm r a]

/-- `[h_{j,r}, x^s_{i,l}] = s r⁻¹ [r a_ji]_{q_j} x^s_{i,r+l}` on the module. -/
theorem imagMode_lsmul_x (hc : ∀ v : V, cHalf C q 1 • v = v) (s : ℤˣ) (i j : I) (r l : ℤ)
    (hr : r ≠ 0) :
    imagMode C q V j r * Algebra.lsmul ℂ ℂ V (x C q s i l) -
        Algebra.lsmul ℂ ℂ V (x C q s i l) * imagMode C q V j r =
      (((s : ℤ) : ℂ) * (r : ℂ)⁻¹ * qInt (qPow C q j) (r * C.cartan j i)) •
        Algebra.lsmul ℂ ℂ V (x C q s i (l + r)) := by
  have hrel := congrArg (Algebra.lsmul ℂ ℂ V) (mk_eq_of_rel (C := C) (q := q)
    (u := freeH j ⟨r, hr⟩ * freeX s i l - freeX s i l * freeH j ⟨r, hr⟩) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, j, i, ⟨r, hr⟩, l, rfl, rfl⟩))
  rw [imagMode, dif_neg hr]
  simp only [map_sub, map_mul, map_smul] at hrel
  refine hrel.trans (congrArg _ (LinearMap.ext fun v => ?_))
  show cHalfPow C q _ • x C q s i (r + l) • v = x C q s i (l + r) • v
  rw [cHalfPow_smul hc, add_comm]

/-- The commutator of `x^+_{i,r}` and `x^-_{i,l}` on the module. -/
theorem lsmul_x_commutator (hc : ∀ v : V, cHalf C q 1 • v = v) (i : I) (r l : ℤ) :
    Algebra.lsmul ℂ ℂ V (x C q 1 i r) * Algebra.lsmul ℂ ℂ V (x C q (-1) i l) -
        Algebra.lsmul ℂ ℂ V (x C q (-1) i l) * Algebra.lsmul ℂ ℂ V (x C q 1 i r) =
      ((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹)⁻¹ •
        ((if 0 ≤ r + l then phiMode C q V 1 i (r + l).toNat else 0) -
          if r + l ≤ 0 then phiMode C q V (-1) i (-(r + l)).toNat else 0) := by
  have hrel := congrArg (Algebra.lsmul ℂ ℂ V) (mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) i l - freeX (-1) i l * freeX 1 i r) (v := _)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, r, l, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, Units.val_inv_eq_inv_val] at hrel
  refine hrel.trans (congrArg _ ?_)
  have hpow : ∀ n (a : QuantumAffine C q),
      Algebra.lsmul ℂ ℂ V (cHalfPow C q n) * Algebra.lsmul ℂ ℂ V a = Algebra.lsmul ℂ ℂ V a :=
    fun n a => LinearMap.ext fun v => cHalfPow_smul hc n (a • v)
  show Algebra.lsmul ℂ ℂ V (cHalfPow C q _) * Algebra.lsmul ℂ ℂ V (phi C q 1 i (r + l)) -
    Algebra.lsmul ℂ ℂ V (cHalfPow C q _) * Algebra.lsmul ℂ ℂ V (phi C q (-1) i (r + l)) = _
  rw [hpow, hpow, lsmul_phi, lsmul_phi]
  simp only [Units.val_one, one_mul, Units.val_neg, neg_one_mul, Left.nonneg_neg_iff]

/-- The exchange of the Cartan series with a current. -/
theorem exchangeRelations_x (hc : ∀ v : V, cHalf C q 1 • v = v) (s : ℤˣ) (i : I) :
    ExchangeRelations
      (Sum.elim (fun p : I × ℕ => phiMode C q V 1 p.1 p.2)
        fun p => phiMode C q V (-1) p.1 p.2)
      (fun j => ((q ^ ((s : ℤ) * ((C.d j : ℤ) * C.cartan j i)) : ℂˣ) : ℂ))
      fun n => Algebra.lsmul ℂ ℂ V (x C q s i n) := by
  have key : ∀ (u : ℤˣ) (j : I) (m : ℕ) (n : ℤ),
      let t : ℂˣ := qPow C q j ^ ((u : ℤ) * ((s : ℤ) * C.cartan j i))
      let X : ℤ → End ℂ V := fun n => Algebra.lsmul ℂ ℂ V (x C q s i ((u : ℤ) * n))
      (∀ n, phiMode C q V u j 0 * X n = (t : ℂ) • (X n * phiMode C q V u j 0)) ∧
      phiMode C q V u j (m + 1) * X n - (t : ℂ) • (phiMode C q V u j m * X (n + 1)) =
        (t : ℂ) • (X n * phiMode C q V u j (m + 1)) - X (n + 1) * phiMode C q V u j m := by
    intro u j m n t X
    set v := qPow C q j
    have hz : ∀ n, phiMode C q V u j 0 * X n = (t : ℂ) • (X n * phiMode C q V u j 0) := by
      intro n
      simp only [phiMode, X, Nat.cast_zero, mul_zero, phi_zero, ← map_mul, ← map_smul]
      congr 1
      have hpow : k C q u j = (((kUnit C q j) ^ (u : ℤ) : (QuantumAffine C q)ˣ) :
          QuantumAffine C q) := by
        rcases Int.units_eq_one_or u with rfl | rfl
        · rw [Units.val_one, zpow_one]; rfl
        · rw [Units.val_neg, Units.val_one, zpow_neg_one]; rfl
      rw [hpow, units_zpow_mul (u := kUnit C q j) (c := v ^ ((s : ℤ) * C.cartan j i))
        (show ((kUnit C q j : (QuantumAffine C q)ˣ) : QuantumAffine C q) * x C q s i _ = _ from
          k_mul_x s j i _) (u : ℤ)]
      simp only [t, v, ← zpow_mul, mul_comm (u : ℤ)]
    refine ⟨hz, ?_⟩
    refine RankOne.cartan_exchange (φ := phiMode C q V u j) (x := X)
      (φ' := phiMode C q V (-u) j 0) (t := t)
      (a := fun r => (((u : ℤ) : ℂ) * ((v : ℂ) - (v : ℂ)⁻¹) * r) • imagMode C q V j ((u : ℤ) * r))
      (by simpa using phiMode_zero_mul (V := V) (-u) j)
      (phiMode_zero_mul u j) (fun r => ((commute_imagMode_phiMode hc j j _ _ _).symm).smul_right _)
      hz (fun m => (natCast_smul_phiMode hc u j (m + 1)).trans (Finset.sum_congr rfl fun r _ => by
        rw [smul_mul_assoc, Nat.add_sub_cancel])) (fun r n => ?_) m n
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub,
      imagMode_lsmul_x hc s i j _ _ (mul_ne_zero u.ne_zero (by omega)), smul_smul]
    simp only [X]
    congr 1
    · have hu : ((u : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr u.ne_zero
      have hr : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.succ_ne_zero
      have h1 := sub_inv_mul_qInt_eq v (C.cartan j i) ((u : ℤ) * (r + 1 : ℕ))
      rw [Int.cast_mul, Int.cast_natCast]
      have hs : ((s : ℤ) : ℂ) * (((v ^ C.cartan j i : ℂˣ) : ℂ) ^ ((u : ℤ) * (r + 1 : ℕ)) -
          ((v ^ C.cartan j i : ℂˣ) : ℂ)⁻¹ ^ ((u : ℤ) * (r + 1 : ℕ))) =
          (t : ℂ) ^ (r + 1) - (t : ℂ)⁻¹ ^ (r + 1) := by
        simp only [t, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul,
          ← zpow_neg]
        rcases Int.units_eq_one_or s with rfl | rfl
        · simp only [Units.val_one, Int.cast_one, one_mul]
          congr 2 <;> ring
        · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
            neg_sub]
          congr 2 <;> ring
      rw [← hs, ← h1]
      field_simp
      rfl
    · rw [mul_add, Nat.cast_add_one]
  have hT : ∀ j, (qPow C q j ^ ((s : ℤ) * C.cartan j i) : ℂˣ) =
      q ^ ((s : ℤ) * ((C.d j : ℤ) * C.cartan j i)) := fun j => by
    rw [qPow, ← zpow_natCast, ← zpow_mul]; congr 1; ring
  refine ⟨fun j n => ?_, fun j m n => ?_, fun j m n => ?_⟩
  · have := (key 1 j 0 0).1 n
    simpa only [Units.val_one, one_mul, hT, Sum.elim_inl] using this
  · have := (key 1 j m n).2
    simpa only [Units.val_one, one_mul, hT, Sum.elim_inl] using this
  · have h := (key (-1) j m (-(n + 1))).2
    simp only [Units.val_neg, Units.val_one, neg_one_mul, neg_neg, zpow_neg, hT,
      show -(-(n + 1) + 1) = n by ring] at h
    set t : ℂˣ := q ^ ((s : ℤ) * ((C.d j : ℤ) * C.cartan j i))
    have h' := congrArg ((t : ℂ) • ·) h
    simp only [smul_sub, smul_smul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ t.ne_zero,
      one_smul] at h'
    simp only [Sum.elim_inr]
    linear_combination (norm := module) -h'

variable (C q V) in
/-- A module over the quantum affine algebra on which `c^{1/2}` is the identity, as an action. -/
noncomputable def loopAction (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) : LoopAction C.cartan C.d q V where
  xPlus i n := Algebra.lsmul ℂ ℂ V (x C q 1 i n)
  xMinus i n := Algebra.lsmul ℂ ℂ V (x C q (-1) i n)
  cartan := Sum.elim (fun p => phiMode C q V 1 p.1 p.2) fun p => phiMode C q V (-1) p.1 p.2
  cartan_comm a b := by
    rcases a with a | a <;> rcases b with b | b <;> exact commute_phiMode hc _ _ _ _ _ _
  cartan_zero_mul j := phiMode_zero_mul 1 j
  lowering_exchange i := by simpa using exchangeRelations_x (V := V) hc (-1) i
  raising_exchange i := by simpa using exchangeRelations_x (V := V) hc 1 i
  commutator_ne i j n m hij := by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, x_mul_x_of_ne hij]
  commutator i := Or.inr fun n m => by
    rw [show (q : ℂ) ^ C.d i = (qPow C q i : ℂ) from (Units.val_pow_eq_pow_val q _).symm,
      lsmul_x_commutator hc, smul_smul, mul_inv_cancel₀ (hq i), one_smul]
    rfl

/-- The action of a module has the full commutator. -/
theorem isFull_loopAction (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) : (loopAction C q V hc hq).IsFull := by
  intro i n m
  simp only [loopAction]
  rw [show (q : ℂ) ^ C.d i = (qPow C q i : ℂ) from (Units.val_pow_eq_pow_val q _).symm,
    lsmul_x_commutator hc, smul_smul, mul_inv_cancel₀ (hq i), one_smul]
  rfl

/-- The exchange relation of the modes of one current on the module. -/
theorem lsmul_x_exchange (s : ℤˣ) (i : I) (a l : ℤ) :
    let X : ℤ → End ℂ V := fun n => Algebra.lsmul ℂ ℂ V (x C q s i n)
    X (a + 1) * X l - (qPow C q i : ℂ) ^ ((s : ℤ) * 2) • (X l * X (a + 1)) =
      (qPow C q i : ℂ) ^ ((s : ℤ) * 2) • (X a * X (l + 1)) - X (l + 1) * X a := by
  intro X
  have hrel := congrArg (Algebra.lsmul ℂ ℂ V) (mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (a + 1) * freeX s i l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i i) : ℂˣ) : ℂ) • (freeX s i l * freeX s i (a + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, i, a, l, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, Units.val_zpow_eq_zpow_val, C.cartan_diag] at hrel
  exact hrel

/-- At each node a module carries the relations of the quantum loop algebra of `sl₂`. -/
theorem slTwoRelations_node (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (i : I) :
    RankOne.SlTwoRelations (qPow C q i : ℂ) (fun n => Algebra.lsmul ℂ ℂ V (x C q 1 i n))
      (fun n => Algebra.lsmul ℂ ℂ V (x C q (-1) i n)) (imagMode C q V i) (phiMode C q V 1 i)
      (phiMode C q V (-1) i) := by
  have hz : ∀ (s : ℤˣ) l, phiMode C q V 1 i 0 * Algebra.lsmul ℂ ℂ V (x C q s i l) =
      (qPow C q i : ℂ) ^ ((s : ℤ) * 2) • (Algebra.lsmul ℂ ℂ V (x C q s i l) *
        phiMode C q V 1 i 0) := fun s l => by
    simp only [phiMode, Nat.cast_zero, mul_zero, phi_zero, ← map_mul, k_mul_x, map_smul,
      C.cartan_diag, Units.val_zpow_eq_zpow_val]
  have hh : ∀ (s : ℤˣ) (r l : ℤ), r ≠ 0 →
      imagMode C q V i r * Algebra.lsmul ℂ ℂ V (x C q s i l) -
          Algebra.lsmul ℂ ℂ V (x C q s i l) * imagMode C q V i r =
        ((((s : ℤ) : ℂ)) * ((((qPow C q i : ℂ) ^ 2) ^ r - (((qPow C q i : ℂ) ^ 2)⁻¹) ^ r) /
          (((qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹) * r))) •
            Algebra.lsmul ℂ ℂ V (x C q s i (l + r)) := fun s r l hr => by
    rw [imagMode_lsmul_x hc s i i r l hr]
    congr 1
    have h := sub_inv_mul_qInt_eq (qPow C q i) (C.cartan i i) r
    rw [C.cartan_diag, Units.val_zpow_eq_zpow_val, zpow_ofNat] at h
    rw [C.cartan_diag, ← h, mul_assoc, inv_mul_eq_div, mul_div_mul_left _ _ (hq i)]
  refine
    { plus_comm := fun _ _ => commute_phiMode hc _ _ _ _ _ _
      minus_comm := fun _ _ => commute_phiMode hc _ _ _ _ _ _
      plus_minus_comm := fun _ _ => commute_phiMode hc _ _ _ _ _ _
      imag_comm := fun _ _ => commute_imagMode hc _ _ _ _
      imag_plus_comm := fun _ _ => commute_imagMode_phiMode hc _ _ _ _ _
      imag_minus_comm := fun _ _ => commute_imagMode_phiMode hc _ _ _ _ _
      minus_zero_mul_plus_zero := by simpa using phiMode_zero_mul (V := V) (-1) i
      plus_zero_lowering := fun l => by simpa [zpow_neg] using! hz (-1) l
      plus_zero_raising := fun l => by simpa using! hz 1 l
      natCast_smul_plus := fun m => by simpa using natCast_smul_phiMode (V := V) hc 1 i m
      natCast_smul_minus := fun m => by simpa using natCast_smul_phiMode (V := V) hc (-1) i m
      imag_lowering := fun r l hr => by simpa using hh (-1) r l hr
      imag_raising := fun r l hr => by simpa using hh 1 r l hr
      lowering_exchange := fun a l => by
        simpa [zpow_neg] using! lsmul_x_exchange (V := V) (C := C) (q := q) (-1) i a l
      raising_exchange := fun a l => by
        simpa using! lsmul_x_exchange (V := V) (C := C) (q := q) 1 i a l
      commutator := fun a b => lsmul_x_commutator hc i a b }

/-- On a type 1 module the zero mode has integral powers of `q_i` as eigenvalues. -/
theorem exists_zpow_of_lSpace_ne_bot (h1 : IsTypeOne C q V)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {p : CartanIndex I → ℂ}
    (hp : (loopAction C q V h1.1 hq).lSpace p ≠ ⊥) (i : I) :
    ∃ z : ℤ, p (.inl (i, 0)) = (qPow C q i : ℂ) ^ z := by
  by_contra hne
  push Not at hne
  set A := loopAction C q V h1.1 hq
  refine hp (eq_bot_iff.mpr fun u hu => ?_)
  refine Submodule.disjoint_def.mp
    ((End.independent_maxGenEigenspace (A.cartan (.inl (i, 0)))) (p (.inl (i, 0)))) u
    ((Submodule.mem_iInf _).mp hu _) ?_
  refine (?_ : (⊤ : Submodule ℂ V) ≤ _) Submodule.mem_top
  rw [← h1.2]
  refine iSup_le fun y => le_trans (fun v hv => ?_)
    (le_iSup₂_of_le ((qPow C q i : ℂ) ^ y i) (fun he => hne (y i) he.symm) le_rfl)
  refine End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr ?_)
  simpa [A, loopAction, phiMode, phi_zero] using! hv i

end QuantumGroup.QuantumAffine
