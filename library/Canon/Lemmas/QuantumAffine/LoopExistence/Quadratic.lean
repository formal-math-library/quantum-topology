import Canon.Lemmas.QuantumAffine.LoopExistence.Extend

/-!
# The quadratic relations of a shifted family

With all shifts of the currents by the Cartan modes `±1`, currents at two nodes commute, the
commutators of two currents of total degree `-1`, `0`, `1` are constant, so the modes of opposite
degrees form Chevalley triples in every degree.  These detect that the quadratic relations hold,
and their brackets with a current give the exchange of a commutator with a current.

## Main statements

* `QuantumGroup.QuantumAffine.LoopShifts.commute_x_ne`, `exchangeDefect_eq_zero`,
  `exchange_lie`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : ℤˣ → I → A}

omit [Algebra ℂ A] in
/-- The bracket is a derivation. -/
theorem lie_mul_eq (a y z : A) : ⁅a, y * z⁆ = ⁅a, y⁆ * z + y * ⁅a, z⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

/-- The failure of the quadratic relation of two currents. -/
def exchangeDefect (v : ℂ) (y z : ℤ → A) (r l : ℤ) : A :=
  y (r + 1) * z l - v • (z l * y (r + 1)) - (v • (y r * z (l + 1)) - z (l + 1) * y r)

/-- The roles of the two currents can be exchanged. -/
theorem exchangeDefect_comm (v : ℂ) (y z : ℤ → A) (r l : ℤ) :
    exchangeDefect v y z r l = exchangeDefect v z y l r := by
  simp only [exchangeDefect]
  abel

/-- The bracket with the failure of a quadratic relation. -/
theorem lie_exchangeDefect (b : A) (v : ℂ) (y z : ℤ → A) (r l : ℤ) :
    ⁅b, exchangeDefect v y z r l⁆ =
      (⁅b, y (r + 1)⁆ * z l - v • (z l * ⁅b, y (r + 1)⁆) -
          (v • (⁅b, y r⁆ * z (l + 1)) - z (l + 1) * ⁅b, y r⁆)) +
        (y (r + 1) * ⁅b, z l⁆ - v • (⁅b, z l⁆ * y (r + 1)) -
          (v • (y r * ⁅b, z (l + 1)⁆) - ⁅b, z (l + 1)⁆ * y r)) := by
  simp only [exchangeDefect, lie_sub, lie_smul, lie_mul_eq, smul_add]
  abel

/-- The parameters of a quadratic relation do not depend on the order of the nodes. -/
theorem qPow_zpow_mul_cartan (s : ℤˣ) (i j : I) :
    qPow C q i ^ ((s : ℤ) * C.cartan i j) = qPow C q j ^ ((s : ℤ) * C.cartan j i) := by
  rw [mul_comm, zpow_mul, qPow_zpow_cartan, ← zpow_mul, mul_comm]

namespace LoopShifts

variable (h : LoopShifts C q k x H)
include h

/-- The bracket of a Cartan mode with the commutator of two currents. -/
theorem lie_H_lie_x (t : ℤˣ) (a i j : I) (r l : ℤ) :
    ⁅H t a, ⁅x 1 i r, x (-1) j l⁆⁆ =
      qInt (qPow C q a) (C.cartan a i) • ⁅x 1 i (r + (t : ℤ)), x (-1) j l⁆ -
        qInt (qPow C q a) (C.cartan a j) • ⁅x 1 i r, x (-1) j (l + (t : ℤ))⁆ := by
  rw [leibniz_lie, h.H_x_all, h.H_x_all, smul_lie, lie_smul]
  simp [sub_eq_add_neg]

/-- The Cartan modes commute with the commutator of degree zero. -/
theorem commute_H_sub (t : ℤˣ) (a i : I) (c : ℂ) :
    Commute (H t a) (c • ((k i : A) - ((k i)⁻¹ : Aˣ))) := by
  have h1 := (h.k_H i t a).symm
  exact (h1.sub_right h1.units_inv_right).smul_right c

section Constants

variable (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hq

/-- The commutators of the total degrees `0` and `1`. -/
theorem lie_x_opposite (i : I) (r : ℤ) :
    ⁅x 1 i r, x (-1) i (-r)⁆ =
        ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)) ∧
      ⁅x 1 i (r + 1), x (-1) i (-r)⁆ = (k i : A) * H 1 i := by
  set K := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ))
  have hc : qInt (qPow C q i) (C.cartan i i) ≠ 0 :=
    _root_.QuantumAffine.qInt_ne_zero (hq i) (by rw [C.cartan_diag]; norm_num)
  have step : ∀ (t : ℤˣ) (a b : ℤ), Commute (H t i) ⁅x 1 i a, x (-1) i b⁆ →
      ⁅x 1 i (a + (t : ℤ)), x (-1) i b⁆ = ⁅x 1 i a, x (-1) i (b + (t : ℤ))⁆ := by
    intro t a b hcomm
    have e := h.lie_H_lie_x t i i i a b
    rw [hcomm.lie_eq, ← smul_sub] at e
    exact sub_eq_zero.1 ((smul_eq_zero_iff_right hc).1 e.symm)
  have hK : ∀ t, Commute (H t i) K := fun t => h.commute_H_sub t i i _
  have hK' : ∀ t, Commute (H t i) ((k i : A) * H 1 i) := fun t =>
    ((h.k_H i t i).symm).mul_right (h.H_comm t 1 i i)
  induction r using Int.induction_on with
  | zero =>
    refine ⟨h.x_zero i 0 (by simp), ?_⟩
    simpa using h.x_unit_left i 1
  | succ r ih =>
    have e0 : ⁅x 1 i ((r : ℤ) + 1), x (-1) i (-((r : ℤ) + 1))⁆ = K := by
      have e := step (-1) (r + 1) (-r) (ih.2 ▸ hK' (-1))
      simp only [Units.val_neg, Units.val_one, add_neg_cancel_right] at e
      rw [neg_add, ← e, ih.1]
    refine ⟨e0, ?_⟩
    have e := step 1 ((r : ℤ) + 1) (-((r : ℤ) + 1)) (e0 ▸ hK 1)
    rw [show -((r : ℤ) + 1) + ((1 : ℤˣ) : ℤ) = -(r : ℤ) by simp, Units.val_one] at e
    rw [e, ih.2]
  | pred r ih =>
    have e1 : ⁅x 1 i (-(r : ℤ)), x (-1) i (-(-(r : ℤ)) + 1)⁆ = (k i : A) * H 1 i := by
      have e := step 1 (-r) (-(-r)) (ih.1 ▸ hK 1)
      rw [Units.val_one] at e
      rw [← e, ih.2]
    refine ⟨?_, ?_⟩
    · have e := step (-1) (-(r : ℤ)) (-(-(r : ℤ)) + 1) (e1 ▸ hK' (-1))
      simp only [Units.val_neg, Units.val_one, add_neg_cancel_right] at e
      rw [show -(-(r : ℤ) - 1) = -(-(r : ℤ)) + 1 by ring,
        show -(r : ℤ) - 1 = -(r : ℤ) + -1 by ring, e, ih.1]
    · rwa [sub_add_cancel, show -(-(r : ℤ) - 1) = -(-(r : ℤ)) + 1 by ring]

/-- The commutators of total degree one. -/
theorem lie_x_one (i : I) (r : ℤ) :
    ⁅x 1 i r, x (-1) i (1 - r)⁆ = (k i : A) * H 1 i := by
  have := (h.lie_x_opposite hq i (r - 1)).2
  rwa [sub_add_cancel, neg_sub] at this

/-- The commutators of total degree zero and one, for either sign. -/
theorem lie_x_signed (s : ℤˣ) (i : I) (r : ℤ) :
    ⁅x (-s) i (-r), x s i r⁆ = -((((s : ℤ) : ℂ)) •
        (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ)))) ∧
      ⁅x (-s) i (-r), x s i (r + 1)⁆ = -((((s : ℤ) : ℂ)) • ((k i : A) * H 1 i)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_smul]
    rw [← lie_skew, ← lie_skew (x (-1 : ℤˣ) i (-r)), (h.lie_x_opposite hq i r).1,
      (h.lie_x_opposite hq i r).2]
    exact ⟨rfl, rfl⟩
  · simp only [neg_neg, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul,
      one_smul]
    have h0 := (h.lie_x_opposite hq i (-r)).1
    have h1 := h.lie_x_one hq i (-r)
    rw [neg_neg] at h0
    rw [sub_neg_eq_add, add_comm (1 : ℤ)] at h1
    exact ⟨h0, h1⟩

/-- The exchange of the first commutators with a current. -/
theorem exchange_first (s : ℤˣ) (i j : I) (l : ℤ) :
    (k i : A) * H 1 i * x s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x s j l * ((k i : A) * H 1 i)) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          ((((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ))) *
            x s j (l + 1)) -
        x s j (l + 1) *
          (((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • ((k i : A) - ((k i)⁻¹ : Aˣ))) := by
  set v := qPow C q i ^ ((s : ℤ) * C.cartan i j) with hv
  set w := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ with hw
  set c := ((s : ℤ) : ℂ) * qInt (qPow C q i) (C.cartan i j) with hc
  have hδ : (qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq i)
  have hcv : c = w * ((v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ)) := by
    rw [hw, eq_inv_mul_iff_mul_eq₀ hδ, hc, mul_left_comm, sub_inv_mul_qInt, hv, ← zpow_neg]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have hk0 : (k i : A) * x s j l = (v : ℂ) • (x s j l * k i) := h.k_x_all s i j l
  have hk1 : (k i : A) * x s j (l + 1) = (v : ℂ) • (x s j (l + 1) * k i) := h.k_x_all s i j _
  have hk2 := inv_mul_smul hk1
  have hH : H 1 i * x s j l = x s j l * H 1 i + c • x s j (l + 1) := by
    rw [← sub_eq_iff_eq_add', ← Ring.lie_def, h.H_x_all, Units.val_one]
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc, hH, mul_add, smul_smul]
  simp only [← mul_assoc, hk0, hk1, hk2, smul_mul_assoc, smul_smul, smul_sub]
  rw [hcv, Units.val_inv_eq_inv_val]
  match_scalars <;> field_simp <;> ring

end Constants

variable [Fintype I] (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hC hq

/-- Currents at two nodes commute. -/
theorem commute_x_ne {i j : I} (hij : i ≠ j) (r l : ℤ) : Commute (x 1 i r) (x (-1) j l) := by
  have step : ∀ (t : ℤˣ) (r l : ℤ), ⁅x 1 i r, x (-1) j l⁆ = 0 →
      ⁅x 1 i (r + (t : ℤ)), x (-1) j l⁆ = 0 ∧ ⁅x 1 i r, x (-1) j (l + (t : ℤ))⁆ = 0 := by
    intro t r l h0
    have hdet := qInt_det_ne_zero hC hq hij one_ne_zero
    simp only [one_mul] at hdet
    have ei := h.lie_H_lie_x t i i j r l
    have ej := h.lie_H_lie_x t j i j r l
    rw [h0, lie_zero] at ei ej
    rw [C.cartan_diag] at ei ej
    constructor
    · refine (smul_eq_zero_iff_right hdet).1 ?_
      linear_combination (norm := module) (-qInt (qPow C q j) 2) • ei +
        qInt (qPow C q i) (C.cartan i j) • ej
    · refine (smul_eq_zero_iff_right hdet).1 ?_
      linear_combination (norm := module) (-qInt (qPow C q j) (C.cartan j i)) • ei +
        qInt (qPow C q i) 2 • ej
  have hr : ∀ r : ℤ, ⁅x 1 i r, x (-1) j 0⁆ = 0 := fun r => by
    induction r using Int.induction_on with
    | zero =>
      have := h.x_ne_zero i j hij 0 (by simp)
      rw [neg_zero] at this
      exact this.lie_eq
    | succ r ih => simpa using (step 1 _ _ ih).1
    | pred r ih => simpa [sub_eq_add_neg] using (step (-1) _ _ ih).1
  refine commute_iff_lie_eq.2 ?_
  induction l using Int.induction_on with
  | zero => exact hr r
  | succ l ih => simpa using (step 1 _ _ ih).2
  | pred l ih => simpa [sub_eq_add_neg] using (step (-1) _ _ ih).2

/-- A current of the other sign at another node commutes with a current. -/
theorem lie_x_neg_ne {i j : I} (hij : i ≠ j) (s : ℤˣ) (r l : ℤ) :
    ⁅x (-s) i r, x s j l⁆ = 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact (h.commute_x_ne hC hq hij.symm l r).symm.lie_eq
  · rw [neg_neg]
    exact (h.commute_x_ne hC hq hij r l).lie_eq

variable [DecidableEq I]

/-- The modes of opposite degrees form Chevalley triples. -/
theorem chevalleyTriples_all (m : ℤ) :
    ChevalleyTriples C (qPow C q) k (fun i => x 1 i m) (fun i => x (-1) i (-m)) where
  k_comm := h.k_comm
  e_mem i := mem_adWeight.2 fun j => by
    simpa [ChevalleyTriples.toWeight_single_apply] using h.k_x_all 1 j i m
  f_mem i := mem_adWeight.2 fun j => by
    simpa [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply] using h.k_x_all (-1) j i (-m)
  symm := qPow_zpow_cartan
  comm i j := by
    split_ifs with hij
    · subst hij
      rw [← Ring.lie_def, (h.lie_x_opposite hq i m).1]
    · exact sub_eq_zero.2 (h.commute_x_ne hC hq hij m (-m)).eq

omit hC hq in
/-- The weight of a current. -/
theorem x_mem_adWeight (s : ℤˣ) (j : I) (r : ℤ) :
    x s j r ∈ adWeight C (qPow C q) k ((s : ℤ) • Pi.single j 1) := by
  rw [mem_adWeight]
  intro i
  rw [C.toWeight_smul, Pi.smul_apply, ChevalleyTriples.toWeight_single_apply, smul_eq_mul]
  exact h.k_x_all s i j r

variable [FiniteDimensional ℂ A]

/-- An element of positive pairing that commutes with a current of the other sign is zero. -/
theorem eq_zero_of_commute {s : ℤˣ} {i : I} {r : ℤ} {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C (qPow C q) k μ) (hpos : 0 < (s : ℤ) * C.toWeight μ i)
    (hcomm : Commute (x (-s) i r) y) : y = 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine (h.swap.chevalleyTriples_all hC hq (-r)).eq_zero_of_commute_raise hC hq (i := i)
      (μ := -μ) (mem_adWeight_inv (by rwa [neg_neg])) ?_ (by simpa using hcomm)
    rw [C.toWeight_neg, Pi.neg_apply]
    simpa using hpos
  · exact (h.chevalleyTriples_all hC hq r).eq_zero_of_commute_raise hC hq (i := i) hy
      (by simpa using hpos) (by simpa using hcomm)

omit hC hq [FiniteDimensional ℂ A] in
/-- The weight of the failure of a quadratic relation. -/
theorem exchangeDefect_mem (s : ℤˣ) (i j : I) (v : ℂ) (r l : ℤ) :
    exchangeDefect v (x s i) (x s j) r l ∈
      adWeight C (qPow C q) k ((s : ℤ) • (Pi.single i 1 + Pi.single j 1)) := by
  have hm : ∀ a b, x s i a * x s j b ∈
        adWeight C (qPow C q) k ((s : ℤ) • (Pi.single i 1 + Pi.single j 1)) ∧
      x s j b * x s i a ∈
        adWeight C (qPow C q) k ((s : ℤ) • (Pi.single i 1 + Pi.single j 1)) := fun a b => by
    have hi := h.x_mem_adWeight s i a
    have hj := h.x_mem_adWeight s j b
    exact ⟨by rw [smul_add]; exact mul_mem_adWeight hi hj,
      by rw [add_comm (Pi.single i 1), smul_add]; exact mul_mem_adWeight hj hi⟩
  exact sub_mem (sub_mem (hm _ _).1 (Submodule.smul_mem _ _ (hm _ _).2))
    (sub_mem (Submodule.smul_mem _ _ (hm _ _).1) (hm _ _).2)

/-- The quadratic relations detected by a triple. -/
theorem exchangeDefect_eq_zero_of_pos (s : ℤˣ) (i j : I) (r l : ℤ)
    (hij : (i ≠ j ∧ -1 ≤ C.cartan i j) ∨ (i = j ∧ r = l)) :
    exchangeDefect ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) (x s i) (x s j) r l =
      0 := by
  refine h.eq_zero_of_commute hC hq (s := s) (i := i) (r := -r) (h.exchangeDefect_mem s i j
    _ r l) ?_ (commute_iff_lie_eq.2 ?_)
  · rw [C.toWeight_smul, Pi.smul_apply, C.toWeight_add, Pi.add_apply,
      ChevalleyTriples.toWeight_single_apply, ChevalleyTriples.toWeight_single_apply,
      C.cartan_diag, smul_eq_mul, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_mul]
    rcases hij with ⟨-, hb⟩ | ⟨rfl, -⟩
    · omega
    · rw [C.cartan_diag]; norm_num
  have e1 := h.exchange_first hq s i j l
  set v := ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ)
  rw [lie_exchangeDefect, (h.lie_x_signed hq s i r).1, (h.lie_x_signed hq s i r).2]
  rcases hij with ⟨hne, -⟩ | ⟨rfl, rfl⟩
  · simp only [h.lie_x_neg_ne hC hq hne, mul_zero, zero_mul, smul_zero, sub_self, add_zero,
      neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg] at e1 ⊢
    linear_combination (norm := module) (-((s : ℤ) : ℂ)) • e1
  · rw [(h.lie_x_signed hq s i r).1, (h.lie_x_signed hq s i r).2]
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_neg] at e1 ⊢
    linear_combination (norm := module) (-(2 * ((s : ℤ) : ℂ))) • e1

/-- **The quadratic relations.** -/
theorem exchangeDefect_eq_zero (s : ℤˣ) (i j : I) (r l : ℤ) :
    exchangeDefect ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) (x s i) (x s j) r l =
      0 := by
  rcases eq_or_ne i j with rfl | hij
  · set v := ((qPow C q i ^ ((s : ℤ) * C.cartan i i) : ℂˣ) : ℂ)
    have hc : ((s : ℤ) : ℂ) * qInt (qPow C q i) (C.cartan i i) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
        (_root_.QuantumAffine.qInt_ne_zero (hq i) (by rw [C.cartan_diag]; norm_num))
    have step : ∀ r l, exchangeDefect v (x s i) (x s i) r l = 0 →
        exchangeDefect v (x s i) (x s i) (r + 1) l +
          exchangeDefect v (x s i) (x s i) r (l + 1) = 0 := fun r l e => by
      refine (smul_eq_zero_iff_right hc).1 ?_
      have e' := congrArg (⁅H 1 i, ·⁆) e
      simp only [lie_zero, lie_exchangeDefect, h.H_x_all, Units.val_one] at e'
      simp only [exchangeDefect, smul_mul_assoc, mul_smul_comm] at e' ⊢
      linear_combination (norm := module) e'
    have key : ∀ (n : ℕ) (l : ℤ), exchangeDefect v (x s i) (x s i) (l + n) l = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro l
        match n with
        | 0 =>
          rw [Nat.cast_zero, add_zero]
          exact h.exchangeDefect_eq_zero_of_pos hC hq s i i l l (.inr ⟨rfl, rfl⟩)
        | 1 =>
          have e := step l l (by simpa using ih 0 one_pos l)
          rw [exchangeDefect_comm v _ _ l (l + 1), ← two_smul ℂ, smul_eq_zero] at e
          exact e.resolve_left two_ne_zero
        | n + 2 =>
          have e := step _ _ (ih (n + 1) (by omega) l)
          have e0 := ih n (by omega) (l + 1)
          push_cast at e ⊢
          rw [show l + ((n : ℤ) + 1) = l + 1 + n by ring, e0, add_zero] at e
          rwa [show l + ((n : ℤ) + 2) = l + 1 + n + 1 by ring]
    rcases le_total l r with hle | hle
    · simpa [hle] using key (r - l).toNat l
    · rw [exchangeDefect_comm]
      simpa [hle] using key (l - r).toNat r
  by_cases hb : -1 ≤ C.cartan i j
  · exact h.exchangeDefect_eq_zero_of_pos hC hq s i j r l (.inl ⟨hij, hb⟩)
  rw [exchangeDefect_comm, qPow_zpow_mul_cartan s i j]
  refine h.exchangeDefect_eq_zero_of_pos hC hq s j i l r (.inl ⟨hij.symm, ?_⟩)
  have hlt := hC.cartan_mul_cartan_lt_four hij
  have hji := C.cartan_nonpos j i hij.symm
  by_contra hne
  nlinarith

/-- **The exchange of a commutator with a current**, the bracket of a quadratic relation. -/
theorem exchange_lie (s : ℤˣ) (i j : I) (t l : ℤ) :
    ⁅x (-s) i t, x s i (l + 1)⁆ * x s j l -
        ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (x s j l * ⁅x (-s) i t, x s i (l + 1)⁆) =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) •
          (⁅x (-s) i t, x s i l⁆ * x s j (l + 1)) -
        x s j (l + 1) * ⁅x (-s) i t, x s i l⁆ := by
  have e := congrArg (⁅x (-s) i t, ·⁆) (h.exchangeDefect_eq_zero hC hq s i j l l)
  simp only [lie_zero, lie_exchangeDefect] at e
  rcases eq_or_ne i j with rfl | hij
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • e
  · simp only [h.lie_x_neg_ne hC hq hij, mul_zero, zero_mul, smul_zero, sub_self, add_zero] at e
    exact sub_eq_zero.1 e

end LoopShifts

end QuantumGroup.QuantumAffine
