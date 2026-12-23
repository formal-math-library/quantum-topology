import Canon.Lemmas.QuantumAffine.LoopExistence.Basic
import Canon.Lemmas.QuantumAffine.LoopExistence.Detection

/-!
# All shifts of the currents from the modes of degree at most one

In a finite-dimensional algebra the Cartan modes `±1` of a seed commute: the differences of their
actions on a current of degree `±1` commute with the opposite current and vanish by the adjoint
action of that pair.  So the currents have modes of every degree, shifted by the Cartan modes.

## Main statements

* `QuantumGroup.QuantumAffine.LoopSeed.exists_loopShifts`, `LoopShifts.swap`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]
  {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : ℤˣ → I → A}

/-- Inverting a unit inverts its scalar. -/
private theorem inv_k_mul {u : Aˣ} {y : A} {c : ℂˣ} (h : (u : A) * y = (c : ℂ) • (y * u)) :
    ((u⁻¹ : Aˣ) : A) * y = ((c⁻¹ : ℂˣ) : ℂ) • (y * ((u⁻¹ : Aˣ) : A)) :=
  inv_mul_smul h

/-- A bracket with an element that commutes with a unit keeps the weight. -/
private theorem mul_lie_eq {u : Aˣ} {a y : A} {c : ℂ} (ha : Commute (u : A) a)
    (hy : (u : A) * y = c • (y * u)) : (u : A) * ⁅a, y⁆ = c • (⁅a, y⁆ * u) := by
  rw [Ring.lie_def, mul_sub, ← mul_assoc, ha.eq, mul_assoc, hy, ← mul_assoc, hy, sub_mul,
    smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc y (u : A), ha.eq, mul_assoc, mul_assoc]

omit [Algebra ℂ A] in
/-- Commuting elements have commuting brackets. -/
private theorem lie_lie_comm {a b : A} (h : Commute a b) (y : A) : ⁅a, ⁅b, y⁆⁆ = ⁅b, ⁅a, y⁆⁆ := by
  rw [leibniz_lie a b y, h.lie_eq, zero_lie, zero_add]

namespace LoopSeed

variable (h : LoopSeed C q k x H)
include h

/-- The modes of opposite degrees form Chevalley triples. -/
theorem chevalleyTriples [Fintype I] [DecidableEq I] {r : ℤ} (hr : |r| ≤ 1) :
    ChevalleyTriples C (qPow C q) k (fun i => x 1 i r) (fun i => x (-1) i (-r)) where
  k_comm := h.k_comm
  e_mem i := mem_adWeight.2 fun j => by
    simpa [ChevalleyTriples.toWeight_single_apply] using h.k_x 1 j i r hr
  f_mem i := mem_adWeight.2 fun j => by
    simpa [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply] using
      h.k_x (-1) j i (-r) (by rwa [abs_neg])
  symm := qPow_zpow_cartan
  comm i j := by
    split_ifs with hij
    · subst hij
      rw [← Ring.lie_def, h.x_zero i r hr]
    · exact sub_eq_zero.2 (h.x_ne_zero i j hij r hr).eq

/-- The mirrored triples of modes of opposite degrees. -/
theorem chevalleyTriples_swap [Fintype I] [DecidableEq I] {r : ℤ} (hr : |r| ≤ 1) :
    ChevalleyTriples C (qPow C q) (fun i => (k i)⁻¹) (fun i => x (-1) i r)
      (fun i => x 1 i (-r)) where
  k_comm i j := ((h.k_comm i j).inv_left).inv_right
  e_mem i := mem_adWeight_inv
    (by simpa using (h.chevalleyTriples (r := -r) (by rwa [abs_neg])).f_mem i)
  f_mem i := mem_adWeight_inv
    (by simpa using (h.chevalleyTriples (r := -r) (by rwa [abs_neg])).e_mem i)
  symm := qPow_zpow_cartan
  comm i j := by
    have hc := (h.chevalleyTriples (r := -r) (by rwa [abs_neg])).comm j i
    simp only [neg_neg] at hc
    rw [← neg_sub, hc]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, if_pos rfl, ← smul_neg, neg_sub, inv_inv]
    · rw [if_neg hij, if_neg (Ne.symm hij), neg_zero]

variable [Fintype I] [FiniteDimensional ℂ A]
  (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hC hq

/-- A vector of the weight of a current that commutes with an opposite current is zero. -/
theorem eq_zero_of_commute {s : ℤˣ} {j : I} {r : ℤ} (hr : |r| ≤ 1) {y : A}
    (hy : ∀ i, (k i : A) * y =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (y * k i))
    (hcomm : Commute (x (-s) j r) y) : y = 0 := by
  classical
  have hμ : (C.toWeight (-Pi.single j 1) j : ℤ) < 0 := by
    simp [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply, C.cartan_diag]
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine (h.chevalleyTriples_swap hr).eq_zero_of_commute_raise hC hq (i := j)
      (μ := -Pi.single j 1) (mem_adWeight_inv (mem_adWeight.2 fun i => ?_)) hμ
      (by simpa using hcomm)
    simpa [ChevalleyTriples.toWeight_single_apply] using hy i
  · refine (h.chevalleyTriples hr).eq_zero_of_commute_raise hC hq (i := j)
      (μ := -Pi.single j 1) (mem_adWeight.2 fun i => ?_) hμ (by simpa using hcomm)
    simpa [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply] using hy i

/-- The actions of two Cartan modes on a current of the same degree are proportional. -/
theorem lie_H_x_unit (t s : ℤˣ) (a j : I) :
    qInt (qPow C q j) (C.cartan j j) • ⁅H t a, x s j (t : ℤ)⁆ =
      qInt (qPow C q a) (C.cartan a j) • ⁅H t j, x s j (t : ℤ)⁆ := by
  have ht : |((t : ℤ))| ≤ 1 := by rcases Int.units_eq_one_or t with rfl | rfl <;> simp
  rw [← sub_eq_zero]
  refine h.eq_zero_of_commute hC hq (s := s) (j := j) (r := -(t : ℤ)) (by rwa [abs_neg])
    (fun i => ?_) (commute_iff_lie_eq.2 ?_)
  · simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc,
      mul_lie_eq (h.k_H i t _) (h.k_x s i j _ ht), smul_comm (qInt _ _)]
  · have hop : ∀ b, ⁅x (-s) j (-(t : ℤ)), ⁅H t b, x s j (t : ℤ)⁆⁆ =
        (((s : ℤ) : ℂ) * qInt (qPow C q b) (C.cartan b j)) • ⁅x (-s) j 0, x s j (t : ℤ)⁆ := by
      intro b
      rw [leibniz_lie, ← lie_skew (x (-s) j (-(t : ℤ))) (H t b),
        h.H_x t (-s) b j (-(t : ℤ)) (by rwa [abs_neg]) (by simp), neg_add_cancel, Units.val_neg,
        Int.cast_neg, neg_mul, neg_smul, neg_neg, smul_lie, add_eq_left]
      have hk : ∀ r : ℤ, |r| ≤ 1 → Commute (H t b) ⁅x 1 j r, x (-1) j (-r)⁆ := fun r hr => by
        rw [h.x_zero j r hr]
        exact ((h.k_H j t b).symm.sub_right ((h.k_H j t b).symm.units_inv_right)).smul_right _
      rcases Int.units_eq_one_or s with rfl | rfl
      · rw [← lie_skew (x (-1 : ℤˣ) j (-(t : ℤ))) (x 1 j (t : ℤ)), lie_neg, (hk t ht).lie_eq,
          neg_zero]
      · simpa using (hk (-(t : ℤ)) (by rwa [abs_neg])).lie_eq
    rw [lie_sub, lie_smul, lie_smul, hop, hop, smul_smul, smul_smul, ← sub_smul,
      show qInt (qPow C q j) (C.cartan j j) *
          (((s : ℤ) : ℂ) * qInt (qPow C q a) (C.cartan a j)) -
        qInt (qPow C q a) (C.cartan a j) *
          (((s : ℤ) : ℂ) * qInt (qPow C q j) (C.cartan j j)) = 0 by ring, zero_smul]

/-- The Cartan modes `±1` commute. -/
theorem commute_H (u t : ℤˣ) (a b : I) : Commute (H u a) (H t b) := by
  have ht : |((t : ℤ))| ≤ 1 := by rcases Int.units_eq_one_or t with rfl | rfl <;> simp
  have hu : |((u : ℤ))| ≤ 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  set G := ⁅x 1 b 0, x (-1) b (t : ℤ)⁆ with hG
  have hH : H t b = ((k b ^ (-(t : ℤ)) : Aˣ) : A) * G := by
    rw [hG, h.x_unit_right, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]
  have hkk : ∀ i : I, Commute (H u a) ((k i ^ (-(t : ℤ)) : Aˣ) : A) := fun i =>
    (h.k_H i u a).symm.units_zpow_right _
  suffices hz : ⁅H u a, G⁆ = 0 by
    rw [hH]; exact (hkk b).mul_right (commute_iff_lie_eq.2 hz)
  rw [hG, leibniz_lie, h.H_x u 1 a b 0 (by simp) (by simpa using hu), zero_add, smul_lie]
  rcases eq_or_ne u t with rfl | hut
  · have hc : qInt (qPow C q b) (C.cartan b b) ≠ 0 :=
      _root_.QuantumAffine.qInt_ne_zero (hq b) (by rw [C.cartan_diag]; norm_num)
    have hA := congrArg (fun z => ⁅x 1 b 0, z⁆) (h.lie_H_x_unit hC hq u (-1) a b)
    have h0 : ⁅H u b, ⁅x 1 b 0, x (-1) b (u : ℤ)⁆⁆ = 0 := by
      rw [h.x_unit_right]
      exact (((h.k_H b u b).symm.units_zpow_right _).mul_right (Commute.refl _)).lie_eq
    rw [leibniz_lie, h.H_x u 1 b b 0 (by simp) (by simpa using hu), zero_add, smul_lie] at h0
    simp only [lie_smul] at hA
    refine smul_right_injective A hc ?_
    simp only [smul_add, hA, smul_zero]
    linear_combination (norm := module) qInt (qPow C q a) (C.cartan a b) • h0
  · obtain rfl : u = -t := Int.units_ne_iff_eq_neg.1 hut
    rw [h.H_x (-t) (-1) a b t ht (by simp), Units.val_neg, add_neg_cancel, lie_smul,
      h.x_zero b 0 (by simp) |>.trans (by rfl) |> fun e => (by simpa using e : ⁅x 1 b 0,
        x (-1) b 0⁆ = _)]
    have := h.x_zero b (-(t : ℤ)) (by rwa [abs_neg])
    rw [neg_neg] at this
    rw [this, ← add_smul, Units.val_neg, Units.val_one]
    simp

/-- **All shifts of the currents.** -/
theorem exists_loopShifts : ∃ x' : ℤˣ → I → ℤ → A,
    LoopShifts C q k x' H ∧ ∀ s i r, |r| ≤ 1 → x' s i r = x s i r := by
  have hc : ∀ (s : ℤˣ) (j : I), (((s : ℤ) : ℂ) * qInt (qPow C q j) (C.cartan j j)) ≠ 0 :=
    fun s j => mul_ne_zero (Int.cast_ne_zero.2 s.ne_zero)
      (_root_.QuantumAffine.qInt_ne_zero (hq j) (by rw [C.cartan_diag]; norm_num))
  let D : ℤˣ → ℤˣ → I → A → A := fun t s j y =>
    (((s : ℤ) : ℂ) * qInt (qPow C q j) (C.cartan j j))⁻¹ • ⁅H t j, y⁆
  let y : ℤˣ → ℤˣ → I → ℕ → A := fun t s j n => (D t s j)^[n] (x s j 0)
  have hHH := h.commute_H hC hq
  have hy1 : ∀ t s j, y t s j 1 = x s j (t : ℤ) := fun t s j => by
    have ht : |((t : ℤ))| ≤ 1 := by rcases Int.units_eq_one_or t with rfl | rfl <;> simp
    simp only [y, D, Function.iterate_one]
    rw [h.H_x t s j j 0 (by simp) (by simpa using ht), zero_add, smul_smul,
      inv_mul_cancel₀ (hc s j), one_smul]
  have hsucc : ∀ t s j n, y t s j (n + 1) = D t s j (y t s j n) := fun t s j n =>
    Function.iterate_succ_apply' _ _ _
  have hup : ∀ t s a j n, ⁅H t a, y t s j n⁆ =
      (((s : ℤ) : ℂ) * qInt (qPow C q a) (C.cartan a j)) • y t s j (n + 1) := by
    intro t s a j n
    have ht : |((t : ℤ))| ≤ 1 := by rcases Int.units_eq_one_or t with rfl | rfl <;> simp
    induction n with
    | zero => rw [hy1, show y t s j 0 = x s j 0 from rfl,
        h.H_x t s a j 0 (by simp) (by simpa using ht), zero_add]
    | succ n ih =>
      rw [hsucc t s j (n + 1), hsucc t s j n]
      simp only [D, lie_smul]
      rw [lie_lie_comm (hHH t t a j), ih, lie_smul, hsucc, smul_comm]
      simp only [D, lie_smul]
  have hdown : ∀ t s a j n, ⁅H (-t) a, y t s j (n + 1)⁆ =
      (((s : ℤ) : ℂ) * qInt (qPow C q a) (C.cartan a j)) • y t s j n := by
    intro t s a j n
    have ht : |((t : ℤ))| ≤ 1 := by rcases Int.units_eq_one_or t with rfl | rfl <;> simp
    induction n with
    | zero => rw [hy1, h.H_x (-t) s a j t ht (by simp), Units.val_neg, add_neg_cancel]; rfl
    | succ n ih =>
      rw [hsucc t s j (n + 1)]
      simp only [D, lie_smul]
      rw [lie_lie_comm (hHH (-t) t a j), ih, lie_smul, hsucc, smul_comm]
  have hk : ∀ t s i j n, (k i : A) * y t s j n =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (y t s j n * k i) := by
    intro t s i j n
    induction n with
    | zero => exact h.k_x s i j 0 (by simp)
    | succ n ih =>
      rw [hsucc]
      simp only [D, mul_smul_comm, smul_mul_assoc, mul_lie_eq (h.k_H i t j) ih, smul_comm _⁻¹]
  let x' : ℤˣ → I → ℤ → A := fun s j r =>
    if 0 ≤ r then y 1 s j r.toNat else y (-1) s j (-r).toNat
  have hx' : ∀ (t s : ℤˣ) (j : I) (n : ℕ), x' s j ((t : ℤ) * n) = y t s j n := by
    intro t s j n
    rcases Int.units_eq_one_or t with rfl | rfl
    · simp [x']
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [x', y]
      · simp [x', hn.ne']
  have hagree : ∀ s i r, |r| ≤ 1 → x' s i r = x s i r := by
    intro s i r hr
    obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = -1 := by rw [abs_le] at hr; omega
    · simp [x', y]
    · simpa [hy1] using hx' 1 s i 1
    · simpa [hy1] using hx' (-1) s i 1
  have hsplit : ∀ r : ℤ, ∃ (u : ℤˣ) (n : ℕ), r = (u : ℤ) * n := fun r =>
    (le_total 0 r).elim (fun hr => ⟨1, r.toNat, by simp [hr]⟩)
      (fun hr => ⟨-1, (-r).toNat, by simp [hr]⟩)
  refine ⟨x', ?_, hagree⟩
  refine
    { k_comm := h.k_comm
      k_x := fun s i j r hr => by rw [hagree s j r hr]; exact h.k_x s i j r hr
      k_H := h.k_H
      H_x := fun t s a j r hr hr' => by
        rw [hagree s j r hr, hagree s j _ hr']; exact h.H_x t s a j r hr hr'
      x_zero := fun i r hr => by
        rw [hagree 1 i r hr, hagree (-1) i (-r) (by rwa [abs_neg])]; exact h.x_zero i r hr
      x_unit_left := fun i t => by
        rw [hagree 1 i t (by rcases Int.units_eq_one_or t with rfl | rfl <;> simp),
          hagree (-1) i 0 (by simp)]
        exact h.x_unit_left i t
      x_unit_right := fun i t => by
        rw [hagree (-1) i t (by rcases Int.units_eq_one_or t with rfl | rfl <;> simp),
          hagree 1 i 0 (by simp)]
        exact h.x_unit_right i t
      x_ne_zero := fun i j hij r hr => by
        rw [hagree 1 i r hr, hagree (-1) j (-r) (by rwa [abs_neg])]
        exact h.x_ne_zero i j hij r hr
      serre := fun s i j hij => by
        rw [hagree s i 0 (by simp), hagree s j 0 (by simp)]; exact h.serre s i j hij
      k_x_all := fun s i j r => ?_
      H_comm := hHH
      H_x_all := fun t s a j r => ?_ }
  · obtain ⟨u, n, rfl⟩ := hsplit r
    rw [hx', hk]
  · obtain ⟨u, n, rfl⟩ := hsplit r
    rcases eq_or_ne t u with rfl | htu
    · rw [hx', hup, ← hx' t s j (n + 1)]
      push_cast
      ring_nf
    · obtain rfl : t = -u := Int.units_ne_iff_eq_neg.1 htu
      rcases n with - | n
      · rw [hx', show y u s j 0 = y (-u) s j 0 from rfl, hup, ← hx' (-u) s j 1]
        simp
      · rw [hx', hdown, ← hx' u s j n]
        push_cast
        ring_nf

end LoopSeed

/-- **The mirrored shifts**, exchanging the two currents and the degrees. -/
theorem LoopShifts.swap (h : LoopShifts C q k x H) :
    LoopShifts C q (fun i => (k i)⁻¹) (fun s i r => x (-s) i (-r)) (fun t a => -H (-t) a) := by
  have hk : ∀ (s : ℤˣ) (i j : I) (r : ℤ), (((k i)⁻¹ : Aˣ) : A) * x (-s) j r =
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (x (-s) j r * ((k i)⁻¹ : Aˣ)) := by
    intro s i j r
    rw [inv_k_mul (h.k_x_all (-s) i j r), Units.val_neg, neg_mul, zpow_neg, inv_inv]
  have hH : ∀ (t s : ℤˣ) (a j : I) (r : ℤ), ⁅-H (-t) a, x (-s) j (-r)⁆ =
      (((s : ℤ) : ℂ) * qInt (qPow C q a) (C.cartan a j)) • x (-s) j (-(r + (t : ℤ))) := by
    intro t s a j r
    rw [neg_lie, h.H_x_all, Units.val_neg, Units.val_neg, Int.cast_neg, neg_mul, neg_smul,
      neg_neg, neg_add]
  refine
    { k_comm := fun i j => ((h.k_comm i j).inv_left).inv_right
      k_x := fun s i j r _ => hk s i j _
      k_H := fun i t a => ((h.k_H i (-t) a).neg_right).units_inv_left
      H_x := fun t s a j r _ _ => hH t s a j r
      x_zero := fun i r hr => ?_
      x_unit_left := fun i t => ?_
      x_unit_right := fun i t => ?_
      x_ne_zero := fun i j hij r hr => ?_
      serre := fun s i j hij => by simpa using h.serre (-s) i j hij
      k_x_all := fun s i j r => hk s i j _
      H_comm := fun s t a b => ((h.H_comm (-s) (-t) a b).neg_left).neg_right
      H_x_all := hH }
  · simp only [neg_neg]
    rw [← lie_skew, h.x_zero i r hr, inv_inv, ← smul_neg, neg_sub]
  · simp only [neg_neg, neg_zero]
    rw [← lie_skew, ← Units.val_neg, h.x_unit_right, Units.val_neg, zpow_neg, inv_zpow, mul_neg]
  · simp only [neg_neg, neg_zero]
    rw [← lie_skew, ← Units.val_neg, h.x_unit_left, Units.val_neg, zpow_neg, inv_zpow, mul_neg]
  · simp only [neg_neg]
    exact (h.x_ne_zero j i hij.symm r hr).symm

end QuantumGroup.QuantumAffine
