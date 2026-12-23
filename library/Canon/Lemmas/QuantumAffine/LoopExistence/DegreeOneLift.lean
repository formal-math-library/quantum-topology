import Canon.Lemmas.QuantumAffine.AlgebraRelations
import Canon.Lemmas.QuantumAffine.LoopExistence.Adjoint
import Canon.Lemmas.QuantumGroup.Presentation
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Lifting the relations of degree one

Let `σ` be an algebra map from the finite quantum group to `A` and `p` a map from `A` to `A₀`
that is injective on the adjoint orbit of a vector `Z`.  Preimages in the orbit of a degree one
system of `A₀` have all linear relations of that system.

## Main statements

* `QuantumAffine.chevalleyTriples_of_hom`, `QuantumAffine.exists_degreeOne_lift`.
-/

open Module QuantumGroup

namespace QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A A₀ : Type*} [Ring A] [Algebra ℂ A] [Ring A₀]
  [Algebra ℂ A₀] {σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] A} {k : I → Aˣ}
  (hk : ∀ i, σ (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) = k i)
include hk

/-- The images of the generators of the finite quantum group are Chevalley triples. -/
theorem chevalleyTriples_of_hom [Fintype I] [DecidableEq I] :
    ChevalleyTriples C (QuantumAffine.qPow C q) k (fun i => σ (Uq.E ℂ q _ i))
      (fun i => σ (Uq.F ℂ q _ i)) where
  k_comm i j := Units.ext <| by
    rw [Units.val_mul, Units.val_mul, ← hk, ← hk, ← map_mul, ← map_mul, Uq.K_mul_K, Uq.K_mul_K,
      add_comm]
  e_mem j := mem_adWeight.2 fun i => by
    rw [ChevalleyTriples.toWeight_single_apply, ← hk, ← map_mul, Uq.K_mul_E, map_smul, map_mul,
      QuantumAffine.qPow_zpow_cartan, QuantumAffine.qPow, ← zpow_natCast, ← zpow_mul,
      LatticeDatum.pairing_root, ← mul_comm (C.cartan j i), C.symm i j, mul_comm]
  f_mem j := mem_adWeight.2 fun i => by
    rw [C.toWeight_neg, Pi.neg_apply, ChevalleyTriples.toWeight_single_apply, ← hk, ← map_mul,
      Uq.K_mul_F, map_smul, map_mul, zpow_neg, zpow_neg, QuantumAffine.qPow_zpow_cartan,
      QuantumAffine.qPow, ← zpow_natCast, ← zpow_mul, LatticeDatum.pairing_root,
      ← mul_comm (C.cartan j i), C.symm i j, mul_comm]
  symm := QuantumAffine.qPow_zpow_cartan
  comm i j := by
    split_ifs with h
    · subst h
      rw [← map_mul, ← map_mul, ← map_sub, Uq.E_mul_F_sub, map_smul, map_sub, hk,
        map_K_neg_root hk]
      rfl
    · rw [← map_mul, ← map_mul, Uq.E_mul_F_comm h, sub_self]

variable [Fintype I] [DecidableEq I] {p : A →ₐ[ℂ] A₀} {Z : A}
  (hinj : ∀ u, p (adjointHom σ u Z) = 0 → adjointHom σ u Z = 0)
  {X H P : I → A₀}
include hinj

/-- **The lift of a degree one system.** -/
theorem exists_degreeOne_lift (hq : ∀ i, ¬ IsOfFinOrder (QuantumAffine.qPow C q i))
    (hX : ∀ i, ∃ y ∈ Submodule.span ℂ (Set.range fun w : List I =>
      w.foldr (fun i => adRaise (σ (Uq.E ℂ q _ i)) (k i)) Z), p y = X i)
    (hXk : ∀ i j, p (k i : A) * X j =
      ((QuantumAffine.qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (X j * p (k i : A)))
    (hH : ∀ i, ⁅p (σ (Uq.E ℂ q _ i)), X i⁆ = p (k i : A) * H i)
    (hHk : ∀ i j, Commute (p (k i : A)) (H j))
    (hE : ∀ i j, i ≠ j → ⁅p (σ (Uq.E ℂ q _ i)), X j⁆ = 0)
    (hHf : ∀ a j, ⁅H a, p (σ (Uq.F ℂ q _ j))⁆ =
      -(qInt (QuantumAffine.qPow C q a) (C.cartan a j) • X j))
    (hHe : ∀ a j, ⁅H a, p (σ (Uq.E ℂ q _ j))⁆ =
      qInt (QuantumAffine.qPow C q a) (C.cartan a j) • P j) :
    ∃ X' H' P' : I → A,
      (∀ i, X' i ∈ Submodule.span ℂ (Set.range fun w : List I =>
        w.foldr (fun i => adRaise (σ (Uq.E ℂ q _ i)) (k i)) Z)) ∧
      (∀ i, H' i ∈ Submodule.span ℂ (Set.range fun w : List I =>
        w.foldr (fun i => adRaise (σ (Uq.E ℂ q _ i)) (k i)) Z)) ∧
      (∀ i, p (X' i) = X i ∧ p (H' i) = H i ∧ p (P' i) = P i) ∧
      (∀ i j, (k i : A) * X' j =
        ((QuantumAffine.qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (X' j * k i)) ∧
      (∀ i j, Commute (k i : A) (H' j)) ∧
      (∀ i j, (k i : A) * P' j =
        ((QuantumAffine.qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • (P' j * k i)) ∧
      (∀ a j, ⁅H' a, σ (Uq.F ℂ q _ j)⁆ =
        -(qInt (QuantumAffine.qPow C q a) (C.cartan a j) • X' j)) ∧
      (∀ a j, ⁅H' a, σ (Uq.E ℂ q _ j)⁆ =
        qInt (QuantumAffine.qPow C q a) (C.cartan a j) • P' j) ∧
      (∀ i j, ⁅σ (Uq.E ℂ q _ i), X' j⁆ = if i = j then (k i : A) * H' i else 0) ∧
      ∀ i j, ⁅P' i, σ (Uq.F ℂ q _ j)⁆ = if i = j then (k i : A) * H' i else 0 := by
  set e := fun i => σ (Uq.E ℂ q (RootDatum.rootLattice C) i)
  set f := fun i => σ (Uq.F ℂ q (RootDatum.rootLattice C) i)
  set S := Submodule.span ℂ (Set.range fun w : List I => w.foldr (fun i => adRaise (e i) (k i)) Z)
  have hT := chevalleyTriples_of_hom hk (A := A)
  let orbit : Submodule ℂ A :=
    LinearMap.range ((LinearMap.applyₗ (R := ℂ) Z).comp (adjointHom σ).toLinearMap)
  have hmem : ∀ u, adjointHom σ u Z ∈ orbit := fun u => ⟨u, rfl⟩
  have hzero : ∀ y ∈ orbit, p y = 0 → y = 0 := by rintro _ ⟨u, rfl⟩ h; exact hinj u h
  have hstab : ∀ u, ∀ y ∈ orbit, adjointHom σ u y ∈ orbit := by
    rintro u _ ⟨u', rfl⟩
    exact ⟨u * u', by simp⟩
  have hSorbit : S ≤ orbit := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact ⟨1, by simp⟩
    | cons i w ih => simpa [e, adjointHom_E hk] using hstab (Uq.E ℂ q _ i) _ ih
  have hup : ∀ i, ∀ y ∈ S, adRaise (e i) (k i) y ∈ S := by
    intro i y hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨w', rfl⟩ := hy
      exact Submodule.subset_span ⟨i :: w', rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c _ _ hx => rw [map_smul]; exact S.smul_mem c hx
  choose X' hX'S hX' using hX
  have hXw : ∀ i j, (k i : A) * X' j =
      ((QuantumAffine.qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • (X' j * k i) := by
    intro i j
    have hy : adCartan (k i) (X' j) -
        ((QuantumAffine.qPow C q i ^ (-C.cartan i j) : ℂˣ) : ℂ) • X' j ∈ orbit := by
      refine sub_mem ?_ (orbit.smul_mem _ (hSorbit (hX'S j)))
      have h := hstab (Uq.K ℂ q _ ((RootDatum.rootLattice C).root i)) _ (hSorbit (hX'S j))
      rw [adjointHom_K, hk, map_K_neg_root hk] at h
      simpa [adCartan] using h
    have h0 := hzero _ hy (by
      rw [map_sub, map_smul, hX', adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, map_mul, map_mul, hX', hXk, smul_mul_assoc, mul_assoc, ← map_mul,
        Units.mul_inv, map_one, mul_one, sub_self])
    rw [sub_eq_zero, adCartan, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply] at h0
    rw [← smul_mul_assoc, ← h0, Units.inv_mul_cancel_right]
  let H' : I → A := fun i => adRaise (e i) (k i) (X' i)
  have hH'S : ∀ i, H' i ∈ S := fun i => hup i _ (hX'S i)
  have hH'k : ∀ i j, Commute (k i : A) (H' j) := fun i j => by
    have h := mem_adWeight.1 (hT.adRaise_mem j (μ := -Pi.single j 1) (y := X' j) (mem_adWeight.2
      fun l => by simpa [C.toWeight_neg, ChevalleyTriples.toWeight_single_apply] using hXw l j)) i
    simpa [H', C.toWeight_zero, Commute, SemiconjBy] using h
  have hlie : ∀ i (y : A), ⁅e i, y⁆ = adRaise (e i) (k i) y * k i := fun i y => by
    rw [adRaise_apply, Units.inv_mul_cancel_right, Ring.lie_def]
  have hpX : ∀ i, p (H' i) = H i := fun i => by
    have h := hH i
    rw [← hX' i] at h
    rw [show H' i = ⁅e i, X' i⁆ * ((k i)⁻¹ : Aˣ) by
      rw [hlie, Units.mul_inv_cancel_right], map_mul, Ring.lie_def, map_sub, map_mul, map_mul,
      ← Ring.lie_def, h, (hHk i i).eq, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have hHf' : ∀ a j, ⁅H' a, f j⁆ =
      -(qInt (QuantumAffine.qPow C q a) (C.cartan a j) • X' j) := by
    intro a j
    have hl : adLower (f j) (k j) (H' a) = ⁅f j, H' a⁆ := by
      rw [adLower_apply, (hH'k j a).units_inv_left.eq, mul_assoc (H' a), Units.inv_mul_cancel_left,
        Ring.lie_def]
    have hy : adLower (f j) (k j) (H' a) -
        qInt (QuantumAffine.qPow C q a) (C.cartan a j) • X' j ∈ orbit := by
      refine sub_mem ?_ (orbit.smul_mem _ (hSorbit (hX'S j)))
      simpa [f, adjointHom_F hk] using hstab (Uq.F ℂ q _ j) _ (hSorbit (hH'S a))
    have h0 := hzero _ hy (by
      rw [hl, ← lie_skew, map_sub, map_neg, map_smul, Ring.lie_def, map_sub, map_mul, map_mul, hX',
        hpX, ← Ring.lie_def, hHf, neg_neg, sub_self])
    rw [sub_eq_zero, hl, ← lie_skew] at h0
    rw [← h0, neg_neg]
  have hc : ∀ i, qInt (QuantumAffine.qPow C q i) (C.cartan i i) ≠ 0 := fun i =>
    qInt_ne_zero (hq i) (by rw [C.cartan_diag]; norm_num)
  let P' : I → A := fun j =>
    (qInt (QuantumAffine.qPow C q j) (C.cartan j j))⁻¹ • ⁅H' j, e j⁆
  have hP : ∀ j, p (P' j) = P j := fun j => by
    rw [map_smul, Ring.lie_def, map_sub, map_mul, map_mul, hpX, ← Ring.lie_def, hHe, smul_smul,
      inv_mul_cancel₀ (hc j), one_smul]
  have hHe' : ∀ a j, ⁅H' a, e j⁆ = qInt (QuantumAffine.qPow C q a) (C.cartan a j) • P' j := by
    intro a j
    set z := qInt (QuantumAffine.qPow C q j) (C.cartan j j) • H' a -
      qInt (QuantumAffine.qPow C q a) (C.cartan a j) • H' j with hz
    have hpz : ⁅p (e j), p z⁆ = 0 := by
      rw [hz, map_sub, map_smul, map_smul, hpX, hpX, lie_sub, lie_smul, lie_smul,
        ← lie_skew (p (e j)) (H a), ← lie_skew (p (e j)) (H j), hHe, hHe]
      module
    have hy : adRaise (e j) (k j) z ∈ orbit :=
      hSorbit (hup j _ (sub_mem (S.smul_mem _ (hH'S a)) (S.smul_mem _ (hH'S j))))
    have h0 := hzero _ hy (by
      rw [adRaise_apply, map_mul, map_sub, map_mul, map_mul, ← Ring.lie_def, hpz, zero_mul])
    have h1 : ⁅e j, z⁆ = 0 := by rw [hlie, h0, zero_mul]
    rw [hz, lie_sub, lie_smul, lie_smul, ← lie_skew (e j) (H' a), ← lie_skew (e j) (H' j)] at h1
    refine smul_right_injective A (hc j) ?_
    simp only [P', smul_smul, mul_left_comm, mul_inv_cancel₀ (hc j), mul_one]
    linear_combination (norm := module) -h1
  have hPw : ∀ i j, (k i : A) * P' j =
      ((QuantumAffine.qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • (P' j * k i) := fun i j => by
    have he : (k i : A) * e j =
        ((QuantumAffine.qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) • (e j * k i) := hT.k_mul_e i j
    simp only [P', mul_smul_comm, smul_mul_assoc, Ring.lie_def, mul_sub, sub_mul]
    rw [← mul_assoc, (hH'k i j).eq, mul_assoc, he, ← mul_assoc (k i : A) (e j), he]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, (hH'k i j).eq, ← smul_sub, smul_smul,
      mul_comm]
  have hEX : ∀ i j, ⁅e i, X' j⁆ = if i = j then (k i : A) * H' i else 0 := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, hlie, (hH'k i i).eq]
    · have h0 := hzero _ (hSorbit (hup i _ (hX'S j))) (by
        rw [adRaise_apply, map_mul, map_sub, map_mul, map_mul, hX', ← Ring.lie_def, hE i j hij,
          zero_mul])
      rw [if_neg hij, hlie, h0, zero_mul]
  refine ⟨X', H', P', hX'S, hH'S, fun i => ⟨hX' i, hpX i, hP i⟩, hXw, hH'k, hPw, hHf', hHe',
    hEX, fun i j => ?_⟩
  have hG : ⁅H' i, ⁅e i, f j⁆⁆ = 0 := by
    rw [Ring.lie_def (e i), hT.comm i j]
    split_ifs
    · exact ((((hH'k i i).symm.sub_right (hH'k i i).symm.units_inv_right).smul_right _)).lie_eq
    · exact lie_zero _
  simp only [P', smul_lie]
  rw [lie_lie, hG, zero_sub, hHf', lie_neg, neg_neg, lie_smul, hEX]
  split_ifs with hij
  · subst hij
    rw [smul_smul, inv_mul_cancel₀ (hc i), one_smul]
  · simp

end QuantumAffine
