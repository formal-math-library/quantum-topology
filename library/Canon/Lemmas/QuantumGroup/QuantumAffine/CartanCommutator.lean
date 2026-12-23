/-
The commutators of the Cartan modes follow from the other relations.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Charged.Cartan
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes

/-!
# The commutators of the Cartan modes

The relation of the elements `h_{i,r}` with each other is redundant in Drinfeld's new realisation:
it follows from their relations with the currents `x^±_{i,r}` and the commutators of the currents,
which give the brackets of `h_{i,r}` with the coefficients of the exponential `φ^±_i`.

## Main statements

* `QuantumGroup.QuantumAffine.CartanShift.lie_H_H`: the commutators.
* `QuantumGroup.QuantumAffine.map_h_commutator`: the relation of the `h_{i,r}` is redundant.
-/

namespace QuantumGroup.QuantumAffine

open ComparisonTheorems.QuantumAffine QuantumGroup.QuantumAffine.Loop

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A] [Algebra ℂ A]

/-- Families in an algebra with the relations of the new realisation in which the `h_{i,r}` and the
currents of both signs meet: `c^{1/2}` is central, `k_i` and `h_{j,r}` commute, `h_{i,r}` shifts the
currents and `x^+_{i,r}`, `x^-_{i,l}` have the commutator `φ^±_{i,r+l}`. -/
structure CartanShift (C : CartanDatum I) (q : ℂˣ) (c : Aˣ) (k : I → Aˣ) (x : ℤˣ → I → ℤ → A)
    (H : I → ℤ → A) : Prop where
  /-- The powers of `c^{1/2}` are central. -/
  commute_c : ∀ (n : ℤ) (a : A), Commute ((c ^ n : Aˣ) : A) a
  /-- There is no Cartan mode of degree zero. -/
  H_zero : ∀ i, H i 0 = 0
  /-- The Cartan modes have weight zero. -/
  k_H : ∀ i j r, Commute (k i : A) (H j r)
  /-- The Cartan modes shift the currents. -/
  H_x : ∀ (s : ℤˣ) (i j : I) (r l : ℤ), r ≠ 0 → ⁅H i r, x s j l⁆ =
    (((s : ℤ) : ℂ) * hCoeff C q i j r) • (((c ^ (-((s : ℤ) * |r|)) : Aˣ) : A) * x s j (r + l))
  /-- The commutators of the currents. -/
  x_x : ∀ (i : I) (r l : ℤ), ⁅x 1 i r, x (-1) i l⁆ =
    ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (((c ^ (r - l) : Aˣ) : A) * realPhi C q k H 1 i (r + l) -
        ((c ^ (l - r) : Aˣ) : A) * realPhi C q k H (-1) i (r + l))

/-- The Cartan series is its unit times the exponential. -/
theorem realPhi_natCast (k : I → Aˣ) (H : I → ℤ → A) (j : I) (n : ℕ) : realPhi C q k H 1 j n = k j *
    expCoeff (fun m : ℕ => ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)) • H j m) n := by
  simp [realPhi]

namespace CartanShift

variable {c : Aˣ} {k : I → Aˣ} {x : ℤˣ → I → ℤ → A} {H : I → ℤ → A} (h : CartanShift C q c k x H)
include h

/-- The mirrored families, with the two currents and the signs of the degrees exchanged. -/
theorem flip : CartanShift C q c⁻¹ (fun i => (k i)⁻¹) (fun s i r => x (-s) i (-r))
    (fun i r => -H i (-r)) where
  commute_c n a := by rw [inv_zpow']; exact h.commute_c _ a
  H_zero i := by rw [neg_zero, h.H_zero, neg_zero]
  k_H i j r := (h.k_H i j (-r)).units_inv_left.neg_right
  H_x s i j r l hr := by
    rw [neg_lie, h.H_x _ _ _ _ _ (neg_ne_zero.2 hr), hCoeff_neg, ← neg_smul, inv_zpow', abs_neg,
      neg_add]
    push_cast
    ring_nf
  x_x i r l := by
    rw [neg_neg, ← lie_skew, h.x_x, realPhi_flip, realPhi_flip, neg_neg, inv_zpow', inv_zpow',
      ← smul_neg, neg_sub, neg_add, add_comm (-l)]
    ring_nf

/-- The powers of `c^{1/2}` pass a bracket, on the right. -/
theorem lie_c_mul (a b : A) (n : ℤ) :
    ⁅a, ((c ^ n : Aˣ) : A) * b⁆ = ((c ^ n : Aˣ) : A) * ⁅a, b⁆ := by
  rw [Ring.lie_def, Ring.lie_def, mul_sub, ← mul_assoc, ← (h.commute_c n a).eq, mul_assoc,
    mul_assoc]

/-- The powers of `c^{1/2}` pass a bracket, on the left. -/
theorem c_mul_lie (a b : A) (n : ℤ) :
    ⁅((c ^ n : Aˣ) : A) * a, b⁆ = ((c ^ n : Aˣ) : A) * ⁅a, b⁆ := by
  rw [← lie_skew, h.lie_c_mul, ← mul_neg, lie_skew]

variable (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i))
include hq

/-- The bracket of a Cartan mode with the Cartan series in a positive degree. -/
theorem lie_H_realPhi (i j : I) {r n : ℤ} (hr : r ≠ 0) (hn : 0 < n) :
    ⁅H i r, realPhi C q k H 1 j n⁆ = hCoeff C q i j r •
      ((((c ^ (r - |r|) : Aˣ) : A) - ((c ^ (|r| - r) : Aˣ) : A)) *
        realPhi C q k H 1 j (r + n)) := by
  have hφ : realPhi C q k H (-1) j n = 0 := if_neg (by simp; omega)
  have hφ' : ((c ^ (-|r| - (r + n)) : Aˣ) : A) * realPhi C q k H (-1) j (r + n) =
      ((c ^ (|r| + (r - n)) : Aˣ) : A) * realPhi C q k H (-1) j (r + n) := by
    rcases lt_or_gt_of_ne hr with hr | hr
    · rw [abs_of_neg hr]
      ring_nf
    · rw [show realPhi C q k H (-1) j (r + n) = 0 from if_neg (by simp; omega), mul_zero, mul_zero]
  have e := leibniz_lie (H i r) (x 1 j n) (x (-1) j 0)
  rw [h.H_x 1 i j r n hr, h.H_x (-1) i j r 0 hr, smul_lie, lie_smul, h.lie_c_mul, h.c_mul_lie,
    h.x_x, h.x_x, h.x_x, lie_smul, lie_sub, h.lie_c_mul, h.lie_c_mul] at e
  simp only [add_zero, hφ, lie_zero, mul_zero, sub_zero, zero_sub, Units.val_one, Units.val_neg,
    one_mul, neg_mul, neg_neg, Int.cast_one, Int.cast_neg, mul_smul_comm, mul_sub, ← mul_assoc,
    ← Units.val_mul, ← zpow_add] at e
  refine (Units.mul_right_inj (c ^ n)).1 (smul_right_injective A
    (inv_ne_zero (qPow_sub_inv_ne_zero hq j)) (e.trans ?_))
  simp only [mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, ← Units.val_mul, ← zpow_add]
  rw [add_comm n r, show -|r| + (r + n) = n + (r - |r|) by ring,
    show |r| + (n - r) = n + (|r| - r) by ring, ← sub_eq_add_neg, hφ']
  module

/-- Two Cartan modes of positive degree commute. -/
theorem commute_H_of_pos (i j : I) {r t : ℤ} (hr : 0 < r) (ht : 0 < t) :
    Commute (H i r) (H j t) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
  have hd := qPow_sub_inv_ne_zero hq j
  set d := (qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)
  let S := Subalgebra.centralizer ℂ {H i r}
  have hS (a : A) : a ∈ S ↔ Commute (H i r) a := by
    simp [S, Subalgebra.mem_centralizer_iff, Commute, SemiconjBy]
  suffices hn : d • H j n ∈ S by
    simpa [smul_smul, inv_mul_cancel₀ hd] using (hS _).1 (S.smul_mem hn d⁻¹)
  clear ht
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h.H_zero]
    have e : Commute (H i r) (expCoeff (fun m : ℕ => d • H j m) n) := by
      have e := h.lie_H_realPhi hq i j hr.ne' (n := n) (by omega)
      rw [abs_of_pos hr, sub_self, zero_mul, smul_zero, realPhi_natCast,
        ← commute_iff_lie_eq] at e
      have e' := (h.k_H j i r).symm.units_inv_right.mul_right e
      rwa [Units.inv_mul_cancel_left] at e'
    have := sub_mem ((hS _).2 e)
      (GarsideBaxter.Borel.expCoeff_sub_mem S (a := fun m : ℕ => d • H j m) hn.ne' ih)
    rwa [sub_sub_cancel] at this

/-- The commutators of two Cartan modes of opposite signs. -/
theorem lie_H_H_of_neg_of_pos (i j : I) {r t : ℤ} (hr : r < 0) (ht : 0 < t) :
    ⁅H i r, H j t⁆ = if r + t = 0 then
      (hCoeff C q i j r * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (((c ^ (2 * r) : Aˣ) : A) - ((c ^ (-(2 * r)) : Aˣ) : A)) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = n := ⟨t.toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = -m := ⟨r.natAbs, by omega⟩
  have hd := qPow_sub_inv_ne_zero hq j
  set d := (qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ)
  set z : A := hCoeff C q i j (-m) • (((c ^ (2 * (-m : ℤ)) : Aˣ) : A) -
    ((c ^ (-(2 * (-m : ℤ))) : Aˣ) : A))
  have hz (a : A) : Commute a z :=
    (((h.commute_c _ a).sub_left (h.commute_c _ a)).symm).smul_right _
  have hH (l : ℕ) (l' : ℕ) : Commute (d • H j l) (d • H j l') := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [h.H_zero]
    rcases Nat.eq_zero_or_pos l' with rfl | hl'
    · simp [h.H_zero]
    exact ((h.commute_H_of_pos hq j j (by omega) (by omega)).smul_left d).smul_right d
  have e := lie_exponent (a := fun l : ℕ => d • H j l) hH (b := H i (-m)) (z := z) (t := m)
    (fun l => hz _) (fun l => ?_) (n := n) (by omega)
  · rw [lie_smul] at e
    refine smul_right_injective A hd (e.trans ?_)
    simp only [neg_add_eq_zero, Nat.cast_inj, eq_comm (a := m)]
    split_ifs
    · rw [smul_smul, mul_left_comm, mul_inv_cancel₀ hd, mul_one]
    · rw [smul_zero]
  · have hk : Commute (H i (-m)) (k j) := (h.k_H j i _).symm
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [if_neg (by omega), expCoeff_zero]
      exact (Commute.one_right _).lie_eq
    have e := h.lie_H_realPhi hq i j (r := -m) (by omega) (n := l) (by omega)
    rw [realPhi_natCast, lie_mul_eq, hk.lie_eq, zero_mul, zero_add] at e
    refine (Units.mul_right_inj (k j)).1 (e.trans ?_)
    rw [abs_neg, Nat.abs_cast, ← smul_mul_assoc,
      show (-m : ℤ) - m = 2 * -m by ring, show (m : ℤ) - -m = -(2 * -m) by ring]
    split_ifs with hml
    · rw [show (-m : ℤ) + l = (l - m : ℕ) by omega, realPhi_natCast, ← mul_assoc, ← mul_assoc,
        (hz (k j)).eq]
    · rw [show realPhi C q k H 1 j (-m + l) = 0 from if_neg (by simp; omega), mul_zero, mul_zero]

/-- **The commutators of the Cartan modes.** -/
theorem lie_H_H (i j : I) {r t : ℤ} (hr : r ≠ 0) (ht : t ≠ 0) :
    ⁅H i r, H j t⁆ = if r + t = 0 then
      (hCoeff C q i j r * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (((c ^ (2 * r) : Aˣ) : A) - ((c ^ (-(2 * r)) : Aˣ) : A)) else 0 := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> rcases lt_or_gt_of_ne ht with ht | ht
  · rw [if_neg (by omega)]
    simpa using (h.flip.commute_H_of_pos hq i j (r := -r) (t := -t) (by omega) (by omega)).lie_eq
  · exact h.lie_H_H_of_neg_of_pos hq i j hr ht
  · rw [← lie_skew, h.lie_H_H_of_neg_of_pos hq j i ht hr, add_comm t]
    split_ifs with hrt
    · obtain rfl : t = -r := by omega
      have hs : hCoeff C q j i r * ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ =
          hCoeff C q i j r * ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (qPow_sub_inv_ne_zero hq i)
          (qPow_sub_inv_ne_zero hq j), mul_comm, ← sub_inv_mul_hCoeff, mul_comm]
      rw [hCoeff_neg, hs, mul_neg, neg_neg, ← smul_neg, neg_sub]
    · exact neg_zero
  · rw [if_neg (by omega)]
    exact (h.commute_H_of_pos hq i j hr ht).lie_eq

end CartanShift

/-- The relations used below are not commutators of two elements `h_{i,r}`: this map to matrices
kills such commutators and none of the left sides of these relations. -/
noncomputable def cartanProbe (I : Type) : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  FreeAlgebra.lift ℂ fun
    | .inl (s, _) => if s = 1 then !![0, 1; 0, 0] else !![0, 0; 1, 0]
    | .inr (.inl _) => !![1, 0; 0, -1]
    | .inr (.inr _) => 1

/-- An element that the map to matrices does not kill is no commutator of two `h_{i,r}`. -/
theorem ne_of_cartanProbe_ne_zero {u : FreeAlgebra ℂ (Gen I)} (hu : cartanProbe I u ≠ 0) (i j : I)
    (r t : {r : ℤ // r ≠ 0}) : u ≠ freeH i r * freeH j t - freeH j t * freeH i r := by
  rintro rfl
  exact hu (by simp [cartanProbe, freeH])

section Redundant

variable (f : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A)
  (hf : ∀ u v, Rel C q u v →
    (∀ i j r t, u ≠ freeH i r * freeH j t - freeH j t * freeH i r) → f u = f v)
include hf

/-- The images of `c^{1/2}` and `c^{-1/2}` are inverse to each other. -/
theorem map_freeC_mul (s : ℤˣ) : f (freeC s) * f (freeC (-s)) = 1 := by
  rw [← map_mul, hf _ _ (.inl ⟨s, rfl, rfl⟩) (ne_of_cartanProbe_ne_zero (by
    simp [cartanProbe, freeC])), map_one]

/-- The images of `k_i` and `k_i⁻¹` are inverse to each other. -/
theorem map_freeK_mul (s : ℤˣ) (i : I) : f (freeK s i) * f (freeK (-s) i) = 1 := by
  rw [← map_mul, hf _ _ (.inr (.inr (.inl ⟨s, i, rfl, rfl⟩))) (ne_of_cartanProbe_ne_zero (by
    simp [cartanProbe, freeK])), map_one]

/-- The image of `c^{1/2}` commutes with all images. -/
theorem commute_map_freeC (u : FreeAlgebra ℂ (Gen I)) : Commute (f (freeC 1)) (f u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | grade1 g =>
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
    refine hf _ _ (.inr (.inl ⟨g, rfl, rfl⟩)) (ne_of_cartanProbe_ne_zero ?_)
    rcases g with ⟨s, g⟩ | g | g
    · simp only [cartanProbe, freeC, map_mul, FreeAlgebra.lift_ι_apply, one_mul]
      split_ifs <;> simp [← Matrix.ext_iff, Fin.forall_fin_two]
    · simp [cartanProbe, freeC, ← Matrix.ext_iff, Fin.forall_fin_two]
    · simp [cartanProbe, freeC]
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb

/-- The images of the generators under a map onto an algebra satisfy the relations of
`CartanShift`. -/
theorem exists_cartanShift (hsurj : Function.Surjective f) :
    ∃ (c : Aˣ) (k : I → Aˣ) (H : I → ℤ → A),
      CartanShift C q c k (fun s i r => f (freeX s i r)) H ∧
        (∀ i r, H i (r : {r : ℤ // r ≠ 0}) = f (freeH i r)) ∧
        ∀ n : ℤ, ((c ^ n : Aˣ) : A) = f (freeCPow n) := by
  let c : Aˣ := ⟨f (freeC 1), f (freeC (-1)), map_freeC_mul f hf 1, by
    simpa using map_freeC_mul f hf (-1)⟩
  let k (i : I) : Aˣ := ⟨f (freeK 1 i), f (freeK (-1) i), map_freeK_mul f hf 1 i, by
    simpa using map_freeK_mul f hf (-1) i⟩
  let H (i : I) (r : ℤ) : A := if hr : r = 0 then 0 else f (freeH i ⟨r, hr⟩)
  have hH (i : I) (r : {r : ℤ // r ≠ 0}) : H i r = f (freeH i r) := dif_neg r.2
  have hc (n : ℤ) : ((c ^ n : Aˣ) : A) = f (freeCPow n) := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp [freeCPow, c]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [freeCPow]
      · rw [freeCPow, if_neg (by omega), neg_neg, Int.toNat_natCast, map_pow, zpow_neg,
          zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
        rfl
  refine ⟨c, k, H, ⟨fun n a => ?_, fun i => dif_pos rfl, fun i j r => ?_, fun s i j r l hr => ?_,
    fun i r l => ?_⟩, hH, hc⟩
  · obtain ⟨u, rfl⟩ := hsurj a
    exact (commute_map_freeC f hf u : Commute (c : A) _).units_zpow_left n
  · by_cases hr : r = 0
    · simp [H, hr]
    · rw [show H j r = f (freeH j ⟨r, hr⟩) from dif_neg hr, Commute, SemiconjBy]
      refine (map_mul f _ _).symm.trans (.trans (hf _ _ (.inr <| .inr <| .inr <| .inr <| .inl
        ⟨i, j, ⟨r, hr⟩, rfl, rfl⟩) (ne_of_cartanProbe_ne_zero ?_)) (map_mul f _ _))
      simp [cartanProbe, freeK, freeH, ← Matrix.ext_iff, Fin.forall_fin_two]
  · rw [show H i r = f (freeH i ⟨r, hr⟩) from dif_neg hr, Ring.lie_def, ← map_mul, ← map_mul,
      ← map_sub, hc, ← map_mul, hCoeff, ← mul_assoc, ← map_smul]
    refine hf _ _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, j, ⟨r, hr⟩, l, rfl, rfl⟩) (ne_of_cartanProbe_ne_zero ?_)
    simp only [cartanProbe, freeH, freeX, map_sub, map_mul, FreeAlgebra.lift_ι_apply]
    split_ifs <;> simp [← Matrix.ext_iff, Fin.forall_fin_two]
    norm_num
  · have hφ (s : ℤˣ) (n : ℤ) : f (freePhi C q s i n) = realPhi C q k H s i n := by
      unfold freePhi realPhi
      split_ifs with hn
      · rw [map_mul, map_expCoeff]
        refine congrArg₂ (· * ·) ?_ ?_
        · rcases Int.units_eq_one_or s with rfl | rfl <;> simp [k]
        · unfold expCoeff
          refine Finset.sum_congr rfl fun l _ => congrArg _ (congrArg _ (congrArg (· ^ l) ?_))
          ext m
          by_cases hm : m = 0 <;> simp [hm, H]
      · exact map_zero _
    rw [Ring.lie_def, ← map_mul, ← map_mul, ← map_sub, hc, hc, ← hφ, ← hφ, ← map_mul, ← map_mul,
      ← map_sub, ← map_smul]
    refine hf _ _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, r, l, rfl, rfl⟩) (ne_of_cartanProbe_ne_zero ?_)
    simp [cartanProbe, freeX, ← Matrix.ext_iff, Fin.forall_fin_two]

end Redundant

/-- **The relation of the `h_{i,r}` with each other is redundant.**  An algebra map from the free
algebra that respects all the other relations of the new realisation respects it too. -/
theorem map_h_commutator (hq : ¬ IsOfFinOrder q) (f : FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A)
    (hf : ∀ u v, Rel C q u v →
      (∀ i j r t, u ≠ freeH i r * freeH j t - freeH j t * freeH i r) → f u = f v)
    (i j : I) (r t : {r : ℤ // r ≠ 0}) :
    f (freeH i r * freeH j t - freeH j t * freeH i r) = f (if (r : ℤ) + t = 0 then
      (((r : ℤ) : ℂ)⁻¹ * qInt (qPow C q i) ((r : ℤ) * C.cartan i j) *
          ((qPow C q j : ℂ) - ((qPow C q j)⁻¹ : ℂˣ))⁻¹) •
        (freeCPow (2 * (r : ℤ)) - freeCPow (-(2 * (r : ℤ))))
      else 0) := by
  suffices h : f.rangeRestrict (freeH i r * freeH j t - freeH j t * freeH i r) = f.rangeRestrict _
    from congrArg Subtype.val h
  obtain ⟨c, k, H, h, hH, hc⟩ := exists_cartanShift f.rangeRestrict
    (fun u v huv hu => Subtype.ext (hf u v huv hu)) f.rangeRestrict_surjective
  have e := h.lie_H_H (GarsideBaxter.Borel.not_isOfFinOrder_qPow hq) i j r.2 t.2
  rw [hH, hH, hc, hc, Ring.lie_def] at e
  rw [map_sub, map_mul, map_mul, e, apply_ite f.rangeRestrict, map_smul, map_sub, map_zero]
  rfl

end QuantumGroup.QuantumAffine
