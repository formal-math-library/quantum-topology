import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic

/-!
# Points that wind about a finite set of the circle

A finite set `Z` of the circle is numbered along the line by lifting its angles. The `u` of the
circle with `exp c * u ^ n` in `Z` are then numbered in circle order by `|n| * Z.card` positions,
anticlockwise when `n` is positive, clockwise when it is negative. These are the points at which a
longitude wound `n` times meets finitely many meridian discs.

## Main definitions

* `Canon.GordonLuecke.CircleLift`: angles numbering a finite set of the circle along the line.
* `Canon.GordonLuecke.windingPoint`: the point at a position.
* `Canon.GordonLuecke.windingEquiv`: the positions round the points of a second finite set.

## Main results

* `Canon.GordonLuecke.exists_circleLift`
* `Canon.GordonLuecke.CircleLift.windingPoint_next`: successive positions are neighbours.
-/

noncomputable section

open Set
open scoped Real

namespace Canon.GordonLuecke

/-- Angles numbering a finite set of the circle along the line, increasingly. -/
structure CircleLift (Z : Finset Circle) (a : ℤ → ℝ) : Prop where
  strictMono : StrictMono a
  add_card : ∀ j, a (j + Z.card) = a j + 2 * π
  range_exp : range (fun j => Circle.exp (a j)) = Z

/-- A finite non-empty set of the circle has a lift. -/
theorem exists_circleLift (Z : Finset Circle) [NeZero Z.card] : ∃ a, CircleLift Z a := by
  classical
  have hinj : InjOn (fun u : Circle => Complex.arg u) Z := fun u _ v _ h => by
    rw [← Circle.exp_arg u, ← Circle.exp_arg v]; exact congrArg Circle.exp h
  let A : Finset ℝ := Z.image fun u : Circle => Complex.arg u
  have hA : A.card = Z.card := Finset.card_image_of_injOn hinj
  let e := A.orderEmbOfFin hA
  have hq : (0 : ℤ) < Z.card := mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hmem : ∀ k, ∃ u ∈ Z, Complex.arg u = e k := fun k =>
    Finset.mem_image.1 (Finset.orderEmbOfFin_mem A hA k)
  have hI : ∀ k, e k ∈ Ioc (-π) π := fun k => by
    obtain ⟨u, -, hu⟩ := hmem k
    exact hu ▸ ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  let r : ℤ → Fin Z.card := fun j => ⟨(j % Z.card).toNat, by
    have := Int.emod_lt_of_pos j hq
    have := Int.emod_nonneg j hq.ne'
    omega⟩
  let a : ℤ → ℝ := fun j => e (r j) + (j / Z.card : ℤ) * (2 * π)
  refine ⟨a, strictMono_int_of_lt_succ fun j => ?_, fun j => ?_, Subset.antisymm ?_ ?_⟩
  · have h1 := Int.emod_add_mul_ediv j Z.card
    have h2 := Int.emod_nonneg j hq.ne'
    have h3 := Int.emod_lt_of_pos j hq
    by_cases hlast : j % Z.card + 1 < Z.card
    · obtain ⟨hd, hm⟩ : (j + 1) / Z.card = j / Z.card ∧ (j + 1) % Z.card = j % Z.card + 1 :=
        (Int.ediv_emod_unique hq).2 ⟨by linarith, by linarith, hlast⟩
      have : r j < r (j + 1) := Fin.lt_def.2 (by simp only [r, hm]; omega)
      show a j < a (j + 1)
      simp only [a, hd]
      linarith [e.strictMono this]
    · obtain ⟨hd, -⟩ : (j + 1) / Z.card = j / Z.card + 1 ∧ (j + 1) % Z.card = 0 :=
        (Int.ediv_emod_unique hq).2 ⟨by linarith, le_rfl, hq⟩
      show a j < a (j + 1)
      simp only [a, hd, Int.cast_add, Int.cast_one]
      linarith [(hI (r j)).2, (hI (r (j + 1))).1]
  · have hm : r (j + Z.card) = r j := Fin.ext (by simp [r])
    simp only [a, hm, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hq.ne', Int.cast_add,
      Int.cast_one]
    ring
  · rintro _ ⟨j, rfl⟩
    obtain ⟨u, hu, he⟩ := hmem (r j)
    simp only [a, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ← he, Circle.exp_arg]
    exact hu
  · intro u hu
    have h : Complex.arg u ∈ (A : Set ℝ) := Finset.mem_coe.2 (Finset.mem_image_of_mem _ hu)
    rw [← A.range_orderEmbOfFin hA] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨(k : ℕ), ?_⟩
    have hr : r (k : ℕ) = k := Fin.ext (by
      simp [r, ← Int.natCast_mod, Nat.mod_eq_of_lt k.2])
    show Circle.exp (e (r (k : ℕ)) + _) = u
    rw [hr, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast k.2), Int.cast_zero,
      zero_mul, add_zero, hk, Circle.exp_arg]

/-- The point at a position, winding `n` times from the angle `c`. -/
def windingPoint (a : ℤ → ℝ) (n : ℤ) (c : ℝ) (j : ℤ) : Circle := Circle.exp ((a j - c) / n)

theorem exp_mul_windingPoint_zpow (a : ℤ → ℝ) {n : ℤ} (hn : n ≠ 0) (c : ℝ) (j : ℤ) :
    Circle.exp c * windingPoint a n c j ^ n = Circle.exp (a j) := by
  rw [windingPoint, ← Circle.exp_intCast_mul, ← Circle.exp_add,
    mul_div_cancel₀ _ (Int.cast_ne_zero.2 hn), add_sub_cancel]

namespace CircleLift

variable {Z : Finset Circle} {a : ℤ → ℝ} (h : CircleLift Z a)
include h

theorem mem (j : ℤ) : Circle.exp (a j) ∈ Z := h.range_exp.subset ⟨j, rfl⟩

theorem add_mul_card (j t : ℤ) : a (j + t * Z.card) = a j + t * (2 * π) := by
  induction t using Int.induction_on with
  | zero => simp
  | succ t ih =>
    rw [show j + ((t : ℤ) + 1) * Z.card = j + t * Z.card + Z.card by ring, h.add_card, ih]
    push_cast
    ring
  | pred t ih =>
    have h1 := h.add_card (j + (-(t : ℤ) - 1) * Z.card)
    rw [show j + (-(t : ℤ) - 1) * Z.card + Z.card = j + -(t : ℤ) * Z.card by ring, ih] at h1
    push_cast at h1 ⊢
    linarith

theorem exists_eq {s : ℝ} (hs : Circle.exp s ∈ Z) : ∃ j, a j = s := by
  obtain ⟨k, hk⟩ := h.range_exp.symm.subset hs
  obtain ⟨t, ht⟩ := Circle.exp_eq_exp.1 hk
  exact ⟨k + -t * Z.card, by rw [h.add_mul_card]; push_cast; linarith⟩

/-- Between two successive angles there is none of the set. -/
theorem notMem_of_mem_Ioo {j : ℤ} {s : ℝ} (hs : s ∈ Ioo (a j) (a (j + 1))) :
    Circle.exp s ∉ Z := fun hm => by
  obtain ⟨k, rfl⟩ := h.exists_eq hm
  have h1 := h.strictMono.lt_iff_lt.1 hs.1
  have h2 := h.strictMono.lt_iff_lt.1 hs.2
  omega

theorem card_pos : 0 < Z.card := Finset.card_pos.2 ⟨_, h.mem 0⟩

theorem succ_le_add_two_pi (j : ℤ) : a (j + 1) ≤ a j + 2 * π :=
  h.add_card j ▸ h.strictMono.monotone (by have := h.card_pos; omega)

theorem exp_eq_iff {j k : ℤ} :
    Circle.exp (a j) = Circle.exp (a k) ↔ (j : ZMod Z.card) = (k : ZMod Z.card) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  constructor
  · intro e
    obtain ⟨t, ht⟩ := Circle.exp_eq_exp.1 e
    rw [← h.add_mul_card] at ht
    exact ⟨-t, by linarith [h.strictMono.injective ht, mul_comm (Z.card : ℤ) (-t)]⟩
  · rintro ⟨t, ht⟩
    rw [show k = j + t * Z.card by linarith [mul_comm (Z.card : ℤ) t], h.add_mul_card,
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

variable {n : ℤ} (hn : n ≠ 0) (c : ℝ)
include hn

theorem exists_windingPoint_eq {u : Circle} (hu : Circle.exp c * u ^ n ∈ Z) :
    ∃ j, windingPoint a n c j = u := by
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u
  rw [← Circle.exp_intCast_mul, ← Circle.exp_add] at hu
  obtain ⟨j, hj⟩ := h.exists_eq hu
  refine ⟨j, ?_⟩
  rw [windingPoint, hj, add_sub_cancel_left, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn)]

/-- The positions repeat after `|n|` turns of the set. -/
theorem windingPoint_eq_iff {j k : ℤ} : windingPoint a n c j = windingPoint a n c k ↔
    (j : ZMod (n.natAbs * Z.card)) = (k : ZMod (n.natAbs * Z.card)) := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hN : ((n.natAbs * Z.card : ℕ) : ℤ) = n.sign * n * Z.card := by
    rw [Nat.cast_mul, Int.sign_mul_self_eq_natAbs]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, hN, windingPoint, windingPoint, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have e : a j = a k + (m * n : ℤ) * (2 * π) := by
      field_simp at hm
      push_cast
      linarith
    rw [← h.add_mul_card] at e
    refine ⟨-(n.sign * m), ?_⟩
    have hs : n.sign * n.sign = 1 := by
      rcases hn.lt_or_gt with hlt | hlt
      · rw [Int.sign_eq_neg_one_of_neg hlt]; ring
      · rw [Int.sign_eq_one_of_pos hlt]; ring
    linear_combination -h.strictMono.injective e + (n * m * (Z.card : ℤ)) * hs
  · rintro ⟨t, ht⟩
    refine ⟨-(n.sign * t), ?_⟩
    rw [show k = j + n.sign * t * n * Z.card by linarith, h.add_mul_card]
    field_simp
    push_cast
    ring

/-- Strictly between two successive positions none lies, in the direction of the winding. -/
theorem windingPoint_next (j : ℤ) :
    (a (j + 1) - a j) / n.natAbs ∈ Ioc 0 (2 * π) ∧
      windingPoint a n c (j + 1) =
        Circle.exp (n.sign * ((a (j + 1) - a j) / n.natAbs)) * windingPoint a n c j ∧
      ∀ k, ∀ φ ∈ Ioo 0 ((a (j + 1) - a j) / (n.natAbs : ℝ)),
        windingPoint a n c k ≠ Circle.exp (n.sign * φ) * windingPoint a n c j := by
  have hN : (0 : ℝ) < n.natAbs := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hsN : (n : ℝ) = n.sign * n.natAbs := by
    rw [← Int.cast_natCast n.natAbs, ← Int.cast_mul, Int.sign_mul_natAbs]
  have hs : (n.sign : ℝ) * n.sign = 1 := by
    rcases hn.lt_or_gt with hlt | hlt
    · simp [Int.sign_eq_neg_one_of_neg hlt]
    · simp [Int.sign_eq_one_of_pos hlt]
  have h1 : 0 < a (j + 1) - a j := sub_pos.2 (h.strictMono (lt_add_one j))
  have hone : (1 : ℝ) ≤ n.natAbs := mod_cast Int.natAbs_pos.2 hn
  refine ⟨⟨by positivity, ?_⟩, ?_, fun k φ hφ he => ?_⟩
  · rw [div_le_iff₀ hN]
    nlinarith [h.succ_le_add_two_pi j, Real.pi_pos]
  · rw [windingPoint, windingPoint, ← Circle.exp_add]
    congr 1
    field_simp
    rw [hsN]
    linear_combination -((a (j + 1) - a j) * (n.natAbs : ℝ)) * hs
  · refine h.notMem_of_mem_Ioo (j := j) (s := a j + n.natAbs * φ) ⟨?_, ?_⟩ ?_
    · linarith [mul_pos hN hφ.1]
    · linarith [(lt_div_iff₀ hN).1 hφ.2]
    · have hk := exp_mul_windingPoint_zpow a hn c k
      rw [he, mul_zpow, mul_left_comm, exp_mul_windingPoint_zpow a hn c j,
        ← Circle.exp_intCast_mul, ← Circle.exp_add] at hk
      convert h.mem k using 1
      rw [← hk]
      congr 1
      rw [hsN]
      linear_combination -((n.natAbs : ℝ) * φ) * hs

end CircleLift

variable {Z W : Finset Circle} {a b : ℤ → ℝ}

/-- The positions round the points of `W` are the pairs of a point `w` of `W` and a `u` with
`w * u ^ n` in `Z`. -/
def windingEquiv (ha : CircleLift Z a) (hb : CircleLift W b) [NeZero Z.card] [NeZero W.card]
    {n : ℤ} (hn : n ≠ 0) {N : ℕ} (hN : n.natAbs = N) :
    ZMod W.card × ZMod (N * Z.card) ≃ {x : Circle × Circle // x.1 ∈ W ∧ x.1 * x.2 ^ n ∈ Z} :=
  Equiv.ofBijective
    (fun d => ⟨(Circle.exp (b d.1.val), windingPoint a n (b d.1.val) d.2.val), hb.mem _, by
      rw [exp_mul_windingPoint_zpow a hn]; exact ha.mem _⟩)
    (by
      subst hN
      have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
      refine ⟨fun d e hde => ?_, fun x => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val hde)
        simp only at h1 h2
        have e1 : d.1 = e.1 := by simpa [hb.exp_eq_iff] using h1
        rw [← e1] at h2
        exact Prod.ext e1 (by simpa [ha.windingPoint_eq_iff hn] using h2)
      · obtain ⟨⟨w, u⟩, hw, hu⟩ := x
        obtain ⟨i, rfl⟩ := hb.range_exp.symm.subset hw
        have hi : Circle.exp (b (i : ZMod W.card).val) = Circle.exp (b i) := hb.exp_eq_iff.2 (by simp)
        obtain ⟨j, rfl⟩ := ha.exists_windingPoint_eq hn (b (i : ZMod W.card).val) (u := u)
          (by rw [hi]; exact hu)
        exact ⟨(i, j), Subtype.ext (Prod.ext hi ((ha.windingPoint_eq_iff hn _).2 (by simp)))⟩)

@[simp] theorem windingEquiv_apply (ha : CircleLift Z a) (hb : CircleLift W b) [NeZero Z.card]
    [NeZero W.card] {n : ℤ} (hn : n ≠ 0) {N : ℕ} (hN : n.natAbs = N)
    (d : ZMod W.card × ZMod (N * Z.card)) : (windingEquiv ha hb hn hN d : Circle × Circle) =
      (Circle.exp (b d.1.val), windingPoint a n (b d.1.val) d.2.val) := rfl

end Canon.GordonLuecke

end
