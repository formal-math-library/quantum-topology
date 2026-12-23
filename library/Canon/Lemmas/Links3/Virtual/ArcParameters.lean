/-
A change of parameter of an arc of a closed curve is continued to the whole curve.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Jordan.Arc
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Changes of parameter of arcs of closed curves

Two parametrisations of an arc that start at the same end differ by an increasing bijection of the
interval of parameters.  If the arc is part of a closed curve, this bijection is continued by the
identity to a change of parameter of the closed curve.

## Main results

* `Published3.Links.FingerMoves.exists_periodic_orderIso`: the continuation.
* `Published3.Links.FingerMoves.exists_orderIso_of_image_eq`: the change of parameter.
-/

open Set Function
open Diagram.PlaneDiagram (InArc)

namespace Published3.Links.FingerMoves

/-- An increasing bijection of an interval is continued to the line by the identity, with a given
period. -/
theorem exists_periodic_orderIso {T a b : ℝ} (hT : 0 < T) (hab : a ≤ b) (hb : b < a + T) {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Icc a b)) (himg : f '' Icc a b = Icc a b) :
    ∃ r : ℝ ≃o ℝ, (∀ u, r (u + T) = r u + T) ∧ EqOn r f (Icc a b) ∧
      ∀ u, (∀ m : ℤ, u + m * T ∉ Ioo a b) → r u = u := by
  have hfm : ∀ v ∈ Icc a b, f v ∈ Icc a b := fun v hv => himg.subset (mem_image_of_mem f hv)
  -- one period
  let s : ℝ → ℝ := fun v => if v ≤ b then f v else v
  have hs : ∀ v ∈ Ico a (a + T), s v ∈ Ico a (a + T) := by
    intro v hv
    dsimp only [s]
    split_ifs with h
    exacts [⟨(hfm v ⟨hv.1, h⟩).1, (hfm v ⟨hv.1, h⟩).2.trans_lt hb⟩, hv]
  have hsm : ∀ v ∈ Ico a (a + T), ∀ w, v < w → s v < s w := by
    intro v hv w h
    dsimp only [s]
    split_ifs with h1 h2 h2
    · exact hf ⟨hv.1, h1⟩ ⟨hv.1.trans h.le, h2⟩ h
    · exact (hfm v ⟨hv.1, h1⟩).2.trans_lt (not_le.1 h2)
    · exact absurd (h.le.trans h2) h1
    · exact h
  have hss : ∀ y ∈ Ico a (a + T), ∃ v ∈ Ico a (a + T), s v = y := by
    intro y hy
    rcases le_or_gt y b with h | h
    · obtain ⟨v, hv, rfl⟩ := himg.symm.subset (show y ∈ Icc a b from ⟨hy.1, h⟩)
      exact ⟨v, ⟨hv.1, hv.2.trans_lt hb⟩, if_pos hv.2⟩
    · exact ⟨y, hy, if_neg h.not_ge⟩
  have hsf : ∀ v ∈ Ico a (a + T), v ∉ Ioo a b → s v = v := by
    intro v hv h
    dsimp only [s]
    split_ifs with h1
    · rcases hv.1.eq_or_lt with rfl | h2
      · obtain ⟨w, hw, e⟩ := himg.symm.subset (left_mem_Icc.2 hab)
        exact ((hf.monotoneOn (left_mem_Icc.2 hab) hw hw.1).trans_eq e).antisymm
          (hfm a (left_mem_Icc.2 hab)).1
      · obtain rfl : v = b := h1.eq_of_not_lt fun h3 => h ⟨h2, h3⟩
        obtain ⟨w, hw, e⟩ := himg.symm.subset (right_mem_Icc.2 hab)
        exact (hfm v (right_mem_Icc.2 hab)).2.antisymm
          (e.symm.trans_le (hf.monotoneOn hw (right_mem_Icc.2 hab) hw.2))
    · rfl
  -- all periods
  let r : ℝ → ℝ := fun u => s (toIcoMod hT a u) + toIcoDiv hT a u * T
  have dec (u : ℝ) : ∃ v ∈ Ico a (a + T), ∃ m : ℤ, v + m * T = u :=
    ⟨toIcoMod hT a u, toIcoMod_mem_Ico hT a u, toIcoDiv hT a u, by
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  have hr : ∀ v ∈ Ico a (a + T), ∀ m : ℤ, r (v + m * T) = s v + m * T := by
    intro v hv m
    have h1 : toIcoDiv hT a (v + m • T) = m :=
      toIcoDiv_eq_of_sub_zsmul_mem_Ico hT (by rwa [add_sub_cancel_right])
    dsimp only [r]
    rw [← zsmul_eq_mul, toIcoMod_add_zsmul, (toIcoMod_eq_self hT).2 hv, h1]
    simp
  have hrm : StrictMono r := by
    intro u w h
    obtain ⟨v, hv, m, rfl⟩ := dec u
    obtain ⟨v', hv', m', rfl⟩ := dec w
    rw [hr v hv, hr v' hv']
    rcases lt_trichotomy m m' with h1 | rfl | h1
    · have h2 : (m + 1 : ℝ) ≤ m' := by exact_mod_cast h1
      nlinarith [(hs v hv).2, (hs v' hv').1]
    · linarith [hsm v hv v' (by linarith)]
    · have h2 : (m' + 1 : ℝ) ≤ m := by exact_mod_cast h1
      nlinarith [hv.1, hv'.2]
  have hrs : Surjective r := by
    intro y
    obtain ⟨y, hy, m, rfl⟩ := dec y
    obtain ⟨v, hv, rfl⟩ := hss y hy
    exact ⟨v + m * T, hr v hv m⟩
  refine ⟨hrm.orderIsoOfSurjective r hrs, fun u => ?_, fun v hv => ?_, fun u hu => ?_⟩
  · obtain ⟨v, hv, m, rfl⟩ := dec u
    have := hr v hv (m + 1)
    push_cast at this
    change r _ = r _ + T
    rw [hr v hv m, add_assoc, add_assoc, ← add_one_mul, this]
  · have := hr v ⟨hv.1, hv.2.trans_lt hb⟩ 0
    rw [Int.cast_zero, zero_mul, add_zero, add_zero] at this
    exact this.trans (if_pos hv.2)
  · obtain ⟨v, hv, m, rfl⟩ := dec u
    refine (hr v hv m).trans (congrArg (· + _) (hsf v hv fun h => hu (-m) ?_))
    push_cast
    rwa [neg_mul, add_neg_cancel_right]

/-- Two closed curves with arcs that have the same image and the same first point: the arcs differ
by a change of parameter of the closed curves, which is the identity off the arcs. -/
theorem exists_orderIso_of_image_eq {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ} {i : Fin n}
    {a b : ℝ} (hab : a ≤ b) {α β : ℝ → X} (hα : Continuous α) (hβ : Continuous β)
    (hp : Periodic α (2 * Real.pi)) (hq : Periodic β (2 * Real.pi)) (hαi : InjOn α (Icc a b))
    (hβi : InjOn β (Icc a b)) (himg : α '' Icc a b = β '' Icc a b) (ha : α a = β a) :
    ∃ r : Fin n → ℝ ≃o ℝ, (∀ k u, r k (u + 2 * Real.pi) = r k u + 2 * Real.pi) ∧
      (∀ k u, InArc i a b k u → InArc i a b k (r k u) ∧ β (r k u) = α u) ∧
      ∀ k u, ¬InArc i a b k u → r k u = u := by
  have hT := Real.two_pi_pos
  have hl := left_mem_Icc.2 hab
  have hb : b < a + 2 * Real.pi := by
    by_contra! h
    have := hαi hl ⟨by linarith, h⟩ (hp a).symm
    linarith
  let f : ℝ → ℝ := fun u => invFunOn β (Icc a b) (α u)
  have hm : ∀ u ∈ Icc a b, f u ∈ Icc a b ∧ β (f u) = α u := fun u hu =>
    ⟨invFunOn_mem (himg.subset (mem_image_of_mem α hu)),
      invFunOn_eq (himg.subset (mem_image_of_mem α hu))⟩
  have hfa : f a = a := hβi (hm a hl).1 hl ((hm a hl).2.trans ha)
  have hf : StrictMonoOn f (Icc a b) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc hab
      (hfa.trans_le (hm b (right_mem_Icc.2 hab)).1.1) ?_ fun u hu v hv e => ?_
    · exact (Jordan.continuousOn_invFunOn isCompact_Icc hβ.continuousOn hβi).comp hα.continuousOn
        fun u hu => himg.subset (mem_image_of_mem α hu)
    · exact hαi hu hv (by rw [← (hm u hu).2, ← (hm v hv).2, e])
  obtain ⟨r, hr, hrf, hri⟩ := exists_periodic_orderIso hT hab hb hf <| by
    refine Subset.antisymm (image_subset_iff.2 fun u hu => (hm u hu).1) fun v hv => ?_
    obtain ⟨u, hu, e⟩ := himg.symm.subset (mem_image_of_mem β hv)
    exact ⟨u, hu, hβi (hm u hu).1 hv ((hm u hu).2.trans e)⟩
  have hrm (u : ℝ) (m : ℤ) : r (u + m * (2 * Real.pi)) = r u + m * (2 * Real.pi) := by
    have h : Periodic (fun u => r u - u) (2 * Real.pi) := fun u => by
      simp only [hr]
      ring
    linarith [h.int_mul m u]
  have hra : r a = a ∧ r b = b := by
    constructor <;> refine hri _ fun m hm => ?_
    · have h : (0 : ℝ) < m := pos_of_mul_pos_left (by linarith [hm.1]) hT.le
      have h' : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith [hm.2]
    · have h : (m : ℝ) < 0 := neg_of_mul_neg_left (by linarith [hm.2]) hT.le
      have h' : (m + 1 : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith [hm.1]
  refine ⟨fun k => if k = i then r else .refl ℝ, fun k u => ?_, ?_, fun k u h => ?_⟩
  · dsimp only
    split_ifs
    exacts [hr u, rfl]
  · rintro _ u ⟨rfl, m, hu⟩
    simp only [if_true]
    refine ⟨⟨rfl, m, ?_⟩, ?_⟩
    · rw [← hrm]
      exact ⟨hra.1.symm.trans_lt (r.strictMono hu.1), (r.strictMono hu.2).trans_eq hra.2⟩
    · rw [← hq.int_mul m, ← hp.int_mul m u, ← hrm, hrf (Ioo_subset_Icc_self hu)]
      exact (hm _ (Ioo_subset_Icc_self hu)).2
  · dsimp only
    split_ifs with hk
    exacts [hri u fun m hm => h ⟨hk, m, hm⟩, rfl]

end Published3.Links.FingerMoves
