/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.CouponMove
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Threading

/-!
# Coupons between two arcs

The middle line of a coupon with one arc on each base continues these arcs, with their framing.

## Main definitions

* `Supplements.GraphHQFT.threads`: the arcs and the middle lines of some coupons.

## Main results

* `Supplements.GraphHQFT.isFramedBy_threading`: the coupon is framed by both arcs.
-/

open Set Topology Filter Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT (RibbonGraph velocity within joint)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

variable {V : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {B : Set (Fin Γ.coupons)}
  {c : Fin Γ.coupons}

/-- Beyond its bases, a coupon with one arc on each base continues into these arcs. -/
theorem eventually_exists_arc_eq_coupon (hc : ∀ top, (Γ.legs c top).length = 1) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (1 / 2, t₀, 0), p.2.1 ∉ Icc (0 : ℝ) 1 →
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, (s = 1 / 2 ↔ p.1 = 1 / 2) ∧
        ∀ z ∈ Icc (-1 : ℝ) 1, Γ.coupon c (p.1, p.2.1, z) = Γ.arc r (s, t, z) := by
  obtain ht | ⟨top, rfl⟩ : t₀ ∈ Ioo (0 : ℝ) 1 ∨ ∃ top, t₀ = level top := by
    obtain h | h := ht₀.1.eq_or_lt
    · exact .inr ⟨false, h.symm⟩
    obtain h' | h' := ht₀.2.eq_or_lt
    · exact .inr ⟨true, h'⟩
    · exact .inl ⟨h, h'⟩
  · filter_upwards [(isOpen_Ioo.preimage (f := fun p : ℝ × ℝ × ℝ => p.2.1)
      (by fun_prop)).mem_nhds ht] with p hp h using (h (Ioo_subset_Icc_self hp)).elim
  let i : Fin (Γ.legs c top).length := ⟨0, by rw [hc]; norm_num⟩
  obtain ⟨δ, hδ, H⟩ := Γ.arc_eq_coupon c top i
  obtain ⟨⟨r, e⟩, hi⟩ : ∃ a, (Γ.legs c top).get i = a := ⟨_, rfl⟩
  replace H : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
      Γ.arc r (s, level e + t, z) = Γ.coupon c (joint 1 0 e top s t z) := fun s hs z hz t ht => by
    simpa only [hi, hc] using H s hs z hz t ht
  have hnear : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (1 / 2, level top, 0), |p.1 - 1 / 2| < 1 / 6 ∧
      |p.2.1 - level top| < min δ 1 := by
    refine ((isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.1 - 1 / 2|) (by fun_prop)
      continuous_const).inter (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.2.1 - level top|)
        (by fun_prop) continuous_const)).mem_nhds ⟨?_, ?_⟩
    · norm_num
    · simpa using hδ
  filter_upwards [hnear] with p ⟨h₁, h₂⟩ hp
  obtain ⟨h₂, h₃⟩ := lt_min_iff.1 h₂
  rw [abs_lt] at h₁ h₂ h₃
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t| < δ → level e + t ∈ Ioo (0 : ℝ) 1 →
      (s = 1 / 2 ↔ p.1 = 1 / 2) → (∀ z, joint 1 0 e top s t z = (p.1, p.2.1, z)) →
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, (s = 1 / 2 ↔ p.1 = 1 / 2) ∧
        ∀ z ∈ Icc (-1 : ℝ) 1, Γ.coupon c (p.1, p.2.1, z) = Γ.arc r (s, t, z) :=
    fun s hs t ht ht' h h' => ⟨r, s, hs, _, ht', h, fun z hz => by rw [H s hs z hz t ht, h']⟩
  have hp' : cond top (1 < p.2.1) (p.2.1 < 0) := by
    by_contra h
    cases top <;> simp [level] at h h₃ <;> exact hp ⟨by linarith, by linarith⟩
  have l₀ : level false = 0 := rfl
  have l₁ : level true = 1 := rfl
  cases e <;> cases top <;> simp only [l₀, l₁, cond_true, cond_false] at hp' h₂ h₃ key
  · refine key (2 - 3 * p.1) ⟨by linarith, by linarith⟩ (-p.2.1 / 3)
      (abs_lt.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ ?_ fun z => ?_
    · constructor <;> intro h <;> linarith
    · simp [joint, portPlace, level]; constructor <;> ring
  · refine key (3 * p.1 - 1) ⟨by linarith, by linarith⟩ ((p.2.1 - 1) / 3)
      (abs_lt.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ ?_ fun z => ?_
    · constructor <;> intro h <;> linarith
    · simp [joint, portPlace, level]; constructor <;> ring
  · refine key (3 * p.1 - 1) ⟨by linarith, by linarith⟩ (p.2.1 / 3)
      (abs_lt.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ ?_ fun z => ?_
    · constructor <;> intro h <;> linarith
    · simp [joint, portPlace, level]; constructor <;> ring
  · refine key (2 - 3 * p.1) ⟨by linarith, by linarith⟩ ((1 - p.2.1) / 3)
      (abs_lt.2 ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩ ?_ fun z => ?_
    · constructor <;> intro h <;> linarith
    · simp [joint, portPlace, level]; constructor <;> ring

/-- The points of the arcs and of the middle lines of the coupons in `B`. -/
def threads (Γ : RibbonGraph V) (B : Set (Fin Γ.coupons)) : Set V.W :=
  (⋃ r, (fun t => Γ.arc r (1 / 2, t, 0)) '' Icc (0 : ℝ) 1) ∪
    ⋃ c ∈ B, (fun t => Γ.coupon c (1 / 2, t, 0)) '' Icc (0 : ℝ) 1

theorem isClosed_threads : IsClosed (threads Γ B) := by
  have h (e : Γ.Stratum) : IsClosed ((fun t => Γ.thick e (1 / 2, t, 0)) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn ((Γ.continuousOn_thick e).comp (by fun_prop)
      fun _ ht => mem_box ht)).isClosed
  exact (isClosed_iUnion_of_finite fun r => h (.inl r)).union
    ((toFinite B).isClosed_biUnion fun c _ => h (.inr c))

theorem mem_threads {w : V.W} (h : (threading Γ B w).Nonempty) : w ∈ threads Γ B := by
  obtain ⟨v, ⟨-, r, t, ht, h, -⟩ | ⟨-, c, hc, t, ht, h, -⟩⟩ := h
  · exact .inl (mem_iUnion.2 ⟨r, t, ht, h⟩)
  · exact .inr (mem_iUnion₂.2 ⟨c, hc, t, ht, h⟩)

theorem threads_subset_support : threads Γ B ⊆ Γ.support := by
  rintro w (h | h)
  · obtain ⟨r, t, ht, h⟩ := mem_iUnion.1 h
    exact .inr (mem_iUnion.2 ⟨r, (1 / 2, t, 0), ⟨rfl, ht, rfl⟩, h⟩)
  · obtain ⟨c, -, t, ht, h⟩ := mem_iUnion₂.1 h
    exact .inl (mem_iUnion.2 ⟨c, (1 / 2, t, 0), ⟨by norm_num, ht, rfl⟩, h⟩)

/-- The box of a coupon with one arc on each base meets the framed lines in its middle line. -/
theorem exists_eq_of_mem_threads (hc : ∀ top, (Γ.legs c top).length = 1) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (h : Γ.coupon c p ∈ threads Γ B) : ∃ t ∈ Icc (0 : ℝ) 1, p = (1 / 2, t, 0) := by
  obtain h | h := h
  · obtain ⟨r, t, ht, h : Γ.arc r (1 / 2, t, 0) = Γ.coupon c p⟩ := mem_iUnion.1 h
    obtain ⟨e, top, hl, rfl⟩ := Γ.arc_coupon r c _ (mem_box ht) p hp h
    obtain ⟨i, hi⟩ := List.get_of_mem hl
    have hz := Γ.arc_level c top i (s := 1 / 2) (z := 0) (by norm_num) (by norm_num)
    rw [hi] at hz
    refine ⟨level top, RibbonGraph.level_mem top, Γ.injOn_thick (.inr c) hp
      (mem_box (RibbonGraph.level_mem top)) (h.symm.trans (hz.trans (congrArg (Γ.coupon c) ?_)))⟩
    have h₀ : (i : ℕ) = 0 := by have := i.2; have := hc top; omega
    simp only [joint, hc, h₀, portPlace]
    split_ifs <;> norm_num
  · obtain ⟨c', -, t, ht, h : Γ.coupon c' (1 / 2, t, 0) = Γ.coupon c p⟩ := mem_iUnion₂.1 h
    obtain rfl : c' = c := by_contra fun hn => disjoint_left.1 (Γ.coupon_disjoint _ _ hn)
      (mem_image_of_mem _ (mem_box ht)) (h ▸ mem_image_of_mem _ hp)
    exact ⟨t, ht, (Γ.injOn_thick (.inr c') (mem_box ht) hp h).symm⟩

/-- **A coupon between two arcs** is framed by them. -/
theorem isFramedBy_threading {B : Set (Fin Γ.coupons)}
    (hB : ∀ c ∈ B, ∀ top, (Γ.legs c top).length = 1) {c : Fin Γ.coupons} (hc : c ∈ B) :
    IsFramedBy (threading Γ B) (Γ.coupon c) where
  line := by
    rw [eventually_nhdsSet_iff_forall]
    intro t₀ ht₀
    have h := (by fun_prop : Continuous fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ)).tendsto t₀
      |>.eventually (eventually_exists_arc_eq_coupon (hB c hc) ht₀)
    filter_upwards [h] with t h
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact threading_coupon hc ht
    obtain ⟨r, s, -, t', ht', hs, h⟩ := h ht
    obtain rfl : s = 1 / 2 := hs.2 rfl
    have hv : (fun z => Γ.coupon c (1 / 2, t, z)) =ᶠ[𝓝 0] fun z => Γ.arc r (1 / 2, t', z) := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos] with z hz using h z hz
    have hv' : (velocity fun z => Γ.coupon c (1 / 2, t, z)) =
        velocity fun z => Γ.arc r (1 / 2, t', z) :=
      congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1) hv.mfderiv_eq
    rw [hv.eq_of_nhds, threading_arc (Ioo_subset_Icc_self ht'), hv']
  off := by
    rw [eventually_nhdsSet_iff_forall]
    intro p₀ hp₀
    by_cases h : Γ.coupon c p₀ ∈ threads Γ B
    · obtain ⟨t₀, ht₀, rfl⟩ := exists_eq_of_mem_threads (hB c hc) hp₀ h
      have hnear : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (1 / 2, t₀, 0), p.1 ∈ Icc (0 : ℝ) 1 ∧
          p.2.2 ∈ Icc (-1 : ℝ) 1 :=
        (continuous_fst.tendsto _ |>.eventually (Icc_mem_nhds (by norm_num) (by norm_num))).and
          ((continuous_snd.comp continuous_snd).tendsto _ |>.eventually
            (Icc_mem_nhds (by norm_num) (by norm_num)))
      filter_upwards [hnear, eventually_exists_arc_eq_coupon (hB c hc) ht₀] with p ⟨h₁, h₃⟩ h₂ hn
      by_cases hp : p.2.1 ∈ Icc (0 : ℝ) 1
      · obtain ⟨t, -, rfl⟩ := exists_eq_of_mem_threads (hB c hc) ⟨h₁, hp, h₃⟩ (mem_threads hn)
        exact ⟨rfl, rfl⟩
      · obtain ⟨r, s, hs, t, ht, hs', h⟩ := h₂ hp
        have hq : Γ.arc r (s, t, p.2.2) ∈ Γ.support :=
          h _ h₃ ▸ threads_subset_support (mem_threads hn)
        have : (s, p.2.2) = (1 / 2, 0) := by_contra fun hne =>
          Γ.arc_notMem r (p := (s, t, p.2.2)) ⟨hs, Ioo_subset_Icc_self ht, h₃⟩ ht hne hq
        exact ⟨hs'.1 (congrArg Prod.fst this), congrArg Prod.snd this⟩
    · obtain ⟨U, hU, hbU, hs, -⟩ := Γ.isThick_coupon c
      have hcont : ContinuousAt (Γ.coupon c) p₀ := hs.continuousOn.continuousAt
        (inter_mem (hU.mem_nhds (hbU hp₀)) (by simp [within]))
      filter_upwards [hcont.eventually (isClosed_threads.isOpen_compl.mem_nhds h)] with p hp hn
        using (hp (mem_threads hn)).elim

end Supplements.GraphHQFT
