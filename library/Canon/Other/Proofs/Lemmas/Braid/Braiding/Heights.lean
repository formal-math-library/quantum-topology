import Canon.Other.Proofs.Lemmas.Braid.Braiding.Braided
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Height

/-!
# Braiding several heights over one shadow alike

A cutting of a link is a cutting of every link with the same shadow that has the same height
order over the windows, and finitely many such links are braided by one set of parameters, so that
their braided forms share the shadow and differ in height as the links do.
-/

noncomputable section

open scoped Topology ContDiff
open Set Filter Function

namespace Canon.Braiding

open Link (planeCross)

namespace Cutting

variable {L : Link} {ι : Type}

/-- On a window the shadow turns by less than any bound that the uniform continuity of the angular
momentum allows for its width. -/
theorem turn_lt_of_mem_window (C : Cutting L ι) {τ δ : ℝ}
    (hδ : ∀ i x y, |x - y| < δ → |L.turn i x - L.turn i y| < τ) (hw : C.w < δ) {k : ι} {t : ℝ}
    (ht : t ∈ Icc (C.lo k - C.w) (C.hi k + C.w)) : L.turn (C.comp k) t < τ := by
  have hlt : C.lo k < C.hi k := by linarith [C.long k, C.w_pos]
  set x := max (C.lo k) (min t (C.hi k)) with hx
  have hxmem : x ∈ Icc (C.lo k) (C.hi k) :=
    ⟨le_max_left _ _, max_le hlt.le (min_le_right _ _)⟩
  have hle : L.turn (C.comp k) x ≤ 0 :=
    (isClosed_le (L.continuous_turn _) continuous_const).closure_subset_iff.2
      (fun y hy => (C.turn_neg k y hy).le) (closure_Ioo hlt.ne ▸ hxmem)
  have hdist : |t - x| < δ := by
    refine lt_of_le_of_lt (abs_le.2 ?_) hw
    rw [hx]
    rcases le_total t (C.hi k) with h | h
    · rw [min_eq_left h]
      rcases le_total t (C.lo k) with h' | h'
      · rw [max_eq_left h']; constructor <;> linarith [ht.1, C.w_pos]
      · rw [max_eq_right h']; constructor <;> linarith [C.w_pos]
    · rw [min_eq_right h, max_eq_right hlt.le]; constructor <;> linarith [ht.2, C.w_pos]
  linarith [(abs_lt.1 (hδ (C.comp k) _ _ hdist)).2]

variable (C : Cutting L ι) (hg : L.IsGeneric) {f : Fin L.numComponents → ℝ → ℝ}
  {hf : ∀ i, ContDiff ℝ ∞ (f i)} {hp : ∀ i, Periodic (f i) 1} {hsep : L.SeparatesDoublePoints f}

/-- The cutting for other heights with the same order over the windows. -/
def withHeight (hfree : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
      ∀ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow (C.comp k) t →
        f p.1 p.2 = L.curve p.1 p.2 2 ∧ f (C.comp k) t = L.curve (C.comp k) t 2) :
    Cutting (L.withHeight hg f hf hp hsep) ι :=
  Cutting.mk C.comp C.lo C.hi C.dir C.over C.rank C.w C.w_pos C.long C.short C.rank_injective
    C.dot_pos
    (fun k t ht p hp' hne => by
      obtain ⟨e₁, e₂⟩ := hfree k t ht p hp'
      show if C.over k then f p.1 p.2 < f (C.comp k) t else f (C.comp k) t < f p.1 p.2
      rw [e₁, e₂]
      exact C.free k t ht p hp' hne)
    C.ahead_lo C.ahead_hi C.cross_ne C.turn_neg C.lo_cases C.hi_cases C.cover C.overlap C.order

variable {C hg} {e ℓ K s : ℝ} [Fintype ι]
  {hfree : ∀ k, ∀ t ∈ Icc (C.lo k - C.w) (C.hi k + C.w),
    ∀ p : Fin L.numComponents × ℝ, L.shadow p.1 p.2 = L.shadow (C.comp k) t →
      f p.1 p.2 = L.curve p.1 p.2 2 ∧ f (C.comp k) t = L.curve (C.comp k) t 2}

theorem movedShadow_withHeight (i : Fin L.numComponents) (t : ℝ) :
    (C.withHeight hg (hf := hf) (hp := hp) (hsep := hsep) hfree).movedShadow e ℓ s i t =
      C.movedShadow e ℓ s i t := rfl

theorem movedHeight_withHeight (i : Fin L.numComponents) (t : ℝ) :
    (C.withHeight hg (hf := hf) (hp := hp) (hsep := hsep) hfree).movedHeight e ℓ K s i t =
      C.movedHeight e ℓ K s i t + (f i t - L.curve i t 2) := by
  show f i t + s * C.lift e ℓ K i t = L.curve i t 2 + s * C.lift e ℓ K i t + _
  ring

omit [Fintype ι] in
/-- Away from the windows the profiles vanish. -/
theorem profile_eq_zero_of_not_mem (h : C.Admissible e ℓ) {k : ι} {t : ℝ}
    (ht : ∀ m : ℤ, t - m ∉ Icc (C.lo k - C.w) (C.hi k + C.w)) : C.profile e ℓ k t = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := h.exists_of_profile_ne_zero h0
  exact ht m ⟨by linarith [hm.1, C.w_pos], by linarith [hm.2, C.w_pos]⟩

end Cutting

/-- Finitely many cuttings with margins admit common parameters. -/
theorem exists_common_tuned {α : Type*} [Finite α] {L : α → Link} {ι : Type} [Fintype ι]
    (C : ∀ a, Cutting (L a) ι) (ρ c R : α → ℝ) (hM : ∀ a, (C a).Margins (ρ a) (c a) (R a)) :
    ∃ e ℓ K, ∀ a, (C a).Tuned (ρ a) (c a) (R a) e ℓ K := by
  have hlim : ∀ x : ℝ, Tendsto (fun e => x * e) (𝓝[>] (0 : ℝ)) (𝓝 0) := fun x =>
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero x)).mono_left nhdsWithin_le_nhds
  obtain ⟨ℓ, hℓ0, hℓ⟩ : ∃ ℓ : ℝ, 0 < ℓ ∧
      ∀ a, ℓ ≤ (C a).w / 4 ∧ 28 * ℓ * R a ^ 4 < c a ^ 2 := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun a => Eventually.and ?_ ?_)).exists
    · exact eventually_of_mem (Ioc_mem_nhdsGT (show 0 < (C a).w / 4 by linarith [(C a).w_pos]))
        fun _ h => h.2
    · exact ((hlim (28 * R a ^ 4)).eventually (gt_mem_nhds (sq_pos_of_pos (hM a).c_pos))).mono
        fun _ h => by linarith
  obtain ⟨K, hK⟩ := (eventually_all.2 fun a =>
    eventually_gt_atTop ((C a).minHeight (ρ a) (c a) (R a))).exists
  set n : ℝ := Fintype.card ι + 1
  obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ∀ a, e ≤ 1 / 24 ∧ 144 * n * e * R a ^ 4 < c a ^ 2 ∧
      ∀ k, 4 * n * e * |(C a).height K k| < c a := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (eventually_all.2 fun a => Eventually.and ?_ (Eventually.and ?_
        (eventually_all.2 fun k => ?_)))).exists
    · exact eventually_of_mem (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 24)) fun _ h => h.2
    · exact ((hlim (144 * n * R a ^ 4)).eventually (gt_mem_nhds (sq_pos_of_pos (hM a).c_pos))).mono
        fun _ h => by linarith
    · exact ((hlim (4 * n * |(C a).height K k|)).eventually (gt_mem_nhds (hM a).c_pos)).mono
        fun _ h => by linarith
  exact ⟨e, ℓ, K, fun a => ⟨⟨he0, (he a).1, hℓ0, (hℓ a).1⟩, hM a, (hℓ a).2, (he a).2.1,
    (he a).2.2, hK a⟩⟩

end Canon.Braiding

end
