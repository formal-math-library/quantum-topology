import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Leg

/-!
# Where the shadows of the legs cross

Seen from the eye the strands of the legs cross only in the steps of the sorting, where the entry
wanted next meets each entry it passes exactly once, transversally and behind it.

## Main definitions

* `Canon.ChainMail.legShadow`: the horizontal place of a strand of a leg at a height.

## Main results

* `Canon.ChainMail.contDiff_legShadow`, `Canon.ChainMail.contDiff_legLift`;
* `Canon.ChainMail.exists_step_of_legShadow_eq`, `Canon.ChainMail.step_unique`: two strands cross
  only in the step in which one passes the other;
* `Canon.ChainMail.existsUnique_legShadow_eq`, `Canon.ChainMail.exists_legShadow_deriv_neg`,
  `Canon.ChainMail.legLift_add_lt`: there they cross once, transversally, the wanted one below;
* `Canon.ChainMail.crossing_lt_iff`: the order of the crossings of one step.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace Canon.ChainMail

variable {β : Type*} [DecidableEq β] (L L' : List β)

/-- The horizontal place of the strand with the disc coordinate `u` in a leg at height `h`. -/
def legShadow (x : β) (u h : ℝ) : ℝ := legCentre L L' x h + legScale L x h * u

variable {L L'}

theorem legPoint_apply_zero (x : β) (h u v : ℝ) :
    legPoint L L' x h u v 0 = legShadow L L' x u h := by
  simp [legPoint, legShadow]

theorem contDiff_uprightShare : ContDiff ℝ ∞ uprightShare :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_slideShare (k : ℕ) : ContDiff ℝ ∞ (slideShare k) :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_liftShare (k : ℕ) : ContDiff ℝ ∞ (liftShare k) :=
  (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_legCentre (x : β) : ContDiff ℝ ∞ (legCentre L L' x) := by
  have := contDiff_uprightShare
  unfold legCentre
  exact (((contDiff_const.sub this).mul (by fun_prop)).add (this.mul contDiff_const)).add
    (contDiff_const.mul (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_slideShare k)))

theorem contDiff_legLift (x : β) : ContDiff ℝ ∞ (legLift L L' x) := by
  classical
  unfold legLift
  refine contDiff_const.mul (ContDiff.sum fun k _ => ?_)
  split_ifs
  exacts [contDiff_liftShare k, contDiff_const]

theorem contDiff_legScale (x : β) : ContDiff ℝ ∞ (legScale L x) := by
  unfold legScale
  exact ((contDiff_const.sub contDiff_uprightShare).mul contDiff_const).add contDiff_uprightShare

theorem contDiff_legShadow (x : β) (u : ℝ) : ContDiff ℝ ∞ (legShadow L L' x u) :=
  (contDiff_legCentre x).add ((contDiff_legScale x).mul contDiff_const)

theorem abs_legScale_mul_le (x : β) (h : ℝ) {u : ℝ} (hu : |u| ≤ 1 / 8) :
    |legScale L x h * u| ≤ 1 / 8 := by
  obtain ⟨w₀, w₁⟩ := legScale_mem (L := L) x h
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ legScale L x h)]
  nlinarith [abs_nonneg u]

/-- Inside a leg the shadows of different strands are apart. -/
theorem legShadow_inj {x : β} {h u u' : ℝ} : legShadow L L' x u h = legShadow L L' x u' h ↔
    u = u' := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have hw : 0 < legScale L x h := by linarith [(legScale_mem (L := L) x h).1]
  exact mul_left_cancel₀ hw.ne' (add_left_cancel e)

theorem strictMonoOn_slideShare (k : ℕ) :
    StrictMonoOn (slideShare k) (Icc (stepStart k + 1 / 4) (stepStart k + 3 / 4)) :=
  fun a ha b hb hab => smoothTransition_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

theorem deriv_slideShare_pos {k : ℕ} {h : ℝ}
    (hh : h ∈ Ioo (stepStart k + 1 / 4) (stepStart k + 3 / 4)) : 0 < deriv (slideShare k) h := by
  have hd : DifferentiableAt ℝ smoothTransition (2 * (h - stepStart k) - 1 / 2) :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
  have := hd.hasDerivAt.comp h
    ((((hasDerivAt_id h).sub_const (stepStart k)).const_mul 2).sub_const (1 / 2))
  rw [show slideShare k = smoothTransition ∘ fun x => 2 * (id x - stepStart k) - 1 / 2 from rfl,
    this.deriv]
  exact mul_pos (deriv_smoothTransition_pos (by linarith [hh.1]) (by linarith [hh.2])) (by norm_num)

variable (hp : L.Perm L') (hn : L'.Nodup)
include hp

/-- In a step the shadow of a strand moves between two places. -/
theorem legShadow_of_mem_step (x : β) {m : ℕ} {h : ℝ} (h₀ : stepStart m ≤ h)
    (h₁ : h < stepStart m + 1) (u : ℝ) :
    legShadow L L' x u h = 16 * ((slot L L' m x : ℝ) +
      ((slot L L' (m + 1) x : ℝ) - slot L L' m x) * slideShare m h) + u := by
  have : uprightShare h = 1 := smoothTransition.one_of_one_le (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [stepStart] at h₀; linarith)
  rw [legShadow, legCentre_of_mem_step hp x h₀ h₁, legScale, this]
  ring

include hn

/-- The shadows of the wanted entry and of one it passes meet where the share of the move has a
certain value. -/
theorem legShadow_eq_iff {m : ℕ} (hm : m < L'.length) {y : β} (hy : y ∈ L)
    (py : IsPassed L L' m y) {h : ℝ} (h₀ : stepStart m ≤ h) (h₁ : h < stepStart m + 1)
    (u u' : ℝ) :
    legShadow L L' L'[m] u h = legShadow L L' y u' h ↔
      16 * ((slot L L' m L'[m] : ℝ) - m + 1) * slideShare m h =
        16 * ((slot L L' m L'[m] : ℝ) - slot L L' m y) + u - u' := by
  have hx : L'[m] ∈ L := hp.mem_iff.2 (List.getElem_mem hm)
  rw [legShadow_of_mem_step hp _ h₀ h₁, legShadow_of_mem_step hp _ h₀ h₁,
    ((slot_succ hp hn hm hx).1 rfl).2.1, (slot_succ hp hn hm hy).2.1 py]
  push_cast
  constructor <;> intro e <;> linarith

/-- In a step a leg that is not passed meets a passed one only if it is the one wanted. -/
theorem eq_wanted_of_legShadow_eq {m : ℕ} {x y : β} (hx : x ∈ L) (hy : y ∈ L)
    (px : ¬IsPassed L L' m x) (py : IsPassed L L' m y) (hm : m < L'.length) {h : ℝ}
    (h₀ : stepStart m ≤ h) (h₁ : h < stepStart m + 1) {u u' : ℝ} (hu : |u| ≤ 1 / 8)
    (hu' : |u'| ≤ 1 / 8) (e : legShadow L L' x u h = legShadow L L' y u' h) : x = L'[m] := by
  by_contra ex
  obtain ⟨s₀, side⟩ := (slot_succ hp hn hm hx).2.2 ex px
  have hsy := (slot_succ hp hn hm hy).2.1 py
  rw [legShadow_of_mem_step hp _ h₀ h₁, legShadow_of_mem_step hp _ h₀ h₁, s₀, hsy] at e
  push_cast at e
  obtain ⟨_, a₀, a₁⟩ := py
  have : (m : ℝ) ≤ slot L L' m y := by exact_mod_cast a₀
  have : (slot L L' m y : ℝ) + 1 ≤ slot L L' m L'[m] := by exact_mod_cast a₁
  have s₁ := smoothTransition.nonneg (2 * (h - stepStart m) - 1 / 2)
  have s₂ := smoothTransition.le_one (2 * (h - stepStart m) - 1 / 2)
  simp only [slideShare] at e
  obtain ⟨b₀, b₁⟩ := abs_le.1 hu
  obtain ⟨c₀, c₁⟩ := abs_le.1 hu'
  rcases side with side | side
  · have : (slot L L' m x : ℝ) + 1 ≤ m := by exact_mod_cast side
    linarith
  · have : (slot L L' m L'[m] : ℝ) + 1 ≤ slot L L' m x := by exact_mod_cast side
    linarith

/-- Shadows of two legs meet only inside a step, where one is wanted and passes the other. -/
theorem exists_step_of_legShadow_eq {x y : β} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) {h u u' : ℝ}
    (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8) (hh : 3 / 2 ≤ h)
    (e : legShadow L L' x u h = legShadow L L' y u' h) :
    ∃ (m : ℕ) (hm : m < L'.length), h ∈ Ioo (stepStart m + 1 / 4) (stepStart m + 3 / 4) ∧
      ((x = L'[m] ∧ IsPassed L L' m y) ∨ (y = L'[m] ∧ IsPassed L L' m x)) := by
  have hc : |legCentre L L' x h - legCentre L L' y h| ≤ 1 / 4 := by
    have a := abs_le.1 (abs_legScale_mul_le (L := L) x h hu)
    have b := abs_le.1 (abs_legScale_mul_le (L := L) y h hu')
    simp only [legShadow] at e
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hl := (leg_separated hp hn hx hy hxy hh).resolve_left (not_lt.2 hc)
  have h25 : 25 ≤ h := by
    by_contra hlt
    rw [legLift_eq_zero x (not_le.1 hlt).le, legLift_eq_zero y (not_le.1 hlt).le] at hl
    norm_num at hl
  obtain ⟨m, h₀, h₁⟩ : ∃ m : ℕ, stepStart m ≤ h ∧ h < stepStart m + 1 :=
    ⟨⌊h - 25⌋₊, by simp only [stepStart]; linarith [Nat.floor_le (show 0 ≤ h - 25 by linarith)],
      by simp only [stepStart]; linarith [Nat.lt_floor_add_one (h - 25)]⟩
  rw [legLift_of_mem_step x h₀ h₁, legLift_of_mem_step y h₀ h₁] at hl
  have one : IsPassed L L' m x ∧ ¬IsPassed L L' m y ∨ ¬IsPassed L L' m x ∧ IsPassed L L' m y := by
    by_cases px : IsPassed L L' m x <;> by_cases py : IsPassed L L' m y
    · norm_num [px, py] at hl
    · exact .inl ⟨px, py⟩
    · exact .inr ⟨px, py⟩
    · norm_num [px, py] at hl
  have hm : m < L'.length := by
    rcases one with ⟨⟨hm, -⟩, -⟩ | ⟨-, ⟨hm, -⟩⟩ <;> exact hm
  have pair : (x = L'[m] ∧ IsPassed L L' m y) ∨ (y = L'[m] ∧ IsPassed L L' m x) := by
    rcases one with ⟨px, py⟩ | ⟨px, py⟩
    · exact .inr ⟨eq_wanted_of_legShadow_eq hp hn hy hx py px hm h₀ h₁ hu' hu e.symm, px⟩
    · exact .inl ⟨eq_wanted_of_legShadow_eq hp hn hx hy px py hm h₀ h₁ hu hu' e, py⟩
  refine ⟨m, hm, ?_, pair⟩
  obtain ⟨a₀, a₁⟩ := abs_le.1 hu
  obtain ⟨b₀, b₁⟩ := abs_le.1 hu'
  have share : slideShare m h ∈ Ioo (0 : ℝ) 1 := by
    rcases pair with ⟨rfl, pz⟩ | ⟨rfl, pz⟩
    · have e' := (legShadow_eq_iff hp hn hm hy pz h₀ h₁ u u').1 e
      obtain ⟨_, p₀, p₁⟩ := pz
      have : (m : ℝ) ≤ slot L L' m y := by exact_mod_cast p₀
      have : (slot L L' m y : ℝ) + 1 ≤ slot L L' m L'[m] := by exact_mod_cast p₁
      constructor <;> nlinarith
    · have e' := (legShadow_eq_iff hp hn hm hx pz h₀ h₁ u' u).1 e.symm
      obtain ⟨_, p₀, p₁⟩ := pz
      have : (m : ℝ) ≤ slot L L' m x := by exact_mod_cast p₀
      have : (slot L L' m x : ℝ) + 1 ≤ slot L L' m L'[m] := by exact_mod_cast p₁
      constructor <;> nlinarith
  constructor
  · by_contra hle
    exact share.1.ne' (slideShare_eq_zero (not_lt.1 hle))
  · by_contra hle
    exact share.2.ne (slideShare_eq_one (not_lt.1 hle))

omit hp in
/-- A pair of entries has at most one step in which one passes the other. -/
theorem step_unique {m k : ℕ} (hm : m < L'.length) (hk : k < L'.length) {y : β}
    (py : IsPassed L L' m y)
    (h : (L'[k] = L'[m] ∧ IsPassed L L' k y) ∨ (L'[k] = y ∧ IsPassed L L' k L'[m])) : k = m := by
  rcases h with ⟨h, -⟩ | ⟨hy, pm⟩
  · exact hn.getElem_inj_iff.1 h
  have placed : ∀ {i j : ℕ} (hi : i < L'.length), i < j → slot L L' j L'[i] < j := by
    intro i j hi hij
    have hmem : L'[i] ∈ L'.take j :=
      List.mem_take_iff_getElem.2 ⟨i, lt_min hij hi, rfl⟩
    have := List.idxOf_lt_length_iff.2 hmem
    rw [slot, sortedRow, List.idxOf_append_of_mem hmem]
    exact this.trans_le (List.length_take_le _ _)
  rcases lt_trichotomy k m with hkm | rfl | hkm
  · have := placed hk hkm
    rw [hy] at this
    obtain ⟨_, p₀, -⟩ := py
    omega
  · rfl
  · have := placed hm hkm
    obtain ⟨_, p₀, -⟩ := pm
    omega

/-- The wanted strand and one it passes meet exactly once. -/
theorem existsUnique_legShadow_eq {m : ℕ} (hm : m < L'.length) {y : β} (hy : y ∈ L)
    (py : IsPassed L L' m y) {u u' : ℝ} (hu : |u| ≤ 1 / 8) (hu' : |u'| ≤ 1 / 8) :
    ∃! h, 3 / 2 ≤ h ∧ legShadow L L' L'[m] u h = legShadow L L' y u' h := by
  set W := (slot L L' m L'[m] : ℝ) - m + 1
  set c := (16 * ((slot L L' m L'[m] : ℝ) - slot L L' m y) + u - u') / (16 * W)
  obtain ⟨a₀, a₁⟩ := abs_le.1 hu
  obtain ⟨b₀, b₁⟩ := abs_le.1 hu'
  obtain ⟨_, p₀, p₁⟩ := id py
  have : (m : ℝ) ≤ slot L L' m y := by exact_mod_cast p₀
  have : (slot L L' m y : ℝ) + 1 ≤ slot L L' m L'[m] := by exact_mod_cast p₁
  have hW : 0 < 16 * W := by simp only [W]; linarith
  have hc : c ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hW, by rw [div_lt_one hW]; simp only [W]; linarith⟩
  obtain ⟨h, ⟨h₀, h₁⟩, hh⟩ := intermediate_value_Icc (a := stepStart m + 1 / 4)
    (b := stepStart m + 3 / 4) (by linarith) (contDiff_slideShare m).continuous.continuousOn
    (show c ∈ Icc (slideShare m (stepStart m + 1 / 4)) (slideShare m (stepStart m + 3 / 4)) by
      rw [slideShare_eq_zero le_rfl, slideShare_eq_one le_rfl]
      exact Ioo_subset_Icc_self hc)
  have h3 : 3 / 2 ≤ h := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    simp only [stepStart] at h₀
    linarith
  refine ⟨h, ⟨h3, (legShadow_eq_iff hp hn hm hy py (by linarith) (by linarith) u u').2 ?_⟩, ?_⟩
  · rw [hh]
    exact mul_div_cancel₀ _ hW.ne'
  intro h' ⟨h3', e⟩
  have hx : L'[m] ∈ L := hp.mem_iff.2 (List.getElem_mem hm)
  have hxy : L'[m] ≠ y := fun e => by rw [e] at p₁; omega
  obtain ⟨k, hk, hwin, hpair⟩ := exists_step_of_legShadow_eq hp hn hx hy hxy hu hu' h3' e
  obtain rfl : k = m := step_unique hn hm hk py
    (hpair.imp (fun q => ⟨q.1.symm, q.2⟩) fun q => ⟨q.1.symm, q.2⟩)
  have e' :=
    (legShadow_eq_iff hp hn hm hy py (by linarith [hwin.1]) (by linarith [hwin.2]) u u').1 e
  refine (strictMonoOn_slideShare k).injOn (Ioo_subset_Icc_self hwin) ⟨h₀, h₁⟩ ?_
  rw [hh, eq_div_iff hW.ne', mul_comm]
  exact e'

/-- Where they meet the wanted strand moves to the left across the passed one. -/
theorem exists_legShadow_deriv_neg {m : ℕ} (hm : m < L'.length) {y : β} (hy : y ∈ L)
    (py : IsPassed L L' m y) {h : ℝ} (hh : h ∈ Ioo (stepStart m + 1 / 4) (stepStart m + 3 / 4))
    (u u' : ℝ) :
    ∃ d < 0, HasDerivAt (fun t => legShadow L L' L'[m] u t - legShadow L L' y u' t) d h := by
  have hx : L'[m] ∈ L := hp.mem_iff.2 (List.getElem_mem hm)
  obtain ⟨_, p₀, p₁⟩ := id py
  have hpos : (0 : ℝ) < 16 * ((slot L L' m L'[m] : ℝ) - m + 1) := by
    have : (m : ℝ) ≤ slot L L' m L'[m] := by exact_mod_cast (Nat.le_of_lt (p₀.trans_lt p₁))
    linarith
  refine ⟨_, mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) (deriv_slideShare_pos hh), ?_⟩
  refine (((((contDiff_slideShare m).differentiable (by simp)) h).hasDerivAt.const_mul
    (-(16 * ((slot L L' m L'[m] : ℝ) - m + 1)))).const_add
      (16 * ((slot L L' m L'[m] : ℝ) - slot L L' m y) + u - u')).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hh.1 hh.2] with t ht
  rw [legShadow_of_mem_step hp _ (by linarith [ht.1]) (by linarith [ht.2]),
    legShadow_of_mem_step hp _ (by linarith [ht.1]) (by linarith [ht.2]),
    ((slot_succ hp hn hm hx).1 rfl).2.1, (slot_succ hp hn hm hy).2.1 py]
  push_cast
  ring

/-- Where they meet the passed strand is nearer the eye. -/
theorem legLift_add_lt {m : ℕ} (hm : m < L'.length) {y : β} (py : IsPassed L L' m y) {h : ℝ}
    (hh : h ∈ Ioo (stepStart m + 1 / 4) (stepStart m + 3 / 4)) {v v' : ℝ} (hv : |v| ≤ 1 / 8)
    (hv' : |v'| ≤ 1 / 8) : legLift L L' L'[m] h + v < legLift L L' y h + v' := by
  have hx : L'[m] ∈ L := hp.mem_iff.2 (List.getElem_mem hm)
  rw [legLift_of_mem_step _ (by linarith [hh.1]) (by linarith [hh.2]),
    legLift_of_mem_step _ (by linarith [hh.1]) (by linarith [hh.2]), if_pos py,
    if_neg ((slot_succ hp hn hm hx).1 rfl).2.2, liftShare_eq_one hh.1.le hh.2.le]
  linarith [(abs_le.1 hv).2, (abs_le.1 hv').1]

/-- In one step a meeting is earlier exactly when it is further to the right in the order given by
the places and disc coordinates before the step. -/
theorem crossing_lt_iff {m : ℕ} (hm : m < L'.length) {y y' : β} (hy : y ∈ L) (hy' : y' ∈ L)
    (py : IsPassed L L' m y) (py' : IsPassed L L' m y') {h h' a a' b b' : ℝ}
    (hh : h ∈ Ioo (stepStart m + 1 / 4) (stepStart m + 3 / 4))
    (hh' : h' ∈ Ioo (stepStart m + 1 / 4) (stepStart m + 3 / 4))
    (e : legShadow L L' L'[m] a h = legShadow L L' y b h)
    (e' : legShadow L L' L'[m] a' h' = legShadow L L' y' b' h') :
    h < h' ↔ 16 * (slot L L' m y' : ℝ) + b' - a' < 16 * (slot L L' m y : ℝ) + b - a := by
  have q := (legShadow_eq_iff hp hn hm hy py (by linarith [hh.1]) (by linarith [hh.2]) a b).1 e
  have q' :=
    (legShadow_eq_iff hp hn hm hy' py' (by linarith [hh'.1]) (by linarith [hh'.2]) a' b').1 e'
  obtain ⟨_, p₀, p₁⟩ := id py
  have hpos : (0 : ℝ) < 16 * ((slot L L' m L'[m] : ℝ) - m + 1) := by
    have : (m : ℝ) ≤ slot L L' m L'[m] := by exact_mod_cast (Nat.le_of_lt (p₀.trans_lt p₁))
    linarith
  rw [← (strictMonoOn_slideShare m).lt_iff_lt (Ioo_subset_Icc_self hh) (Ioo_subset_Icc_self hh'),
    ← mul_lt_mul_iff_right₀ hpos, q, q']
  constructor <;> intro e <;> linarith

end Canon.ChainMail

end
