/-
The stems of the corners in the cone of a profile, and strips round them which do not meet.
-/
import Canon.Lemmas.Surface.Collar.ConeAngle
import Canon.Lemmas.Surface.FatGraph.Gluing.Profile

/-!
# Stems

In the cone of the profile read from a corner, the room of the corner becomes a vertical segment,
its stem, which rises from its foot to the top level: the foot of a peak is the top of the tips,
the foot of another corner is its height.  Some corners are bases.  The strip round the stem of a
base narrows to a point at the foot, the others go on a little below it.  When the strips are
narrow enough they meet, after moving to a common line, only in the feet of bases.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.Contour.Tips.stemX`, `Surface.Contour.Tips.foot`: the stem of a corner.
* `Surface.Contour.Tips.coneX_collapsed`: the room of a corner is on its stem.
* `Surface.Contour.Tips.eventually_strips`: narrow strips do not meet.
-/

noncomputable section

open Set Filter Function
open scoped Topology Classical

namespace Surface

namespace Contour

variable {D : Type} [Finite D] {π : Equiv.Perm D} {ℓ : D → ℝ} {c : Contour π ℓ}

theorem arcStart_natCast (d : D) (n : ℕ) : arcStart π ℓ d n = arcSum π ℓ d n := by
  induction n with
  | zero => simp [arcStart_zero, arcSum]
  | succ n ih => rw [Nat.cast_succ, arcStart_add_one, ih, arcSum_succ, zpow_natCast]

namespace Tips

variable (T : c.Tips)

/-- The lowest level of the stem of a corner. -/
def foot (e : D) : ℝ :=
  if c.IsPeak e then T.top else c.height e 0

/-- The place of the stem of a corner in the cone read from the corner. -/
def stemX (H : ℝ) (e : D) : ℝ :=
  Collar.coneX (T.profile e) 0 H

/-- How much of the width of a strip is left at a level. -/
def stripWeight (base : D → Prop) (H : ℝ) (e : D) (s : ℝ) : ℝ :=
  if base e then (s - T.foot e) / (H - T.foot e) else 1

/-- The levels of a strip of the width `ε`. -/
def InStrip (base : D → Prop) (H ε : ℝ) (e : D) (s : ℝ) : Prop :=
  s ∈ Icc (if base e then T.foot e else T.foot e - ε) H

omit [Finite D] in
theorem foot_le_top (e : D) : T.foot e ≤ T.top := by
  unfold foot
  split_ifs
  exacts [le_rfl, (T.height_lt e 0).le]

omit [Finite D] in
theorem foot_nonneg (e : D) : 0 ≤ T.foot e := by
  unfold foot
  split_ifs
  exacts [(c.height_nonneg e 0).trans (T.height_lt e 0).le, c.height_nonneg e 0]

theorem profile_zero (e : D) : T.profile e 0 = T.top := by
  simpa using T.profile_corner e 0

theorem profile_room {e : D} (hp : ¬ c.IsPeak e) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    T.profile e v = c.height e 0 + (T.top - c.height e 0) * (1 - 2 * |v|) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have := T.profile_eq (d := e) (k := 0) (v := v) ⟨by linarith, by linarith⟩
  simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply] at this
  rw [this, blockHeight, c.cornerShift_of_collapsed hp hv, lift, if_neg hp,
    max_eq_right (by linarith)]

theorem profilePos_room {e : D} (hp : ¬ c.IsPeak e) {v : ℝ} (hv : |v| ≤ 1 / 2) :
    c.profilePos e v = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hv
  have := c.profilePos_eq (d := e) (k := 0) (v := v) ⟨by linarith, by linarith⟩
  simp only [Int.cast_zero, mul_zero, zero_add, zpow_zero, Equiv.Perm.one_apply,
    arcStart_zero, c.cornerShift_of_collapsed hp hv] at this
  exact this

variable {T} (hℓ : ∀ d, 0 < ℓ d) {H : ℝ} (hH : T.top < H)

include hℓ in
theorem profile_le_top (e : D) (U : ℝ) : T.profile e U ≤ T.top := by
  by_cases h : ∃ k : ℤ, U = 2 * k
  · obtain ⟨k, rfl⟩ := h
    exact (T.profile_corner e k).le
  · exact (T.profile_lt_top e (fun k hk => h ⟨k, hk⟩) hℓ).le

include hℓ hH in
theorem profile_lt (e : D) (U : ℝ) : T.profile e U < H :=
  (profile_le_top hℓ e U).trans_lt hH

include hℓ in
/-- The stem is vertical. -/
theorem coneX_stem (e : D) {s : ℝ} (hs : s ∈ Icc (T.foot e) H) :
    Collar.coneX (T.profile e) 0 s = T.stemX H e := by
  have h := T.isHeight_profile hℓ e
  have hfH : T.foot e ≤ H := hs.1.trans hs.2
  suffices hsym : ∀ t, T.foot e ≤ t → Collar.coneX (T.profile e) 0 t =
      Collar.coneX (T.profile e) 0 (T.foot e) from (hsym s hs.1).trans (hsym H hfH).symm
  intro t ht
  by_cases hp : c.IsPeak e
  · have := h.coneX_of_symmetric (c := 0) (r := 0) (a := T.foot e)
      le_rfl (T.foot_nonneg e) (fun t ht => by simp [le_antisymm ht.2 ht.1])
      (by simp [foot, hp, T.profile_zero]) ht
    simpa using this
  · have := h.coneX_of_symmetric (c := 0) (r := 1 / 2) (a := T.foot e) (by norm_num)
      (T.foot_nonneg e) (fun t ht => by
        rw [zero_sub, zero_add, T.profile_room hp (by rw [abs_neg, abs_of_nonneg ht.1]; exact ht.2),
          T.profile_room hp (by rw [abs_of_nonneg ht.1]; exact ht.2), abs_neg])
      (by rw [zero_add, T.profile_room hp (by norm_num), foot, if_neg hp]; norm_num) ht
    simpa using this

include hℓ hH in
/-- The room of a corner is on its stem. -/
theorem coneX_collapsed {e : D} {v : ℝ} (hv : |v| ≤ c.collapse e) :
    T.profile e v ∈ Icc (T.foot e) T.top ∧
      Collar.coneX (T.profile e) v (T.profile e v) = T.stemX H e := by
  by_cases hp : c.IsPeak e
  · obtain rfl : v = 0 := abs_nonpos_iff.1 (by rwa [collapse, if_pos hp] at hv)
    rw [T.profile_zero]
    exact ⟨⟨T.foot_le_top e, le_rfl⟩, coneX_stem hℓ e ⟨T.foot_le_top e, hH.le⟩⟩
  rw [collapse, if_neg hp] at hv
  have hpos := T.top_sub_pos e
  have hval := T.profile_room hp hv
  have hfoot : T.foot e = c.height e 0 := if_neg hp
  have h2 : 0 ≤ 1 - 2 * |v| := by linarith
  have hmem : T.profile e v ∈ Icc (T.foot e) T.top := by
    rw [hfoot, hval]
    constructor
    · linarith [mul_nonneg hpos.le h2]
    · linarith [mul_nonneg hpos.le (abs_nonneg v)]
  refine ⟨hmem, ((T.isHeight_profile hℓ e).coneX_congr fun w hw => ?_).trans
    (coneX_stem hℓ e ⟨hmem.1, hmem.2.trans hH.le⟩)⟩
  have hwv : |w| ≤ |v| := by
    rcases mem_uIcc.1 hw with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [abs_le] <;> constructor <;>
      cases abs_cases v <;> linarith
  rw [hval, T.profile_room hp (hwv.trans hv)]
  linarith [mul_le_mul_of_nonneg_left hwv hpos.le]

include hℓ hH in
/-- The point of the room of a corner at a level, on either side. -/
theorem exists_room {e : D} {M : ℝ} (hM : M ∈ Icc (T.foot e) T.top) :
    ∃ v ∈ Icc 0 (c.collapse e), T.profile e v = M ∧ T.profile e (-v) = M ∧
      Collar.coneX (T.profile e) v M = T.stemX H e ∧
        Collar.coneX (T.profile e) (-v) M = T.stemX H e ∧
          (T.foot e < M → ¬ c.IsPeak e → v < 1 / 2) := by
  suffices hv : ∃ v ∈ Icc 0 (c.collapse e), T.profile e v = M ∧ T.profile e (-v) = M ∧
      (T.foot e < M → ¬ c.IsPeak e → v < 1 / 2) by
    obtain ⟨v, hv, h1, h2, h3⟩ := hv
    have a1 := (coneX_collapsed hℓ hH (e := e) (v := v) (by rw [abs_of_nonneg hv.1]; exact hv.2)).2
    have a2 := (coneX_collapsed hℓ hH (e := e) (v := -v)
      (by rw [abs_neg, abs_of_nonneg hv.1]; exact hv.2)).2
    rw [h1] at a1
    rw [h2] at a2
    exact ⟨v, hv, h1, h2, a1, a2, h3⟩
  by_cases hp : c.IsPeak e
  · obtain rfl : M = T.top := le_antisymm hM.2 (le_trans (if_pos hp).ge hM.1)
    exact ⟨0, ⟨le_rfl, (c.collapse_mem e).1⟩, T.profile_zero e, by rw [neg_zero, T.profile_zero],
      fun _ h => absurd hp h⟩
  have hfoot : T.foot e = c.height e 0 := if_neg hp
  have hpos := T.top_sub_pos e
  set v := (T.top - M) / (2 * (T.top - c.height e 0)) with hv
  rw [hfoot] at hM
  have hv0 : 0 ≤ v := div_nonneg (sub_nonneg.2 hM.2) (by linarith)
  have hv1 : v ≤ 1 / 2 := by rw [hv, div_le_iff₀ (by linarith)]; linarith [hM.1]
  have hval : (T.top - c.height e 0) * (1 - 2 * v) = M - c.height e 0 := by
    rw [hv]; field_simp; ring
  refine ⟨v, ⟨hv0, hv1.trans (if_neg hp).ge⟩, ?_, ?_, fun hlt _ => ?_⟩
  · rw [T.profile_room hp (by rwa [abs_of_nonneg hv0]), abs_of_nonneg hv0]
    linarith
  · rw [T.profile_room hp (by rwa [abs_neg, abs_of_nonneg hv0]), abs_neg, abs_of_nonneg hv0]
    linarith
  · rw [hfoot] at hlt
    by_contra hge
    obtain rfl' : v = 1 / 2 := le_antisymm hv1 (not_lt.1 hge)
    rw [rfl'] at hval
    linarith

include hℓ in
/-- The stem of a later corner in the cone read from an earlier one. -/
theorem coneX_later (e : D) (n : ℤ) (v : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Collar.coneX (T.profile e) (2 * n + v) s =
      Collar.coneX (T.profile ((π ^ n) e)) v s + 2 * n * s := by
  rw [show T.profile ((π ^ n) e) = fun U => T.profile e (U + 2 * n) from
      funext (T.profile_zpow e n), (T.isHeight_profile hℓ e).coneX_translate _ _ hs,
    add_comm v]
  ring

variable {base : D → Prop} (hsep : ∀ e e', ¬ c.IsPeak e → ¬ c.IsPeak e' → ¬ (base e ∧ base e') →
  c.Rel (e, 0) (e', 0) → e = e')
  (hend : ∀ e, ¬ base e → ¬ c.IsPeak e → c.height e 0 ≠ 0)

include hℓ hH in
/-- Above the feet a later stem is right of the earlier one. -/
theorem stem_le (e : D) {n : ℕ} (hn : 0 < n) {M : ℝ}
    (hM : M ∈ Icc (max (T.foot e) (T.foot ((π ^ (n : ℤ)) e))) T.top) :
    T.stemX H e ≤ T.stemX H ((π ^ (n : ℤ)) e) + 2 * n * M := by
  obtain ⟨v, hv, -, -, hx, -⟩ := exists_room hℓ hH (e := e) ⟨(le_max_left _ _).trans hM.1, hM.2⟩
  obtain ⟨v', hv', -, -, -, hx', -⟩ := exists_room hℓ hH (e := (π ^ (n : ℤ)) e)
    ⟨(le_max_right _ _).trans hM.1, hM.2⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 ≤ M := (T.foot_nonneg e).trans ((le_max_left _ _).trans hM.1)
  have := (T.isHeight_profile hℓ e).coneX_mono (u := v) (v := 2 * ((n : ℤ) : ℝ) + -v')
    (by push_cast; linarith [hv.2, hv'.2, (c.collapse_mem e).2,
      (c.collapse_mem ((π ^ (n : ℤ)) e)).2]) hM0
  rw [coneX_later hℓ e n (-v') hM0, hx, hx'] at this
  exact_mod_cast this

include hℓ hH hsep hend in
/-- Where two feet are not both of bases at one level the later stem is strictly to the right. -/
theorem stem_lt (e : D) {n : ℕ} (hn : 0 < n)
    (h : ¬ (base e ∧ base ((π ^ (n : ℤ)) e) ∧ T.foot e = T.foot ((π ^ (n : ℤ)) e))) :
    T.stemX H e < T.stemX H ((π ^ (n : ℤ)) e) +
      2 * n * max (T.foot e) (T.foot ((π ^ (n : ℤ)) e)) := by
  set e' := (π ^ (n : ℤ)) e with he'
  set M := max (T.foot e) (T.foot e')
  have hMt : M ≤ T.top := max_le (T.foot_le_top e) (T.foot_le_top e')
  refine (stem_le hℓ hH e hn (M := M) ⟨le_rfl, hMt⟩).lt_of_ne fun heq => ?_
  obtain ⟨v, hv, hvM, -, hx, -, hlt⟩ :=
    exists_room hℓ hH (e := e) (M := M) ⟨le_max_left _ _, hMt⟩
  obtain ⟨v', hv', -, hvM', -, hx', hlt'⟩ :=
    exists_room hℓ hH (e := e') (M := M) ⟨le_max_right _ _, hMt⟩
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM0 : 0 ≤ M := (T.foot_nonneg e).trans (le_max_left _ _)
  have hvv : v ≤ 1 / 2 ∧ v' ≤ 1 / 2 :=
    ⟨hv.2.trans (c.collapse_mem e).2, hv'.2.trans (c.collapse_mem e').2⟩
  have hI := T.isHeight_profile hℓ e
  have hu' : T.profile e (2 * n + -v') = M := by
    rw [add_comm, ← hvM', he', T.profile_zpow]
    simp
  obtain ⟨-, -, hb⟩ := ((hI.coneX_eq_iff hvM.le hu'.le).1 (by
    rw [hx, show (2 * (n : ℝ)) = 2 * ((n : ℤ) : ℝ) by simp, coneX_later hℓ e n (-v') hM0]
    rw [hx']
    simpa [he'] using heq)).resolve_left (by intro e0; linarith [hvv.1, hvv.2, hv.1, hv'.1])
  rw [uIcc_of_le (by linarith [hvv.1, hvv.2, hv.1, hv'.1])] at hb
  -- both are no peaks and have the foot at the level
  have nopeak : ¬ c.IsPeak e ∧ ¬ c.IsPeak e' := by
    by_contra hne
    have hMtop : M = T.top := by
      refine le_antisymm hMt ?_
      rcases not_and_or.1 hne with hp | hp
      · exact le_trans (if_pos (not_not.1 hp)).ge (le_max_left _ _)
      · exact le_trans (if_pos (not_not.1 hp)).ge (le_max_right _ _)
    have := hb 1 ⟨by linarith, by linarith⟩
    rw [hMtop] at this
    exact this.not_gt (T.profile_lt_top e (fun k hk => by
      have h2 : (2 : ℤ) * k = 1 := by exact_mod_cast hk.symm
      omega) hℓ)
  obtain ⟨hp, hp'⟩ := nopeak
  have hA : T.foot e = M := by
    refine le_antisymm (le_max_left _ _) (not_lt.1 fun hlt0 => ?_)
    have hv2 := hlt hlt0 hp
    have := hb (1 / 2) ⟨hv2.le, by linarith⟩
    have hf : T.foot e = c.height e 0 := if_neg hp
    rw [T.profile_room hp (by norm_num), ← hf] at this
    norm_num at this
    linarith
  have hA' : T.foot e' = M := by
    refine le_antisymm (le_max_right _ _) (not_lt.1 fun hlt0 => ?_)
    have hv2 := hlt' hlt0 hp'
    have := hb (2 * n + -(1 / 2)) ⟨by linarith, by linarith⟩
    have hf : T.foot e' = c.height e' 0 := if_neg hp'
    rw [show (2 : ℝ) * n + -(1 / 2) = -(1 / 2) + 2 * ((n : ℤ) : ℝ) by push_cast; ring,
      ← T.profile_zpow, ← he', T.profile_room hp' (by norm_num), ← hf] at this
    norm_num at this
    linarith
  have hnb : ¬ (base e ∧ base e') := fun hb' => h ⟨hb'.1, hb'.2, hA.trans hA'.symm⟩
  have hM1 : 0 < M := by
    rcases not_and_or.1 hnb with hb' | hb'
    · rw [← hA, show T.foot e = c.height e 0 from if_neg hp]
      exact lt_of_le_of_ne (c.height_nonneg _ _) (hend e hb' hp).symm
    · rw [← hA', show T.foot e' = c.height e' 0 from if_neg hp']
      exact lt_of_le_of_ne (c.height_nonneg _ _) (hend e' hb' hp').symm
  -- so the corners are identified
  have hrel : c.Rel (e, 0) (e', 0) := by
    have hl := T.lineRel_of_tie hℓ (d := e) (U := v) (V := 2 * n + -v') (hvM.trans hu'.symm)
      (by
        rw [uIcc_of_le (by linarith [hvv.1, hvv.2, hv.1, hv'.1]), hvM]
        exact hb)
    rw [profilePos_room hp (by rw [abs_of_nonneg hv.1]; exact hvv.1),
      add_comm, show (2 * (n : ℝ)) = 2 * ((n : ℤ) : ℝ) by simp, Tips.profilePos_zpow, ← he',
      profilePos_room hp' (by rw [abs_neg, abs_of_nonneg hv'.1]; exact hvv.2), add_zero,
      arcStart_natCast] at hl
    exact LiesAt.rel hℓ (a := (e, 0)) (b := (e', 0)) (liesAt_self ⟨le_rfl, (hℓ e).le⟩)
      ⟨n, 0, by rw [he', zpow_natCast], ⟨le_rfl, (hℓ e').le⟩, by simp⟩ hl
  have hee : e = e' := hsep e e' hp hp' hnb hrel
  -- a zero lies between the corner and its copy
  obtain ⟨z, hz⟩ := hI.exists_zero
  have hper : Periodic (T.profile e) (2 * n) := fun U => by
    conv_rhs => rw [hee, he', T.profile_zpow]
    simp
  obtain ⟨y, hy, hyz⟩ := hper.exists_mem_Ico (by linarith) z (-(1 / 2))
  rw [hz] at hyz
  rcases le_or_gt y (1 / 2) with hy1 | hy1
  · have := T.profile_room hp (v := y) (abs_le.2 ⟨hy.1, hy1⟩)
    have hf : T.foot e = c.height e 0 := if_neg hp
    rw [← hyz, ← hf, hA] at this
    nlinarith [T.top_sub_pos e, abs_le.2 ⟨hy.1, hy1⟩, hMt]
  · have := hb y ⟨hvv.1.trans hy1.le, by linarith [hy.2]⟩
    linarith

include hℓ hH hsep hend in
/-- **Narrow strips round the stems do not meet**, but for the feet of bases. -/
theorem eventually_strips : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ e, ¬ base e → ε < T.foot e) ∧
    ∀ e (n : ℤ), n ≠ 0 → ∀ s o o', T.InStrip base H ε e s → T.InStrip base H ε ((π ^ n) e) s →
      |o| ≤ ε → |o'| ≤ ε →
      T.stemX H e + o * T.stripWeight base H e s =
        T.stemX H ((π ^ n) e) + 2 * n * s + o' * T.stripWeight base H ((π ^ n) e) s →
      base e ∧ base ((π ^ n) e) ∧ T.foot e = s ∧ T.foot ((π ^ n) e) = s := by
  set N := orderOf π
  have small : ∀ {x : ℝ}, 0 < x → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < x := fun hx =>
    nhdsWithin_le_nhds (gt_mem_nhds hx)
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ¬ base e → ε < T.foot e := eventually_all.2 fun e => by
    by_cases hb : base e
    · exact .of_forall fun _ h => absurd hb h
    refine (small (lt_of_le_of_ne (T.foot_nonneg e) fun h0 => ?_)).mono fun _ h _ => h
    unfold foot at h0
    split_ifs at h0 with hp
    · exact ((c.height_nonneg e 0).trans_lt (T.height_lt e 0)).ne h0
    · exact hend e hb hp h0.symm
  have e2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ e, ∀ i : Fin N,
      2 * ε < T.stemX H ((π ^ ((i + 1 : ℕ) : ℤ)) e) + 2 * (i + 1 : ℕ) * H - T.stemX H e ∧
      (¬ (base e ∧ base ((π ^ ((i + 1 : ℕ) : ℤ)) e) ∧
          T.foot e = T.foot ((π ^ ((i + 1 : ℕ) : ℤ)) e)) →
        2 * ε * (N + 1) < T.stemX H ((π ^ ((i + 1 : ℕ) : ℤ)) e) +
          2 * (i + 1 : ℕ) * max (T.foot e) (T.foot ((π ^ ((i + 1 : ℕ) : ℤ)) e)) -
            T.stemX H e) := by
    refine eventually_all.2 fun e => eventually_all.2 fun i => Eventually.and ?_ ?_
    · have hlt := (T.isHeight_profile hℓ e).strictMono_top (profile_lt hℓ hH e)
        (show (0 : ℝ) < 2 * (((i + 1 : ℕ) : ℤ) : ℝ) + 0 by push_cast; positivity)
      simp only at hlt
      rw [coneX_later hℓ e _ 0 ((T.foot_nonneg e).trans ((T.foot_le_top e).trans hH.le))] at hlt
      change T.stemX H e < T.stemX H _ + _ at hlt
      push_cast at hlt ⊢
      exact (small (half_pos (sub_pos.2 hlt))).mono fun ε h => by linarith
    · by_cases hb : base e ∧ base ((π ^ ((i + 1 : ℕ) : ℤ)) e) ∧
          T.foot e = T.foot ((π ^ ((i + 1 : ℕ) : ℤ)) e)
      · exact .of_forall fun _ h => absurd hb h
      have hlt := stem_lt hℓ hH hsep hend e i.1.succ_pos hb
      refine (small (div_pos (sub_pos.2 hlt) (show (0 : ℝ) < 2 * (N + 1) by positivity))).mono
        fun ε h _ => ?_
      rw [lt_div_iff₀ (by positivity)] at h
      linarith
  filter_upwards [e1, e2, self_mem_nhdsWithin] with ε hε h2 hεpos
  refine ⟨hε, ?_⟩
  have hεpos : 0 < ε := hεpos
  -- it is enough to look forward
  suffices fwd : ∀ e (n : ℕ), 0 < n → ∀ s o o', T.InStrip base H ε e s →
      T.InStrip base H ε ((π ^ (n : ℤ)) e) s → |o| ≤ ε → |o'| ≤ ε →
      T.stemX H e + o * T.stripWeight base H e s =
        T.stemX H ((π ^ (n : ℤ)) e) + 2 * (n : ℤ) * s +
          o' * T.stripWeight base H ((π ^ (n : ℤ)) e) s →
      base e ∧ base ((π ^ (n : ℤ)) e) ∧ T.foot e = s ∧ T.foot ((π ^ (n : ℤ)) e) = s by
    intro e n hn s o o' hs hs' ho ho' heq
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hneg.le
      have hback : (π ^ (m : ℤ)) ((π ^ (-(m : ℤ))) e) = e := by
        rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
      obtain ⟨b1, b2, f1, f2⟩ := fwd ((π ^ (-(m : ℤ))) e) m (by omega) s o' o hs'
        (hback.symm ▸ hs) ho' ho (by rw [hback]; push_cast at heq ⊢; linarith)
      rw [hback] at b2 f2
      exact ⟨b2, b1, f2, f1⟩
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
      exact fwd e m (by omega) s o o' hs hs' ho ho' heq
  intro e n hn s o o' hs hs' ho ho' heq
  have hN : 0 < N := orderOf_pos π
  set i : Fin N := ⟨(n - 1) % N, Nat.mod_lt _ hN⟩
  set q := (n - 1) / N
  have hnq : n = (i + 1 : ℕ) + q * N := by
    have := Nat.mod_add_div (n - 1) N
    simp only [i, q]
    rw [mul_comm ((n - 1) / N)]
    omega
  have hsame : (π ^ ((i + 1 : ℕ) : ℤ)) e = (π ^ (n : ℤ)) e := by
    rw [zpow_natCast, zpow_natCast]
    conv_rhs => rw [hnq, pow_add, mul_comm q, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  obtain ⟨h2a, h2b⟩ := h2 e i
  rw [hsame] at h2a h2b
  set e' := (π ^ (n : ℤ)) e
  have hni : ((i + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast i.2
  have hin : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show (i + 1 : ℕ) ≤ n by omega)
  have hwt : ∀ {d}, T.InStrip base H ε d s → |T.stripWeight base H d s| ≤ 1 := by
    intro d hd
    unfold InStrip at hd
    unfold stripWeight
    split_ifs at hd ⊢ with hb
    · have : T.foot d < H := (T.foot_le_top d).trans_lt hH
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 hd.1) (sub_pos.2 this).le),
        div_le_one (sub_pos.2 this)]
      linarith [hd.2]
    · rw [abs_one]
  by_cases hb : base e ∧ base e' ∧ T.foot e = T.foot e'
  · obtain ⟨b1, b2, hf⟩ := hb
    refine ⟨b1, b2, ?_⟩
    simp only [InStrip, if_pos b1] at hs
    rcases hs.1.eq_or_lt with e0 | e0
    · exact ⟨e0, hf ▸ e0⟩
    exfalso
    have hA := stem_le hℓ hH e hn (M := T.foot e)
      ⟨max_le le_rfl hf.ge, T.foot_le_top e⟩
    have hHA : 0 < H - T.foot e := by linarith [T.foot_le_top e]
    simp only [stripWeight, if_pos b1, if_pos b2, ← hf] at heq
    set t := (s - T.foot e) / (H - T.foot e) with ht
    have ht0 : 0 < t := div_pos (sub_pos.2 e0) hHA
    have hst : s = T.foot e + t * (H - T.foot e) := by
      rw [ht, div_mul_cancel₀ _ hHA.ne']; ring
    have ht1 : t ≤ 1 := by rw [ht, div_le_one hHA]; linarith [hs.2]
    have hpos0 : 0 ≤ H := by linarith [T.foot_nonneg e]
    have hi2 := mul_le_mul_of_nonneg_right hin hpos0
    have hnum : 0 < T.stemX H e' + 2 * n * H - T.stemX H e + (o' - o) := by
      linarith [abs_le.1 ho, abs_le.1 ho']
    have hkey : (1 - t) * (T.stemX H e' + 2 * n * T.foot e - T.stemX H e) +
        t * (T.stemX H e' + 2 * n * H - T.stemX H e + (o' - o)) = 0 := by
      rw [hst] at heq
      push_cast at heq
      linear_combination -heq
    have := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hA)
    linarith [mul_pos ht0 hnum]
  · exfalso
    have hlow := h2b hb
    set M := max (T.foot e) (T.foot e')
    have hlo : ∀ {d}, T.InStrip base H ε d s → T.foot d - ε ≤ s ∧ 0 ≤ s := by
      intro d hd
      unfold InStrip at hd
      split_ifs at hd with hbd
      · exact ⟨by linarith [hd.1], (T.foot_nonneg d).trans hd.1⟩
      · exact ⟨hd.1, by linarith [hd.1, hε d hbd]⟩
    have hs0 := (hlo hs).2
    have hsM : M - ε ≤ s := by
      rw [sub_le_iff_le_add]
      exact max_le (by linarith [(hlo hs).1]) (by linarith [(hlo hs').1])
    have b1 := abs_mul o (T.stripWeight base H e s)
    have b2 := abs_mul o' (T.stripWeight base H e' s)
    have c1 := (abs_le.1 (b1.le.trans (mul_le_mul ho (hwt hs) (abs_nonneg _) hεpos.le)))
    have c2 := (abs_le.1 (b2.le.trans (mul_le_mul ho' (hwt hs') (abs_nonneg _) hεpos.le)))
    have i1 := mul_le_mul_of_nonneg_right hin hs0
    have i2 := mul_le_mul_of_nonneg_left hsM (show (0 : ℝ) ≤ (i + 1 : ℕ) by positivity)
    have i3 := mul_le_mul_of_nonneg_right hni hεpos.le
    push_cast at heq i1 i2 i3 hlow
    linarith

end Tips

end Contour

end Surface

end
