import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepLevels
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepSchedule

/-!
# Clear factors of a swept line

An affine factor of large constant term is clear, and so is the line of a level without events
other than those of the turns. A line bumped about the events of one level, within a narrow band
of levels, meets the rest as lines of the band do: it is clear unless a bump has the level itself,
and then only the events of these bumps are in the way.

## Main definitions

* `Link.FarArc.windowScale`, `Link.FarArc.IsLevelWindow`.

## Main results

* `Link.FarArc.isClear_affine_of_lt`, `Link.FarArc.IsTurnPair.isClear_line`;
* `Link.FarArc.IsSweepSlope.eventually_exists_isLevelWindow`;
* `Link.FarArc.IsLevelWindow.hasSimpleZeros`, `Link.FarArc.IsLevelWindow.rest_or_event`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Canon.Link.FarArc

open Sweep

variable {L : Link} {F : L.FarArc} {a b e : ℝ}

theorem abs_apply_one_le {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t) :
    |L.curve i t 1| ≤ F.radius :=
  (PiLp.norm_apply_le (L.curve i t) 1).trans (F.norm_le_of_not_onArc h)

/-- The levels of the rest are bounded. -/
theorem abs_levelCoord_le (he : 0 ≤ e) {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t) :
    |F.levelCoord e i t| ≤ F.radius / F.height + e * F.radius := by
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hH]
    exact div_le_div_of_nonneg_right (abs_apply_one_le h) hH.le
  · rw [abs_mul, abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_left (F.abs_apply_zero_le h) he

theorem IsLevelEvent.abs_le (he : 0 ≤ e) {c : ℝ} {q : ℝ × ℝ} (h : F.IsLevelEvent e c q) :
    |c| ≤ F.radius / F.height + e * F.radius := by
  obtain ⟨i, t, ht, -, hc, -⟩ := h
  exact hc ▸ abs_levelCoord_le he ht

/-- Zeros in affine pieces are simple and away from the turns if the turns are no zeros. -/
theorem IsTurnPair.hasSimpleZeros_of_affine (hT : F.IsTurnPair a b) {A : ℝ → ℝ}
    (h : ∀ x, F.radius < |x| → A x = 0 → ∃ α β, β ≠ 0 ∧ A =ᶠ[𝓝 x] fun y => α - β * y)
    (ha : A (L.curve F.component a 0) ≠ 0) (hb : A (L.curve F.component b 0) ≠ 0) :
    F.HasSimpleZeros A := by
  intro u hu hx hA
  obtain ⟨α, β, hβ, heq⟩ := h _ hx hA
  refine ⟨?_, fun h0 => ?_⟩
  · rw [heq.deriv_eq, (((hasDerivAt_id' _).const_mul β).const_sub α).deriv]
    simpa using hβ
  · rcases (hT.deriv_eq_zero_iff u hu).1 h0 with rfl | rfl
    exacts [ha hA, hb hA]

/-- An affine factor whose constant term outweighs the slope is clear. -/
theorem isClear_affine_of_lt (hT : F.IsTurnPair a b) {α β M : ℝ} (hβ : 0 ≤ β)
    (hR : F.radius ≤ M) (ha : |L.curve F.component a 0| ≤ M)
    (hb : |L.curve F.component b 0| ≤ M) (h : F.radius / F.height + β * M < |α|) :
    F.IsClear fun x => α - β * x := by
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  have hne : ∀ x : ℝ, |x| ≤ M → F.radius / F.height < |α - β * x| := fun x hx => by
    have h₁ := abs_sub_abs_le_abs_sub α (β * x)
    rw [abs_mul, abs_of_nonneg hβ] at h₁
    linarith [mul_le_mul_of_nonneg_left hx hβ]
  have hpos : 0 ≤ F.radius / F.height := div_nonneg F.radius_pos.le hH.le
  have hne0 : ∀ x : ℝ, |x| ≤ M → α - β * x ≠ 0 := fun x hx h0 => by
    have := hne x hx
    rw [h0, abs_zero] at this
    linarith
  refine ⟨hT.hasSimpleZeros_of_affine (fun x _ h0 => ⟨α, β, fun hβ0 => ?_, .refl _ _⟩)
    (hne0 _ ha) (hne0 _ hb), fun i t ht hy => ?_⟩
  · exact hne0 0 (by simpa using F.radius_pos.le.trans hR) (by simpa [hβ0] using h0)
  · have := hne _ ((F.abs_apply_zero_le ht).trans hR)
    have hyR := abs_apply_one_le ht
    rw [hy, abs_mul, abs_of_pos hH] at hyR
    rw [div_lt_iff₀ hH] at this
    linarith [mul_comm F.height |α - β * L.curve i t 0|]

/-- Where the factor is the line of the level `ℓ` the rest is met transversally away from its
double points, unless it has an event of that level there. -/
theorem rest_or_event_of_eventuallyEq_line {A : ℝ → ℝ} {ℓ : ℝ} {i : Fin L.numComponents} {t : ℝ}
    (ht : ¬F.OnArc i t) (hy : L.curve i t 1 = F.height * A (L.curve i t 0))
    (hA : A =ᶠ[𝓝 (L.curve i t 0)] fun x => ℓ - e * x) :
    F.levelCoord e i t = ℓ ∧
      ((deriv (fun s => L.curve i s 1) t -
          F.height * deriv A (L.curve i t 0) * deriv (fun s => L.curve i s 0) t ≠ 0 ∧
        ∀ j t', ¬F.OnArc j t' → L.shadow j t' = L.shadow i t → i = j ∧ ∃ k : ℤ, t' = t + k) ∨
      F.IsLevelEvent e ℓ (L.shadow i t)) := by
  have hlev : F.levelCoord e i t = ℓ := by
    rw [levelCoord, hy, hA.eq_of_nhds, mul_div_cancel_left₀ _ F.height_ne_zero]
    ring
  refine ⟨hlev, or_iff_not_imp_right.2 fun hne => ⟨fun h0 => ?_, fun j t' hj hsh => ?_⟩⟩
  · refine hne ⟨i, t, ht, rfl, hlev, .inl ?_⟩
    rw [hA.deriv_eq, (((hasDerivAt_id' _).const_mul e).const_sub ℓ).deriv, mul_one] at h0
    rw [(F.hasDerivAt_levelCoord i t).deriv]
    field_simp [F.height_ne_zero]
    linarith
  · by_contra hs
    exact hne ⟨i, t, ht, rfl, hlev, .inr ⟨(j, t'), hj, hs, hsh⟩⟩

/-- The line of a level without events that passes by both turns is clear. -/
theorem IsTurnPair.isClear_line (hT : F.IsTurnPair a b) (he : 0 < e) {ℓ : ℝ}
    (ha : ℓ ≠ e * L.curve F.component a 0) (hb : ℓ ≠ e * L.curve F.component b 0)
    (h : ∀ q, ¬F.IsLevelEvent e ℓ q) : F.IsClear fun x => ℓ - e * x :=
  ⟨hT.hasSimpleZeros_of_affine (fun _ _ _ => ⟨ℓ, e, he.ne', .refl _ _⟩) (sub_ne_zero.2 ha)
    (sub_ne_zero.2 hb),
  fun _ _ ht hy => (rest_or_event_of_eventuallyEq_line ht hy (.refl _ _)).2.resolve_right (h _)⟩

variable (F) in
/-- How many radii of a window hold what a bumped line moves there. -/
def windowScale (e : ℝ) : ℝ := 4 * (1 + F.height * e + F.height)

variable (F) in
/-- Places, radius and band of one level: the places of its events are apart and over the ball,
the band has no other event and no turn, and what is in the band is at the places or off them. -/
structure IsLevelWindow (a b e c : ℝ) (S : Finset ℝ) (r η : ℝ) : Prop where
  radius_pos : 0 < r
  band_pos : 0 < η
  band_le : η ≤ r
  mem_iff : ∀ p, p ∈ S ↔ ∃ q, F.IsLevelEvent e c q ∧ q.1 = p
  separated : (S : Set ℝ).Pairwise fun p q => 2 * F.windowScale e * r < |p - q|
  inside : ∀ p ∈ S, |p| + F.windowScale e * r < F.radius
  eq_of_event : ∀ c' q, F.IsLevelEvent e c' q → |c' - c| ≤ η → c' = c
  turns : ∀ ℓ, |ℓ - c| ≤ η →
    ℓ ≠ e * L.curve F.component a 0 ∧ ℓ ≠ e * L.curve F.component b 0
  cover : ∀ i t, ¬F.OnArc i t → |F.levelCoord e i t - c| ≤ η →
    (∃ p ∈ S, |L.curve i t 0 - p| < r) ∨
      ∀ p ∈ S, F.windowScale e * r < |L.curve i t 0 - p|
  exact : ∀ q, F.IsLevelEvent e c q → ∀ i t, ¬F.OnArc i t → F.levelCoord e i t = c →
    |L.curve i t 0 - q.1| ≤ F.windowScale e * r → L.shadow i t = q

/-- The places of the events of a level between the turns have windows of every small radius. -/
theorem IsSweepSlope.eventually_exists_isLevelWindow (hS : F.IsSweepSlope e) (hL : L.IsGeneric)
    {c : ℝ} (ha : c ≠ e * L.curve F.component a 0) (hb : c ≠ e * L.curve F.component b 0) :
    ∃ S : Finset ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ η, F.IsLevelWindow a b e c S r η := by
  have hfin : {q | F.IsLevelEvent e c q}.Finite :=
    (hS.finite_events hL).subset fun q hq => ⟨c, hq⟩
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  have hK : 4 ≤ F.windowScale e := by
    have := mul_pos hH hS.pos
    simp only [windowScale]
    linarith
  refine ⟨(hfin.image Prod.fst).toFinset, ?_⟩
  filter_upwards [hS.eventually_exists_level_window hL c
      (show (1 : ℝ) ≤ F.windowScale e by linarith),
    hS.eventually_eq_of_level hL c (F.windowScale e), self_mem_nhdsWithin]
    with r ⟨η, hη, hηr, hsep, hin, hlev, hcov⟩ hex (hr : 0 < r)
  set δ := min η
    (min (|c - e * L.curve F.component a 0| / 2) (|c - e * L.curve F.component b 0| / 2))
  have hmem : ∀ p, p ∈ (hfin.image Prod.fst).toFinset ↔ ∃ q, F.IsLevelEvent e c q ∧ q.1 = p :=
    fun p => by simp [mem_image]
  refine ⟨δ, hr, lt_min hη (lt_min (half_pos (abs_pos.2 (sub_ne_zero.2 ha)))
    (half_pos (abs_pos.2 (sub_ne_zero.2 hb)))), (min_le_left _ _).trans hηr, hmem, ?_, ?_, ?_,
    fun ℓ hℓ => ⟨?_, ?_⟩, ?_, hex⟩
  · intro p hp q hq hne
    obtain ⟨P, hP, rfl⟩ := (hmem p).1 hp
    obtain ⟨Q, hQ, rfl⟩ := (hmem q).1 hq
    exact hsep P Q hP hQ fun h => hne (congrArg Prod.fst h)
  · intro p hp
    obtain ⟨P, hP, rfl⟩ := (hmem p).1 hp
    exact (hin P hP).1
  · intro c' q hq hc'
    by_contra hne
    exact (hlev c' q hq hne).not_ge (hc'.trans (min_le_left _ _))
  · intro h
    subst h
    have := hℓ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [abs_sub_comm] at this
    linarith [abs_pos.2 (sub_ne_zero.2 ha)]
  · intro h
    subst h
    have := hℓ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_sub_comm] at this
    linarith [abs_pos.2 (sub_ne_zero.2 hb)]
  · intro i t ht hlt
    rcases hcov i t ht (hlt.trans (min_le_left _ _)) with ⟨q, hq, hd⟩ | hfar
    · refine .inl ⟨q.1, (hmem _).2 ⟨q, hq, rfl⟩, ?_⟩
      rw [Prod.dist_eq] at hd
      exact (le_max_left _ _).trans_lt hd
    · refine .inr fun p hp => ?_
      obtain ⟨q, hq, rfl⟩ := (hmem p).1 hp
      simpa only [shadow] using hfar q hq

theorem IsLevelEvent.eq_of_fst_eq {c : ℝ} {q q' : ℝ × ℝ} (hq : F.IsLevelEvent e c q)
    (hq' : F.IsLevelEvent e c q') (h : q.1 = q'.1) : q = q' := by
  obtain ⟨i, t, -, rfl, hc, -⟩ := hq
  exact F.shadow_eq_of_levelCoord_eq (hc.trans hq'.level_eq.symm) h

namespace IsLevelWindow

variable {c r η : ℝ} {S : Finset ℝ} (W : F.IsLevelWindow a b e c S r η)

include W

theorem two_mul_lt (he : 0 < e) : 2 * r < F.windowScale e * r := by
  have hH := F.radius_pos.trans F.radius_lt_height
  have := mul_pos hH he
  simp only [windowScale]
  nlinarith [W.radius_pos]

theorem separated_four (he : 0 < e) :
    (S : Set ℝ).Pairwise fun p q => 4 * r ≤ |p - q| :=
  W.separated.imp fun _ _ h => by
    have : 0 ≤ (F.height * e + F.height) * r := by
      have := F.radius_pos.trans F.radius_lt_height
      have := W.radius_pos
      positivity
    simp only [windowScale] at h
    nlinarith [W.radius_pos]

/-- Off the ball the bumps are not seen. -/
theorem bumpLevel_eventuallyEq (he : 0 < e) {ℓ₀ : ℝ} {ℓ : ℝ → ℝ} {x : ℝ} (hx : F.radius ≤ |x|) :
    (fun y => bumpLevel S r ℓ₀ ℓ y - e * y) =ᶠ[𝓝 x] fun y => ℓ₀ - e * y := by
  have hK : 4 ≤ F.windowScale e := by
    have := mul_pos (F.radius_pos.trans F.radius_lt_height) he
    simp only [windowScale]
    linarith [F.radius_pos.trans F.radius_lt_height]
  have hev : ∀ᶠ y in 𝓝 x, ∀ p ∈ S, 2 * r < |y - p| :=
    S.eventually_all.2 fun p hp =>
      (show Continuous fun y => |y - p| by fun_prop).continuousAt.eventually (eventually_gt_nhds (by
        have := W.inside p hp
        have := abs_sub_abs_le_abs_sub x p
        nlinarith [W.radius_pos]))
  filter_upwards [hev] with y hy
  rw [bumpLevel_eq_base W.radius_pos fun p hp => (hy p hp).le]

theorem hasSimpleZeros (hT : F.IsTurnPair a b) (he : 0 < e) {ℓ₀ : ℝ} (h₀ : |ℓ₀ - c| ≤ η)
    (ℓ : ℝ → ℝ) : F.HasSimpleZeros fun x => bumpLevel S r ℓ₀ ℓ x - e * x := by
  refine hT.hasSimpleZeros_of_affine
    (fun x hx _ => ⟨ℓ₀, e, he.ne', W.bumpLevel_eventuallyEq he hx.le⟩) ?_ ?_
  · rw [(W.bumpLevel_eventuallyEq he (hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩).1.le).eq_of_nhds]
    exact sub_ne_zero.2 (W.turns ℓ₀ h₀).1
  · rw [(W.bumpLevel_eventuallyEq he
      (hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩).1.le).eq_of_nhds]
    exact sub_ne_zero.2 (W.turns ℓ₀ h₀).2

/-- A bumped line in the band meets the rest transversally away from its double points, but at
the events whose bump has the level itself. -/
theorem rest_or_event (he : 0 < e) {ℓ₀ : ℝ} {ℓ : ℝ → ℝ} (h₀ : |ℓ₀ - c| ≤ η)
    (hℓ : ∀ p ∈ S, |ℓ p - c| ≤ η) {i : Fin L.numComponents} {t : ℝ} (ht : ¬F.OnArc i t)
    (hy : L.curve i t 1 = F.height * (bumpLevel S r ℓ₀ ℓ (L.curve i t 0) - e * L.curve i t 0)) :
    (deriv (fun s => L.curve i s 1) t -
        F.height * deriv (fun x => bumpLevel S r ℓ₀ ℓ x - e * x) (L.curve i t 0) *
          deriv (fun s => L.curve i s 0) t ≠ 0 ∧
      ∀ j t', ¬F.OnArc j t' → L.shadow j t' = L.shadow i t → i = j ∧ ∃ k : ℤ, t' = t + k) ∨
    ∃ q, F.IsLevelEvent e c q ∧ L.shadow i t = q ∧ ℓ q.1 = c := by
  have hsep := W.separated_four he
  have hband : |F.levelCoord e i t - c| ≤ η := by
    have : F.levelCoord e i t = bumpLevel S r ℓ₀ ℓ (L.curve i t 0) := by
      rw [levelCoord, hy, mul_div_cancel_left₀ _ F.height_ne_zero]
      ring
    have hI : ∀ {l : ℝ}, |l - c| ≤ η → l ∈ Set.Icc (c - η) (c + η) := fun h =>
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    have := this ▸ bumpLevel_mem_Icc (ℓ := ℓ) W.radius_pos hsep (hI h₀) (fun p hp => hI (hℓ p hp))
      (L.curve i t 0)
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  set x := L.curve i t 0 with hxdef
  rcases W.cover i t ht hband with ⟨p, hp, hlt⟩ | hfar
  · have hev : (fun y => bumpLevel S r ℓ₀ ℓ y - e * y) =ᶠ[𝓝 x] fun y => ℓ p - e * y := by
      filter_upwards [((show Continuous fun y => |y - p| by fun_prop).continuousAt
        (x := x)).eventually (eventually_lt_nhds hlt)] with y hy
      rw [bumpLevel_eq_value W.radius_pos hsep hp (le_of_lt hy)]
    obtain ⟨hlev, hcase⟩ := rest_or_event_of_eventuallyEq_line ht hy hev
    refine hcase.imp_right fun hev' => ?_
    have hc : ℓ p = c := W.eq_of_event _ _ hev' (hℓ p hp)
    obtain ⟨q, hq, rfl⟩ := (W.mem_iff p).1 hp
    rw [hc] at hev'
    refine ⟨q, hq, hev'.eq_of_fst_eq hq ?_, hc⟩
    by_contra hne
    have := W.separated ((W.mem_iff _).2 ⟨_, hev', rfl⟩) ((W.mem_iff _).2 ⟨q, hq, rfl⟩) hne
    have := hsep ((W.mem_iff _).2 ⟨_, hev', rfl⟩) ((W.mem_iff _).2 ⟨q, hq, rfl⟩) hne
    simp only [shadow] at this
    linarith [W.radius_pos]
  · replace hfar : ∀ p ∈ S, 2 * r < |x - p| := fun p hp =>
      (W.two_mul_lt he).trans (hfar p hp)
    have hev : (fun y => bumpLevel S r ℓ₀ ℓ y - e * y) =ᶠ[𝓝 x] fun y => ℓ₀ - e * y := by
      filter_upwards [S.eventually_all.2 fun p hp =>
        ((show Continuous fun y => |y - p| by fun_prop).continuousAt (x := x)).eventually
          (eventually_gt_nhds (hfar p hp))] with y hy
      rw [bumpLevel_eq_base W.radius_pos fun p hp => le_of_lt (hy p hp)]
    obtain ⟨hlev, hcase⟩ := rest_or_event_of_eventuallyEq_line ht hy hev
    refine .inl (hcase.resolve_right fun hev' => ?_)
    rw [W.eq_of_event _ _ hev' h₀] at hev'
    have := hfar _ ((W.mem_iff _).2 ⟨_, hev', rfl⟩)
    simp [shadow, hxdef] at this
    linarith [W.radius_pos]

/-- A bumped line in the band is clear if no bump has the level itself. -/
theorem isClear (hT : F.IsTurnPair a b) (he : 0 < e) {ℓ₀ : ℝ} {ℓ : ℝ → ℝ} (h₀ : |ℓ₀ - c| ≤ η)
    (hℓ : ∀ p ∈ S, |ℓ p - c| ≤ η) (hne : ∀ p ∈ S, ℓ p ≠ c) :
    F.IsClear fun x => bumpLevel S r ℓ₀ ℓ x - e * x :=
  ⟨W.hasSimpleZeros hT he h₀ ℓ, fun _ _ ht hy => (W.rest_or_event he h₀ hℓ ht hy).resolve_right
    fun ⟨q, hq, _, hqc⟩ => hne _ ((W.mem_iff _).2 ⟨q, hq, rfl⟩) hqc⟩

end IsLevelWindow

end Canon.Link.FarArc

end
