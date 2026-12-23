import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepProfiles
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentSlides

/-!
# Slides of a line from level to level

A factor can be slid to another when every linear change of the bend from the one to the other
falls into regular and slide stretches. The line of a level can be slid to that of a lower one:
between levels with events it is clear, and at a level with events it is bumped about them, the
bumps being let down one after another.

## Main definitions

* `Link.FarArc.IsStretch`, `Link.FarArc.CanSlide`.

## Main results

* `Link.FarArc.IsLevelWindow.canSlide_update`;
* `Link.FarArc.IsTurnPair.reflTransGen_canSlide_line`.
-/

noncomputable section

open Set Function Filter Relation
open scoped ContDiff Topology Real
open Real (cos smoothTransition)

namespace Canon.Link.FarArc

open Sweep

variable {L : Link} {F : L.FarArc} {a b e : ℝ}

variable (F) in
/-- One stretch of a sweep between the curls, ending in general position. -/
def IsStretch (a b : ℝ) {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} (h : F.IsBend π θ d) (u v : ℝ) : Prop :=
  u < v ∧ (F.IsClear fun x => cos (θ v) + d v x) ∧
    (F.IsRegularStretch θ d u v ∨ F.IsSlideStretch a b h u v)

variable (F) in
/-- Changing the bend from `P` to `Q` at a right angle falls into stretches. -/
def CanSlide (a b : ℝ) (P Q : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ Q ∧ ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ : ℝ),
    0 ≤ s₀ → s₀ < s₁ → s₁ ≤ 1 → (∀ s ∈ Icc s₀ s₁, θ s = π / 2) →
      (∀ s ∈ Icc s₀ s₁, ∀ x,
        d s x = P x + smoothTransition ((s - s₀) / (s₁ - s₀)) * (Q x - P x)) →
        ReflTransGen (F.IsStretch a b h) s₀ s₁

theorem clearFactor_eq {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {s : ℝ} (hθ : θ s = π / 2) :
    (fun x => cos (θ s) + d s x) = d s :=
  funext fun x => by rw [hθ, Real.cos_pi_div_two, zero_add]

/-- A change through clear factors only is one regular stretch. -/
theorem canSlide_of_isClear {P Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hc : ∀ v ∈ Icc (0 : ℝ) 1, F.IsClear fun x => P x + v * (Q x - P x)) :
    F.CanSlide a b P Q := by
  refine ⟨hQ, fun θ d h s₀ s₁ _ hlt _ hθ hd => .single ?_⟩
  have hreg : ∀ s ∈ Icc s₀ s₁, F.IsClear fun x => cos (θ s) + d s x := fun s hs => by
    rw [clearFactor_eq (hθ s hs), funext (hd s hs)]
    exact hc _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  exact ⟨hlt, hreg s₁ (right_mem_Icc.2 hlt.le), .inl hreg⟩

/-- Two lines are joined by lines. -/
theorem line_combination (l l' v x : ℝ) :
    (l - e * x) + v * ((l' - e * x) - (l - e * x)) = (l + v * (l' - l)) - e * x := by
  ring

theorem contDiff_bumpLine {S : Finset ℝ} {r ℓ₀ : ℝ} {ℓ : ℝ → ℝ} :
    ContDiff ℝ ∞ fun x => bumpLevel S r ℓ₀ ℓ x - e * x :=
  contDiff_bumpLevel.sub (contDiff_const.mul contDiff_id)

theorem bumpLine_combination (S : Finset ℝ) (r ℓ₀ ℓ₀' : ℝ) (ℓ ℓ' : ℝ → ℝ) (v x : ℝ) :
    (bumpLevel S r ℓ₀ ℓ x - e * x) +
        v * ((bumpLevel S r ℓ₀' ℓ' x - e * x) - (bumpLevel S r ℓ₀ ℓ x - e * x)) =
      bumpLevel S r (ℓ₀ + v * (ℓ₀' - ℓ₀)) (fun p => ℓ p + v * (ℓ' p - ℓ p)) x - e * x := by
  rw [← bumpLevel_combination v]
  ring

theorem abs_combination_le {l l' c η v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : |l - c| ≤ η)
    (h' : |l' - c| ≤ η) : |l + v * (l' - l) - c| ≤ η := by
  rw [show l + v * (l' - l) - c = (1 - v) * (l - c) + v * (l' - c) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hv.1, abs_of_nonneg (sub_nonneg.2 hv.2)]
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hv.2),
    mul_le_mul_of_nonneg_left h' hv.1]

namespace IsLevelWindow

variable {c r η : ℝ} {S : Finset ℝ} (W : F.IsLevelWindow a b e c S r η)

include W

/-- What a bump of the band moves lies in the disc of the window scale round the event. -/
theorem mem_openRoundDisc (he : 0 < e) {q : ℝ × ℝ} (hq : F.IsLevelEvent e c q) {x l : ℝ}
    (hx : |x - q.1| < 2 * r) (hl : |l - c| ≤ η) :
    (x, F.height * (l - e * x)) ∈ openRoundDisc q (F.windowScale e * r) := by
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  have hr := W.radius_pos
  have hq2 : q.2 = F.height * (c - e * q.1) := by
    rw [← hq.level_eq]
    field_simp [F.height_ne_zero]
    ring
  have hdy : |F.height * (l - e * x) - q.2| ≤ F.height * r + 2 * (F.height * e * r) := by
    rw [hq2, ← mul_sub, abs_mul, abs_of_pos hH,
      show l - e * x - (c - e * q.1) = (l - c) - e * (x - q.1) by ring]
    have := abs_sub (l - c) (e * (x - q.1))
    rw [abs_mul, abs_of_pos he] at this
    nlinarith [mul_le_mul_of_nonneg_left hx.le he.le, W.band_le,
      mul_le_mul_of_nonneg_left (this.trans (add_le_add (hl.trans W.band_le) le_rfl)) hH.le]
  show (x - q.1) ^ 2 + (F.height * (l - e * x) - q.2) ^ 2 < (F.windowScale e * r) ^ 2
  have hHe : 0 < F.height * e * r := by positivity
  have hHr : 0 < F.height * r := by positivity
  have h₁ : |x - q.1| + |F.height * (l - e * x) - q.2| < F.windowScale e * r := by
    simp only [windowScale]
    nlinarith
  calc (x - q.1) ^ 2 + (F.height * (l - e * x) - q.2) ^ 2
      ≤ (|x - q.1| + |F.height * (l - e * x) - q.2|) ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg (x - q.1)) (abs_nonneg (F.height * (l - e * x) - q.2)),
          sq_abs (x - q.1), sq_abs (F.height * (l - e * x) - q.2)]
    _ < (F.windowScale e * r) ^ 2 := by
        nlinarith [abs_nonneg (x - q.1), abs_nonneg (F.height * (l - e * x) - q.2)]

/-- The rest meets a bumped line over the disc at the event only, if its bump has the level. -/
theorem eq_of_mem_roundDisc (he : 0 < e) {q : ℝ × ℝ} (hq : F.IsLevelEvent e c q) {ℓ₀ : ℝ}
    {ℓ : ℝ → ℝ} (h₀ : |ℓ₀ - c| ≤ η) (hℓ : ∀ p ∈ S, |ℓ p - c| ≤ η) (hqc : ℓ q.1 = c)
    {i : Fin L.numComponents} {t : ℝ} (ht : ¬F.OnArc i t)
    (hd : L.shadow i t ∈ roundDisc q (F.windowScale e * r))
    (hy : L.curve i t 1 = F.height * (bumpLevel S r ℓ₀ ℓ (L.curve i t 0) - e * L.curve i t 0)) :
    L.shadow i t = q := by
  have hsep := W.separated_four he
  have hqS : q.1 ∈ S := (W.mem_iff _).2 ⟨q, hq, rfl⟩
  have hx : |L.curve i t 0 - q.1| ≤ F.windowScale e * r :=
    abs_sub_le_of_mem_roundDisc ((mul_pos two_pos W.radius_pos).le.trans (W.two_mul_lt he).le) hd
  have hlev : F.levelCoord e i t = bumpLevel S r ℓ₀ ℓ (L.curve i t 0) := by
    rw [levelCoord, hy, mul_div_cancel_left₀ _ F.height_ne_zero]
    ring
  have hband : |F.levelCoord e i t - c| ≤ η := by
    have hI : ∀ {l : ℝ}, |l - c| ≤ η → l ∈ Set.Icc (c - η) (c + η) := fun h =>
      ⟨by linarith [(abs_le.1 h).1], by linarith [(abs_le.1 h).2]⟩
    have := hlev ▸ bumpLevel_mem_Icc (ℓ := ℓ) W.radius_pos hsep (hI h₀) (fun p hp => hI (hℓ p hp))
      (L.curve i t 0)
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  rcases W.cover i t ht hband with ⟨p, hp, hlt⟩ | hfar
  · obtain rfl : p = q.1 := by
      by_contra hne
      have := W.separated (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hqS) hne
      have h₁ := abs_sub_le p (L.curve i t 0) q.1
      rw [abs_sub_comm p (L.curve i t 0)] at h₁
      nlinarith [W.two_mul_lt he, W.radius_pos]
    refine W.exact q hq i t ht ?_ hx
    rw [hlev, bumpLevel_eq_value W.radius_pos hsep hp hlt.le, hqc]
  · exact absurd hx (not_le.2 (hfar _ hqS))

/-- Letting down one bump through the level is a slide. -/
theorem canSlide_update (hT : F.IsTurnPair a b) (he : 0 < e) {q : ℝ × ℝ}
    (hq : F.IsLevelEvent e c q)
    (hslide : ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
      F.IsPassage θ d e c q (F.windowScale e * r) s₀ s₁ τ →
        ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧ F.IsSlideStretch a b h u v)
    {ℓ₀ : ℝ} {ℓ : ℝ → ℝ} (h₀ : |ℓ₀ - c| ≤ η) (hℓ : ∀ p ∈ S, |ℓ p - c| ≤ η)
    (hne : ∀ p ∈ S, p ≠ q.1 → ℓ p ≠ c) (hqv : ℓ q.1 = c + η) :
    F.CanSlide a b (fun x => bumpLevel S r ℓ₀ ℓ x - e * x)
      (fun x => bumpLevel S r ℓ₀ (update ℓ q.1 (c - η)) x - e * x) := by
  classical
  refine ⟨contDiff_bumpLine, fun θ d h s₀ s₁ hs₀ hlt hs₁ hθ hd => ?_⟩
  have hr := W.radius_pos
  have hη := W.band_pos
  have hsep := W.separated_four he
  set v : ℝ → ℝ := fun s => smoothTransition ((s - s₀) / (s₁ - s₀))
  have hv : ∀ s, v s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set ℓs : ℝ → ℝ → ℝ := fun s p => ℓ p + v s * (update ℓ q.1 (c - η) p - ℓ p) with hℓsdef
  have hℓq : ∀ s, ℓs s q.1 = c + η * (1 - 2 * v s) := fun s => by
    simp only [hℓsdef, update_self, hqv]
    ring
  have hℓp : ∀ s p, p ≠ q.1 → ℓs s p = ℓ p := fun s p hp => by
    simp [hℓsdef, update_of_ne hp]
  have hℓs : ∀ s, ∀ p ∈ S, |ℓs s p - c| ≤ η := fun s p hp => by
    by_cases hpq : p = q.1
    · subst hpq
      rw [hℓq, add_sub_cancel_left, abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_right hη.le
        (abs_le.2 ⟨by linarith [(hv s).2], by linarith [(hv s).1]⟩)
    · rw [hℓp s p hpq]
      exact hℓ p hp
  have hds : ∀ s ∈ Icc s₀ s₁, ∀ x, d s x = bumpLevel S r ℓ₀ (ℓs s) x - e * x := fun s hs x => by
    rw [hd s hs x, bumpLine_combination, sub_self, mul_zero, add_zero]
  have hA : ∀ s ∈ Icc s₀ s₁,
      (fun x => cos (θ s) + d s x) = fun x => bumpLevel S r ℓ₀ (ℓs s) x - e * x := fun s hs => by
    rw [clearFactor_eq (hθ s hs), funext (hds s hs)]
  set τ := (s₀ + s₁) / 2 with hτdef
  have hτ : τ ∈ Ioo s₀ s₁ := ⟨by linarith, by linarith⟩
  have hvτ : v τ = 1 / 2 := by
    simp only [v, hτdef]
    rw [show ((s₀ + s₁) / 2 - s₀) / (s₁ - s₀) = 1 / 2 by
      field_simp [sub_ne_zero.2 hlt.ne']; ring, smoothTransition_half]
  have hclear : ∀ s ∈ Icc s₀ s₁, s ≠ τ → F.IsClear fun x => cos (θ s) + d s x := fun s hs hsτ => by
    rw [hA s hs]
    refine W.isClear hT he h₀ (hℓs s) fun p hp => ?_
    by_cases hpq : p = q.1
    · subst hpq
      rw [hℓq]
      have : v s ≠ 1 / 2 := Sweep.smoothTransition_ne_half fun hh => hsτ (by
        rw [div_eq_iff (sub_ne_zero.2 hlt.ne')] at hh
        simp only [hτdef]
        linarith)
      intro hh
      have h0 : η * (1 - 2 * v s) = 0 := by linarith
      exact this (by linarith [(mul_eq_zero.1 h0).resolve_left hη.ne'])
    · rw [hℓp s p hpq]
      exact hne p hp hpq
  have hτI : τ ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hτ
  have hqS : q.1 ∈ S := (W.mem_iff _).2 ⟨q, hq, rfl⟩
  have hlevelτ : ℓs τ q.1 = c := by rw [hℓq, hvτ]; ring
  have hpass : F.IsPassage θ d e c q (F.windowScale e * r) s₀ s₁ τ := by
    refine ⟨hτ, hs₀, hs₁, hθ, fun s hs x => ?_, ?_, ?_, ⟨?_, fun i t ht hne' hy => ?_⟩,
      fun i t ht hd' hy => ?_⟩
    · by_cases hx : |x - q.1| < 2 * r
      · refine .inr ⟨?_, ?_⟩
        · rw [hds s hs x]
          refine W.mem_openRoundDisc he hq (l := bumpLevel S r ℓ₀ (ℓs s) x) hx (abs_le.2 ?_)
          have := bumpLevel_mem_Icc (ℓ₀ := ℓ₀) (ℓ := ℓs s) hr hsep (m := c - η) (M := c + η)
            ⟨by linarith [(abs_le.1 h₀).1], by linarith [(abs_le.1 h₀).2]⟩
            (fun p hp => ⟨by linarith [(abs_le.1 (hℓs s p hp)).1],
              by linarith [(abs_le.1 (hℓs s p hp)).2]⟩) x
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        · rw [hds τ hτI x]
          refine W.mem_openRoundDisc he hq (l := bumpLevel S r ℓ₀ (ℓs τ) x) hx (abs_le.2 ?_)
          have := bumpLevel_mem_Icc (ℓ₀ := ℓ₀) (ℓ := ℓs τ) hr hsep (m := c - η) (M := c + η)
            ⟨by linarith [(abs_le.1 h₀).1], by linarith [(abs_le.1 h₀).2]⟩
            (fun p hp => ⟨by linarith [(abs_le.1 (hℓs τ p hp)).1],
              by linarith [(abs_le.1 (hℓs τ p hp)).2]⟩) x
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · refine .inl ?_
        rw [hds s hs x, hds τ hτI x]
        simp only [bumpLevel]
        congr 2
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpq : p = q.1
        · subst hpq
          rw [Knot.plateau_eq_zero hr.le (by linarith) (not_lt.1 hx)]
          simp
        · rw [hℓp s p hpq, hℓp τ p hpq]
    · filter_upwards [(show Continuous fun y => |y - q.1| by fun_prop).continuousAt.eventually
        (eventually_lt_nhds (show |q.1 - q.1| < r by simpa using hr))] with x hx
      rw [hds τ hτI x, bumpLevel_eq_value hr hsep hqS hx.le, hlevelτ]
    · have hev : (fun s => d s q.1) =ᶠ[𝓝 τ] fun s => c + η * (1 - 2 * v s) - e * q.1 := by
        filter_upwards [(Icc_mem_nhds hτ.1 hτ.2 : Icc s₀ s₁ ∈ 𝓝 τ)] with s hs
        rw [hds s hs, bumpLevel_eq_value hr hsep hqS (by simpa using hr.le), hℓq]
      have hu : (τ - s₀) / (s₁ - s₀) = 1 / 2 := by
        simp only [hτdef]
        field_simp [sub_ne_zero.2 hlt.ne']
        ring
      have hhalf : HasDerivAt smoothTransition 2 ((τ - s₀) / (s₁ - s₀)) := by
        rw [hu]; exact smoothTransition_hasDerivAt_half
      have hvd : HasDerivAt v (2 * (1 / (s₁ - s₀))) τ :=
        HasDerivAt.comp (h := fun s => (s - s₀) / (s₁ - s₀)) τ hhalf
          (((hasDerivAt_id' τ).sub_const s₀).div_const (s₁ - s₀))
      rw [hev.deriv_eq, (((((hvd.const_mul 2).const_sub 1).const_mul η).const_add c).sub_const
        (e * q.1)).deriv]
      have : (0 : ℝ) < η * (2 * (2 * (1 / (s₁ - s₀)))) := by
        have := sub_pos.2 hlt
        positivity
      intro hh
      linarith
    · rw [hA τ hτI]
      exact W.hasSimpleZeros hT he h₀ _
    · change L.curve i t 1 = F.height * (fun x => cos (θ τ) + d τ x) (L.curve i t 0) at hy
      rw [hA τ hτI] at hy ⊢
      refine (W.rest_or_event he h₀ (hℓs τ) ht hy).resolve_right fun ⟨q', hq', hsh, hc'⟩ => ?_
      by_cases hpq : q'.1 = q.1
      · exact hne' (hsh.trans (hq'.eq_of_fst_eq hq hpq))
      · rw [hℓp τ _ hpq] at hc'
        exact hne _ ((W.mem_iff _).2 ⟨q', hq', rfl⟩) hpq hc'
    · change L.curve i t 1 = F.height * (fun x => cos (θ τ) + d τ x) (L.curve i t 0) at hy
      rw [hA τ hτI] at hy
      exact W.eq_of_mem_roundDisc he hq h₀ (hℓs τ) hlevelτ ht hd' hy
  obtain ⟨u, w, hu, huτ, hτw, hw, hslideuw⟩ := hslide θ d h s₀ s₁ τ hpass
  have h₁ : ReflTransGen (F.IsStretch a b h) s₀ u := by
    rcases hu.lt_or_eq with hlt' | rfl
    · refine .single ⟨hlt', hclear u ⟨hu, by linarith⟩ huτ.ne, .inl fun s hs => ?_⟩
      exact hclear s ⟨hs.1, by linarith [hs.2]⟩ (hs.2.trans_lt huτ).ne
    · exact .refl
  have h₂ : F.IsStretch a b h u w :=
    ⟨huτ.trans hτw, hclear w ⟨by linarith, hw⟩ hτw.ne', .inr hslideuw⟩
  refine (h₁.tail h₂).trans ?_
  rcases hw.lt_or_eq with hlt' | rfl
  · refine .single ⟨hlt', hclear s₁ (right_mem_Icc.2 hlt.le) (by linarith), .inl fun s hs => ?_⟩
    exact hclear s ⟨by linarith [hs.1], hs.2⟩ (hτw.trans_le hs.1).ne'
  · exact .refl

/-- From the line over the band to the line under it. -/
theorem reflTransGen_canSlide (hT : F.IsTurnPair a b) (he : 0 < e)
    (hslide : ∀ q, F.IsLevelEvent e c q →
      ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
        F.IsPassage θ d e c q (F.windowScale e * r) s₀ s₁ τ →
          ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧ F.IsSlideStretch a b h u v) :
    ReflTransGen (F.CanSlide a b) (fun x => (c + η) - e * x) fun x => (c - η) - e * x := by
  classical
  have hη := W.band_pos
  have hlow : |c - η - c| ≤ η := by simp [abs_of_pos hη]
  have hhigh : |c + η - c| ≤ η := by simp [abs_of_pos hη]
  have hne : c - η ≠ c ∧ c + η ≠ c := ⟨by linarith, by linarith⟩
  set ind : Finset ℝ → ℝ → ℝ := fun T p => if p ∈ T then c + η else c - η with hinddef
  have hind : ∀ T, ∀ p ∈ S, |ind T p - c| ≤ η := fun T p _ => by
    simp only [hinddef]
    split_ifs <;> assumption
  have hstart : F.CanSlide a b (fun x => (c + η) - e * x)
      (fun x => bumpLevel S r (c - η) (ind S) x - e * x) := by
    have heq : (fun x => (c + η) - e * x) = fun x => bumpLevel S r (c + η) (ind S) x - e * x :=
      funext fun x => by rw [bumpLevel_eq_const fun p hp => if_pos hp]
    rw [heq]
    refine canSlide_of_isClear contDiff_bumpLine fun v hv => ?_
    rw [funext (bumpLine_combination S r _ _ _ _ v)]
    refine W.isClear hT he (abs_combination_le hv hhigh hlow) (fun p hp => ?_) fun p hp => ?_
    · simpa using hind S p hp
    · simpa [hinddef, hp] using hne.2
  have hdrop : ∀ T : Finset ℝ, T ⊆ S → ReflTransGen (F.CanSlide a b)
      (fun x => bumpLevel S r (c - η) (ind T) x - e * x) fun x => (c - η) - e * x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      rw [funext fun x => show bumpLevel S r (c - η) (ind ∅) x - e * x = c - η - e * x by
        rw [bumpLevel_eq_const fun p _ => by simp [hinddef]]]
    | @insert p T hp ih =>
      intro hTS
      obtain ⟨q, hq, rfl⟩ := (W.mem_iff p).1 (hTS (Finset.mem_insert_self _ _))
      refine .head ?_ (ih fun x hx => hTS (Finset.mem_insert_of_mem hx))
      have hupd : ind T = update (ind (insert q.1 T)) q.1 (c - η) := by
        funext x
        by_cases hx : x = q.1
        · subst hx
          simp [hinddef, hp]
        · simp [hinddef, hx]
      rw [hupd]
      refine W.canSlide_update hT he hq (hslide q hq) hlow (hind _) (fun x _ _ => ?_)
        (by simp [hinddef])
      simp only [hinddef]
      split_ifs
      exacts [hne.2, hne.1]
  exact .head hstart (hdrop S Finset.Subset.rfl)

end IsLevelWindow

/-- The line of a level can be slid to that of a lower one between the turns. -/
theorem IsTurnPair.reflTransGen_canSlide_line (hT : F.IsTurnPair a b) (hS : F.IsSweepSlope e)
    (hL : L.IsGeneric) {lo hi : ℝ} (hle : lo < hi)
    (hlo : ∀ q, ¬F.IsLevelEvent e lo q) (hhi : ∀ q, ¬F.IsLevelEvent e hi q)
    (hturn : ∀ l ∈ Icc lo hi,
      l ≠ e * L.curve F.component a 0 ∧ l ≠ e * L.curve F.component b 0) :
    ReflTransGen (F.CanSlide a b) (fun x => hi - e * x) fun x => lo - e * x := by
  have he := hS.pos
  have hfin := hS.finite_eventLevels hL
  have hreg : ∀ hi', hi' ≤ hi → ∀ lo', lo ≤ lo' → lo' ≤ hi' →
      (∀ c ∈ Icc lo' hi', ∀ q, ¬F.IsLevelEvent e c q) →
      F.CanSlide a b (fun x => hi' - e * x) fun x => lo' - e * x := by
    intro hi' h₁ lo' h₂ h₃ hc
    refine canSlide_of_isClear (contDiff_const.sub (contDiff_const.mul contDiff_id)) fun v hv => ?_
    rw [funext (line_combination _ _ v)]
    have hl : hi' + v * (lo' - hi') ∈ Icc lo' hi' :=
      ⟨by nlinarith [hv.2], by nlinarith [hv.1]⟩
    obtain ⟨ha, hb⟩ := hturn _ ⟨h₂.trans hl.1, hl.2.trans h₁⟩
    exact hT.isClear_line he ha hb (hc _ hl)
  induction hn : ({c | ∃ q, F.IsLevelEvent e c q} ∩ Ioo lo hi).ncard using Nat.strong_induction_on
    generalizing hi with
  | _ n ih =>
    set C := {c | ∃ q, F.IsLevelEvent e c q} ∩ Ioo lo hi with hC
    have hCf : C.Finite := hfin.inter_of_left _
    rcases C.eq_empty_or_nonempty with he' | hne'
    · refine .single (hreg hi le_rfl lo le_rfl hle.le fun c hc q hq => ?_)
      rcases hc.1.eq_or_lt with rfl | h₁
      · exact hlo q hq
      rcases hc.2.eq_or_lt with rfl | h₂
      · exact hhi q hq
      exact (he' ▸ (⟨⟨q, hq⟩, h₁, h₂⟩ : c ∈ C) : c ∈ (∅ : Set ℝ))
    obtain ⟨c, hcC, hmax⟩ := Set.exists_max_image C id hCf hne'
    replace hmax : ∀ c' ∈ C, c' ≤ c := hmax
    obtain ⟨hcl, hlc, hch⟩ := hcC
    obtain ⟨hca, hcb⟩ := hturn c ⟨hlc.le, hch.le⟩
    obtain ⟨S, hwin⟩ := hS.eventually_exists_isLevelWindow (a := a) (b := b) hL hca hcb
    have hK : Tendsto (fun r => F.windowScale e * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      have hpos : 0 < F.windowScale e := by
        have := F.radius_pos.trans F.radius_lt_height
        simp only [windowScale]
        positivity
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hpos hr
    have hsl : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ {q | F.IsLevelEvent e c q},
        ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
          F.IsPassage θ d e c q (F.windowScale e * r) s₀ s₁ τ →
            ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧ F.IsSlideStretch a b h u v :=
      ((hS.finite_events hL).subset fun q hq => ⟨c, hq⟩).eventually_all.2 fun q hq =>
        hK.eventually (hS.eventually_exists_slide hT hL hq)
    obtain ⟨r, ⟨η, W⟩, hs, hr₁, hr₂⟩ := (hwin.and (hsl.and
      ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 hlc))).and
        (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 hch)))))).exists
    have hη := W.band_pos
    have hηr := W.band_le
    have hnolev : ∀ l, |l - c| ≤ η → l ≠ c → ∀ q, ¬F.IsLevelEvent e l q := fun l hl hne q hq =>
      hne (W.eq_of_event l q hq hl)
    have h₁ : F.CanSlide a b (fun x => hi - e * x) fun x => (c + η) - e * x := by
      refine hreg hi le_rfl _ (by linarith) (by linarith) fun l hl q hq => ?_
      rcases hl.2.eq_or_lt with rfl | hlt
      · exact hhi q hq
      · linarith [hmax l ⟨⟨q, hq⟩, by linarith [hl.1], hlt⟩, hl.1]
    refine (ReflTransGen.head h₁ (W.reflTransGen_canSlide hT he hs)).trans ?_
    refine ih _ ?_ (by linarith) (hnolev _ (by simp [abs_of_pos hη]) (by linarith))
      (fun l hl => hturn l ⟨hl.1, by linarith [hl.2]⟩) (fun hi' h => hreg hi' (by linarith)) rfl
    rw [← hn]
    refine Set.ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩, fun hsub => ?_⟩ hCf
    linarith [(hsub ⟨hcl, hlc, hch⟩).2.2]

end Canon.Link.FarArc

end
