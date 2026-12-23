import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentSlideChain

/-!
# A line bumped at a turn

The line through a turn off the ball is bumped there: the line of a higher level turns through
clear factors into the bumped one, and letting the bump down passes the turn and nothing else.

## Main definitions

* `Link.FarArc.IsCurlPassage`, `Link.FarArc.HasCurls`.

## Main results

* `Link.FarArc.IsTurnPair.exists_curl_window`.
-/

noncomputable section

open Set Function Filter Relation
open scoped ContDiff Topology Real
open Real (cos smoothTransition)

namespace Canon.Link.FarArc

open Sweep

variable {L : Link} {F : L.FarArc} {a b e : ℝ}

variable (F) in
/-- On `[s₀, s₁]` only the bend within `r` of the place `x₀` off the ball changes, by at most
`C r`, and at `τ` it falls through a simple zero at `x₀`, being clear at the other times. -/
structure IsCurlPassage (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (e C x₀ r s₀ s₁ τ : ℝ) : Prop where
  mem : τ ∈ Ioo s₀ s₁
  nonneg : 0 ≤ s₀
  le_one : s₁ ≤ 1
  angle : ∀ s ∈ Icc s₀ s₁, θ s = π / 2
  moves : ∀ s ∈ Icc s₀ s₁, ∀ x, d s x = d τ x ∨
    |x - x₀| < r ∧ |d s x| ≤ C * r ∧ |d τ x| ≤ C * r
  line : ∀ᶠ x in 𝓝 x₀, d τ x = e * (x₀ - x)
  speed : deriv (fun s => d s x₀) τ < 0
  unique : ∀ x, F.radius < |x| → d τ x = 0 → x = x₀
  above : ∀ s ∈ Icc s₀ s₁, ∀ x, |x| ≤ F.radius → F.radius < F.height * |d s x|
  clear : ∀ s ∈ Icc s₀ s₁, s ≠ τ → F.IsClear fun x => cos (θ s) + d s x

variable (F) in
/-- Over every small window a passage of the turn at `t` makes a curl on the positive side of the
axis and loses one on the negative side. -/
def HasCurls (a b e t : ℝ) : Prop :=
  ∀ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
      F.IsCurlPassage θ d e C (L.curve F.component t 0) r s₀ s₁ τ →
        ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧
          F.IsCurlStretch a b h u v t (decide (L.curve F.component t 0 < 0))

/-- Beyond the levels of the rest a bumped line at a turn is clear until the bump has the level
of the turn. -/
theorem IsTurnPair.isClear_curlLine (hT : F.IsTurnPair a b) (he : 0 < e) {x₀ r η ℓ₀ l : ℝ}
    (hr : 0 < r) (hηr : η < e * r) (hfar : F.radius / F.height + e * F.radius + η < |e * x₀|)
    (ha : L.curve F.component a 0 = x₀ ∨ r < |L.curve F.component a 0 - x₀|)
    (hb : L.curve F.component b 0 = x₀ ∨ r < |L.curve F.component b 0 - x₀|)
    (h₀ : |ℓ₀ - e * x₀| ≤ η) (hl : |l - e * x₀| ≤ η) (hne : l ≠ e * x₀) :
    F.IsClear fun x => bumpLevel {x₀} r ℓ₀ (fun _ => l) x - e * x := by
  have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
  have hsep : (({x₀} : Finset ℝ) : Set ℝ).Pairwise fun p q => 4 * r ≤ |p - q| := by simp
  have hband : ∀ x, |bumpLevel {x₀} r ℓ₀ (fun _ => l) x - e * x₀| ≤ η := fun x => by
    have := bumpLevel_mem_Icc (ℓ₀ := ℓ₀) (ℓ := fun _ => l) hr hsep
      (m := e * x₀ - η) (M := e * x₀ + η)
      ⟨by linarith [(abs_le.1 h₀).1], by linarith [(abs_le.1 h₀).2]⟩
      (fun _ _ => ⟨by linarith [(abs_le.1 hl).1], by linarith [(abs_le.1 hl).2]⟩) x
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hnear : ∀ x, bumpLevel {x₀} r ℓ₀ (fun _ => l) x - e * x = 0 → |x - x₀| < r := fun x hx => by
    have := hband x
    rw [show bumpLevel {x₀} r ℓ₀ (fun _ => l) x - e * x₀ = e * (x - x₀) by linarith, abs_mul,
      abs_of_pos he] at this
    exact lt_of_mul_lt_mul_left (this.trans_lt hηr) he.le
  have hval : ∀ {x}, |x - x₀| ≤ r → bumpLevel {x₀} r ℓ₀ (fun _ => l) x = l := fun hx =>
    bumpLevel_eq_value hr hsep (Finset.mem_singleton_self _) hx
  have hturn : ∀ {X}, X = x₀ ∨ r < |X - x₀| →
      bumpLevel {x₀} r ℓ₀ (fun _ => l) X - e * X ≠ 0 := by
    intro X hX h0
    rcases hX with rfl | hX
    · rw [hval (by simpa using hr.le)] at h0
      exact hne (by linarith)
    · exact hX.not_gt (hnear X h0)
  refine ⟨hT.hasSimpleZeros_of_affine (fun x _ h0 => ⟨l, e, he.ne', ?_⟩) (hturn ha) (hturn hb),
    fun i t ht hy => ?_⟩
  · filter_upwards [(show Continuous fun y => |y - x₀| by fun_prop).continuousAt.eventually
      (eventually_lt_nhds (hnear x h0))] with y hy
    rw [hval hy.le]
  · exfalso
    have hx := F.abs_apply_zero_le ht
    have hyR := abs_apply_one_le ht
    rw [hy, abs_mul, abs_of_pos hH] at hyR
    have h₁ := (le_div_iff₀' hH).2 hyR
    have h₂ := hband (L.curve i t 0)
    have h₃ := abs_sub_abs_le_abs_sub (e * x₀) (bumpLevel {x₀} r ℓ₀ (fun _ => l) (L.curve i t 0))
    have h₄ := abs_sub_abs_le_abs_sub (bumpLevel {x₀} r ℓ₀ (fun _ => l) (L.curve i t 0))
      (e * L.curve i t 0)
    rw [abs_sub_comm] at h₂
    rw [abs_mul e (L.curve i t 0), abs_of_pos he] at h₄
    nlinarith [mul_le_mul_of_nonneg_left hx he.le]

/-- Just over the level of a turn the line is bumped through clear factors; letting the bump down
passes the turn with a curl stretch between two regular ones. -/
theorem IsTurnPair.exists_curl_window (hT : F.IsTurnPair a b) (he : 0 < e) {t : ℝ}
    (ht : t = a ∨ t = b) (hcurl : F.HasCurls a b e t)
    (hfar : F.radius / F.height + e * F.radius < |e * L.curve F.component t 0|) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ η, 0 < η ∧ η < δ ∧ ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧
      (∀ v ∈ Icc (0 : ℝ) 1, F.IsClear fun x =>
        (e * L.curve F.component t 0 + η - e * x) +
          v * (B x - (e * L.curve F.component t 0 + η - e * x))) ∧
      ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ : ℝ),
        0 ≤ s₀ → s₀ < s₁ → s₁ ≤ 1 → (∀ s ∈ Icc s₀ s₁, θ s = π / 2) →
        (∀ s ∈ Icc s₀ s₁, ∀ x, d s x = B x + smoothTransition ((s - s₀) / (s₁ - s₀)) *
          ((e * L.curve F.component t 0 - η - e * x) - B x)) →
        ∃ u v, s₀ ≤ u ∧ u < v ∧ v ≤ s₁ ∧ F.IsRegularStretch θ d s₀ u ∧
          F.IsRegularStretch θ d v s₁ ∧
          F.IsCurlStretch a b h u v t (decide (L.curve F.component t 0 < 0)) := by
  set x₀ := L.curve F.component t 0 with hx₀
  have hne : L.curve F.component a 0 ≠ L.curve F.component b 0 := fun hab => by
    have h₁ := hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩
    have h₂ := hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩
    rw [F.apply_zero_last, ← hab] at h₂
    nlinarith
  have hlim : ∀ {m : ℝ}, 0 < m → ∀ᶠ r in 𝓝[>] (0 : ℝ), r < m := fun hm =>
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hm)
  have h2r : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos two_pos hr
  obtain ⟨r, hr, hrab, hcr⟩ : ∃ r, 0 < r ∧
      r < |L.curve F.component a 0 - L.curve F.component b 0| ∧
      ∀ (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (h : F.IsBend π θ d) (s₀ s₁ τ : ℝ),
        F.IsCurlPassage θ d e (1 + e) x₀ (2 * r) s₀ s₁ τ →
          ∃ u v, s₀ ≤ u ∧ u < τ ∧ τ < v ∧ v ≤ s₁ ∧
            F.IsCurlStretch a b h u v t (decide (x₀ < 0)) :=
    (eventually_mem_nhdsWithin.and ((hlim (abs_pos.2 (sub_ne_zero.2 hne))).and
      (h2r.eventually (hcurl (1 + e))))).exists
  set η := min (δ / 2) (min r (min (e * r / 2)
    ((|e * x₀| - (F.radius / F.height + e * F.radius)) / 2)))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min hr (lt_min (half_pos (mul_pos he hr))
    (half_pos (sub_pos.2 hfar))))
  have hηr : η ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hηer : η < e * r := by
    have : η ≤ e * r / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith [mul_pos he hr]
  have hfar' : F.radius / F.height + e * F.radius + η < |e * x₀| := by
    have : η ≤ (|e * x₀| - (F.radius / F.height + e * F.radius)) / 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have hab : (L.curve F.component a 0 = x₀ ∨ r < |L.curve F.component a 0 - x₀|) ∧
      (L.curve F.component b 0 = x₀ ∨ r < |L.curve F.component b 0 - x₀|) := by
    rcases ht with rfl | rfl
    · exact ⟨.inl rfl, .inr (by rwa [abs_sub_comm])⟩
    · exact ⟨.inr hrab, .inl rfl⟩
  have hclear : ∀ {ℓ₀ l : ℝ}, |ℓ₀ - e * x₀| ≤ η → |l - e * x₀| ≤ η → l ≠ e * x₀ →
      F.IsClear fun x => bumpLevel {x₀} r ℓ₀ (fun _ => l) x - e * x :=
    hT.isClear_curlLine he hr hηer hfar' hab.1 hab.2
  have hlow : |e * x₀ - η - e * x₀| ≤ η := by simp [abs_of_pos hη]
  have hhigh : |e * x₀ + η - e * x₀| ≤ η := by simp [abs_of_pos hη]
  have hsep : (({x₀} : Finset ℝ) : Set ℝ).Pairwise fun p q => 4 * r ≤ |p - q| := by simp
  set B : ℝ → ℝ := fun x => bumpLevel {x₀} r (e * x₀ - η) (fun _ => e * x₀ + η) x - e * x
  refine ⟨η, hη, (min_le_left _ _).trans_lt (half_lt_self hδ), B, contDiff_bumpLine,
    fun v hv => ?_, fun θ d h s₀ s₁ hs₀ hlt hs₁ hθ hd => ?_⟩
  · have heq : ∀ x, e * x₀ + η - e * x =
        bumpLevel {x₀} r (e * x₀ + η) (fun _ => e * x₀ + η) x - e * x := fun x => by
      rw [bumpLevel_eq_const fun _ _ => rfl]
    simp only [B, heq, bumpLine_combination, sub_self, mul_zero, add_zero]
    exact hclear (abs_combination_le hv hhigh hlow) hhigh (by linarith)
  set lv : ℝ → ℝ := fun s => e * x₀ + η * (1 - 2 * smoothTransition ((s - s₀) / (s₁ - s₀)))
    with hlvdef
  have hlv : ∀ s, |lv s - e * x₀| ≤ η := fun s => by
    rw [hlvdef, add_sub_cancel_left, abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le (abs_le.2
      ⟨by linarith [smoothTransition.le_one ((s - s₀) / (s₁ - s₀))],
        by linarith [smoothTransition.nonneg ((s - s₀) / (s₁ - s₀))]⟩)
  have hds : ∀ s ∈ Icc s₀ s₁, ∀ x,
      d s x = bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s) x - e * x := fun s hs x => by
    rw [hd s hs x, show e * x₀ - η - e * x =
      bumpLevel {x₀} r (e * x₀ - η) (fun _ => e * x₀ - η) x - e * x by
        rw [bumpLevel_eq_const fun _ _ => rfl]]
    simp only [B, bumpLine_combination, sub_self, mul_zero, add_zero, hlvdef]
    congr 2
    funext p
    ring
  have hA : ∀ s ∈ Icc s₀ s₁, (fun x => cos (θ s) + d s x) =
      fun x => bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s) x - e * x := fun s hs => by
    rw [clearFactor_eq (hθ s hs), funext (hds s hs)]
  set τ := (s₀ + s₁) / 2 with hτdef
  have hτ : τ ∈ Ioo s₀ s₁ := ⟨by linarith, by linarith⟩
  have hτI : τ ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hτ
  have hu : (τ - s₀) / (s₁ - s₀) = 1 / 2 := by
    simp only [hτdef]
    field_simp [sub_ne_zero.2 hlt.ne']
    ring
  have hlvτ : lv τ = e * x₀ := by
    simp only [hlvdef, hu, smoothTransition_half]
    ring
  have hreg : ∀ s ∈ Icc s₀ s₁, s ≠ τ → F.IsClear fun x => cos (θ s) + d s x := fun s hs hsτ => by
    rw [hA s hs]
    refine hclear hlow (hlv s) fun hh => hsτ ?_
    have hne' := Sweep.smoothTransition_ne_half (x := (s - s₀) / (s₁ - s₀))
    by_contra hsne
    refine hne' (fun hh' => hsne ?_) ?_
    · rw [div_eq_iff (sub_ne_zero.2 hlt.ne')] at hh'
      simp only [hτdef]
      linarith
    · simp only [hlvdef] at hh
      have h0 : η * (1 - 2 * smoothTransition ((s - s₀) / (s₁ - s₀))) = 0 := by linarith
      linarith [(mul_eq_zero.1 h0).resolve_left hη.ne']
  have hval : ∀ s x, |x - x₀| ≤ r →
      bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s) x = lv s :=
    fun s x hx => bumpLevel_eq_value hr hsep (Finset.mem_singleton_self _) hx
  have hband : ∀ s x,
      |bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s) x - e * x₀| ≤ η := fun s x => by
    have := bumpLevel_mem_Icc (ℓ₀ := e * x₀ - η) (ℓ := fun _ => lv s) hr hsep
      (m := e * x₀ - η) (M := e * x₀ + η) ⟨le_rfl, by linarith⟩
      (fun _ _ => ⟨by linarith [(abs_le.1 (hlv s)).1], by linarith [(abs_le.1 (hlv s)).2]⟩) x
    exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have hpass : F.IsCurlPassage θ d e (1 + e) x₀ (2 * r) s₀ s₁ τ := by
    refine ⟨hτ, hs₀, hs₁, hθ, fun s hs x => ?_, ?_, ?_, fun x _ h0 => ?_, fun s hs x hx => ?_,
      hreg⟩
    · rcases lt_or_ge (|x - x₀|) (2 * r) with hx | hx
      · have hb : ∀ s' ∈ Icc s₀ s₁, |d s' x| ≤ (1 + e) * (2 * r) := fun s' hs' => by
          rw [hds s' hs' x, show bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s') x - e * x =
            (bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s') x - e * x₀) - e * (x - x₀) by ring]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos he]
          nlinarith [hband s' x, mul_le_mul_of_nonneg_left hx.le he.le]
        exact .inr ⟨hx, hb s hs, hb τ hτI⟩
      · refine .inl ?_
        rw [hds s hs, hds τ hτI, bumpLevel_eq_base hr, bumpLevel_eq_base hr] <;>
          · intro p hp
            rwa [Finset.mem_singleton.1 hp]
    · filter_upwards [(show Continuous fun y => |y - x₀| by fun_prop).continuousAt.eventually
        (eventually_lt_nhds (show |x₀ - x₀| < r by simpa using hr))] with y hy
      rw [hds τ hτI y, hval τ y hy.le, hlvτ]
      ring
    · have hev : (fun s => d s x₀) =ᶠ[𝓝 τ] fun s => lv s - e * x₀ := by
        filter_upwards [(Icc_mem_nhds hτ.1 hτ.2 : Icc s₀ s₁ ∈ 𝓝 τ)] with s hs
        rw [hds s hs, hval s x₀ (by simpa using hr.le)]
      have hhalf : HasDerivAt smoothTransition 2 ((τ - s₀) / (s₁ - s₀)) := by
        rw [hu]; exact smoothTransition_hasDerivAt_half
      have hvd := HasDerivAt.comp (h := fun s => (s - s₀) / (s₁ - s₀)) τ hhalf
        (((hasDerivAt_id' τ).sub_const s₀).div_const (s₁ - s₀))
      rw [hev.deriv_eq, show (fun s => lv s - e * x₀) = fun s => η * (1 - 2 *
        (smoothTransition ∘ fun s => (s - s₀) / (s₁ - s₀)) s) from funext fun s => by
          simp [hlvdef, Function.comp]]
      rw [(((hvd.const_mul 2).const_sub 1).const_mul η).deriv]
      have : 0 < η * (2 * (2 * (1 / (s₁ - s₀)))) := by
        have := sub_pos.2 hlt
        positivity
      linarith
    · rw [hds τ hτI] at h0
      have := hband τ x
      rw [show bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv τ) x - e * x₀ = e * (x - x₀) by linarith,
        abs_mul, abs_of_pos he] at this
      have hxr : |x - x₀| < r := lt_of_mul_lt_mul_left (this.trans_lt hηer) he.le
      rw [hval τ x hxr.le, hlvτ, ← mul_sub] at h0
      linarith [(mul_eq_zero.1 h0).resolve_left he.ne']
    · have hH : 0 < F.height := F.radius_pos.trans F.radius_lt_height
      rw [hds s hs x]
      refine (div_lt_iff₀' hH).1 ?_
      have h₁ := hband s x
      have h₂ := abs_sub_abs_le_abs_sub (e * x₀)
        (bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s) x)
      have h₃ := abs_sub_abs_le_abs_sub (bumpLevel {x₀} r (e * x₀ - η) (fun _ => lv s) x) (e * x)
      rw [abs_sub_comm] at h₁
      rw [abs_mul e x, abs_of_pos he] at h₃
      nlinarith [mul_le_mul_of_nonneg_left hx he.le]
  obtain ⟨u, v, hu', huτ, hτv, hv', hcs⟩ := hcr θ d h s₀ s₁ τ hpass
  exact ⟨u, v, hu', huτ.trans hτv, hv',
    fun s hs => hreg s ⟨hs.1, by linarith [hs.2]⟩ (hs.2.trans_lt huτ).ne,
    fun s hs => hreg s ⟨by linarith [hs.1], hs.2⟩ (hτv.trans_le hs.1).ne', hcs⟩

end Canon.Link.FarArc

end
