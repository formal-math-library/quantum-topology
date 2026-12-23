import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Height profiles for the laws of stacking

The unit laws and the associativity of the stacking of ribbon diagrams compare figures that
differ by a change of heights which is affine, with given slopes, on finitely many pieces of the
cube and is the identity near its bottom and its top.

* `RibbonGraphB.exists_height_profile`, `RibbonGraphB.exists_height_profile₃`: a smooth increasing
  bijection of the line that is the identity near `0` and near `1` and a given affine map on
  one, or on three, given closed intervals between them.
* `RibbonGraphB.exists_glue_affine`: the step of the construction, which continues a smooth
  increasing function by an increasing affine map.
-/

open Set Filter
open scoped Topology ContDiff

namespace RibbonGraphB

/-! ### Gluing affine pieces -/

/-- An increasing affine map that is below a bound at a point stays below it at some point
further to the right, before a given point. -/
theorem exists_gt_affine_lt {a b q P M : ℝ} (ha : 0 < a) (hq : q < P) (hM : a * q + b < M) :
    ∃ u : ℝ, q < u ∧ u < P ∧ a * u + b < M := by
  have h1 : 0 < P - q := sub_pos.2 hq
  have h2 : 0 < (M - (a * q + b)) / a := div_pos (sub_pos.2 hM) ha
  have h3 : 0 < min (P - q) ((M - (a * q + b)) / a) := lt_min h1 h2
  have h4 : min (P - q) ((M - (a * q + b)) / a) ≤ P - q := min_le_left _ _
  have h5 : min (P - q) ((M - (a * q + b)) / a) ≤ (M - (a * q + b)) / a := min_le_right _ _
  have h6 : a * ((M - (a * q + b)) / a) = M - (a * q + b) := mul_div_cancel₀ _ ha.ne'
  have h7 := mul_le_mul_of_nonneg_left h5 ha.le
  rw [h6] at h7
  refine ⟨q + min (P - q) ((M - (a * q + b)) / a) / 2, by linarith, by linarith, ?_⟩
  have h8 : a * (q + min (P - q) ((M - (a * q + b)) / a) / 2) + b =
      a * q + b + a * min (P - q) ((M - (a * q + b)) / a) / 2 := by ring
  rw [h8]
  linarith

/-- An increasing affine map that is above a bound at a point stays above it at some point
further to the left, after a given point. -/
theorem exists_lt_affine_gt {a b q P M : ℝ} (ha : 0 < a) (hq : q < P) (hM : M < a * P + b) :
    ∃ s : ℝ, q < s ∧ s < P ∧ M < a * s + b := by
  have h1 : 0 < P - q := sub_pos.2 hq
  have h2 : 0 < (a * P + b - M) / a := div_pos (sub_pos.2 hM) ha
  have h3 : 0 < min (P - q) ((a * P + b - M) / a) := lt_min h1 h2
  have h4 : min (P - q) ((a * P + b - M) / a) ≤ P - q := min_le_left _ _
  have h5 : min (P - q) ((a * P + b - M) / a) ≤ (a * P + b - M) / a := min_le_right _ _
  have h6 : a * ((a * P + b - M) / a) = a * P + b - M := mul_div_cancel₀ _ ha.ne'
  have h7 := mul_le_mul_of_nonneg_left h5 ha.le
  rw [h6] at h7
  refine ⟨P - min (P - q) ((a * P + b - M) / a) / 2, by linarith, by linarith, ?_⟩
  have h8 : a * (P - min (P - q) ((a * P + b - M) / a) / 2) + b =
      a * P + b - a * min (P - q) ((a * P + b - M) / a) / 2 := by ring
  rw [h8]
  linarith

/-- The derivative of an affine map is its slope. -/
theorem hasDerivAt_affine (a b z : ℝ) : HasDerivAt (fun x : ℝ => a * x + b) a z := by
  simpa using ((hasDerivAt_id z).const_mul a).add_const b

/-- A function that is affine on an open interval has the slope as derivative there. -/
theorem deriv_eq_of_affine_on {h : ℝ → ℝ} {a b s t z : ℝ}
    (hst : ∀ x, s < x → x < t → h x = a * x + b) (hs : s < z) (ht : z < t) : deriv h z = a := by
  have e : h =ᶠ[𝓝 z] fun x => a * x + b := by
    filter_upwards [Ioo_mem_nhds hs ht] with x hx
    exact hst x hx.1 hx.2
  rw [e.deriv_eq]
  exact (hasDerivAt_affine a b z).deriv

/-- Gluing an affine piece: a smooth function with positive derivative whose value at `u` is
below the value at `p > u` of an increasing affine map can be changed after `u` to a smooth
function with positive derivative that is this affine map from some point before `p` on. -/
theorem exists_glue_affine {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hf' : ∀ t, 0 < deriv f t)
    {a b u p : ℝ} (ha : 0 < a) (hup : u < p) (hfu : f u < a * p + b) :
    ∃ (h : ℝ → ℝ) (p' : ℝ), ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ u < p' ∧ p' < p ∧
      (∀ t, t ≤ u → h t = f t) ∧ ∀ t, p' ≤ t → h t = a * t + b := by
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_lt_affine_gt ha hup hfu
  have hg : ContDiff ℝ ∞ fun x : ℝ => a * x + b :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hg' : ∀ t, 0 < deriv (fun x : ℝ => a * x + b) t := fun t => by
    rw [(hasDerivAt_affine a b t).deriv]
    exact ha
  obtain ⟨h, hh, hh', h1, h2⟩ := exists_smooth_increasing_glue hf hg hf' hg' hs1 hs3
  exact ⟨h, s, hh, hh', hs1, hs2, h1, h2⟩

/-- A smooth function with positive derivative that is the identity far to the left and far to
the right is an increasing bijection of the line. -/
theorem strictMono_surjective_of_eq_id {h : ℝ → ℝ} (hc : ContDiff ℝ ∞ h)
    (hd : ∀ z, 0 < deriv h z) {ε c : ℝ} (hl : ∀ t, t ≤ ε → h t = t)
    (hr : ∀ t, c ≤ t → h t = t) : StrictMono h ∧ Function.Surjective h := by
  refine ⟨strictMono_of_deriv_pos hd, hc.continuous.surjective ?_ ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop c] with t ht
    exact (hr t ht).symm
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot ε] with t ht
    exact (hl t ht).symm

/-! ### Height profiles -/

/-- **A height profile with one affine piece.** Given an increasing affine map `z ↦ a z + b`
that sends the interval `[p, q]` inside `(0, 1)` into `(0, 1)`, there is a smooth increasing
bijection of the line that is the identity near `0` and near `1` and is this affine map on
`[p, q]`. -/
theorem exists_height_profile {a b p q : ℝ} (ha : 0 < a) (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (h0 : 0 < a * p + b) (h1 : a * q + b < 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, 0 < deriv h z) ∧ (∀ᶠ z in 𝓝 0, h z = z) ∧
      (∀ᶠ z in 𝓝 1, h z = z) ∧ (∀ z ∈ Icc p q, h z = a * z + b ∧ deriv h z = a) ∧
      StrictMono h ∧ Function.Surjective h ∧ h 0 = 0 ∧ h 1 = 1 := by
  obtain ⟨ε, hε0, hεp, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < p ∧ ε < a * p + b := by
    have h3 : 0 < min p (a * p + b) := lt_min hp h0
    have h4 : min p (a * p + b) ≤ p := min_le_left _ _
    have h5 : min p (a * p + b) ≤ a * p + b := min_le_right _ _
    exact ⟨min p (a * p + b) / 2, by linarith, by linarith, by linarith⟩
  have hid' : ∀ t : ℝ, 0 < deriv (id : ℝ → ℝ) t := fun t => by
    rw [deriv_id]
    exact one_pos
  obtain ⟨h₁, p', hc₁, hd₁, hp'1, hp'2, he₁, hL₁⟩ :=
    exists_glue_affine (f := id) contDiff_id hid' ha hεp hεb
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_gt_affine_lt ha hq h1
  have hfu : h₁ u < 1 * 1 + 0 := by
    rw [hL₁ u (by linarith)]
    linarith
  obtain ⟨h, c, hc, hd, hc1, hc2, he, hL⟩ := exists_glue_affine hc₁ hd₁ one_pos hu2 hfu
  have hleft : ∀ t, t ≤ ε → h t = t := fun t ht => by
    rw [he t (by linarith), he₁ t ht]
    rfl
  have hright : ∀ t, c ≤ t → h t = t := fun t ht => by
    rw [hL t ht]
    ring
  have hmid : ∀ x, p' < x → x < u → h x = a * x + b := fun x hx1 hx2 => by
    rw [he x hx2.le, hL₁ x hx1.le]
  obtain ⟨hmono, hsurj⟩ := strictMono_surjective_of_eq_id hc hd hleft hright
  refine ⟨h, hc, hd, ?_, ?_, ?_, hmono, hsurj, hleft 0 hε0.le, hright 1 hc2.le⟩
  · filter_upwards [Iio_mem_nhds hε0] with z hz
    exact hleft z (le_of_lt hz)
  · filter_upwards [Ioi_mem_nhds hc2] with z hz
    exact hright z (le_of_lt hz)
  · intro z hz
    have hz1 : p' < z := lt_of_lt_of_le hp'2 hz.1
    have hz2 : z < u := lt_of_le_of_lt hz.2 hu1
    exact ⟨hmid z hz1 hz2, deriv_eq_of_affine_on hmid hz1 hz2⟩

/-- **A height profile with three affine pieces.** Given three increasing affine maps and three
intervals `[p₁, q₁]`, `[p₂, q₂]`, `[p₃, q₃]` inside `(0, 1)`, in this order, whose images under
the respective maps lie inside `(0, 1)` in the same order, there is a smooth increasing
bijection of the line that is the identity near `0` and near `1` and is the respective affine
map on each of the three intervals. -/
theorem exists_height_profile₃ {a₁ b₁ p₁ q₁ a₂ b₂ p₂ q₂ a₃ b₃ p₃ q₃ : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hp₁ : 0 < p₁) (h₁ : p₁ < q₁) (h₁₂ : q₁ < p₂) (h₂ : p₂ < q₂)
    (h₂₃ : q₂ < p₃) (h₃ : p₃ < q₃) (hq₃ : q₃ < 1) (h0 : 0 < a₁ * p₁ + b₁)
    (hm₁ : a₁ * q₁ + b₁ < a₂ * p₂ + b₂) (hm₂ : a₂ * q₂ + b₂ < a₃ * p₃ + b₃)
    (h1 : a₃ * q₃ + b₃ < 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ z, 0 < deriv h z) ∧ (∀ᶠ z in 𝓝 0, h z = z) ∧
      (∀ᶠ z in 𝓝 1, h z = z) ∧ (∀ z ∈ Icc p₁ q₁, h z = a₁ * z + b₁ ∧ deriv h z = a₁) ∧
      (∀ z ∈ Icc p₂ q₂, h z = a₂ * z + b₂ ∧ deriv h z = a₂) ∧
      (∀ z ∈ Icc p₃ q₃, h z = a₃ * z + b₃ ∧ deriv h z = a₃) ∧
      StrictMono h ∧ Function.Surjective h ∧ h 0 = 0 ∧ h 1 = 1 := by
  obtain ⟨ε, hε0, hεp, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < p₁ ∧ ε < a₁ * p₁ + b₁ := by
    have h3 : 0 < min p₁ (a₁ * p₁ + b₁) := lt_min hp₁ h0
    have h4 : min p₁ (a₁ * p₁ + b₁) ≤ p₁ := min_le_left _ _
    have h5 : min p₁ (a₁ * p₁ + b₁) ≤ a₁ * p₁ + b₁ := min_le_right _ _
    exact ⟨min p₁ (a₁ * p₁ + b₁) / 2, by linarith, by linarith, by linarith⟩
  have hid' : ∀ t : ℝ, 0 < deriv (id : ℝ → ℝ) t := fun t => by
    rw [deriv_id]
    exact one_pos
  -- the first piece
  obtain ⟨f₁, s₁, hc₁, hd₁, hs₁1, hs₁2, he₁, hL₁⟩ :=
    exists_glue_affine (f := id) contDiff_id hid' ha₁ hεp hεb
  obtain ⟨u₁, hu₁1, hu₁2, hu₁3⟩ := exists_gt_affine_lt ha₁ h₁₂ hm₁
  have hfu₁ : f₁ u₁ < a₂ * p₂ + b₂ := by
    rw [hL₁ u₁ (by linarith)]
    exact hu₁3
  -- the second piece
  obtain ⟨f₂, s₂, hc₂, hd₂, hs₂1, hs₂2, he₂, hL₂⟩ := exists_glue_affine hc₁ hd₁ ha₂ hu₁2 hfu₁
  obtain ⟨u₂, hu₂1, hu₂2, hu₂3⟩ := exists_gt_affine_lt ha₂ h₂₃ hm₂
  have hfu₂ : f₂ u₂ < a₃ * p₃ + b₃ := by
    rw [hL₂ u₂ (by linarith)]
    exact hu₂3
  -- the third piece
  obtain ⟨f₃, s₃, hc₃, hd₃, hs₃1, hs₃2, he₃, hL₃⟩ := exists_glue_affine hc₂ hd₂ ha₃ hu₂2 hfu₂
  obtain ⟨u₃, hu₃1, hu₃2, hu₃3⟩ := exists_gt_affine_lt ha₃ hq₃ h1
  have hfu₃ : f₃ u₃ < 1 * 1 + 0 := by
    rw [hL₃ u₃ (by linarith)]
    linarith
  -- back to the identity
  obtain ⟨h, c, hc, hd, hc1, hc2, he, hL⟩ := exists_glue_affine hc₃ hd₃ one_pos hu₃2 hfu₃
  have hleft : ∀ t, t ≤ ε → h t = t := fun t ht => by
    rw [he t (by linarith), he₃ t (by linarith), he₂ t (by linarith), he₁ t ht]
    rfl
  have hright : ∀ t, c ≤ t → h t = t := fun t ht => by
    rw [hL t ht]
    ring
  have hmid₁ : ∀ x, s₁ < x → x < u₁ → h x = a₁ * x + b₁ := fun x hx1 hx2 => by
    rw [he x (by linarith), he₃ x (by linarith), he₂ x hx2.le, hL₁ x hx1.le]
  have hmid₂ : ∀ x, s₂ < x → x < u₂ → h x = a₂ * x + b₂ := fun x hx1 hx2 => by
    rw [he x (by linarith), he₃ x hx2.le, hL₂ x hx1.le]
  have hmid₃ : ∀ x, s₃ < x → x < u₃ → h x = a₃ * x + b₃ := fun x hx1 hx2 => by
    rw [he x hx2.le, hL₃ x hx1.le]
  obtain ⟨hmono, hsurj⟩ := strictMono_surjective_of_eq_id hc hd hleft hright
  refine ⟨h, hc, hd, ?_, ?_, ?_, ?_, ?_, hmono, hsurj, hleft 0 hε0.le, hright 1 hc2.le⟩
  · filter_upwards [Iio_mem_nhds hε0] with z hz
    exact hleft z (le_of_lt hz)
  · filter_upwards [Ioi_mem_nhds hc2] with z hz
    exact hright z (le_of_lt hz)
  · intro z hz
    have hz1 : s₁ < z := lt_of_lt_of_le hs₁2 hz.1
    have hz2 : z < u₁ := lt_of_le_of_lt hz.2 hu₁1
    exact ⟨hmid₁ z hz1 hz2, deriv_eq_of_affine_on hmid₁ hz1 hz2⟩
  · intro z hz
    have hz1 : s₂ < z := lt_of_lt_of_le hs₂2 hz.1
    have hz2 : z < u₂ := lt_of_le_of_lt hz.2 hu₂1
    exact ⟨hmid₂ z hz1 hz2, deriv_eq_of_affine_on hmid₂ hz1 hz2⟩
  · intro z hz
    have hz1 : s₃ < z := lt_of_lt_of_le hs₃2 hz.1
    have hz2 : z < u₃ := lt_of_le_of_lt hz.2 hu₃1
    exact ⟨hmid₃ z hz1 hz2, deriv_eq_of_affine_on hmid₃ hz1 hz2⟩

end RibbonGraphB
