/-
The strips of the orbit picture of two strands are families of pairs of strips.
-/
import Canon.Lemmas.Skein.TwoStrand.PairStrips

/-!
# The families of strips of the orbit picture

The pictures of two strands crossing twice (`Skein.TwoStrand.pairSet`) are joined to the straight
pair by one-parameter families of pairs of graph strips.  This file shows that the three
families of `Canon.Lemmas.Skein.TwoStrand.PairStrips` are families of pairs of strips in the
sense of `Skein.TwoStrand.IsPairFamily`, and computes the sets they sweep out at the time `1`.

## Main results

* `Skein.TwoStrand.isPairFamily_placeFamily`: the two ends of the segment from the straight pair
  to a picture, in the parametrisation with sheared cross-sections.
* `Skein.TwoStrand.isPairFamily_moveFamily`: the isotopy from the straight pair to the picture
  in which one strand passes over the other at both crossings.
* `Skein.TwoStrand.isPairFamily_throughFamily`: the planar isotopy from the straight pair to the
  through-going pair.
* `Skein.TwoStrand.pairImage_placeFamily_one`, `Skein.TwoStrand.pairImage_moveFamily_one`,
  `Skein.TwoStrand.pairImage_throughFamily_one`: the pictures at the time `1`.
* `Skein.TwoStrand.pairSet_subset_standardBall`: the pictures lie in the standard ball.
-/

open Set

open scoped ContDiff

noncomputable section

namespace Skein

namespace TwoStrand

/-! ### Immersions from two coordinate functions -/

/-- A differentiable map `G` of the plane into `ℝ³` has injective derivative at `q` if some
function `B` of `ℝ³` gives back the second parameter along `G` and some function `A` of `ℝ³` has
nonzero derivative along the curve `t ↦ G (t, q.2)` at `q.1`. -/
theorem injective_fderiv_of_coords {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {q : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G q) {A B : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA : DifferentiableAt ℝ A (G q)) (hB : DifferentiableAt ℝ B (G q))
    (hBG : ∀ x, B (G x) = x.2) {c : ℝ} (hc : c ≠ 0)
    (hAG : HasDerivAt (fun t => A (G (t, q.2))) c q.1) :
    Function.Injective (fderiv ℝ G q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : HasFDerivAt (fun x => B (G x)) ((fderiv ℝ B (G q)).comp (fderiv ℝ G q)) q :=
    hB.hasFDerivAt.comp q hG.hasFDerivAt
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => B (G x)) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    rw [funext hBG]
    exact hasFDerivAt_snd
  have hb : v.2 = 0 := by
    have h3 := DFunLike.congr_fun (h1.unique h2) v
    rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h3
    exact h3.symm
  have h4 : HasDerivAt (fun t => G (t, q.2)) (fderiv ℝ G q (1, 0)) q.1 :=
    hG.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have h5 : HasDerivAt (fun t => A (G (t, q.2))) (fderiv ℝ A (G q) (fderiv ℝ G q (1, 0))) q.1 :=
    hA.hasFDerivAt.comp_hasDerivAt q.1 h4
  have h6 := h5.unique hAG
  have hv' : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [hb]
  rw [hv', map_smul] at hv
  by_contra hne
  have ha : v.1 ≠ 0 := fun h => hne (by rw [hv', h, zero_smul])
  have hD : fderiv ℝ G q (1, 0) = 0 := (smul_eq_zero.1 hv).resolve_left ha
  rw [hD, map_zero] at h6
  exact hc h6.symm

/-- Two points of `ℝ³` with the same coordinates are equal. -/
theorem vec_eq_iff {a b c a' b' c' : ℝ} :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c'] ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
    exact ⟨h0, h1, h2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-! ### The hills -/

/-- The height functions are smooth. -/
theorem contDiff_height (e₁ e₂ ς : ℝ) : ContDiff ℝ ∞ (height e₁ e₂ ς) := by
  have hh := contDiff_hill
  unfold height
  fun_prop

/-- The hill over the crossing at `u = -1` vanishes over `0 ≤ u`. -/
theorem hill_left_eq_zero {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u s : ℝ} (hu : 0 ≤ u) (hs : |s| ≤ 1) :
    hill (8 * (u + 1) - ς * s / 4) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  refine hill_of_one_le (le_abs.2 (Or.inl ?_))
  rcases hς with rfl | rfl <;> linarith

/-- The hill over the crossing at `u = 1` vanishes over `u ≤ 0`. -/
theorem hill_right_eq_zero {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u s : ℝ} (hu : u ≤ 0) (hs : |s| ≤ 1) :
    hill (8 * (u - 1) + ς * s / 4) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  refine hill_of_one_le (le_abs.2 (Or.inr ?_))
  rcases hς with rfl | rfl <;> linarith

/-- The hill over the crossing at `u = -1` is positive over `|u + 1| ≤ 1/16`. -/
theorem hill_left_pos {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u s : ℝ} (hu : |u + 1| ≤ 1 / 16)
    (hs : |s| ≤ 1) : 0 < hill (8 * (u + 1) - ς * s / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨h3, h4⟩ := abs_le.1 hu
  refine hill_pos_iff.2 (abs_lt.2 ?_)
  rcases hς with rfl | rfl <;> constructor <;> linarith

/-- The hill over the crossing at `u = 1` is positive over `|u - 1| ≤ 1/16`. -/
theorem hill_right_pos {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u s : ℝ} (hu : |u - 1| ≤ 1 / 16)
    (hs : |s| ≤ 1) : 0 < hill (8 * (u - 1) + ς * s / 4) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨h3, h4⟩ := abs_le.1 hu
  refine hill_pos_iff.2 (abs_lt.2 ?_)
  rcases hς with rfl | rfl <;> constructor <;> linarith

/-- The height functions vanish near the two ends. -/
theorem height_eq_zero (e₁ e₂ : ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u s : ℝ} (hu : 5 / 2 ≤ |u|)
    (hs : |s| ≤ 1) : height e₁ e₂ ς (u, s) = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have ha : hill (8 * (u + 1) - ς * s / 4) = 0 := by
    refine hill_of_one_le ?_
    rcases le_abs.1 hu with h | h
    · refine le_abs.2 (Or.inl ?_)
      rcases hς with rfl | rfl <;> linarith
    · refine le_abs.2 (Or.inr ?_)
      rcases hς with rfl | rfl <;> linarith
  have hb : hill (8 * (u - 1) + ς * s / 4) = 0 := by
    refine hill_of_one_le ?_
    rcases le_abs.1 hu with h | h
    · refine le_abs.2 (Or.inl ?_)
      rcases hς with rfl | rfl <;> linarith
    · refine le_abs.2 (Or.inr ?_)
      rcases hς with rfl | rfl <;> linarith
  show e₁ * hill (8 * (u + 1) - ς * s / 4) + e₂ * hill (8 * (u - 1) + ς * s / 4) = 0
  rw [ha, hb]
  ring

/-- The height functions are at most `2` in absolute value. -/
theorem abs_height_le {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) (ς : ℝ)
    (q : ℝ × ℝ) : |height e₁ e₂ ς q| ≤ 2 := by
  have a0 := hill_nonneg (8 * (q.1 + 1) - ς * q.2 / 4)
  have a1 := hill_le_one (8 * (q.1 + 1) - ς * q.2 / 4)
  have b0 := hill_nonneg (8 * (q.1 - 1) + ς * q.2 / 4)
  have b1 := hill_le_one (8 * (q.1 - 1) + ς * q.2 / 4)
  unfold height
  rw [abs_le]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> constructor <;> linarith

/-! ### The deformed strands -/

/-- The deformed strands are smooth. -/
theorem contDiff_pairStrip (e₁ e₂ : ℝ) (θ : ℝ × ℝ × ℝ) (ς : ℝ) :
    ContDiff ℝ ∞ (pairStrip e₁ e₂ θ ς) := by
  have hH := contDiff_height e₁ e₂ ς
  have hp := contDiff_profile
  have hb := contDiff_bump
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ς * ((1 - θ.2.1) * profile q.1 + θ.2.1) + q.2 / 16
    fun_prop
  · show ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      ς * ((1 - θ.1) * height e₁ e₂ ς q + θ.1 * (1 - θ.2.2) * e₁ * bump q.1)
    fun_prop

/-- At the parameters `(1, 1, 1)` the strands are the straight strips. -/
theorem pairStrip_one (e₁ e₂ ς : ℝ) : pairStrip e₁ e₂ (1, 1, 1) ς = strip ς (1 / 16) := by
  funext q
  refine vec_eq_iff.2 ⟨rfl, ?_, ?_⟩ <;> ring

/-- Near the two ends the deformed strands are the straight strips. -/
theorem pairStrip_of_le_abs (e₁ e₂ : ℝ) (θ : ℝ × ℝ × ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {u s : ℝ} (hu : 5 / 2 ≤ |u|) (hs : |s| ≤ 1) :
    pairStrip e₁ e₂ θ ς (u, s) = strip ς (1 / 16) (u, s) := by
  refine vec_eq_iff.2 ⟨rfl, ?_, ?_⟩
  · show ς * ((1 - θ.2.1) * profile u + θ.2.1) + s / 16 = ς + 1 / 16 * s
    rw [profile_of_le_abs (by linarith)]
    ring
  · show ς * ((1 - θ.1) * height e₁ e₂ ς (u, s) + θ.1 * (1 - θ.2.2) * e₁ * bump u) = 0
    rw [height_eq_zero e₁ e₂ hς hu hs, bump_of_le_abs (by linarith)]
    ring

/-- The deformed strands lie in the standard ball. -/
theorem pairStrip_mem_standardBall {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    {θ : ℝ × ℝ × ℝ} (hθ₁ : θ.1 ∈ Icc (0 : ℝ) 1) (hθ₂ : θ.2.1 ∈ Icc (0 : ℝ) 1)
    (hθ₃ : θ.2.2 ∈ Icc (0 : ℝ) 1) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : pairStrip e₁ e₂ θ ς q ∈ standardBall := by
  obtain ⟨⟨hu1, hu2⟩, hs1, hs2⟩ := hq
  obtain ⟨hp1, hp2⟩ := profile_mem q.1
  obtain ⟨hb1, hb2⟩ := bump_mem q.1
  obtain ⟨hH1, hH2⟩ := abs_le.1 (abs_height_le h₁ h₂ ς q)
  intro k
  fin_cases k
  · exact abs_le.2 ⟨hu1, hu2⟩
  · show |ς * ((1 - θ.2.1) * profile q.1 + θ.2.1) + q.2 / 16| ≤ 3
    have ha1 : -(7 / 8) ≤ (1 - θ.2.1) * profile q.1 + θ.2.1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hθ₂.2) (by linarith : (0 : ℝ) ≤ profile q.1 + 7 / 8),
        hθ₂.1]
    have ha2 : (1 - θ.2.1) * profile q.1 + θ.2.1 ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hθ₂.2) (by linarith : (0 : ℝ) ≤ 1 - profile q.1)]
    rw [abs_le]
    rcases hς with rfl | rfl <;> constructor <;> linarith
  · show |ς * ((1 - θ.1) * height e₁ e₂ ς q + θ.1 * (1 - θ.2.2) * e₁ * bump q.1)| ≤ 3
    have hw : |(1 - θ.2.2) * e₁ * bump q.1| ≤ 1 := by
      rw [abs_le]
      have := mul_nonneg (sub_nonneg.2 hθ₃.2) hb1
      have := mul_le_one₀ (by linarith [hθ₃.1] : 1 - θ.2.2 ≤ 1) hb1 hb2
      rcases h₁ with rfl | rfl <;> constructor <;> linarith
    obtain ⟨hw1, hw2⟩ := abs_le.1 hw
    have e : (1 - θ.1) * height e₁ e₂ ς q + θ.1 * (1 - θ.2.2) * e₁ * bump q.1 =
        (1 - θ.1) * height e₁ e₂ ς q + θ.1 * ((1 - θ.2.2) * e₁ * bump q.1) := by ring
    have hx1 : -2 ≤ (1 - θ.1) * height e₁ e₂ ς q + θ.1 * ((1 - θ.2.2) * e₁ * bump q.1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hθ₁.2) (by linarith : (0 : ℝ) ≤ height e₁ e₂ ς q + 2),
        mul_nonneg hθ₁.1 (by linarith : (0 : ℝ) ≤ (1 - θ.2.2) * e₁ * bump q.1 + 1), hθ₁.1]
    have hx2 : (1 - θ.1) * height e₁ e₂ ς q + θ.1 * ((1 - θ.2.2) * e₁ * bump q.1) ≤ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hθ₁.2) (by linarith : (0 : ℝ) ≤ 2 - height e₁ e₂ ς q),
        mul_nonneg hθ₁.1 (by linarith : (0 : ℝ) ≤ 1 - (1 - θ.2.2) * e₁ * bump q.1), hθ₁.1]
    rw [e, abs_le]
    rcases hς with rfl | rfl <;> constructor <;> linarith

/-- A graph strip `(u, s) ↦ (u, Y u + s / 16, Z (u, s))` is immersed. -/
theorem injective_fderiv_graphStrip {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {Y : ℝ → ℝ}
    (hG : Differentiable ℝ G) (hY : Differentiable ℝ Y) (h0 : ∀ x, G x 0 = x.1)
    (h1 : ∀ x, G x 1 = Y x.1 + x.2 / 16) (q : ℝ × ℝ) : Function.Injective (fderiv ℝ G q) := by
  have d0 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable
  have d1 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiable
  refine injective_fderiv_of_coords (A := fun p => p 0) (B := fun p => 16 * (p 1 - Y (p 0)))
    (hG q) (d0 _) (((d1.sub (hY.comp d0)).const_mul 16) _) (fun x => ?_) one_ne_zero ?_
  · show 16 * (G x 1 - Y (G x 0)) = x.2
    rw [h0, h1]
    ring
  · have e : (fun t => G (t, q.2) 0) = fun t : ℝ => t := funext fun t => h0 (t, q.2)
    show HasDerivAt (fun t => G (t, q.2) 0) 1 q.1
    rw [e]
    exact hasDerivAt_id q.1

/-- The deformed strands are immersed. -/
theorem injective_fderiv_pairStrip (e₁ e₂ : ℝ) (θ : ℝ × ℝ × ℝ) (ς : ℝ) (q : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (pairStrip e₁ e₂ θ ς) q) :=
  injective_fderiv_graphStrip (Y := fun u => ς * ((1 - θ.2.1) * profile u + θ.2.1))
    ((contDiff_pairStrip e₁ e₂ θ ς).differentiable (by simp))
    ((((contDiff_profile.differentiable (by simp)).const_mul (1 - θ.2.1)).add_const
      θ.2.1).const_mul ς) (fun _ => rfl) (fun _ => rfl) q

/-- The two deformed strands do not meet, along a path of the deformation parameters on which
the plateau is lowered only while the centre lines are apart and the hills replace the plateau
only when the centre lines are in place. -/
theorem pairStrip_one_ne_neg_one {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    {θ₁ θ₂ θ₃ : ℝ} (hθ₁ : θ₁ ∈ Icc (0 : ℝ) 1) (hθ₂ : θ₂ ∈ Icc (0 : ℝ) 1)
    (h23 : θ₂ < 1 → θ₃ = 0) (h12 : θ₁ < 1 → θ₂ = 0) (he : e₁ = e₂ ∨ θ₁ = 0) {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) :
    pairStrip e₁ e₂ (θ₁, θ₂, θ₃) 1 q ≠ pairStrip e₁ e₂ (θ₁, θ₂, θ₃) (-1) q' := by
  intro h
  obtain ⟨u, s⟩ := q
  obtain ⟨u', s'⟩ := q'
  have hu : u = u' := (vec_eq_iff.1 h).1
  subst hu
  have hy : 1 * ((1 - θ₂) * profile u + θ₂) + s / 16 =
      -1 * ((1 - θ₂) * profile u + θ₂) + s' / 16 := (vec_eq_iff.1 h).2.1
  have hz : 1 * ((1 - θ₁) * (e₁ * hill (8 * (u + 1) - 1 * s / 4) +
        e₂ * hill (8 * (u - 1) + 1 * s / 4)) + θ₁ * (1 - θ₃) * e₁ * bump u) =
      -1 * ((1 - θ₁) * (e₁ * hill (8 * (u + 1) - -1 * s' / 4) +
        e₂ * hill (8 * (u - 1) + -1 * s' / 4)) + θ₁ * (1 - θ₃) * e₁ * bump u) :=
    (vec_eq_iff.1 h).2.2
  have hs : |s| ≤ 1 := abs_le.2 hq.2
  have hs' : |s'| ≤ 1 := abs_le.2 hq'.2
  obtain ⟨hs1, hs2⟩ := hq.2
  obtain ⟨hs1', hs2'⟩ := hq'.2
  have ha : |(1 - θ₂) * profile u + θ₂| ≤ 1 / 16 := by
    rw [abs_le]
    constructor <;> linarith
  by_cases hθ₂' : θ₂ < 1
  · have hθ₃ := h23 hθ₂'
    subst hθ₃
    by_cases hθ₁' : θ₁ < 1
    · have hθ₂0 := h12 hθ₁'
      subst hθ₂0
      have hp : |profile u| ≤ 1 / 16 := by
        have e : (1 - (0 : ℝ)) * profile u + 0 = profile u := by ring
        rwa [e] at ha
      have hU := abs_le.1 (abs_abs_sub_one_le_of_abs_profile_le hp)
      have hb : bump u = 1 := bump_of_abs_le (by linarith [hU.2])
      rw [hb] at hz
      have h1θ : 0 < 1 - θ₁ := by linarith
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0] at hU
        have hu1 : |u - 1| ≤ 1 / 16 := abs_le.2 ⟨by linarith [hU.1], by linarith [hU.2]⟩
        have a0 := hill_left_eq_zero (ς := 1) (Or.inl rfl) hu0 hs
        have b0 := hill_left_eq_zero (ς := -1) (Or.inr rfl) hu0 hs'
        have a1 := hill_right_pos (ς := 1) (Or.inl rfl) hu1 hs
        have b1 := hill_right_pos (ς := -1) (Or.inr rfl) hu1 hs'
        rw [a0, b0] at hz
        have p1 := mul_pos h1θ a1
        have p2 := mul_pos h1θ b1
        rcases he with rfl | rfl
        · rcases h₁ with rfl | rfl <;> nlinarith [hθ₁.1]
        · rcases h₂ with rfl | rfl <;> nlinarith
      · rw [abs_of_nonpos hu0] at hU
        have hu1 : |u + 1| ≤ 1 / 16 := abs_le.2 ⟨by linarith [hU.2], by linarith [hU.1]⟩
        have a0 := hill_right_eq_zero (ς := 1) (Or.inl rfl) hu0 hs
        have b0 := hill_right_eq_zero (ς := -1) (Or.inr rfl) hu0 hs'
        have a1 := hill_left_pos (ς := 1) (Or.inl rfl) hu1 hs
        have b1 := hill_left_pos (ς := -1) (Or.inr rfl) hu1 hs'
        rw [a0, b0] at hz
        have p1 := mul_pos h1θ a1
        have p2 := mul_pos h1θ b1
        rcases h₁ with rfl | rfl <;> nlinarith [hθ₁.1]
    · have hθ₁1 : θ₁ = 1 := le_antisymm hθ₁.2 (not_lt.1 hθ₁')
      subst hθ₁1
      have hb : bump u = 0 := by
        rcases h₁ with rfl | rfl <;> linarith
      have hu2 : 2 ≤ |u| := by
        have h4 : 4 - u * u ≤ 0 := Real.smoothTransition.zero_iff_nonpos.1 hb
        have h5 := abs_mul_abs_self u
        nlinarith [abs_nonneg u]
      have hp := (profile_mem_of_le_abs (u := u) (by linarith)).1
      have ha' := (abs_le.1 ha).2
      nlinarith [mul_nonneg (sub_nonneg.2 hθ₂.2) (by linarith : (0 : ℝ) ≤ profile u - 3 / 4),
        hθ₂.1]
  · have hθ₂1 : θ₂ = 1 := le_antisymm hθ₂.2 (not_lt.1 hθ₂')
    subst hθ₂1
    have ha' := (abs_le.1 ha).2
    linarith

/-- **The deformed strands are embedded and disjoint**, along a path of the deformation
parameters on which the plateau is lowered only while the centre lines are apart and the hills
replace the plateau only when the centre lines are in place. -/
theorem pairStrip_inj {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    {θ : ℝ × ℝ × ℝ} (hθ₁ : θ.1 ∈ Icc (0 : ℝ) 1) (hθ₂ : θ.2.1 ∈ Icc (0 : ℝ) 1)
    (h23 : θ.2.1 < 1 → θ.2.2 = 0) (h12 : θ.1 < 1 → θ.2.1 = 0) (he : e₁ = e₂ ∨ θ.1 = 0)
    {ς ς' : ℝ} (hς : ς = 1 ∨ ς = -1) (hς' : ς' = 1 ∨ ς' = -1) {q q' : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) (hq' : q' ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)
    (h : pairStrip e₁ e₂ θ ς q = pairStrip e₁ e₂ θ ς' q') : ς = ς' ∧ q = q' := by
  obtain ⟨θ₁, θ₂, θ₃⟩ := θ
  have hsame : ∀ ς₀ : ℝ, pairStrip e₁ e₂ (θ₁, θ₂, θ₃) ς₀ q = pairStrip e₁ e₂ (θ₁, θ₂, θ₃) ς₀ q' →
      q = q' := by
    intro ς₀ h'
    have hu : q.1 = q'.1 := (vec_eq_iff.1 h').1
    have hy : ς₀ * ((1 - θ₂) * profile q.1 + θ₂) + q.2 / 16 =
        ς₀ * ((1 - θ₂) * profile q'.1 + θ₂) + q'.2 / 16 := (vec_eq_iff.1 h').2.1
    rw [← hu] at hy
    exact Prod.ext hu (by linarith)
  rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl
  · exact ⟨rfl, hsame 1 h⟩
  · exact absurd h (pairStrip_one_ne_neg_one h₁ h₂ hθ₁ hθ₂ h23 h12 he hq hq')
  · exact absurd h.symm (pairStrip_one_ne_neg_one h₁ h₂ hθ₁ hθ₂ h23 h12 he hq' hq)
  · exact ⟨rfl, hsame (-1) h⟩

/-! ### The path of the deformation parameters -/

/-- The path starts at `(1, 1, 1)`. -/
theorem moveAngle_zero : moveAngle 0 = (1, 1, 1) := by
  unfold moveAngle
  rw [Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num), sub_zero]

/-- The path ends at `(0, 0, 0)`. -/
theorem moveAngle_one : moveAngle 1 = 0 := by
  unfold moveAngle
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.one_of_one_le (by norm_num), sub_self]
  rfl

/-- The deformation parameters lie in `[0, 1]`. -/
theorem moveAngle_mem (τ : ℝ) : (moveAngle τ).1 ∈ Icc (0 : ℝ) 1 ∧
    (moveAngle τ).2.1 ∈ Icc (0 : ℝ) 1 ∧ (moveAngle τ).2.2 ∈ Icc (0 : ℝ) 1 := by
  have a0 := Real.smoothTransition.nonneg (3 * τ - 2)
  have a1 := Real.smoothTransition.le_one (3 * τ - 2)
  have b0 := Real.smoothTransition.nonneg (3 * τ - 1)
  have b1 := Real.smoothTransition.le_one (3 * τ - 1)
  have c0 := Real.smoothTransition.nonneg (3 * τ)
  have c1 := Real.smoothTransition.le_one (3 * τ)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · show 0 ≤ 1 - Real.smoothTransition (3 * τ - 2)
    linarith
  · show 1 - Real.smoothTransition (3 * τ - 2) ≤ 1
    linarith
  · show 0 ≤ 1 - Real.smoothTransition (3 * τ - 1)
    linarith
  · show 1 - Real.smoothTransition (3 * τ - 1) ≤ 1
    linarith
  · show 0 ≤ 1 - Real.smoothTransition (3 * τ)
    linarith
  · show 1 - Real.smoothTransition (3 * τ) ≤ 1
    linarith

/-- While the centre lines move, the plateau is at its full height. -/
theorem moveAngle_snd_lt (τ : ℝ) (h : (moveAngle τ).2.1 < 1) : (moveAngle τ).2.2 = 0 := by
  have h' : 1 - Real.smoothTransition (3 * τ - 1) < 1 := h
  have hτ : 0 < 3 * τ - 1 := by
    by_contra hcon
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hcon)] at h'
    linarith
  show 1 - Real.smoothTransition (3 * τ) = 0
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- While the hills replace the plateau, the centre lines are in place. -/
theorem moveAngle_fst_lt (τ : ℝ) (h : (moveAngle τ).1 < 1) : (moveAngle τ).2.1 = 0 := by
  have h' : 1 - Real.smoothTransition (3 * τ - 2) < 1 := h
  have hτ : 0 < 3 * τ - 2 := by
    by_contra hcon
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.1 hcon)] at h'
    linarith
  show 1 - Real.smoothTransition (3 * τ - 1) = 0
  rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-! ### The isotopy to the picture with one strand on top -/

/-- The isotopy is smooth in the time and the point. -/
theorem contDiff_moveFamily (e ς : ℝ) : ContDiff ℝ ∞ (moveFamily e ς) := by
  have hh := contDiff_hill
  have hp := contDiff_profile
  have hb := contDiff_bump
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1
    fun_prop
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      ς * ((1 - (1 - Real.smoothTransition (3 * x.1 - 1))) * profile x.2.1 +
        (1 - Real.smoothTransition (3 * x.1 - 1))) + x.2.2 / 16
    fun_prop
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      ς * ((1 - (1 - Real.smoothTransition (3 * x.1 - 2))) *
          (e * hill (8 * (x.2.1 + 1) - ς * x.2.2 / 4) +
            e * hill (8 * (x.2.1 - 1) + ς * x.2.2 / 4)) +
        (1 - Real.smoothTransition (3 * x.1 - 2)) * (1 - (1 - Real.smoothTransition (3 * x.1))) *
          e * bump x.2.1)
    fun_prop

/-- The isotopy starts at the straight strips. -/
theorem moveFamily_zero (e ς : ℝ) (q : ℝ × ℝ) : moveFamily e ς (0, q) = strip ς (1 / 16) q := by
  show pairStrip e e (moveAngle 0) ς q = _
  rw [moveAngle_zero, pairStrip_one]

/-- The isotopy from the straight pair to the picture in which one strand passes over the other
at both crossings is a pair family. -/
theorem isPairFamily_moveFamily {e : ℝ} (he : e = 1 ∨ e = -1) :
    IsPairFamily (moveFamily e) (Icc 0 1) where
  contDiff ς := contDiff_moveFamily e ς
  ends ς hς τ u s _ hu hs := by
    have hu' : 5 / 2 ≤ |u| := by
      rcases hu with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    show pairStrip e e (moveAngle τ) ς (u, s) = pairStrip e e (moveAngle 0) ς (u, s)
    rw [pairStrip_of_le_abs e e _ hς hu' hs, pairStrip_of_le_abs e e _ hς hu' hs]
  mem τ _ ς hς q hq :=
    pairStrip_mem_standardBall he he (moveAngle_mem τ).1 (moveAngle_mem τ).2.1
      (moveAngle_mem τ).2.2 hς hq
  imm τ _ ς _ q _ := injective_fderiv_pairStrip e e (moveAngle τ) ς q
  inj τ _ ς hς ς' hς' q hq q' hq' h :=
    pairStrip_inj he he (moveAngle_mem τ).1 (moveAngle_mem τ).2.1 (moveAngle_snd_lt τ)
      (moveAngle_fst_lt τ) (Or.inl rfl) hς hς' hq hq' h

/-- The isotopy ends at the picture. -/
theorem pairImage_moveFamily_one (e : ℝ) : pairImage (moveFamily e) 1 = pairSet e e := by
  have h : ∀ ς : ℝ, (fun q : ℝ × ℝ => moveFamily e ς (1, q)) = pairStrip e e 0 ς := by
    intro ς
    funext q
    show pairStrip e e (moveAngle 1) ς q = _
    rw [moveAngle_one]
  unfold pairImage pairSet
  rw [h 1, h (-1)]

/-- The pictures lie in the standard ball. -/
theorem pairSet_subset_standardBall {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 1 ∨ e₂ = -1) : pairSet e₁ e₂ ⊆ standardBall := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rintro p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
  · exact pairStrip_mem_standardBall h₁ h₂ (θ := 0) h0 h0 h0 (Or.inl rfl) hq
  · exact pairStrip_mem_standardBall h₁ h₂ (θ := 0) h0 h0 h0 (Or.inr rfl) hq

/-! ### The planar isotopy to the through-going pair -/

/-- The upper through-going strand stays at most `1` above the axis. -/
theorem throughProfile_le_one (u : ℝ) : throughProfile u ≤ 1 := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← throughProfile_neg]
    exact this (-u) (by linarith)
  rcases le_total u (3 / 16) with h1 | h1
  · rw [throughProfile_of_abs_le (by rw [abs_of_nonneg hu]; linarith)]
    have := le_corner (l := 1 / 8) (by norm_num) u
    linarith
  rcases le_total u (29 / 16) with h2 | h2
  · rw [throughProfile_near_one (by rw [abs_le]; constructor <;> linarith)]
    have h3 := corner_le (l := 1 / 8) (by norm_num) (u - 1)
    have h4 : |u - 1| ≤ 13 / 16 := by rw [abs_le]; constructor <;> linarith
    linarith
  · rw [throughProfile_of_le_abs (by rw [abs_of_nonneg hu]; linarith)]
    exact (profile_mem u).2

/-- The planar isotopy is smooth in the time and the point. -/
theorem contDiff_throughFamily (ς : ℝ) : ContDiff ℝ ∞ (throughFamily ς) := by
  have hT := contDiff_throughProfile
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.1
    fun_prop
  · show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      ς * ((1 - x.1) + x.1 * throughProfile x.2.1) + x.2.2 / 16
    fun_prop
  · show ContDiff ℝ ∞ fun _ : ℝ × ℝ × ℝ => (0 : ℝ)
    fun_prop

/-- The centre line of the upper band of the planar isotopy stays between `1/8` and `1`. -/
theorem throughLine_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    1 / 8 ≤ (1 - τ) + τ * throughProfile u ∧ (1 - τ) + τ * throughProfile u ≤ 1 := by
  have h1 := le_throughProfile u
  have h2 := throughProfile_le_one u
  constructor
  · nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ throughProfile u - 1 / 8), hτ.2]
  · nlinarith [mul_nonneg hτ.1 (by linarith : (0 : ℝ) ≤ 1 - throughProfile u)]

/-- The planar isotopy starts at the straight strips. -/
theorem throughFamily_zero (ς : ℝ) (q : ℝ × ℝ) :
    throughFamily ς (0, q) = strip ς (1 / 16) q := by
  refine vec_eq_iff.2 ⟨rfl, ?_, rfl⟩
  ring

/-- The planar isotopy from the straight pair to the through-going pair is a pair family. -/
theorem isPairFamily_throughFamily : IsPairFamily throughFamily (Icc 0 1) where
  contDiff ς := contDiff_throughFamily ς
  ends ς _ τ u s _ hu _ := by
    have hu' : 35 / 16 ≤ |u| := by
      rcases hu with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    refine vec_eq_iff.2 ⟨rfl, ?_, rfl⟩
    show ς * ((1 - τ) + τ * throughProfile u) + s / 16 =
      ς * ((1 - 0) + 0 * throughProfile u) + s / 16
    rw [throughProfile_of_le_abs' hu']
    ring
  mem τ hτ ς hς q hq := by
    obtain ⟨⟨hu1, hu2⟩, hs1, hs2⟩ := hq
    obtain ⟨ha1, ha2⟩ := throughLine_mem hτ q.1
    intro k
    fin_cases k
    · exact abs_le.2 ⟨hu1, hu2⟩
    · show |ς * ((1 - τ) + τ * throughProfile q.1) + q.2 / 16| ≤ 3
      rw [abs_le]
      rcases hς with rfl | rfl <;> constructor <;> linarith
    · show |(0 : ℝ)| ≤ 3
      norm_num
  imm τ _ ς _ q _ :=
    injective_fderiv_graphStrip (Y := fun u => ς * ((1 - τ) + τ * throughProfile u))
      (((contDiff_throughFamily ς).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp))
      ((((contDiff_throughProfile.differentiable (by simp)).const_mul τ).const_add
        (1 - τ)).const_mul ς) (fun _ => rfl) (fun _ => rfl) q
  inj τ hτ ς hς ς' hς' q hq q' hq' h := by
    have hu : q.1 = q'.1 := (vec_eq_iff.1 h).1
    have hy : ς * ((1 - τ) + τ * throughProfile q.1) + q.2 / 16 =
        ς' * ((1 - τ) + τ * throughProfile q'.1) + q'.2 / 16 := (vec_eq_iff.1 h).2.1
    rw [← hu] at hy
    obtain ⟨ha1, -⟩ := throughLine_mem hτ q.1
    obtain ⟨hs1, hs2⟩ := hq.2
    obtain ⟨hs1', hs2'⟩ := hq'.2
    rcases hς with rfl | rfl <;> rcases hς' with rfl | rfl
    · exact ⟨rfl, Prod.ext hu (by linarith)⟩
    · exfalso
      linarith
    · exfalso
      linarith
    · exact ⟨rfl, Prod.ext hu (by linarith)⟩

/-- The planar isotopy ends at the through-going pair. -/
theorem pairImage_throughFamily_one : pairImage throughFamily 1 = throughPair := by
  ext p
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨⟨hu1, hu2⟩, hs1, hs2⟩ := hq
      have hT := le_throughProfile q.1
      refine ⟨rfl, abs_le.2 ⟨hu1, hu2⟩, ?_⟩
      have hin : |1 * ((1 - 1) + 1 * throughProfile q.1) + q.2 / 16| =
          throughProfile q.1 + q.2 / 16 := by
        rw [abs_of_nonneg (by linarith)]
        ring
      show |(|1 * ((1 - 1) + 1 * throughProfile q.1) + q.2 / 16|) - throughProfile q.1| ≤ 1 / 16
      rw [hin, abs_le]
      constructor <;> linarith
    · obtain ⟨⟨hu1, hu2⟩, hs1, hs2⟩ := hq
      have hT := le_throughProfile q.1
      refine ⟨rfl, abs_le.2 ⟨hu1, hu2⟩, ?_⟩
      have hin : |-1 * ((1 - 1) + 1 * throughProfile q.1) + q.2 / 16| =
          throughProfile q.1 - q.2 / 16 := by
        rw [abs_of_nonpos (by linarith)]
        ring
      show |(|-1 * ((1 - 1) + 1 * throughProfile q.1) + q.2 / 16|) - throughProfile q.1| ≤ 1 / 16
      rw [hin, abs_le]
      constructor <;> linarith
  · rintro ⟨hz, hu, hy⟩
    obtain ⟨hu1, hu2⟩ := abs_le.1 hu
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    rcases le_total 0 (p 1) with h1 | h1
    · rw [abs_of_nonneg h1] at hy1 hy2
      refine Or.inl ⟨(p 0, 16 * (p 1 - throughProfile (p 0))), ⟨⟨hu1, hu2⟩, by linarith,
        by linarith⟩, ?_⟩
      ext l
      fin_cases l
      · rfl
      · show 1 * ((1 - 1) + 1 * throughProfile (p 0)) + 16 * (p 1 - throughProfile (p 0)) / 16 =
          p 1
        ring
      · exact hz.symm
    · rw [abs_of_nonpos h1] at hy1 hy2
      refine Or.inr ⟨(p 0, 16 * (p 1 + throughProfile (p 0))), ⟨⟨hu1, hu2⟩, by linarith,
        by linarith⟩, ?_⟩
      ext l
      fin_cases l
      · rfl
      · show -1 * ((1 - 1) + 1 * throughProfile (p 0)) + 16 * (p 1 + throughProfile (p 0)) / 16 =
          p 1
        ring
      · exact hz.symm

/-! ### The shear -/

/-- The slope function is at most `2` in absolute value. -/
theorem abs_slope_le (u : ℝ) : |slope u| ≤ 2 := by
  have a0 := SmoothReparam.step_nonneg (-(1 / 2)) (-(1 / 2) + 1) u
  have a1 := SmoothReparam.step_le_one (-(1 / 2)) (-(1 / 2) + 1) u
  have b0 := SmoothReparam.step_nonneg (-(5 / 2)) (-(5 / 2) + 1) u
  have b1 := SmoothReparam.step_le_one (-(5 / 2)) (-(5 / 2) + 1) u
  have c0 := SmoothReparam.step_nonneg (3 / 2) (3 / 2 + 1) u
  have c1 := SmoothReparam.step_le_one (3 / 2) (3 / 2 + 1) u
  unfold slope
  rw [abs_le]
  constructor <;> linarith

/-- The derivative of the first coordinate of the shear along the strip. -/
theorem hasDerivAt_shear_fst (ς s u : ℝ) :
    HasDerivAt (fun t : ℝ => t - ς * slope t * s / 32) (1 - ς * deriv slope u * s / 32) u := by
  have h : HasDerivAt slope (deriv slope u) u :=
    ((contDiff_slope.differentiable (by simp)) u).hasDerivAt
  exact (hasDerivAt_id u).sub (((h.const_mul ς).mul_const s).div_const 32)

/-- The derivative of the first coordinate of the shear along the strip is positive. -/
theorem shear_deriv_pos {ς s : ℝ} (hς : ς = 1 ∨ ς = -1) (hs : |s| ≤ 1) (u : ℝ) :
    0 < 1 - ς * deriv slope u * s / 32 := by
  have h1 := abs_deriv_slope_le u
  have h2 : |deriv slope u * s| ≤ 30 := by
    rw [abs_mul]
    calc |deriv slope u| * |s| ≤ 30 * 1 := mul_le_mul h1 hs (abs_nonneg _) (by norm_num)
      _ = 30 := mul_one _
  obtain ⟨h3, h4⟩ := abs_le.1 h2
  rcases hς with rfl | rfl <;> linarith

/-- For `|s| ≤ 1` the shear is strictly increasing along the strip. -/
theorem strictMono_shear_fst {ς s : ℝ} (hς : ς = 1 ∨ ς = -1) (hs : |s| ≤ 1) :
    StrictMono fun u : ℝ => u - ς * slope u * s / 32 :=
  strictMono_of_hasDerivAt_pos (fun u => hasDerivAt_shear_fst ς s u)
    fun u => shear_deriv_pos hς hs u

/-- The shear is the identity near the two ends. -/
theorem shear_of_le_abs (ς : ℝ) {u : ℝ} (hu : 5 / 2 ≤ |u|) (s : ℝ) : shear ς (u, s) = (u, s) := by
  refine Prod.ext ?_ rfl
  show u - ς * slope u * s / 32 = u
  rw [slope_of_le_abs hu]
  ring

/-- The shear maps the rectangle `[-3, 3] × [-1, 1]` into itself. -/
theorem shear_mem {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {q : ℝ × ℝ}
    (hq : q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) : shear ς q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨u, s⟩ := q
  obtain ⟨⟨hu1, hu2⟩, hs1, hs2⟩ := hq
  rcases le_total (5 / 2) |u| with h | h
  · rw [shear_of_le_abs ς h]
    exact ⟨⟨hu1, hu2⟩, hs1, hs2⟩
  · refine ⟨?_, hs1, hs2⟩
    obtain ⟨h1, h2⟩ := abs_le.1 h
    have h3 : |slope u * s| ≤ 2 := by
      rw [abs_mul]
      calc |slope u| * |s| ≤ 2 * 1 :=
            mul_le_mul (abs_slope_le u) (abs_le.2 ⟨hs1, hs2⟩) (abs_nonneg _) (by norm_num)
        _ = 2 := mul_one _
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    show u - ς * slope u * s / 32 ∈ Icc (-3 : ℝ) 3
    rcases hς with rfl | rfl <;> constructor <;> linarith

/-- The shear is injective on the strip `|s| ≤ 1`. -/
theorem shear_inj {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {q q' : ℝ × ℝ} (hs : |q.2| ≤ 1)
    (h : shear ς q = shear ς q') : q = q' := by
  have h2 : q.2 = q'.2 := by
    have := congrArg Prod.snd h
    exact this
  have h1 : q.1 - ς * slope q.1 * q.2 / 32 = q'.1 - ς * slope q'.1 * q'.2 / 32 := by
    have := congrArg Prod.fst h
    exact this
  rw [← h2] at h1
  exact Prod.ext ((strictMono_shear_fst hς hs).injective h1) h2

/-- The shear maps the rectangle `[-3, 3] × [-1, 1]` onto itself. -/
theorem image_shear {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    shear ς '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) = Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact shear_mem hς hq
  · rintro ⟨u', s⟩ ⟨⟨hu1, hu2⟩, hs1, hs2⟩
    have hs : |s| ≤ 1 := abs_le.2 ⟨hs1, hs2⟩
    have hmono := strictMono_shear_fst hς hs
    have hcont : Continuous fun u : ℝ => u - ς * slope u * s / 32 :=
      continuous_iff_continuousAt.2 fun u => (hasDerivAt_shear_fst ς s u).continuousAt
    have e1 : (-3 : ℝ) - ς * slope (-3) * s / 32 = -3 := by
      rw [slope_of_le_abs (by rw [abs_neg]; norm_num)]
      ring
    have e2 : (3 : ℝ) - ς * slope 3 * s / 32 = 3 := by
      rw [slope_of_le_abs (by norm_num)]
      ring
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (by norm_num : (-3 : ℝ) ≤ 3) hcont.continuousOn
      (show u' ∈ Icc ((-3 : ℝ) - ς * slope (-3) * s / 32) ((3 : ℝ) - ς * slope 3 * s / 32) by
        rw [e1, e2]
        exact ⟨hu1, hu2⟩)
    exact ⟨(u, s), ⟨hu, hs1, hs2⟩, Prod.ext hu' rfl⟩

/-- The shear is smooth. -/
theorem contDiff_shear (ς : ℝ) : ContDiff ℝ ∞ (shear ς) := by
  have h := contDiff_slope
  unfold shear
  fun_prop

/-! ### The segment from the straight pair to a picture -/

/-- The strands with sheared cross-sections are smooth. -/
theorem contDiff_orbitStrip (e₁ e₂ ς : ℝ) : ContDiff ℝ ∞ (orbitStrip e₁ e₂ ς) :=
  (contDiff_pairStrip e₁ e₂ 0 ς).comp (contDiff_shear ς)

/-- Near the two ends the strands with sheared cross-sections are the straight strips. -/
theorem orbitStrip_of_le_abs (e₁ e₂ : ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {u s : ℝ}
    (hu : 5 / 2 ≤ |u|) (hs : |s| ≤ 1) : orbitStrip e₁ e₂ ς (u, s) = strip ς (1 / 16) (u, s) := by
  rw [orbitStrip, shear_of_le_abs ς hu, pairStrip_of_le_abs e₁ e₂ 0 hς hu hs]

/-- The strands with sheared cross-sections are immersed. -/
theorem injective_fderiv_orbitStrip (e₁ e₂ : ℝ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {q : ℝ × ℝ}
    (hs : |q.2| ≤ 1) : Function.Injective (fderiv ℝ (orbitStrip e₁ e₂ ς) q) := by
  have d0 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable
  have d1 : Differentiable ℝ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiable
  have dp : Differentiable ℝ profile := contDiff_profile.differentiable (by simp)
  refine injective_fderiv_of_coords (A := fun p => p 0)
    (B := fun p => 16 * (p 1 - ς * profile (p 0)))
    ((contDiff_orbitStrip e₁ e₂ ς).differentiable (by simp) q) (d0 _)
    (((d1.sub ((dp.comp d0).const_mul ς)).const_mul 16) _) (fun x => ?_)
    (shear_deriv_pos hς hs q.1).ne' (hasDerivAt_shear_fst ς q.2 q.1)
  show 16 * (ς * ((1 - 0) * profile (shear ς x).1 + 0) + x.2 / 16 -
    ς * profile (shear ς x).1) = x.2
  ring

/-- The value of the segment at the time `1`. -/
theorem placeFamily_one (e₁ e₂ ς : ℝ) (q : ℝ × ℝ) :
    placeFamily e₁ e₂ ς (1, q) = orbitStrip e₁ e₂ ς q := by
  show ((1 : ℝ) - 1) • strip ς (1 / 16) q + (1 : ℝ) • orbitStrip e₁ e₂ ς q = _
  rw [sub_self, zero_smul, one_smul, zero_add]

/-- The value of the segment at the time `0`. -/
theorem placeFamily_zero (e₁ e₂ ς : ℝ) (q : ℝ × ℝ) :
    placeFamily e₁ e₂ ς (0, q) = strip ς (1 / 16) q := by
  show ((1 : ℝ) - 0) • strip ς (1 / 16) q + (0 : ℝ) • orbitStrip e₁ e₂ ς q = _
  rw [sub_zero, zero_smul, one_smul, add_zero]

/-- The segment is smooth in the time and the point. -/
theorem contDiff_placeFamily (e₁ e₂ ς : ℝ) : ContDiff ℝ ∞ (placeFamily e₁ e₂ ς) := by
  have h1 : ContDiff ℝ ∞ (strip ς (1 / 16)) := by
    rw [← pairStrip_one 1 1 ς]
    exact contDiff_pairStrip 1 1 _ ς
  have h2 := contDiff_orbitStrip e₁ e₂ ς
  exact ((contDiff_const.sub contDiff_fst).smul (h1.comp contDiff_snd)).add
    (contDiff_fst.smul (h2.comp contDiff_snd))

/-- The ends of the segment from the straight pair to a picture form a pair family. -/
theorem isPairFamily_placeFamily {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) :
    IsPairFamily (placeFamily e₁ e₂) {0, 1} where
  contDiff ς := contDiff_placeFamily e₁ e₂ ς
  ends ς hς τ u s _ hu hs := by
    have hu' : 5 / 2 ≤ |u| := by
      rcases hu with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    rw [placeFamily_zero]
    show (1 - τ) • strip ς (1 / 16) (u, s) + τ • orbitStrip e₁ e₂ ς (u, s) = _
    rw [orbitStrip_of_le_abs e₁ e₂ hς hu' hs, ← add_smul, sub_add_cancel, one_smul]
  mem τ hτ ς hς q hq := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases hτ with rfl | rfl
    · rw [placeFamily_zero, ← pairStrip_one 1 1 ς]
      exact pairStrip_mem_standardBall (Or.inl rfl) (Or.inl rfl) (θ := (1, 1, 1)) h1 h1 h1 hς hq
    · rw [placeFamily_one]
      exact pairStrip_mem_standardBall h₁ h₂ (θ := 0) h0 h0 h0 hς (shear_mem hς hq)
  imm τ hτ ς hς q hq := by
    rcases hτ with rfl | rfl
    · have e : (fun q : ℝ × ℝ => placeFamily e₁ e₂ ς (0, q)) = pairStrip 1 1 (1, 1, 1) ς := by
        funext q
        rw [placeFamily_zero, pairStrip_one]
      rw [e]
      exact injective_fderiv_pairStrip 1 1 _ ς q
    · have e : (fun q : ℝ × ℝ => placeFamily e₁ e₂ ς (1, q)) = orbitStrip e₁ e₂ ς :=
        funext fun q => placeFamily_one e₁ e₂ ς q
      rw [e]
      exact injective_fderiv_orbitStrip e₁ e₂ hς (abs_le.2 hq.2)
  inj τ hτ ς hς ς' hς' q hq q' hq' h := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases hτ with rfl | rfl
    · rw [placeFamily_zero, placeFamily_zero, ← pairStrip_one 1 1 ς, ← pairStrip_one 1 1 ς'] at h
      exact pairStrip_inj (Or.inl rfl) (Or.inl rfl) (θ := (1, 1, 1)) h1 h1
        (fun h => absurd h (lt_irrefl _)) (fun h => absurd h (lt_irrefl _)) (Or.inl rfl) hς hς'
        hq hq' h
    · rw [placeFamily_one, placeFamily_one] at h
      obtain ⟨rfl, hsh⟩ := pairStrip_inj h₁ h₂ (θ := 0) h0 h0 (fun _ => rfl) (fun _ => rfl)
        (Or.inr rfl) hς hς' (shear_mem hς hq) (shear_mem hς' hq') h
      exact ⟨rfl, shear_inj hς (abs_le.2 hq.2) hsh⟩

/-- At the time `1` the segment from the straight pair ends at the picture. -/
theorem pairImage_placeFamily_one (e₁ e₂ : ℝ) :
    pairImage (placeFamily e₁ e₂) 1 = pairSet e₁ e₂ := by
  have h : ∀ ς : ℝ, ς = 1 ∨ ς = -1 →
      (fun q : ℝ × ℝ => placeFamily e₁ e₂ ς (1, q)) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) =
        pairStrip e₁ e₂ 0 ς '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro ς hς
    have e : (fun q : ℝ × ℝ => placeFamily e₁ e₂ ς (1, q)) = pairStrip e₁ e₂ 0 ς ∘ shear ς :=
      funext fun q => placeFamily_one e₁ e₂ ς q
    rw [e, image_comp, image_shear hς]
  unfold pairImage pairSet
  rw [h 1 (Or.inl rfl), h (-1) (Or.inr rfl)]

end TwoStrand

end Skein
