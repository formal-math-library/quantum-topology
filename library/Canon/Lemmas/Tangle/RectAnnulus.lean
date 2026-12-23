/-
Homotopy classes of paths between two rectangles around a vertical line.
-/
import Canon.Lemmas.Tangle.ComplementPaths
import Canon.Lemmas.Tangle.ComplementWinding

/-!
# Paths between two rectangles around a vertical line

The region of space between two rectangles around a vertical line, at a convex set of heights,
is the image of a convex set under polar coordinates around the line.  Hence two paths in the
region with the same end points are homotopic in it as soon as they turn equally often around
the line: the change of a continuous logarithm of the horizontal position relative to the line
is the same along both.  This is the tool by which loops in the complement of vertical strands
are compared.
-/

open Set unitInterval

noncomputable section

namespace TangleB

/-- Two paths in a set `S` with the same end points that are the images, under a continuous map
`F` which maps a convex set `D` into `S`, of two curves in `D` with the same end points are
homotopic. -/
theorem homotopic_of_lift {S : Set (ℝ × ℝ × ℝ)} {x y : S} (γ₁ γ₂ : Path x y)
    {D : Set (ℝ × ℝ × ℝ)} (hD : Convex ℝ D) {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hF : Continuous F)
    (hFD : ∀ e ∈ D, F e ∈ S) {g₁ g₂ : I → ℝ × ℝ × ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hD₁ : ∀ t, g₁ t ∈ D) (hD₂ : ∀ t, g₂ t ∈ D) (hF₁ : ∀ t, F (g₁ t) = (γ₁ t).1)
    (hF₂ : ∀ t, F (g₂ t) = (γ₂ t).1) (h0 : g₁ 0 = g₂ 0) (h1 : g₁ 1 = g₂ 1) :
    γ₁.Homotopic γ₂ := by
  have hmem : ∀ q : I × I, (1 - (q.1 : ℝ)) • g₁ q.2 + (q.1 : ℝ) • g₂ q.2 ∈ D := fun q =>
    hD (hD₁ q.2) (hD₂ q.2) (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)
  refine ⟨{ toFun := fun q => ⟨F ((1 - (q.1 : ℝ)) • g₁ q.2 + (q.1 : ℝ) • g₂ q.2),
              hFD _ (hmem q)⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · refine Continuous.subtype_mk (hF.comp ?_) _
    fun_prop
  · intro t
    apply Subtype.ext
    simp [hF₁]
  · intro t
    apply Subtype.ext
    simp [hF₂]
  · intro s t ht
    rcases ht with rfl | rfl
    · apply Subtype.ext
      show F ((1 - (s : ℝ)) • g₁ 0 + (s : ℝ) • g₂ 0) = ((γ₁ : C(I, S)) 0 : ℝ × ℝ × ℝ)
      rw [← h0, ← add_smul, sub_add_cancel, one_smul, hF₁]
      rfl
    · apply Subtype.ext
      show F ((1 - (s : ℝ)) • g₁ 1 + (s : ℝ) • g₂ 1) = ((γ₁ : C(I, S)) 1 : ℝ × ℝ × ℝ)
      rw [← h1, ← add_smul, sub_add_cancel, one_smul, hF₁]
      rfl

/-- The horizontal position relative to a vertical line depends continuously on the point. -/
theorem continuous_planePhase (b : ℝ) : Continuous (planePhase b) := by
  unfold planePhase
  fun_prop

/-- The point with the polar coordinates `(θ, λ)` around the vertical line over `(b₀, 0)`, the
radius running from `lo θ` to `hi θ` as `λ` runs from `0` to `1`, at the height `z`. -/
def polarChart (b₀ : ℝ) (lo hi : ℝ → ℝ) (e : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (b₀ + (lo e.1 + e.2.1 * (hi e.1 - lo e.1)) * Real.cos e.1,
    (lo e.1 + e.2.1 * (hi e.1 - lo e.1)) * Real.sin e.1, e.2.2)

/-- Two paths with the same end points in a region of space that is described in polar
coordinates around a vertical line, by bounds `lo θ < ρ ≤ hi θ` on the radius in every direction
and a convex set of heights, are homotopic in the region if they turn equally often around the
line. -/
theorem homotopic_of_polar {S : Set (ℝ × ℝ × ℝ)} {x y : S} (γ₁ γ₂ : Path x y) (b₀ : ℝ)
    {lo hi : ℝ → ℝ} (hlo : Continuous lo) (hhi : Continuous hi) (hlt : ∀ θ, lo θ < hi θ)
    {Z : Set ℝ} (hZ : Convex ℝ Z)
    (hS : ∀ θ ρ z, lo θ < ρ → ρ ≤ hi θ → z ∈ Z →
      ((b₀ + ρ * Real.cos θ, ρ * Real.sin θ, z) : ℝ × ℝ × ℝ) ∈ S)
    (h₁ : ∀ (t : I) (θ ρ : ℝ), 0 < ρ →
      planePhase b₀ (γ₁ t).1 = ρ * Complex.exp (θ * Complex.I) → lo θ < ρ ∧ ρ ≤ hi θ)
    (h₂ : ∀ (t : I) (θ ρ : ℝ), 0 < ρ →
      planePhase b₀ (γ₂ t).1 = ρ * Complex.exp (θ * Complex.I) → lo θ < ρ ∧ ρ ≤ hi θ)
    (hz₁ : ∀ t, (γ₁ t).1.2.2 ∈ Z) (hz₂ : ∀ t, (γ₂ t).1.2.2 ∈ Z)
    (hne₁ : ∀ t, planePhase b₀ (γ₁ t).1 ≠ 0) (hne₂ : ∀ t, planePhase b₀ (γ₂ t).1 ≠ 0)
    (hw : Complex.logChange (fun t => planePhase b₀ (γ₁ t).1) =
      Complex.logChange fun t => planePhase b₀ (γ₂ t).1) :
    γ₁.Homotopic γ₂ := by
  have hc₁ : Continuous fun t : I => planePhase b₀ (γ₁ t).1 :=
    (continuous_planePhase b₀).comp (continuous_subtype_val.comp γ₁.continuous)
  have hc₂ : Continuous fun t : I => planePhase b₀ (γ₂ t).1 :=
    (continuous_planePhase b₀).comp (continuous_subtype_val.comp γ₂.continuous)
  obtain ⟨ℓ₁, hℓ₁, he₁⟩ := Complex.exists_continuous_log_of_ne_zero hc₁ hne₁
  obtain ⟨ℓ₂', hℓ₂', he₂'⟩ := Complex.exists_continuous_log_of_ne_zero hc₂ hne₂
  -- the second logarithm, normalised so that the two agree at the initial point
  obtain ⟨ℓ₂, hℓ₂, he₂, h00⟩ : ∃ ℓ₂ : I → ℂ, Continuous ℓ₂ ∧
      (∀ t, Complex.exp (ℓ₂ t) = planePhase b₀ (γ₂ t).1) ∧ ℓ₁ 0 = ℓ₂ 0 := by
    refine ⟨fun t => ℓ₂' t + (ℓ₁ 0 - ℓ₂' 0), by fun_prop, fun t => ?_, by ring⟩
    have hs : (γ₁ 0) = (γ₂ 0) := by rw [γ₁.source, γ₂.source]
    rw [Complex.exp_add, he₂', Complex.exp_sub, he₁, he₂', hs, div_self (hne₂ 0), mul_one]
  have h11 : ℓ₁ 1 = ℓ₂ 1 := by
    rw [Complex.logChange_eq hℓ₁ he₁, Complex.logChange_eq hℓ₂ he₂] at hw
    linear_combination hw + h00
  have hpol : ∀ ℓ : ℂ, Complex.exp ℓ =
      ((Real.exp ℓ.re : ℝ) : ℂ) * Complex.exp ((ℓ.im : ℂ) * Complex.I) := by
    intro ℓ
    conv_lhs => rw [← Complex.re_add_im ℓ]
    rw [Complex.exp_add, Complex.ofReal_exp]
  have hr₁ : ∀ t, lo (ℓ₁ t).im < Real.exp (ℓ₁ t).re ∧ Real.exp (ℓ₁ t).re ≤ hi (ℓ₁ t).im :=
    fun t => h₁ t _ _ (Real.exp_pos _) (by rw [← he₁, hpol])
  have hr₂ : ∀ t, lo (ℓ₂ t).im < Real.exp (ℓ₂ t).re ∧ Real.exp (ℓ₂ t).re ≤ hi (ℓ₂ t).im :=
    fun t => h₂ t _ _ (Real.exp_pos _) (by rw [← he₂, hpol])
  have hpt : ∀ (ℓ : ℂ) (q : ℝ × ℝ × ℝ), Complex.exp ℓ = planePhase b₀ q →
      ((b₀ + Real.exp ℓ.re * Real.cos ℓ.im, Real.exp ℓ.re * Real.sin ℓ.im, q.2.2) :
        ℝ × ℝ × ℝ) = q := by
    intro ℓ q hq
    rw [hpol] at hq
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, planePhase_re] at hre
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, planePhase_im] at him
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show b₀ + Real.exp ℓ.re * Real.cos ℓ.im = q.1
      linarith
    · exact him
  -- the curves in polar coordinates
  have hden : ∀ θ, hi θ - lo θ ≠ 0 := fun θ => (sub_pos.2 (hlt θ)).ne'
  have hg : ∀ {ℓ : I → ℂ} {γ : Path x y}, Continuous ℓ →
      Continuous fun t : I => (((ℓ t).im, (Real.exp (ℓ t).re - lo (ℓ t).im) /
        (hi (ℓ t).im - lo (ℓ t).im), (γ t).1.2.2) : ℝ × ℝ × ℝ) := by
    intro ℓ γ hℓ
    have him : Continuous fun t : I => (ℓ t).im := Complex.continuous_im.comp hℓ
    have hre : Continuous fun t : I => (ℓ t).re := Complex.continuous_re.comp hℓ
    have hz : Continuous fun t : I => (γ t).1.2.2 :=
      (continuous_snd.comp continuous_snd).comp (continuous_subtype_val.comp γ.continuous)
    refine him.prodMk (Continuous.prodMk ?_ hz)
    exact ((Real.continuous_exp.comp hre).sub (hlo.comp him)).div
      ((hhi.comp him).sub (hlo.comp him)) fun t => hden _
  have hDmem : ∀ {ℓ : I → ℂ} {γ : Path x y},
      (∀ t, lo (ℓ t).im < Real.exp (ℓ t).re ∧ Real.exp (ℓ t).re ≤ hi (ℓ t).im) →
      (∀ t, (γ t).1.2.2 ∈ Z) → ∀ t : I, (((ℓ t).im, (Real.exp (ℓ t).re - lo (ℓ t).im) /
        (hi (ℓ t).im - lo (ℓ t).im), (γ t).1.2.2) : ℝ × ℝ × ℝ) ∈
          {e : ℝ × ℝ × ℝ | 0 < e.2.1 ∧ e.2.1 ≤ 1 ∧ e.2.2 ∈ Z} := by
    intro ℓ γ hr hz t
    have hpos := sub_pos.2 (hlt (ℓ t).im)
    refine ⟨div_pos (sub_pos.2 (hr t).1) hpos, (div_le_one hpos).2 ?_, hz t⟩
    linarith [(hr t).2]
  have hFg : ∀ {ℓ : I → ℂ} {γ : Path x y},
      (∀ t, Complex.exp (ℓ t) = planePhase b₀ (γ t).1) → ∀ t : I,
      polarChart b₀ lo hi (((ℓ t).im, (Real.exp (ℓ t).re - lo (ℓ t).im) /
        (hi (ℓ t).im - lo (ℓ t).im), (γ t).1.2.2) : ℝ × ℝ × ℝ) = (γ t).1 := by
    intro ℓ γ he t
    have e1 : lo (ℓ t).im + (Real.exp (ℓ t).re - lo (ℓ t).im) / (hi (ℓ t).im - lo (ℓ t).im) *
        (hi (ℓ t).im - lo (ℓ t).im) = Real.exp (ℓ t).re := by
      rw [div_mul_cancel₀ _ (hden _)]
      ring
    unfold polarChart
    simp only [e1]
    exact hpt _ _ (he t)
  refine homotopic_of_lift γ₁ γ₂ (D := {e : ℝ × ℝ × ℝ | 0 < e.2.1 ∧ e.2.1 ≤ 1 ∧ e.2.2 ∈ Z}) ?_
    (F := polarChart b₀ lo hi) ?_ ?_ (hg hℓ₁) (hg hℓ₂) (hDmem hr₁ hz₁) (hDmem hr₂ hz₂)
    (hFg he₁) (hFg he₂) ?_ ?_
  · -- convexity
    intro e₁ he₁ e₂ he₂ s t hs ht hst
    refine ⟨?_, ?_, ?_⟩
    · show 0 < s * e₁.2.1 + t * e₂.2.1
      rcases eq_or_lt_of_le hs with h0 | h0
      · have ht1 : t = 1 := by linarith
        rw [← h0, ht1]
        simpa using he₂.1
      · have := mul_pos h0 he₁.1
        have := mul_nonneg ht he₂.1.le
        linarith
    · show s * e₁.2.1 + t * e₂.2.1 ≤ 1
      have := mul_le_mul_of_nonneg_left he₁.2.1 hs
      have := mul_le_mul_of_nonneg_left he₂.2.1 ht
      linarith
    · exact hZ he₁.2.2 he₂.2.2 hs ht hst
  · unfold polarChart
    fun_prop
  · intro e he
    have hpos := sub_pos.2 (hlt e.1)
    refine hS e.1 _ e.2.2 ?_ ?_ he.2.2
    · have := mul_pos he.1 hpos
      linarith
    · have := mul_le_mul_of_nonneg_right he.2.1 hpos.le
      linarith
  · show (((ℓ₁ 0).im, (Real.exp (ℓ₁ 0).re - lo (ℓ₁ 0).im) / (hi (ℓ₁ 0).im - lo (ℓ₁ 0).im),
      (γ₁ 0).1.2.2) : ℝ × ℝ × ℝ) = _
    rw [h00, γ₁.source, γ₂.source]
  · show (((ℓ₁ 1).im, (Real.exp (ℓ₁ 1).re - lo (ℓ₁ 1).im) / (hi (ℓ₁ 1).im - lo (ℓ₁ 1).im),
      (γ₁ 1).1.2.2) : ℝ × ℝ × ℝ) = _
    rw [h11, γ₁.target, γ₂.target]

/-- The region of space between two rectangles around the vertical line over the point
`(b₀, 0)`: the points whose horizontal position lies in the rectangle with the half sides `a₂`
and `b₂` around `(b₀, 0)` and outside the rectangle with the half sides `a₁` and `b₁`, at the
heights in `Z`. -/
def rectAnnulus (b₀ a₁ b₁ a₂ b₂ : ℝ) (Z : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | |q.1 - b₀| ≤ a₂ ∧ |q.2.1| ≤ b₂ ∧ (a₁ < |q.1 - b₀| ∨ b₁ < |q.2.1|) ∧ q.2.2 ∈ Z}

/-- The horizontal position relative to the line does not vanish between the rectangles. -/
theorem planePhase_ne_zero_of_mem_rectAnnulus {b₀ a₁ b₁ a₂ b₂ : ℝ} {Z : Set ℝ} (ha₁ : 0 ≤ a₁)
    (hb₁ : 0 ≤ b₁) {q : ℝ × ℝ × ℝ} (hq : q ∈ rectAnnulus b₀ a₁ b₁ a₂ b₂ Z) :
    planePhase b₀ q ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  rw [planePhase_re, Complex.zero_re] at hre
  rw [planePhase_im, Complex.zero_im] at him
  obtain ⟨-, -, hor, -⟩ := hq
  rw [hre, him, abs_zero] at hor
  rcases hor with h | h <;> linarith

/-- Two paths with the same end points in the region between two rectangles around a vertical
line are homotopic in the region if they turn equally often around the line. -/
theorem homotopic_of_mem_rectAnnulus {S : Set (ℝ × ℝ × ℝ)} {x y : S} (γ₁ γ₂ : Path x y) (b₀ : ℝ)
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha : a₁ < a₂) (hb : b₁ < b₂) {Z : Set ℝ}
    (hZ : Convex ℝ Z) (hS : rectAnnulus b₀ a₁ b₁ a₂ b₂ Z ⊆ S)
    (h₁ : ∀ t, (γ₁ t).1 ∈ rectAnnulus b₀ a₁ b₁ a₂ b₂ Z)
    (h₂ : ∀ t, (γ₂ t).1 ∈ rectAnnulus b₀ a₁ b₁ a₂ b₂ Z)
    (hw : Complex.logChange (fun t => planePhase b₀ (γ₁ t).1) =
      Complex.logChange fun t => planePhase b₀ (γ₂ t).1) :
    γ₁.Homotopic γ₂ := by
  have ha₂ : 0 < a₂ := ha₁.trans ha
  have hb₂ : 0 < b₂ := hb₁.trans hb
  -- the two gauges on the unit circle
  have hpos : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ θ : ℝ,
      0 < max (|Real.cos θ| / a) (|Real.sin θ| / b) := by
    intro a b ha hb θ
    rcases eq_or_ne (Real.cos θ) 0 with hc | hc
    · have hs : Real.sin θ ≠ 0 := by
        intro hs
        have := Real.cos_sq_add_sin_sq θ
        rw [hc, hs] at this
        norm_num at this
      exact lt_max_of_lt_right (div_pos (abs_pos.2 hs) hb)
    · exact lt_max_of_lt_left (div_pos (abs_pos.2 hc) ha)
  have hcont : ∀ {a b : ℝ}, Continuous fun θ : ℝ => max (|Real.cos θ| / a) (|Real.sin θ| / b) :=
    fun {a b} => (Real.continuous_cos.abs.div_const a).max (Real.continuous_sin.abs.div_const b)
  have hlt : ∀ θ : ℝ, max (|Real.cos θ| / a₂) (|Real.sin θ| / b₂) <
      max (|Real.cos θ| / a₁) (|Real.sin θ| / b₁) := by
    intro θ
    refine max_lt ?_ ?_
    · rcases eq_or_ne (Real.cos θ) 0 with hc | hc
      · have h0 : |Real.cos θ| / a₂ = 0 := by rw [hc, abs_zero, zero_div]
        rw [h0]
        exact hpos ha₁ hb₁ θ
      · exact lt_max_of_lt_left (div_lt_div_of_pos_left (abs_pos.2 hc) ha₁ ha)
    · rcases eq_or_ne (Real.sin θ) 0 with hs | hs
      · have h0 : |Real.sin θ| / b₂ = 0 := by rw [hs, abs_zero, zero_div]
        rw [h0]
        exact hpos ha₁ hb₁ θ
      · exact lt_max_of_lt_right (div_lt_div_of_pos_left (abs_pos.2 hs) hb₁ hb)
  -- a point of the region in polar coordinates
  have hmem : ∀ {q : ℝ × ℝ × ℝ} {θ ρ : ℝ}, q ∈ rectAnnulus b₀ a₁ b₁ a₂ b₂ Z → 0 < ρ →
      planePhase b₀ q = ρ * Complex.exp (θ * Complex.I) →
      1 / max (|Real.cos θ| / a₁) (|Real.sin θ| / b₁) < ρ ∧
        ρ ≤ 1 / max (|Real.cos θ| / a₂) (|Real.sin θ| / b₂) := by
    intro q θ ρ hq hρ hph
    have hre := congrArg Complex.re hph
    have him := congrArg Complex.im hph
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, planePhase_re] at hre
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, planePhase_im] at him
    obtain ⟨hx, hy, hor, -⟩ := hq
    rw [hre, abs_mul, abs_of_pos hρ] at hx hor
    rw [him, abs_mul, abs_of_pos hρ] at hy hor
    constructor
    · rw [div_lt_iff₀ (hpos ha₁ hb₁ θ), mul_max_of_nonneg _ _ hρ.le, lt_max_iff]
      rcases hor with h | h
      · left
        rw [← mul_div_assoc, lt_div_iff₀ ha₁]
        linarith
      · right
        rw [← mul_div_assoc, lt_div_iff₀ hb₁]
        linarith
    · rw [le_div_iff₀ (hpos ha₂ hb₂ θ), mul_max_of_nonneg _ _ hρ.le, max_le_iff]
      constructor
      · rw [← mul_div_assoc, div_le_iff₀ ha₂]
        linarith
      · rw [← mul_div_assoc, div_le_iff₀ hb₂]
        linarith
  refine homotopic_of_polar γ₁ γ₂ b₀
    (lo := fun θ => 1 / max (|Real.cos θ| / a₁) (|Real.sin θ| / b₁))
    (hi := fun θ => 1 / max (|Real.cos θ| / a₂) (|Real.sin θ| / b₂))
    (continuous_const.div hcont fun θ => (hpos ha₁ hb₁ θ).ne')
    (continuous_const.div hcont fun θ => (hpos ha₂ hb₂ θ).ne')
    (fun θ => one_div_lt_one_div_of_lt (hpos ha₂ hb₂ θ) (hlt θ)) hZ ?_
    (fun t θ ρ hρ hph => hmem (h₁ t) hρ hph) (fun t θ ρ hρ hph => hmem (h₂ t) hρ hph)
    (fun t => (h₁ t).2.2.2) (fun t => (h₂ t).2.2.2)
    (fun t => planePhase_ne_zero_of_mem_rectAnnulus ha₁.le hb₁.le (h₁ t))
    (fun t => planePhase_ne_zero_of_mem_rectAnnulus ha₁.le hb₁.le (h₂ t)) hw
  intro θ ρ z hlo hhi hz
  have hρ : 0 < ρ := lt_trans (one_div_pos.2 (hpos ha₁ hb₁ θ)) hlo
  rw [div_lt_iff₀ (hpos ha₁ hb₁ θ), mul_max_of_nonneg _ _ hρ.le, lt_max_iff] at hlo
  rw [le_div_iff₀ (hpos ha₂ hb₂ θ), mul_max_of_nonneg _ _ hρ.le, max_le_iff] at hhi
  refine hS ⟨?_, ?_, ?_, hz⟩
  · show |b₀ + ρ * Real.cos θ - b₀| ≤ a₂
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hρ]
    have := hhi.1
    rw [← mul_div_assoc, div_le_iff₀ ha₂] at this
    linarith
  · show |ρ * Real.sin θ| ≤ b₂
    rw [abs_mul, abs_of_pos hρ]
    have := hhi.2
    rw [← mul_div_assoc, div_le_iff₀ hb₂] at this
    linarith
  · show a₁ < |b₀ + ρ * Real.cos θ - b₀| ∨ b₁ < |ρ * Real.sin θ|
    rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos hρ]
    rcases hlo with h | h
    · left
      rw [← mul_div_assoc, lt_div_iff₀ ha₁] at h
      linarith
    · right
      rw [← mul_div_assoc, lt_div_iff₀ hb₁] at h
      linarith

/-- A convex combination of two points of a convex set of real numbers. -/
theorem combo_mem {s : Set ℝ} (hs : Convex ℝ s) {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (t : I) :
    (1 - (t : ℝ)) * u + t * v ∈ s :=
  hs hu hv (sub_nonneg.2 t.2.2) t.2.1 (by ring)

/-- A segment between two points in the outer rectangle that lie on the same side of the inner
rectangle lies between the rectangles. -/
theorem segPoint_mem_rectAnnulus {b₀ a₁ b₁ a₂ b₂ : ℝ} {Z : Set ℝ} (hZ : Convex ℝ Z)
    {x y : ℝ × ℝ × ℝ} (hx : |x.1 - b₀| ≤ a₂ ∧ |x.2.1| ≤ b₂ ∧ x.2.2 ∈ Z)
    (hy : |y.1 - b₀| ≤ a₂ ∧ |y.2.1| ≤ b₂ ∧ y.2.2 ∈ Z)
    (hside : (x.2.1 < -b₁ ∧ y.2.1 < -b₁) ∨ (b₁ < x.2.1 ∧ b₁ < y.2.1) ∨
      (x.1 - b₀ < -a₁ ∧ y.1 - b₀ < -a₁) ∨ (a₁ < x.1 - b₀ ∧ a₁ < y.1 - b₀)) (t : I) :
    segPoint x y t ∈ rectAnnulus b₀ a₁ b₁ a₂ b₂ Z := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  rw [abs_le] at hx1 hx2 hy1 hy2
  have e : (1 - (t : ℝ)) * x.1 + t * y.1 - b₀ = (1 - (t : ℝ)) * (x.1 - b₀) + t * (y.1 - b₀) := by
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |(1 - (t : ℝ)) * x.1 + t * y.1 - b₀| ≤ a₂
    rw [e, abs_le]
    exact combo_mem (convex_Icc (-a₂) a₂) hx1 hy1 t
  · show |(1 - (t : ℝ)) * x.2.1 + t * y.2.1| ≤ b₂
    rw [abs_le]
    exact combo_mem (convex_Icc (-b₂) b₂) hx2 hy2 t
  · show a₁ < |(1 - (t : ℝ)) * x.1 + t * y.1 - b₀| ∨ b₁ < |(1 - (t : ℝ)) * x.2.1 + t * y.2.1|
    rw [e]
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      rw [lt_abs]
      right
      have := combo_mem (convex_Iio (-b₁)) h1 h2 t
      rw [mem_Iio] at this
      linarith
    · right
      rw [lt_abs]
      left
      exact combo_mem (convex_Ioi b₁) h1 h2 t
    · left
      rw [lt_abs]
      right
      have := combo_mem (convex_Iio (-a₁)) h1 h2 t
      rw [mem_Iio] at this
      linarith
    · left
      rw [lt_abs]
      left
      exact combo_mem (convex_Ioi a₁) h1 h2 t
  · show (1 - (t : ℝ)) * x.2.2 + t * y.2.2 ∈ Z
    exact combo_mem hZ hx3 hy3 t

/-- The horizontal position relative to a vertical line is constant along a vertical segment,
so its logarithm does not change. -/
theorem logChange_planePhase_vertical (b : ℝ) {x y z₀ z₁ : ℝ} (hne : x ≠ b ∨ y ≠ 0) :
    Complex.logChange (fun s : I => planePhase b (segPoint (x, y, z₀) (x, y, z₁) s)) = 0 := by
  have e : (fun s : I => planePhase b (segPoint (x, y, z₀) (x, y, z₁) s)) =
      fun _ => planePhase b (x, y, z₀) := by
    funext s
    rw [planePhase_segPoint]
    show (1 - (s : ℂ)) * planePhase b (x, y, z₀) + s * planePhase b (x, y, z₀) = _
    ring
  rw [e]
  refine Complex.logChange_const fun h0 => ?_
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  rw [planePhase_re, Complex.zero_re] at hre
  rw [planePhase_im, Complex.zero_im] at him
  rcases hne with h | h
  · exact h (by linarith)
  · exact h him

end TangleB
