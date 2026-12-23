import Canon.Models.Trefoil.R3.Raw
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Function Set Real

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace BridgeTrefoil

open TrefoilR3

/-- The set `S` of `ℝ³` is carried onto the set `T` by some homeomorphism of `ℝ³`. -/
def HomeoEquiv (S T : Set ℝ³) : Prop := ∃ Ψ : ℝ³ ≃ₜ ℝ³, Ψ '' S = T

/-- Being carried onto one another by a homeomorphism of `ℝ³` is an equivalence relation on the
sets of `ℝ³`. -/
theorem homeoEquiv_equivalence : Equivalence HomeoEquiv where
  refl S := ⟨Homeomorph.refl _, image_id S⟩
  symm := by
    rintro S T ⟨Ψ, h⟩
    exact ⟨Ψ.symm, by rw [← h, image_image]; simp⟩
  trans := by
    rintro S T U ⟨Ψ, h⟩ ⟨Φ, h'⟩
    exact ⟨Ψ.trans Φ, by rw [← h', ← h, image_image]; rfl⟩

/-- The height of a map `f : S¹ → ℝ³` at the angle `t`: the third coordinate of `f (e^{it})`. -/
def knotHeight (f : Circle → ℝ³) (t : ℝ) : ℝ := f (Circle.exp t) 2

/-- The height of the smooth trefoil at the angle `t` is `sin 3t`. -/
theorem knotHeight_trefoilR3 (t : ℝ) : knotHeight trefoilR3 t = sin (3 * t) := by
  show ((Circle.exp t ^ 3 : Circle) : ℂ).im = _
  rw [← Circle.exp_nsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- The height of any map `S¹ → ℝ³` is `2π`-periodic in the angle. -/
theorem knotHeight_periodic (f : Circle → ℝ³) : Periodic (knotHeight f) (2 * π) := fun t => by
  simp only [knotHeight, Circle.periodic_exp t]

/-- `h` falls strictly from the top `t₀` to the bottom `m` and rises strictly from `m` to
`t₀ + 2π`: one valley in a period. -/
def IsValley (h : ℝ → ℝ) (t₀ m : ℝ) : Prop :=
  t₀ < m ∧ m < t₀ + 2 * π ∧ StrictAntiOn h (Icc t₀ m) ∧ StrictMonoOn h (Icc m (t₀ + 2 * π))

/-- The cosine has one valley in a period: top at `0`, bottom at `π`. -/
theorem isValley_cos : IsValley cos 0 π := by
  refine ⟨pi_pos, by linarith [pi_pos], strictAntiOn_cos, fun x hx y hy hxy => ?_⟩
  have h := strictAntiOn_cos (a := 2 * π - y) (b := 2 * π - x)
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (by linarith)
  rwa [cos_two_pi_sub, cos_two_pi_sub] at h

/-- The height of `f` has one valley in a period: `f` is two strictly monotone arcs in the third
coordinate. -/
def IsUnimodalKnot (f : Circle → ℝ³) : Prop := ∃ t₀ m : ℝ, IsValley (knotHeight f) t₀ m

/-- The plane circle, whose height is constant, does not have one valley in a period. -/
theorem not_isUnimodalKnot_circleR3 : ¬ IsUnimodalKnot circleR3 := by
  rintro ⟨t₀, m, hlt, -, hanti, -⟩
  have h := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  exact lt_irrefl _ h

/-- A parameter in `[lo, hi]` at which `h` takes the value `c` (a chosen one; an arbitrary
number if there is none). -/
def arcParam (h : ℝ → ℝ) (lo hi c : ℝ) : ℝ :=
  Classical.epsilon fun t : ℝ => t ∈ Icc lo hi ∧ h t = c

/-- For `h` continuous on `[lo, hi]` and `c` between `h lo` and `h hi`, the parameter lies in
`[lo, hi]` and `h` takes the value `c` there. -/
theorem arcParam_spec {h : ℝ → ℝ} {lo hi c : ℝ} (hlh : lo ≤ hi)
    (hc : ContinuousOn h (Icc lo hi)) (hv : c ∈ uIcc (h lo) (h hi)) :
    arcParam h lo hi c ∈ Icc lo hi ∧ h (arcParam h lo hi c) = c := by
  obtain ⟨t, ht, hct⟩ := intermediate_value_uIcc (a := lo) (b := hi)
    (by rwa [uIcc_of_le hlh]) hv
  exact Classical.epsilon_spec (p := fun t => t ∈ Icc lo hi ∧ h t = c)
    ⟨t, by rwa [uIcc_of_le hlh] at ht, hct⟩

/-- Where `h` is injective on `[lo, hi]`, the parameter at the height `h t` is `t`. -/
theorem arcParam_apply {h : ℝ → ℝ} {lo hi t : ℝ} (hinj : InjOn h (Icc lo hi))
    (ht : t ∈ Icc lo hi) : arcParam h lo hi (h t) = t := by
  have hs := Classical.epsilon_spec (p := fun s => s ∈ Icc lo hi ∧ h s = h t) ⟨t, ht, rfl⟩
  exact hinj hs.1 ht hs.2

/-- The horizontal part `(x₀, x₁)` of a point `x` of `ℝ³`, as the complex number `x₀ + x₁ i`. -/
def horiz (x : ℝ³) : ℂ := ⟨x 0, x 1⟩

/-- The horizontal part of the plane circle at `z` is `z`. -/
theorem horiz_circleR3 (z : Circle) : horiz (circleR3 z) = z := Complex.ext rfl rfl

/-- The point of `ℝ³` with horizontal part `w` and height `c`. -/
def lift3 (w : ℂ) (c : ℝ) : ℝ³ := !₂[w.re, w.im, c]

/-- A point of `ℝ³` is the point with its horizontal part and its height. -/
theorem lift3_horiz (x : ℝ³) : lift3 (horiz x) (x 2) = x := by
  ext i
  fin_cases i <;> rfl

/-- The horizontal position, at the height `c`, of `f` on its falling arc from the top `t₀` to
the bottom `m`. -/
def arc₁ (f : Circle → ℝ³) (t₀ m c : ℝ) : ℂ :=
  horiz (f (Circle.exp (arcParam (knotHeight f) t₀ m c)))

/-- The horizontal position, at the height `c`, of `f` on its rising arc from the bottom `m` to
the top `t₀ + 2π`. -/
def arc₂ (f : Circle → ℝ³) (t₀ m c : ℝ) : ℂ :=
  horiz (f (Circle.exp (arcParam (knotHeight f) m (t₀ + 2 * π) c)))

/-- At the height of the bottom, the falling arc is at the bottom point. -/
theorem arc₁_bottom {f : Circle → ℝ³} {t₀ m : ℝ} (hv : IsValley (knotHeight f) t₀ m) :
    arc₁ f t₀ m (knotHeight f m) = horiz (f (Circle.exp m)) := by
  rw [arc₁, arcParam_apply hv.2.2.1.injOn ⟨hv.1.le, le_rfl⟩]

/-- At the height of the bottom, the rising arc is at the bottom point. -/
theorem arc₂_bottom {f : Circle → ℝ³} {t₀ m : ℝ} (hv : IsValley (knotHeight f) t₀ m) :
    arc₂ f t₀ m (knotHeight f m) = horiz (f (Circle.exp m)) := by
  rw [arc₂, arcParam_apply hv.2.2.2.injOn ⟨le_rfl, hv.2.1.le⟩]

/-- The two arcs `{(p₁ c, c)}` and `{(p₂ c, c)}`, `a ≤ c ≤ b`, as one set of `ℝ³`. -/
def arcsSet (p₁ p₂ : ℝ → ℂ) (a b : ℝ) : Set ℝ³ :=
  (fun c : ℝ => lift3 (p₁ c) c) '' Icc a b ∪ (fun c : ℝ => lift3 (p₂ c) c) '' Icc a b

/-- The two arcs lie between the heights `a` and `b`. -/
theorem height_mem_of_mem_arcsSet {p₁ p₂ : ℝ → ℂ} {a b : ℝ} {x : ℝ³}
    (hx : x ∈ arcsSet p₁ p₂ a b) : x 2 ∈ Icc a b := by
  rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ <;> exact hc

/-- `p₁`, `p₂` are the horizontal positions of two arcs over the heights `[a, b]`: continuous,
apart strictly between the ends, meeting at both ends. -/
def IsArcPair (p₁ p₂ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn p₁ (Icc a b) ∧ ContinuousOn p₂ (Icc a b) ∧ p₁ a = p₂ a ∧ p₁ b = p₂ b ∧
    ∀ c : ℝ, c ∈ Ioo a b → p₁ c ≠ p₂ c

/-- The midpoint of the chord from `p₁ c` to `p₂ c`. -/
def chordMid (p₁ p₂ : ℝ → ℂ) (c : ℝ) : ℂ := (p₁ c + p₂ c) / 2

/-- The length of the chord from `p₁ c` to `p₂ c`. -/
def chordWidth (p₁ p₂ : ℝ → ℂ) (c : ℝ) : ℝ := ‖p₂ c - p₁ c‖

/-- The chord between the two halves `∓ d c / 2` of a lens has its midpoint at `0`. -/
theorem chordMid_lens (d : ℝ → ℝ) (c : ℝ) :
    chordMid (fun c : ℝ => -((d c : ℂ) / 2)) (fun c : ℝ => (d c : ℂ) / 2) c = 0 := by
  simp [chordMid]

/-- The chord between the two halves `∓ d c / 2` of a lens has length `|d c|`. -/
theorem chordWidth_lens (d : ℝ → ℝ) (c : ℝ) :
    chordWidth (fun c : ℝ => -((d c : ℂ) / 2)) (fun c : ℝ => (d c : ℂ) / 2) c = |d c| := by
  simp only [chordWidth, sub_neg_eq_add, add_halves, Complex.norm_real, Real.norm_eq_abs]

/-- `d` is the width of a lens over the heights `[a, b]`: continuous there, zero at both ends,
positive strictly between. -/
def IsLensWidth (d : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn d (Icc a b) ∧ d a = 0 ∧ d b = 0 ∧ ∀ c : ℝ, c ∈ Ioo a b → 0 < d c

/-- The width `2 √((c - a)(b - c))` at the height `c` of the round circle through the heights
`a` and `b`, in a vertical plane. -/
def roundWidth (a b c : ℝ) : ℝ := 2 * √((c - a) * (b - c))

/-- The round width is a lens width. -/
theorem isLensWidth_roundWidth {a b : ℝ} (hab : a < b) : IsLensWidth (roundWidth a b) a b := by
  refine ⟨hab, Continuous.continuousOn (by unfold roundWidth; fun_prop), by simp [roundWidth],
    by simp [roundWidth], fun c hc => ?_⟩
  have : 0 < (c - a) * (b - c) := mul_pos (by linarith [hc.1]) (by linarith [hc.2])
  unfold roundWidth
  positivity

/-- The round width at the middle height is the distance `b - a` of the heights. -/
theorem roundWidth_mid {a b : ℝ} (hab : a ≤ b) : roundWidth a b ((a + b) / 2) = b - a := by
  have e : ((a + b) / 2 - a) * (b - (a + b) / 2) = ((b - a) / 2) ^ 2 := by ring
  rw [roundWidth, e, Real.sqrt_sq (by linarith)]
  ring

/-- The lens `{(± d c / 2, 0, c) : a ≤ c ≤ b}` of width `d`: a curve in the plane `x₁ = 0`,
symmetric in `x₀`. -/
def lensSet (d : ℝ → ℝ) (a b : ℝ) : Set ℝ³ :=
  arcsSet (fun c : ℝ => -((d c : ℂ) / 2)) (fun c : ℝ => (d c : ℂ) / 2) a b

/-- The lens of width zero is the vertical segment of the heights `[a, b]`. -/
theorem lensSet_zero (a b : ℝ) :
    lensSet (fun _ : ℝ => 0) a b = (fun c : ℝ => lift3 0 c) '' Icc a b := by
  simp [lensSet, arcsSet]

/-- The two halves of a lens form a pair of arcs. -/
theorem isArcPair_lens {d : ℝ → ℝ} {a b : ℝ} (hd : IsLensWidth d a b) :
    IsArcPair (fun c : ℝ => -((d c : ℂ) / 2)) (fun c : ℝ => (d c : ℂ) / 2) a b := by
  obtain ⟨hab, hc, ha, hb, hpos⟩ := hd
  have hc' : ContinuousOn (fun c => (d c : ℂ) / 2) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn hc).div_const 2
  refine ⟨hab, hc'.neg, hc', by simp [ha], by simp [hb], fun c hc₀ h => ?_⟩
  have h' : (d c : ℂ) = 0 := by linear_combination -h
  exact (hpos c hc₀).ne' (Complex.ofReal_eq_zero.1 h')

end BridgeTrefoil
