import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.StraightCrossing
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurveSegment
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.PlaneMapDrawing
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.Descending
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.SiteFraming

/-!
# A closed word drawn with a crossing site

For every positive letter of a word whose two strands lie on different components, some framed
link drawn by the closed word has a crossing site at that letter, blackboard framing on the lower
component and any framing numbers on the others, and a slide at the site.

The link is swept out by the word with that crossing straight. An affine map of the plane turns
the two lines into the diagonals and magnifies a small neighbourhood of the crossing.

## Main results

* `Canon.BraidWord.exists_drawn_orientedSlide`, `Canon.BraidWord.exists_drawn_slide`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open BandAxes StrandSystem

/-- The angle at the axis between the point at distance `ρ` and the point at the parameter `σ` of
the line through it with slope `m` against the radius. -/
def lineAngle (m ρ σ : ℝ) : ℝ := Real.arctan (((1 + m ^ 2) * σ + m * ρ) / ρ) - Real.arctan m

/-- The polar equation of a line. -/
lemma lineAngle_spec (m : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (σ : ℝ) :
    ρ / (Real.cos (lineAngle m ρ σ) - m * Real.sin (lineAngle m ρ σ)) *
        Real.cos (lineAngle m ρ σ) = ρ + m * σ ∧
      ρ / (Real.cos (lineAngle m ρ σ) - m * Real.sin (lineAngle m ρ σ)) *
        Real.sin (lineAngle m ρ σ) = σ := by
  obtain ⟨x, hx⟩ : ∃ x, x = ((1 + m ^ 2) * σ + m * ρ) / ρ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (1 + x ^ 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (1 + m ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (by positivity)
  have hq0 : 0 < q := hq ▸ Real.sqrt_pos.2 (by positivity)
  have hc : Real.cos (lineAngle m ρ σ) = (1 + x * m) / (r * q) := by
    rw [lineAngle, ← hx, Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan,
      Real.sin_arctan, ← hr, ← hq]
    field_simp
  have hs : Real.sin (lineAngle m ρ σ) = (x - m) / (r * q) := by
    rw [lineAngle, ← hx, Real.sin_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan,
      Real.sin_arctan, ← hr, ← hq]
    field_simp
  have hD : Real.cos (lineAngle m ρ σ) - m * Real.sin (lineAngle m ρ σ) =
      (1 + m ^ 2) / (r * q) := by
    rw [hc, hs]
    field_simp
    ring
  have hm : (1 + m ^ 2) ≠ 0 := by positivity
  rw [hD, hc, hs]
  constructor
  · field_simp
    rw [hx]
    field_simp
    ring
  · field_simp
    rw [hx]
    field_simp
    ring

/-- The angle is a smooth function of the parameter of the line. -/
lemma contDiff_lineAngle (m ρ : ℝ) : ContDiff ℝ ∞ (lineAngle m ρ) :=
  (Real.contDiff_arctan.comp
    (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)).sub contDiff_const

/-- The angle of the crossing point is zero. -/
lemma lineAngle_zero (m : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) : lineAngle m ρ 0 = 0 := by
  simp [lineAngle, hρ]

/-- A change of parameter of a component with `N` turns that runs along a line through the
crossing over the angle `b` at the speed `κ` in a window of radius `3/8` about `1/8`. -/
lemma exists_lineReparam (m : ℝ) {ρ κ N : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (hN : 1 ≤ N) (b : ℝ) :
    ∃ h : CircleReparam, ∀ s, |s| ≤ 3 / 8 →
      h.toFun (1 / 8 + s) = (b + lineAngle m ρ (κ * s) / (2 * π)) / N := by
  set f : ℝ → ℝ := fun u => (b + lineAngle m ρ (κ * (u - 3 / 8)) / (2 * π)) / N
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_const.add (((contDiff_lineAngle m ρ).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)).div_const _
  have hπ := Real.pi_pos
  have hd : ∀ t, 0 < deriv f t := fun t => by
    have h0 : HasDerivAt (fun u : ℝ => ((1 + m ^ 2) * (κ * (u - 3 / 8)) + m * ρ) / ρ)
        ((1 + m ^ 2) * κ / ρ) t :=
      (((((hasDerivAt_id' t).sub_const (3 / 8 : ℝ)).const_mul κ).const_mul (1 + m ^ 2)).add_const
        (m * ρ)).div_const ρ |>.congr_deriv (by ring)
    have h1 : HasDerivAt f _ t :=
      (((h0.arctan.sub_const (Real.arctan m)).div_const (2 * π)).const_add b).div_const N
    rw [h1.deriv]
    positivity
  have hlt : f (3 / 4) < f 0 + 1 := by
    have hA : ∀ u, |lineAngle m ρ u + Real.arctan m| < π / 2 := fun u => by
      rw [lineAngle, sub_add_cancel, abs_lt]
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
    have h1 := (abs_lt.1 (hA (κ * (3 / 4 - 3 / 8)))).2
    have h2 := (abs_lt.1 (hA (κ * (0 - 3 / 8)))).1
    have h3 : lineAngle m ρ (κ * (3 / 4 - 3 / 8)) - lineAngle m ρ (κ * (0 - 3 / 8)) < π := by
      linarith
    have hN0 : 0 < N := by linarith
    have e : f (3 / 4) - f 0 =
        (lineAngle m ρ (κ * (3 / 4 - 3 / 8)) - lineAngle m ρ (κ * (0 - 3 / 8))) / (2 * π * N) := by
      simp only [f]
      field_simp
      ring
    have : f (3 / 4) - f 0 < 1 := by
      rw [e, div_lt_one (by positivity)]
      nlinarith
    linarith
  obtain ⟨θ, hθ⟩ := CircleReparam.exists_eqOn hf hd (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num) hlt
  refine ⟨(CircleReparam.shift (1 / 4)).trans θ, fun s hs => ?_⟩
  obtain ⟨s0, s1⟩ := abs_le.1 hs
  show θ.toFun (1 / 8 + s + 1 / 4) = _
  rw [hθ ⟨by linarith, by linarith⟩]
  simp only [f]
  ring_nf

/-- The coordinates of a plane point in the frame turned by `Θ`. -/
def turnedFrame (Θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 * Real.cos Θ + x.2 * Real.sin Θ, -(x.1 * Real.sin Θ) + x.2 * Real.cos Θ)

/-- A plane point is as near to a point on the first axis of the turned frame as its coordinates
there say. -/
lemma norm_sub_le_turnedFrame (Θ ρ : ℝ) (x : ℝ × ℝ) :
    ‖x - (ρ * Real.cos Θ, ρ * Real.sin Θ)‖ ≤
      |(turnedFrame Θ x).1 - ρ| + |(turnedFrame Θ x).2| := by
  obtain ⟨a, b⟩ := x
  have hcs := Real.sin_sq_add_cos_sq Θ
  set u := (turnedFrame Θ (a, b)).1 - ρ with hu
  set v := (turnedFrame Θ (a, b)).2 with hv
  simp only [turnedFrame] at hu hv
  have h1 : a - ρ * Real.cos Θ = u * Real.cos Θ - v * Real.sin Θ := by
    linear_combination (-Real.cos Θ) * hu + Real.sin Θ * hv - a * hcs
  have h2 : b - ρ * Real.sin Θ = u * Real.sin Θ + v * Real.cos Θ := by
    linear_combination (-Real.sin Θ) * hu - Real.cos Θ * hv - b * hcs
  have hc := Real.abs_cos_le_one Θ
  have hs := Real.abs_sin_le_one Θ
  rw [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    h1, h2]
  constructor
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
      exact mul_le_of_le_one_right (abs_nonneg _) (by assumption)

/-- The linear part of the magnification of the crossing with slopes `±c` to the scale `κ`. -/
def siteMap (Θ c κ : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((c * κ)⁻¹ • (Real.cos Θ • ContinuousLinearMap.fst ℝ ℝ ℝ +
    Real.sin Θ • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (κ⁻¹ • ((-Real.sin Θ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.cos Θ • ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The magnification multiplies areas by one positive number. -/
lemma planeCross_siteMap (Θ c κ : ℝ) (x y : ℝ × ℝ) :
    Link.planeCross (siteMap Θ c κ x) (siteMap Θ c κ y) =
      (c * κ)⁻¹ * κ⁻¹ * Link.planeCross x y := by
  simp [siteMap, Link.planeCross]
  linear_combination ((c * κ)⁻¹ * κ⁻¹ * (x.1 * y.2 - x.2 * y.1)) * Real.sin_sq_add_cos_sq Θ

/-- The magnification in the turned frame. -/
lemma planeAffinePoint_siteMap (Θ c κ ρ : ℝ) (q : E3) :
    planeAffinePoint (siteMap Θ c κ) (-(ρ / (c * κ)), 0) q =
      !₂[((turnedFrame Θ (q 0, q 1)).1 - ρ) / (c * κ), (turnedFrame Θ (q 0, q 1)).2 / κ, q 2] := by
  ext k
  fin_cases k <;> simp [planeAffinePoint, siteMap, turnedFrame, div_eq_mul_inv] <;> ring

namespace Link

/-- Near a parameter whose shadow misses a point, the shadow keeps a distance from it. -/
lemma eventually_le_norm_shadow_sub (L : Link) {k : Fin L.numComponents} {t : ℝ} {pt : ℝ × ℝ}
    (h : L.shadow k t ≠ pt) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), z.1 ≤ ‖L.shadow k z.2 - pt‖ := by
  have hs : Continuous (L.shadow k) :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp (L.smooth k).continuous).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp (L.smooth k).continuous)
  have hc : Continuous fun z : ℝ × ℝ => ‖L.shadow k z.2 - pt‖ - z.1 :=
    ((hs.comp continuous_snd).sub continuous_const).norm.sub continuous_fst
  filter_upwards [(hc.continuousAt (x := ((0 : ℝ), t))).eventually_const_lt
    (show 0 < ‖L.shadow k t - pt‖ - 0 by simpa [sub_eq_zero] using h)] with z hz
  linarith

end Link

namespace StrandSystem

variable {n : ℕ} (A : StrandSystem n)

/-- Near a crossing point nothing comes but the two sheets through it. -/
lemma exists_crossing_window (hg : A.toLink.IsGeneric) (P : Bool → Fin A.toLink.numComponents × ℝ)
    (str : Bool → Fin n) {α₀ r : ℝ} (hr : 0 < r) {pt : ℝ × ℝ}
    (hP : ∀ b, A.IsPlace (P b) α₀ (str b))
    (hP0 : ∀ b, A.toLink.shadow (P b).1 (P b).2 = pt)
    (hne : (P true).1 ≠ (P false).1) :
    ∃ η > 0, ∀ k t, ‖A.toLink.shadow k t - pt‖ < η →
      ∃ b φ, |φ - α₀| ≤ r ∧ A.toLink.curve k t = A.sheetPoint (str b) φ := by
  have key : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ‖A.toLink.shadow k t - pt‖ < η →
      ∃ b φ, |φ - α₀| ≤ r ∧ A.toLink.curve k t = A.sheetPoint (str b) φ := by
    refine eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_
    by_cases hsh : A.toLink.shadow k t = pt
    swap
    · filter_upwards [A.toLink.eventually_le_norm_shadow_sub hsh] with z hz h
      linarith
    obtain ⟨b, hb⟩ : ∃ b, SameParam (P b) (k, t) := by
      rcases hg.sameParam_or (p := (k, t)) (q := P true) (r := P false)
        (hsh.trans (hP0 true).symm) (hsh.trans (hP0 false).symm) with h | h | h
      exacts [⟨true, h.symm⟩, ⟨false, h.symm⟩, absurd h.1 hne]
    obtain ⟨z, hz, hz'⟩ := (hP b).of_sameParam hb
    set N : ℝ := (A.turnCount (A.componentEquiv.symm k) : ℝ)
    have hmove : Continuous fun u : ℝ × ℝ => |N * (u.2 - t)| := by fun_prop
    filter_upwards [(hmove.continuousAt (x := ((0 : ℝ), t))).eventually_lt_const
      (show |N * (t - t)| < r by simpa using hr)] with u hu _
    refine ⟨b, α₀ + N * (u.2 - t), by rw [add_sub_cancel_left]; exact hu.le,
      IsPlace.curve_eq (p := (k, u.2)) ⟨z, ?_, hz'⟩⟩
    linear_combination hz
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨η / 2, half_pos hη, fun k t h => ?_⟩
  have hper : A.toLink.curve k (Int.fract t) = A.toLink.curve k t := by
    have := (A.toLink.periodic k).sub_int_mul_eq (⌊t⌋) (x := t)
    rwa [mul_one] at this
  obtain ⟨b, φ, hφ, e⟩ := hball (y := η / 2)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; linarith) k (Int.fract t)
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    (by rwa [show A.toLink.shadow k (Int.fract t) = A.toLink.shadow k t by
      simp only [Link.shadow, hper]])
  exact ⟨b, φ, hφ, hper ▸ e⟩

/-- A sheet that follows a line of slope `m` through the crossing is, magnified, the line through
the origin, and a change of parameter runs along it at constant speed. -/
lemma exists_line_branch {p : Fin A.toLink.numComponents × ℝ} {a : Fin n} {α₀ r m c κ ρ e : ℝ}
    (hp : A.IsPlace p α₀ a) (hρ : 0 < ρ) (hc : 0 < c) (hκ : 0 < κ)
    (hsheet : ∀ φ, |φ - α₀| ≤ r → A.sheetPoint a φ 2 = e ∧
      turnedFrame (2 * π * α₀) (A.sheetPoint a φ 0, A.sheetPoint a φ 1) =
        (ρ / (Real.cos (2 * π * (φ - α₀)) - m * Real.sin (2 * π * (φ - α₀))) *
            Real.cos (2 * π * (φ - α₀)),
          ρ / (Real.cos (2 * π * (φ - α₀)) - m * Real.sin (2 * π * (φ - α₀))) *
            Real.sin (2 * π * (φ - α₀))))
    (hsmall : ∀ σ, |σ| ≤ κ → |lineAngle m ρ σ / (2 * π)| ≤ r) :
    ∃ h : CircleReparam, h.toFun (1 / 8) = p.2 ∧ ∀ s, |s| ≤ 3 / 8 →
      planeAffinePoint (siteMap (2 * π * α₀) c κ) (-(ρ / (c * κ)), 0)
        (A.toLink.curve p.1 (h.toFun (1 / 8 + s))) = !₂[m / c * s, s, e] := by
  obtain ⟨z, hz, hz'⟩ := hp
  set N : ℝ := (A.turnCount (A.componentEquiv.symm p.1) : ℝ)
  have hN : 1 ≤ N := Nat.one_le_cast.2 (A.turnCount_pos _)
  obtain ⟨h, hh⟩ := exists_lineReparam m hρ hκ hN (α₀ + z)
  refine ⟨h, ?_, fun s hs => ?_⟩
  · have h0 := hh 0 (by norm_num)
    rw [add_zero] at h0
    rw [h0, mul_zero, lineAngle_zero _ hρ.ne', zero_div, add_zero, ← hz,
      mul_div_cancel_left₀ _ (by linarith : N ≠ 0)]
  · set θ := lineAngle m ρ (κ * s) with hθ
    set φ := α₀ + θ / (2 * π) with hφdef
    have hpl : A.IsPlace (p.1, h.toFun (1 / 8 + s)) φ a := by
      refine ⟨z, ?_, hz'⟩
      show N * h.toFun (1 / 8 + s) = _
      rw [hh s hs, mul_div_cancel₀ _ (by linarith : N ≠ 0)]
      ring
    have hφ : |φ - α₀| ≤ r := by
      rw [hφdef, add_sub_cancel_left]
      refine hsmall _ ?_
      rw [abs_mul, abs_of_pos hκ]
      nlinarith [abs_nonneg s]
    obtain ⟨h2, hR⟩ := hsheet φ hφ
    rw [show 2 * π * (φ - α₀) = θ by rw [hφdef]; field_simp; ring] at hR
    obtain ⟨e₁, e₂⟩ := lineAngle_spec m hρ.ne' (κ * s)
    rw [← hθ] at e₁ e₂
    rw [hpl.curve_eq, planeAffinePoint_siteMap, hR, h2]
    simp only [e₁, e₂]
    ext k
    fin_cases k <;> simp <;> field_simp

end StrandSystem

/-- A point of the band of size `1/16` at the origin lies over the square of radius one; at the
heights `±1` it is on one of the two sides when its shadow is on their line. -/
lemma crossingBand_zero_bounds {q x : E3} (hq : q ∈ bandCube)
    (hx : crossingBand 0 (1 / 16) q = x) : |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧
      (x 2 = 1 → x 0 = x 1 → |x 1| ≤ 1 / 8) ∧ (x 2 = -1 → x 0 = -x 1 → |x 1| ≤ 1 / 8) := by
  obtain ⟨q0, q1⟩ := abs_le.1 (hq 1)
  obtain ⟨q2, q3⟩ := abs_le.1 (hq 2)
  obtain ⟨T0, T1⟩ := abs_le.1 (abs_turn_le (q 0))
  subst hx
  simp only [crossingBand_apply]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨?_, ?_, fun h e => ?_, fun h e => ?_⟩
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · rw [turn_of_le (show q 0 ≤ -(1 / 2) by linarith)] at e ⊢
    rw [abs_le]; constructor <;> linarith
  · rw [turn_of_ge (show 1 / 2 ≤ q 0 by linarith)] at e ⊢
    rw [abs_le]; constructor <;> linarith

namespace BraidWord

open BraidGroup

variable {n : ℕ}

/-- The middle angle of a layer is turned to zero. -/
lemma middleTurn_eq (w : BraidWord n) (c₀ : Fin w.length) (φ : ℝ) :
    middleTurn w c₀ (φ * ((w.length : ℝ) + 1)) = 2 * π * (φ - middleAngle w c₀) := by
  have : ((w.length : ℝ) + 1) ≠ 0 := by positivity
  rw [middleTurn, middleAngle]
  field_simp

/-- The strand of a branch at a letter: `true` is the front one. -/
def crossStrand (w : BraidWord n) (c₀ : Fin w.length) (b : Bool) : Fin n :=
  if b then frontStrand w c₀ else backStrand w c₀

/-- The slope of a branch at the straight crossing. -/
def crossSlope (w : BraidWord n) (b : Bool) : ℝ := if b then lineSlope w else -lineSlope w

/-- The height of a branch at the straight crossing. -/
def crossHeight (b : Bool) : ℝ := if b then 1 else -1

/-- The two branches of the straight crossing in the frame turned to it. -/
lemma straightSystem_sheet {w : BraidWord n} {c₀ : Fin w.length} (hpos : (w.get c₀).2 = true)
    (b : Bool) {φ : ℝ} (hφ : |φ - middleAngle w c₀| ≤ 1 / (16 * ((w.length : ℝ) + 1))) :
    0 < Real.cos (2 * π * (φ - middleAngle w c₀)) -
        crossSlope w b * Real.sin (2 * π * (φ - middleAngle w c₀)) ∧
      (straightSystem w c₀ hpos).sheetPoint (crossStrand w c₀ b) φ 2 = crossHeight b ∧
      turnedFrame (2 * π * middleAngle w c₀)
          ((straightSystem w c₀ hpos).sheetPoint (crossStrand w c₀ b) φ 0,
            (straightSystem w c₀ hpos).sheetPoint (crossStrand w c₀ b) φ 1) =
        (Real.exp (-(((w.get c₀).1 : ℕ) + 3 / 2 : ℝ)) /
              (Real.cos (2 * π * (φ - middleAngle w c₀)) -
                crossSlope w b * Real.sin (2 * π * (φ - middleAngle w c₀))) *
            Real.cos (2 * π * (φ - middleAngle w c₀)),
          Real.exp (-(((w.get c₀).1 : ℕ) + 3 / 2 : ℝ)) /
              (Real.cos (2 * π * (φ - middleAngle w c₀)) -
                crossSlope w b * Real.sin (2 * π * (φ - middleAngle w c₀))) *
            Real.sin (2 * π * (φ - middleAngle w c₀))) := by
  set α₀ := middleAngle w c₀ with hα
  set θ := 2 * π * (φ - α₀) with hθ
  set X₀ : ℝ := ((w.get c₀).1 : ℕ) + 3 / 2
  have hL : (0 : ℝ) < (w.length : ℝ) + 1 := by positivity
  have hφ' : |φ * ((w.length : ℝ) + 1) - middleTime w c₀| ≤ 1 / 16 := by
    rw [← middleAngle_mul c₀, ← sub_mul, abs_mul, abs_of_pos hL]
    rw [le_div_iff₀ (by positivity)] at hφ
    linarith
  have hDpos : 0 < Real.cos θ - crossSlope w b * Real.sin θ := by
    have h := (straightArg_mem w c₀ (m := crossSlope w b)
      (by cases b <;> simp [crossSlope, abs_of_pos (lineSlope_pos w)])
      (φ * ((w.length : ℝ) + 1))).1
    rw [middleBump_eq_one w c₀ hφ', middleTurn_eq] at h
    linarith
  have hp : (straightSystem w c₀ hpos).point (crossStrand w c₀ b) φ =
      (X₀ + Real.log (Real.cos θ - crossSlope w b * Real.sin θ), crossHeight b) := by
    cases b
    · have h := straightSystem_back hpos hφ'
      rw [middleTurn_eq] at h
      simpa [crossStrand, crossSlope, crossHeight, X₀, hθ, hα] using h
    · have h := straightSystem_front hpos hφ'
      rw [middleTurn_eq] at h
      simpa [crossStrand, crossSlope, crossHeight, X₀, hθ, hα] using h
  have hexp : Real.exp (-(X₀ + Real.log (Real.cos θ - crossSlope w b * Real.sin θ))) =
      Real.exp (-X₀) / (Real.cos θ - crossSlope w b * Real.sin θ) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hDpos, div_eq_mul_inv]
  refine ⟨hDpos, by simp [sheetPoint, sweep, hp], ?_⟩
  have eφ : 2 * π * φ = θ + 2 * π * α₀ := by rw [hθ]; ring
  have hcs := Real.sin_sq_add_cos_sq (2 * π * α₀)
  simp only [sheetPoint, sweep, hp, hexp, eφ, turnedFrame]
  simp [Real.cos_add, Real.sin_add]
  constructor
  · linear_combination
      (Real.exp (-X₀) / (Real.cos θ - crossSlope w b * Real.sin θ) * Real.cos θ) * hcs
  · linear_combination
      (Real.exp (-X₀) / (Real.cos θ - crossSlope w b * Real.sin θ) * Real.sin θ) * hcs

/-- A word with a positive letter between two components is drawn on a framed link with a
crossing site at the letter, blackboard framed on the lower component and with any framing
numbers on the others, and some link is the slide at the site, keeping components and
directions. -/
theorem exists_drawn_orientedSlide (w : BraidWord n) (c₀ : Fin w.length)
    (hpos : (w.get c₀).2 = true)
    (hne : w.componentAt (topOf w c₀ (left (w.get c₀).1)) ≠
      w.componentAt (topOf w c₀ (right (w.get c₀).1)))
    (a : Fin n → ℤ) (ha : ∀ q, a (toPerm (ofWord w) q) = a q) :
    ∃ (F B : SpatialFramedLink) (τ : Fin F.numComponents ≃ Fin B.numComponents)
      (i j : Fin F.numComponents) (p : ℝ × ℝ) (r : ℝ)
      (hs : F.CrossingSite i j p r) (W : w.closureDiagram.Drawing F.toLink)
      (f : Fin n → Fin F.numComponents),
      AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)) ∧
      w.LabelsPositions F.toLink W.strand f ∧ SameParam (W.strand (c₀, true)) (i, hs.upper) ∧
      (∀ q, f q ≠ j → F.framingNumber (f q) = a q) ∧ F.IsOrientedSlideAt i j p B τ := by
  classical
  set A := straightSystem w c₀ hpos
  obtain ⟨hg, place, hproj, hlab, hplace⟩ := exists_labelsPositions_straightSystem hpos
  set α₀ := middleAngle w c₀
  set c := lineSlope w
  have hc : 0 < c := lineSlope_pos w
  set ρ := Real.exp (-(((w.get c₀).1 : ℕ) + 3 / 2 : ℝ))
  have hρ : 0 < ρ := Real.exp_pos _
  set r : ℝ := 1 / (16 * ((w.length : ℝ) + 1))
  have hr : 0 < r := by positivity
  have hsheet := fun b φ (h : |φ - α₀| ≤ r) => straightSystem_sheet hpos b h
  -- the crossing
  let P : Bool → Fin A.toLink.numComponents × ℝ := fun b => place (c₀, b)
  have hP : ∀ b, A.IsPlace (P b) α₀ (crossStrand w c₀ b) := fun b => hplace c₀ b
  have hP0 : ∀ b, A.toLink.shadow (P b).1 (P b).2 =
      (ρ * Real.cos (2 * π * α₀), ρ * Real.sin (2 * π * α₀)) := fun b => by
    rw [(hP b).shadow_eq]
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ((norm_sub_le_turnedFrame _ ρ _).trans ?_))
    rw [sheetShadow, (hsheet b α₀ (by rw [sub_self, abs_zero]; exact hr.le)).2.2]
    simp only [α₀, ρ, sub_self, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero, div_one, mul_one,
      abs_zero, add_zero, le_refl]
  have hij : (P true).1 ≠ (P false).1 := by
    rw [← (hP true).componentOf_eq, ← (hP false).componentOf_eq]
    have h : (posAbove w c₀).symm = toPerm (ofWord (w.take c₀)) := by
      simp [posAbove, Layer.bottom_ofWord]
      rfl
    simp only [crossStrand, if_true, Bool.false_eq_true, if_false, frontStrand, backStrand,
      hpos, h]
    exact fun e => hne e.symm
  obtain ⟨η, hη, hnear⟩ := A.exists_crossing_window hg P (crossStrand w c₀) hr hP hP0 hij
  obtain ⟨ν, hν, hsmall⟩ : ∃ ν > 0, ∀ σ, |σ| ≤ ν → ∀ b,
      |lineAngle (crossSlope w b) ρ σ / (2 * π)| ≤ r := by
    have key : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ b, |lineAngle (crossSlope w b) ρ σ / (2 * π)| ≤ r := by
      refine eventually_all.2 fun b => ?_
      filter_upwards [((((contDiff_lineAngle (crossSlope w b) ρ).continuous.div_const
        (2 * π)).abs).continuousAt (x := (0 : ℝ))).eventually_lt_const
          (show |lineAngle (crossSlope w b) ρ 0 / (2 * π)| < r by
            rw [lineAngle_zero _ hρ.ne']; simpa using hr)] with σ hσ
      exact hσ.le
    obtain ⟨ν, hν, hball⟩ := Metric.eventually_nhds_iff.1 key
    exact ⟨ν / 2, half_pos hν, fun σ hσ => hball (by rw [Real.dist_eq, sub_zero]; linarith)⟩
  obtain ⟨κ, hκ, hκν, hκη⟩ : ∃ κ > 0, κ ≤ ν ∧ κ * (c + 1) < η := by
    refine ⟨min ν (η / (2 * (c + 1))), lt_min hν (by positivity), min_le_left _ _, ?_⟩
    have h := min_le_right ν (η / (2 * (c + 1)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- the link
  have hd : (0 : ℝ) < (c * κ)⁻¹ * κ⁻¹ := by positivity
  set Aκ := siteMap (2 * π * α₀) c κ
  set v : ℝ × ℝ := (-(ρ / (c * κ)), 0)
  have hA := planeCross_siteMap (2 * π * α₀) c κ
  choose hb hb0 hbs using fun b => A.exists_line_branch (hP b) hρ hc hκ
    (fun φ h => (hsheet b φ h).2)
    fun σ hσ => hsmall σ (hσ.trans hκν) b
  let W₀ : w.closureDiagram.Drawing A.toLink :=
    ⟨hproj.visits hg, ((Finite.equivFin _).trans (finCongr (hproj.visits hg).free.symm)).symm⟩
  let L₁ := A.toLink.planeImage Aκ v hd hA
  let H : Fin A.toLink.numComponents → CircleReparam := fun k =>
    if k = (P true).1 then hb true else if k = (P false).1 then hb false else .id
  obtain ⟨M, -, e, he⟩ := L₁.exists_isIsotopic_reparam H
  let W : w.closureDiagram.Drawing M := (W₀.planeImage Aκ v hd hA).reparam
    (e := e) (h := fun k => (H k).symm) fun k t =>
      (he k _).trans (congrArg (L₁.curve k) ((H k).toFun_symm t))
  have hHu : H (P true).1 = hb true := if_pos rfl
  have hHl : H (P false).1 = hb false := (if_neg hij.symm).trans (if_pos rfl)
  have hline : ∀ b s, |s| ≤ 3 / 8 →
      M.curve (e (P b).1) (1 / 8 + s) = !₂[crossSlope w b / c * s, s, crossHeight b] := by
    intro b s hs
    refine (he _ _).trans ?_
    cases b
    · rw [hHl]; exact hbs false s hs
    · rw [hHu]; exact hbs true s hs
  have hclear : ∀ k t, M.curve k t ∈ crossingBand 0 (1 / 16) '' bandCube →
      ∃ s, |s| ≤ 1 / 8 ∧ ∃ m : ℤ, t = 1 / 8 + s + m ∧ (k = e (P true).1 ∨ k = e (P false).1) := by
    rintro k t ⟨q, hq, hx⟩
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨b0, b1, hup, hlo⟩ := crossingBand_zero_bounds hq hx
    have hc' := (he k t).trans (planeAffinePoint_siteMap (2 * π * α₀) c κ ρ _)
    rw [hc'] at b0 b1 hup hlo
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at b0 b1 hup hlo
    rw [abs_div, abs_of_pos (by positivity : 0 < c * κ), div_le_one (by positivity)] at b0
    rw [abs_div, abs_of_pos hκ, div_le_one hκ] at b1
    obtain ⟨b, φ, hφ, ecurve⟩ := hnear k ((H k).toFun t) (by
      refine (norm_sub_le_turnedFrame _ ρ _).trans_lt ?_
      simp only [Link.shadow]
      linarith)
    obtain ⟨hD0, h2, hR⟩ := hsheet b φ hφ
    rw [ecurve, hR, h2] at hc' hup hlo
    simp only at hc' hup hlo
    set θ := 2 * π * (φ - α₀)
    set D := Real.cos θ - crossSlope w b * Real.sin θ with hD
    set s := ρ / D * Real.sin θ / κ
    have hD0' : D ≠ 0 := hD0.ne'
    have hslope : (ρ / D * Real.cos θ - ρ) / (c * κ) = crossSlope w b / c * s := by
      simp only [s]
      field_simp
      rw [hD]
      ring
    rw [hslope] at hc' hup hlo
    have hs : |s| ≤ 1 / 8 := by
      cases b
      · refine hlo rfl ?_
        simp [crossSlope, c, neg_div, div_self (show lineSlope w ≠ 0 from hc.ne')]
      · refine hup rfl ?_
        simp [crossSlope, c, div_self (show lineSlope w ≠ 0 from hc.ne')]
    obtain ⟨hk, m, hm⟩ := M.eq_imp _ _ _ _ ((hline b s (hs.trans (by norm_num))).trans hc'.symm)
    refine ⟨s, hs, m, hm, ?_⟩
    cases b
    exacts [.inr hk.symm, .inl hk.symm]
  -- the framings
  have hconst : ∀ p q, A.componentOf p = A.componentOf q → a p = a q := by
    intro p q hpq
    obtain ⟨l, rfl⟩ := ((w.componentAt_eq_iff p q).1 hpq).exists_nat_pow_eq
    clear hpq
    induction l with
    | zero => simp
    | succ l ih => rw [ih, pow_succ', Equiv.Perm.mul_apply, ha]
  choose rep hrep using A.componentOf_surjective
  let a' : Fin M.numComponents → ℤ := fun k => a (rep (e.symm k))
  obtain ⟨vF, hvF, hwide, hvj, hnum⟩ := Link.exists_wideSite (M := M) (i := e (P true).1)
    (j := e (P false).1) W.generic (e.injective.ne hij)
    (fun s hs => by rw [hline true s hs]; simp [crossSlope, crossHeight, c, hc.ne'])
    (fun s hs => by rw [hline false s hs]; simp [crossSlope, crossHeight, c, hc.ne'])
    hclear a'
  obtain ⟨B, τ, hB⟩ := hwide.exists_isOrientedSlideAt
  refine ⟨⟨M, vF, hvF⟩, B, τ, _, _, 0, 1 / 64, hwide.crossingSite, W, e ∘ A.componentOf,
    ?_, ?_, ?_, fun q hq => ?_, hB⟩
  · show AreFramingsHomotopic (M.curve _) (vF _) _
    rw [hvj]
    exact (M.blackboard W.generic.immersed).isFraming _ |>.homotopic_refl
  · obtain ⟨h₁, h₂, h₃⟩ := hlab
    exact ⟨fun c' b' hfirst => congrArg e (h₁ c' b' hfirst),
      fun p hp q hq h => h₂ hp hq (e.injective h),
      fun p hp x h => h₃ p hp x (e.injective h)⟩
  · show SameParam (e (P true).1, Int.fract ((H (P true).1).symm.toFun (P true).2))
      (e (P true).1, 1 / 8)
    have h8 : (H (P true).1).symm.toFun (P true).2 = 1 / 8 :=
      (H (P true).1).strictMono.injective
        (((H (P true).1).toFun_symm _).trans (by rw [hHu, hb0]))
    rw [h8, Int.fract_eq_self.2 (by norm_num)]
    exact ⟨rfl, 0, by simp⟩
  · refine (hnum _ hq).trans (hconst _ _ ?_)
    exact (hrep _).trans (e.symm_apply_apply _)

/-- A word with a positive letter between two components is drawn on a framed link with a
crossing site at the letter, blackboard framed on the lower component and with any framing
numbers on the others, and some link is the slide at the site. -/
theorem exists_drawn_slide (w : BraidWord n) (c₀ : Fin w.length) (hpos : (w.get c₀).2 = true)
    (hne : w.componentAt (topOf w c₀ (left (w.get c₀).1)) ≠
      w.componentAt (topOf w c₀ (right (w.get c₀).1)))
    (a : Fin n → ℤ) (ha : ∀ q, a (toPerm (ofWord w) q) = a q) :
    ∃ (F B : SpatialFramedLink) (i j : Fin F.numComponents) (p : ℝ × ℝ) (r : ℝ)
      (hs : F.CrossingSite i j p r) (W : w.closureDiagram.Drawing F.toLink)
      (f : Fin n → Fin F.numComponents),
      AreFramingsHomotopic (F.curve j) (F.framing j) (blackboardField (F.curve j)) ∧
      w.LabelsPositions F.toLink W.strand f ∧ SameParam (W.strand (c₀, true)) (i, hs.upper) ∧
      (∀ q, f q ≠ j → F.framingNumber (f q) = a q) ∧ F.IsSlideAt i j p B := by
  obtain ⟨F, B, τ, i, j, p, r, hs, W, f, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_drawn_orientedSlide w c₀ hpos hne a ha
  exact ⟨F, B, i, j, p, r, hs, W, f, h₁, h₂, h₃, h₄,
    h₅.isSlideAt (SpatialFramedLink.isIsotopic_refl B).isIsotopicUnoriented⟩

end BraidWord

end Canon

end
