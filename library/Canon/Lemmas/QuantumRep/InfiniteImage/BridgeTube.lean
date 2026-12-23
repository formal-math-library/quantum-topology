/-
The periodic tube chart about the two strands of the bridge which run round the hole `0`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriple
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePassage
import Canon.Lemmas.Skein.Fibred.ChartFamily

/-!
# The tube chart round the hole `0`

Two of the three strands across the bridge of the standard handlebody, `out` and `inn`, run
round the hole `0`: they are the annuli `v₁` and `v₁'` with a straight side
(`Surface.StandardModel.exists_bridge_triple`).  This file builds a chart of a tube about the
two of them, all the way round the hole: the model point `p = (y, X, W)` goes to the point at
the level `1 - 2W` over the point of the plane, at the angle `φ (5gy/2)` about the centre of the
hole, of the closed curve with a straight side at the distance `3ρ + X` which away from the
bridge is the circle of radius `17ρ/10 + 8X/9`; the columns of the plane are then rescaled by
the column factor of the bridge and the central box is bent.  The chart has the period
`2 / (5g)` in the height `y`, in the box `|y| ≤ 1 / (10g)` it is the model chart of the bridge
arm, and the lines `X = -3/(20g)`, `W = 0` and `X = 0`, `W = 1/(5g)` are the middle curves of the
two annuli.

## Main definitions

* `Surface.StandardModel.bridgeTube`: the tube `-1/(6g) < p 1 < 1/(30g)` of the model.
* `Surface.StandardModel.tubeRadius`, `Surface.StandardModel.tubeSheet`,
  `Surface.StandardModel.tubeChart`: the polar radius of the tube, the tube in sheet coordinates
  and the tube chart for a lengthwise parameter `φ`.

## Main statements

* `Surface.StandardModel.exists_bridgeTubeChart`: the tube chart with all its properties, for a
  lengthwise parameter of constant speed along the straight sides.
* `Surface.StandardModel.tubeChart_of_abs_le`: the tube chart is the model chart in the box.
* `Surface.StandardModel.eq_add_single_of_tubeChart_eq`: it is injective up to the period.
* `Surface.StandardModel.eq_add_single_of_tubeChart_eq_bridgeModelChart`: it meets the image of
  the straight box under the model chart only as that chart.
* `Surface.StandardModel.det_fderiv_tubeChart_ne_zero`: its Jacobian determinant does not vanish.
* `Surface.StandardModel.defect_tubeChart_nonpos`: the depths `0 ≤ p 2 ≤ 1/(5g)` lie in the
  closed handlebody.
* `Surface.StandardModel.image_tubeChart_line`: the lines of the tube are middle curves of ring
  bands.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand

variable {g : ℕ}

/-- The tube of the model about the strands `out` and `inn`: the points `p` with
`-1 / (6 g) < p 1 < 1 / (30 g)`, at any height `p 0` and any depth `p 2`. -/
def bridgeTube (g : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | -(1 / (6 * (g : ℝ))) < p 1 ∧ p 1 < 1 / (30 * (g : ℝ))}

/-- The tube in terms of the radius `ρ` of the holes: `-ρ/2 < p 1 < ρ/10`. -/
theorem mem_bridgeTube_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ bridgeTube g ↔ -(1 / 2 * holeRadius g) < p 1 ∧ p 1 < 1 / 10 * holeRadius g := by
  have e1 : 1 / (6 * (g : ℝ)) = 1 / 2 * holeRadius g := by unfold holeRadius; ring
  have e2 : 1 / (30 * (g : ℝ)) = 1 / 10 * holeRadius g := by unfold holeRadius; ring
  show (-(1 / (6 * (g : ℝ))) < p 1 ∧ p 1 < 1 / (30 * (g : ℝ))) ↔ _
  rw [e1, e2]

/-! ### The radius of the tube -/

/-- The polar radius of the tube chart about the centre of the hole `0`, as a function of the
angle `q.1` (in full turns) and of the second coordinate `q.2 = X` of the model: the closed
curve with a straight side at the distance `3ρ + X` from the centre which away from the bridge
is the circle of radius `17ρ/10 + 8X/9`. -/
def tubeRadius (g : ℕ) (q : ℝ × ℝ) : ℝ :=
  bulge 1 (17 / 10 * holeRadius g) (3 * holeRadius g) q.1 + q.2 * bulge 1 (8 / 9) 1 q.1

/-- The radius of the tube is the radius of a curve with a straight side. -/
theorem tubeRadius_apply (g : ℕ) (s X : ℝ) : tubeRadius g (s, X) =
    bulge 1 (17 / 10 * holeRadius g + 8 / 9 * X) (3 * holeRadius g + X) s := by
  unfold tubeRadius bulge
  ring

/-- The radius of the tube is smooth. -/
theorem contDiff_tubeRadius (g : ℕ) : ContDiff ℝ ∞ (tubeRadius g) :=
  ((contDiff_bulge _ _ _).comp contDiff_fst).add
    (contDiff_snd.mul ((contDiff_bulge _ _ _).comp contDiff_fst))

/-- The radius of the tube is a function of the angle. -/
theorem tubeRadius_add_one (g : ℕ) (s X : ℝ) : tubeRadius g (s + 1, X) = tubeRadius g (s, X) := by
  unfold tubeRadius
  simp only [bulge_add_one]

/-- The derivative of the radius of the tube across the tube. -/
theorem fderiv_tubeRadius_apply (g : ℕ) (s X : ℝ) :
    fderiv ℝ (tubeRadius g) (s, X) (0, 1) = bulge 1 (8 / 9) 1 s := by
  have hD : HasFDerivAt (tubeRadius g) (fderiv ℝ (tubeRadius g) (s, X)) (s, X) :=
    ((contDiff_tubeRadius g).differentiable (by simp)).differentiableAt.hasFDerivAt
  have e0 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) X :=
    HasDerivAt.prodMk (hasDerivAt_const X s) (hasDerivAt_id X)
  have e1 : HasDerivAt (tubeRadius g ∘ fun t : ℝ => ((s, t) : ℝ × ℝ))
      (fderiv ℝ (tubeRadius g) (s, X) (0, 1)) X :=
    HasFDerivAt.comp_hasDerivAt X hD e0
  have e2 : HasDerivAt (fun t : ℝ => bulge 1 (17 / 10 * holeRadius g) (3 * holeRadius g) s +
      t * bulge 1 (8 / 9) 1 s) (bulge 1 (8 / 9) 1 s) X := by
    simpa using ((hasDerivAt_id X).mul_const (bulge 1 (8 / 9) 1 s)).const_add
      (bulge 1 (17 / 10 * holeRadius g) (3 * holeRadius g) s)
  exact e1.unique e2

/-- In the tube the radius lies between `6ρ/5` and the curve with the circle of radius
`161ρ/90` and the straight side at the distance `31ρ/10`. -/
theorem tubeRadius_mem (hg : 0 < g) {X : ℝ} (h1 : -(1 / 2 * holeRadius g) < X)
    (h2 : X < 1 / 10 * holeRadius g) (s : ℝ) :
    6 / 5 * holeRadius g < tubeRadius g (s, X) ∧
      tubeRadius g (s, X) < bulge 1 (161 / 90 * holeRadius g) (31 / 10 * holeRadius g) s := by
  have hρ := holeRadius_pos hg
  rw [tubeRadius_apply]
  refine ⟨lt_of_lt_of_le ?_ (le_bulge abs_one (by linarith) (by linarith) s),
    bulge_lt_bulge (by linarith) (by linarith) s⟩
  linarith

/-! ### The tube in sheet coordinates -/

/-- The tube chart in sheet coordinates, for a lengthwise parameter `φ`: the model point `p`
goes to the point of the plane with the polar radius of the tube at the angle `φ (5 g p 0 / 2)`
about the centre of the hole `0`, at the level `1 - 2 p 2`. -/
def tubeSheet (g : ℕ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ :=
  (polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (φ (5 * g / 2 * p 0), p 1), 1 - 2 * p 2)

/-- The tube chart, for a lengthwise parameter `φ`: the tube in sheet coordinates with the
columns of the plane rescaled by the column factor of the bridge, bent in the central box and
carried to `ℝ³` by the sheet chart. -/
def tubeChart (g : ℕ) (φ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (tubeSheet g φ p)))

/-- The tube in sheet coordinates is smooth. -/
theorem contDiff_tubeSheet (g : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (tubeSheet g φ) := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact ((contDiff_polarBand _ (contDiff_tubeRadius g)).comp
    ((hφ.comp (contDiff_const.mul h0)).prodMk h1)).prodMk
      (contDiff_const.sub (contDiff_const.mul h2))

/-- The points of the tube lie, with their columns rescaled, in the region of sheet
coordinates. -/
theorem colScale_tubeSheet_mem_sheetDomain (hg : 2 ≤ g) (φ : ℝ → ℝ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) :
    colScale (bridgeFactor g) 1 (tubeSheet g φ p) ∈ sheetDomain g := by
  have hg0 : 0 < g := by omega
  have hρ := holeRadius_pos hg0
  obtain ⟨h1, h2⟩ := mem_bridgeTube_iff.1 hp
  obtain ⟨h3, h4⟩ := tubeRadius_mem hg0 h1 h2 (φ (5 * g / 2 * p 0))
  have hmem : (sideCentre g 1 : ℂ) + (tubeRadius g (φ (5 * g / 2 * p 0), p 1) : ℂ) *
      curve (φ (5 * g / 2 * p 0)) ∈ sheetRegion g :=
    sideCentre_add_mem_sheetRegion hg abs_one (by positivity) (by linarith) (by linarith) le_rfl
      (by linarith) h4
  have him := abs_im_sideCentre_add_le (g := g) (e := 1)
    (by positivity : (0 : ℝ) ≤ 161 / 90 * holeRadius g)
    (by linarith : 161 / 90 * holeRadius g ≤ 31 / 10 * holeRadius g)
    (by linarith : (0 : ℝ) ≤ tubeRadius g (φ (5 * g / 2 * p 0), p 1)) h4.le
  exact (isColFactor_bridgeFactor hg0).colScale_mem_sheetDomain hg 1
    (show tubeSheet g φ p ∈ sheetDomain g from hmem) (by
      show |((sideCentre g 1 : ℂ) + (tubeRadius g (φ (5 * g / 2 * p 0), p 1) : ℂ) *
        curve (φ (5 * g / 2 * p 0))).im| ≤ 5 * holeRadius g
      linarith)

/-! ### The tube in the box -/

/-- **The straight side of the tube.**  Where the cosine of the angle is at least `4/5`, the
point of the tube at the angle `s`, with its column rescaled, lies on the vertical line
`x = x₀ + X` at the height `2ρ tan (2πs)`. -/
theorem colScale_polarBand_tubeRadius (hg : 0 < g) {s X : ℝ} (h1 : -(1 / 2 * holeRadius g) < X)
    (h2 : X < 1 / 10 * holeRadius g) (hs : 4 / 5 ≤ Real.cos (2 * Real.pi * s)) (ℓ : ℝ) :
    colScale (bridgeFactor g) 1 (polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s, X), ℓ) =
      ((⟨neckCentre g + X, 2 * holeRadius g * Real.tan (2 * Real.pi * s)⟩ : ℂ), ℓ) := by
  have hρ := holeRadius_pos hg
  set C := Real.cos (2 * Real.pi * s) with hC
  have hC0 : 0 < C := by linarith
  set d := 3 * holeRadius g + X with hd
  have hd0 : 0 < d := by linarith
  have hrad : tubeRadius g (s, X) = d / C := by
    rw [tubeRadius_apply, bulge_of_ge (by rw [one_mul]; exact hs), one_mul]
  have hre : ((sideCentre g 1 : ℂ) + (tubeRadius g (s, X) : ℂ) * curve s).re =
      neckCentre g + X := by
    rw [re_add_mul_curve, hrad, ← hC, div_mul_cancel₀ _ hC0.ne', hd]
    unfold sideCentre
    ring
  have him : ((sideCentre g 1 : ℂ) + (tubeRadius g (s, X) : ℂ) * curve s).im =
      d / C * Real.sin (2 * Real.pi * s) := by
    rw [im_add_mul_curve, hrad]
  have hfac : bridgeFactor g (neckCentre g + X) = 2 * holeRadius g / d := by
    have hS := isStraightSide_bridgeFactor_one hg (r₁ := 6 / 5 * holeRadius g)
      (r₂ := 7 / 5 * holeRadius g) (d₁ := 5 / 2 * holeRadius g) (d₂ := 31 / 10 * holeRadius g)
      le_rfl (by linarith) (by linarith) (by linarith) le_rfl le_rfl
    have e : 1 * (neckCentre g + X - sideCentre g 1) = d := by
      rw [hd]
      unfold sideCentre
      ring
    rw [hS.factor_eq _ (by rw [e]; linarith) (by rw [e]; linarith), e]
  refine Prod.ext (Complex.ext hre ?_) rfl
  show ((sideCentre g 1 : ℂ) + (tubeRadius g (s, X) : ℂ) * curve s).im *
    colRate (bridgeFactor g) 1 ((sideCentre g 1 : ℂ) + (tubeRadius g (s, X) : ℂ) * curve s).re =
      2 * holeRadius g * Real.tan (2 * Real.pi * s)
  rw [colRate_one, hre, hfac, him, Real.tan_eq_sin_div_cos, ← hC]
  field_simp

/-- **The tube in the box.**  For a lengthwise parameter which is the parameter of constant
speed on `[-1/4, 1/4]`, the rescaled point of the tube at a height `|p 0| ≤ 1 / (10 g)` is the
point `(x₀ + p 1, p 0)` of the straight box, at the level `1 - 2 p 2`. -/
theorem colScale_tubeSheet_of_abs_le (hg : 2 ≤ g) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), φ x = bridgeParam x)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) (h0 : |p 0| ≤ 1 / (10 * g)) :
    colScale (bridgeFactor g) 1 (tubeSheet g φ p) =
      ((⟨neckCentre g + p 1, p 0⟩ : ℂ), 1 - 2 * p 2) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  obtain ⟨h1, h2⟩ := mem_bridgeTube_iff.1 hp
  have hρg : holeRadius g * g = 1 / 3 := by unfold holeRadius; field_simp
  set x : ℝ := 5 * g / 2 * p 0 with hx
  have hx4 : |x| ≤ 1 / 4 := by
    rw [hx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 5 * g / 2)]
    have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 5 * g / 2)
    have e : 5 * (g : ℝ) / 2 * (1 / (10 * g)) = 1 / 4 := by field_simp; norm_num
    linarith
  unfold tubeSheet
  rw [← hx, hφ x (abs_le.1 hx4), colScale_polarBand_tubeRadius hg0 h1 h2 (cos_bridgeParam hx4),
    tan_bridgeParam]
  refine Prod.ext (Complex.ext rfl ?_) rfl
  show 2 * holeRadius g * (3 / 5 * x) = p 0
  rw [hx]
  linear_combination (3 * p 0) * hρg

/-- **The tube chart is the chart of the box** at the heights `|p 0| ≤ 1 / (10 g)`. -/
theorem tubeChart_of_abs_le (hg : 2 ≤ g) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), φ x = bridgeParam x)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) (h0 : |p 0| ≤ 1 / (10 * g)) :
    tubeChart g φ p = bridgeModelChart g p := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 (by omega)
  obtain ⟨h1, h2⟩ := hp
  have h3 : |p 1| ≤ 1 / (5 * (g : ℝ)) := by
    have e1 : 1 / (6 * (g : ℝ)) ≤ 1 / (5 * g) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have e2 : 1 / (30 * (g : ℝ)) ≤ 1 / (5 * g) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    rw [abs_le]
    constructor <;> linarith
  unfold tubeChart
  rw [colScale_tubeSheet_of_abs_le hg hφ ⟨h1, h2⟩ h0,
    sheetChart_boxBend_eq_bridgeModelChart hg (by norm_num) (by
      show |neckCentre g + p 1 - neckCentre g| ≤ 1 / (5 * (g : ℝ))
      rwa [add_sub_cancel_left]) (by exact h0)]
  congr 1
  ext i
  fin_cases i
  · rfl
  · show neckCentre g + p 1 - neckCentre g = p 1
    ring
  · show -(1 / 2 * (1 - 2 * p 2 - 1)) = p 2
    ring

/-! ### The period, the handlebody and the far strand -/

/-- The tube in sheet coordinates has the period `2 / (5 g)` in the height, for a lengthwise
parameter of period `1`. -/
theorem tubeSheet_add_single (hg : 0 < g) {φ : ℝ → ℝ} (hφ : ∀ x, φ (x + 1) = φ x + 1)
    (p : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    tubeSheet g φ (p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ))))) = tubeSheet g φ p := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have e0 : (p + EuclideanSpace.single (0 : Fin 3) ((k : ℝ) * (2 / (5 * (g : ℝ))))) 0 =
      p 0 + k * (2 / (5 * (g : ℝ))) := by simp
  have e1 : (p + EuclideanSpace.single (0 : Fin 3) ((k : ℝ) * (2 / (5 * (g : ℝ))))) 1 = p 1 := by
    simp
  have e2 : (p + EuclideanSpace.single (0 : Fin 3) ((k : ℝ) * (2 / (5 * (g : ℝ))))) 2 = p 2 := by
    simp
  have e3 : 5 * (g : ℝ) / 2 * (p 0 + k * (2 / (5 * (g : ℝ)))) = 5 * g / 2 * p 0 + k := by
    field_simp
  have hc : curve (φ (5 * g / 2 * p 0) + k) = curve (φ (5 * g / 2 * p 0)) := by
    simpa using periodic_curve.int_mul k (φ (5 * g / 2 * p 0))
  unfold tubeSheet
  rw [e0, e1, e2, e3, SmoothReparam.apply_add_intCast hφ]
  refine Prod.ext ?_ rfl
  show (sideCentre g 1 : ℂ) + (tubeRadius g (φ (5 * g / 2 * p 0) + k, p 1) : ℂ) *
    curve (φ (5 * g / 2 * p 0) + k) = (sideCentre g 1 : ℂ) +
      (tubeRadius g (φ (5 * g / 2 * p 0), p 1) : ℂ) * curve (φ (5 * g / 2 * p 0))
  rw [hc, apply_add_intCast_of_periodic (tubeRadius_add_one g)]

/-- The tube chart carries the depths `0 ≤ p 2 ≤ 1 / (5 g)` of the tube into the closed
handlebody. -/
theorem defect_tubeChart_nonpos (hg : 2 ≤ g) (φ : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bridgeTube g) (h0 : 0 ≤ p 2) (h1 : p 2 ≤ 1 / (5 * g)) :
    defect g (tubeChart g φ p) ≤ 0 := by
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h5 : 1 / (5 * (g : ℝ)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine defect_sheetChart_nonpos (p := boxBend g (1 / 2) 1
    (colScale (bridgeFactor g) 1 (tubeSheet g φ p)))
    (colScale_tubeSheet_mem_sheetDomain hg φ hp) ?_
  refine abs_boxBend_snd_le_one hg (by norm_num) le_rfl 1 ?_
  show |1 - 2 * p 2| ≤ 1
  rw [abs_le]
  constructor <;> linarith

/-- The first coordinate of the points of the tube chart is less than `x₀ + 1 / (30 g)`: the
tube stays on the side of the hole `0` of the far strand. -/
theorem tubeChart_apply_zero_lt (hg : 0 < g) (φ : ℝ → ℝ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ bridgeTube g) : tubeChart g φ p 0 < neckCentre g + 1 / (30 * g) := by
  have hρ := holeRadius_pos hg
  obtain ⟨h1, h2⟩ := mem_bridgeTube_iff.1 hp
  have h3 := side_mul_re_sub_le (g := g) (e := 1) abs_one
    (by linarith : (0 : ℝ) ≤ 17 / 10 * holeRadius g + 8 / 9 * p 1)
    (by linarith : 17 / 10 * holeRadius g + 8 / 9 * p 1 ≤ 3 * holeRadius g + p 1)
    (by linarith [(tubeRadius_mem hg h1 h2 (φ (5 * g / 2 * p 0))).1] :
      (0 : ℝ) ≤ tubeRadius g (φ (5 * g / 2 * p 0), p 1))
    (tubeRadius_apply g (φ (5 * g / 2 * p 0)) (p 1)).le
  have h4 : tubeChart g φ p 0 = ((sideCentre g 1 : ℂ) +
      (tubeRadius g (φ (5 * g / 2 * p 0), p 1) : ℂ) * curve (φ (5 * g / 2 * p 0))).re := rfl
  rw [h4]
  obtain ⟨-, h5⟩ := hp
  unfold sideCentre at h3 ⊢
  linarith

/-! ### Injectivity -/

/-- Two points of the tube with the same image in sheet coordinates differ by a multiple of the
period in the height, for an increasing lengthwise parameter of period `1`. -/
theorem eq_add_single_of_tubeSheet_eq (hg : 0 < g) {φ : ℝ → ℝ} (hφm : StrictMono φ)
    (hφ : ∀ x, φ (x + 1) = φ x + 1) {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g)
    (hq : q ∈ bridgeTube g) (h : tubeSheet g φ p = tubeSheet g φ q) :
    ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hρ := holeRadius_pos hg
  obtain ⟨hp1, hp2⟩ := mem_bridgeTube_iff.1 hp
  obtain ⟨hq1, hq2⟩ := mem_bridgeTube_iff.1 hq
  set s := φ (5 * g / 2 * p 0) with hs
  set s' := φ (5 * g / 2 * q 0) with hs'
  have hF := (tubeRadius_mem hg hp1 hp2 s).1
  have hF' := (tubeRadius_mem hg hq1 hq2 s').1
  have h1 : polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s, p 1) =
      polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s', q 1) := congrArg Prod.fst h
  have h2 : 1 - 2 * p 2 = 1 - 2 * q 2 := congrArg Prod.snd h
  have hn : tubeRadius g (s, p 1) = tubeRadius g (s', q 1) := by
    have e := congrArg (fun w => ‖w - (sideCentre g 1 : ℂ)‖) h1
    simp only [norm_polarBand_sub] at e
    rwa [abs_of_pos (by linarith), abs_of_pos (by linarith)] at e
  have hc : curve s = curve s' := by
    have e : (tubeRadius g (s, p 1) : ℂ) * curve s = (tubeRadius g (s, p 1) : ℂ) * curve s' := by
      have e' := add_left_cancel h1
      rw [hn]
      rw [hn] at e'
      exact e'
    exact mul_left_cancel₀ (by exact_mod_cast (by linarith : tubeRadius g (s, p 1) ≠ 0)) e
  obtain ⟨k, hk⟩ := curve_eq_imp hc
  have h3 : p 1 = q 1 := by
    rw [hk, apply_add_intCast_of_periodic (tubeRadius_add_one g)] at hn
    have hB := le_bulge (e := 1) abs_one (by norm_num : (0 : ℝ) ≤ 8 / 9)
      (by norm_num : (8 : ℝ) / 9 ≤ 1) s
    unfold tubeRadius at hn
    have h4 : (p 1 - q 1) * bulge 1 (8 / 9) 1 s = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith
    · linarith
  have h4 : q 0 = p 0 + k * (2 / (5 * (g : ℝ))) := by
    have e : φ (5 * g / 2 * q 0) = φ (5 * g / 2 * p 0 + k) := by
      rw [SmoothReparam.apply_add_intCast hφ]
      exact hk
    have e' := hφm.injective e
    field_simp at e' ⊢
    linarith
  refine ⟨k, ?_⟩
  ext i
  fin_cases i
  · simpa using h4
  · simpa using h3.symm
  · have h5 : q 2 = p 2 := by linarith
    simpa using h5

/-- **The tube chart is injective up to the period.**  Two points of the tube with the same
image under the tube chart differ by a multiple of the period in the height. -/
theorem eq_add_single_of_tubeChart_eq (hg : 2 ≤ g) {φ : ℝ → ℝ} (hφm : StrictMono φ)
    (hφ : ∀ x, φ (x + 1) = φ x + 1) {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g)
    (hq : q ∈ bridgeTube g) (h : tubeChart g φ p = tubeChart g φ q) :
    ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))) := by
  have hg0 : 0 < g := by omega
  have h1 := injOn_sheetChart g (x₁ := boxBend g (1 / 2) 1
    (colScale (bridgeFactor g) 1 (tubeSheet g φ p))) (colScale_tubeSheet_mem_sheetDomain hg φ hp)
    (x₂ := boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (tubeSheet g φ q)))
    (colScale_tubeSheet_mem_sheetDomain hg φ hq) h
  exact eq_add_single_of_tubeSheet_eq hg0 hφm hφ hp hq
    ((isColFactor_bridgeFactor hg0).injective_colScale 1
      (injective_boxBend hg (by norm_num) 1 h1))

/-! ### The tube and the box -/

/-- **The tube meets the box only in the box.**  Let the lengthwise parameter be increasing, of
period `1` and the parameter of constant speed on `[-1/4, 1/4]`.  If the rescaled point of the
tube at `p` lies to the right of the column `x = x₀ - 1/g` and at most `1 / (10 g)` from the real
axis, then the height `p 0` is within `1 / (10 g)` of a multiple of the period. -/
theorem exists_int_abs_sub_le_of_colScale_tubeSheet (hg : 2 ≤ g) {φ : ℝ → ℝ}
    (hφm : StrictMono φ) (hφper : ∀ x, φ (x + 1) = φ x + 1)
    (hφ : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), φ x = bridgeParam x)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g)
    (hre : neckCentre g - 1 / g < (colScale (bridgeFactor g) 1 (tubeSheet g φ p)).1.re)
    (him : |(colScale (bridgeFactor g) 1 (tubeSheet g φ p)).1.im| ≤ 1 / (10 * g)) :
    ∃ k : ℤ, |p 0 - k * (2 / (5 * (g : ℝ)))| ≤ 1 / (10 * g) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hρ := holeRadius_pos hg0
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := mem_bridgeTube_iff.1 hp
  have e1 : 1 / (g : ℝ) = 3 * holeRadius g := by unfold holeRadius; field_simp
  have e10 : 1 / (10 * (g : ℝ)) = 3 / 10 * holeRadius g := by unfold holeRadius; field_simp
  rw [e1] at hre
  have him₀ := him
  rw [e10] at him₀
  set x : ℝ := 5 * g / 2 * p 0 with hx
  set s := φ x with hs
  set C := Real.cos (2 * Real.pi * s) with hC
  set F := tubeRadius g (s, p 1) with hF
  have hF6 : 6 / 5 * holeRadius g < F := (tubeRadius_mem hg0 h1 h2 s).1
  have hw : tubeSheet g φ p =
      (polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s, p 1), 1 - 2 * p 2) := rfl
  -- the cosine of the angle is at least `4/5`
  have hC45 : 4 / 5 ≤ C := by
    by_contra hcon
    rw [not_le] at hcon
    rcases le_or_gt C 0 with h0 | h0
    · have hre' : (colScale (bridgeFactor g) 1 (tubeSheet g φ p)).1.re =
          sideCentre g 1 + F * C := by
        rw [colScale_fst_re]
        exact re_add_mul_curve _ _ _
      rw [hre'] at hre
      unfold sideCentre at hre
      nlinarith
    · set D := colRate (bridgeFactor g) 1
        (polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s, p 1)).re with hD
      have hδ : 1 / 2 ≤ D := ((isColFactor_bridgeFactor hg0).colRate_mem 1 _).1
      set S := Real.sin (2 * Real.pi * s) with hS
      have him' : (colScale (bridgeFactor g) 1 (tubeSheet g φ p)).1.im = F * S * D := by
        show (polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s, p 1)).im * D = F * S * D
        rw [show (polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (s, p 1)).im = F * S from
          im_add_mul_curve _ _ _]
      have hSC : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      have hS2 : 9 / 25 < S ^ 2 := by nlinarith
      rw [him'] at him₀
      have h3 : (F * S * D) ^ 2 ≤ (3 / 10 * holeRadius g) ^ 2 := by
        rw [← sq_abs (F * S * D)]
        exact pow_le_pow_left₀ (abs_nonneg _) him₀ 2
      have h4 : (6 / 5 * holeRadius g) ^ 2 < F ^ 2 := by nlinarith
      have h5 : (1 / 2 : ℝ) ^ 2 ≤ D ^ 2 := by nlinarith
      have h6 : (6 / 5 * holeRadius g) ^ 2 * (9 / 25) < F ^ 2 * S ^ 2 :=
        mul_lt_mul'' h4 hS2 (by positivity) (by norm_num)
      have h7 : F ^ 2 * S ^ 2 * (1 / 2) ^ 2 ≤ F ^ 2 * S ^ 2 * D ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      nlinarith [sq_pos_of_pos hρ]
  -- on the straight side the height is `2ρ` times the tangent of the angle
  have hval := colScale_polarBand_tubeRadius hg0 h1 h2 hC45 (1 - 2 * p 2)
  rw [hw, hval] at him₀
  have him' : |2 * holeRadius g * Real.tan (2 * Real.pi * s)| ≤ 3 / 10 * holeRadius g := him₀
  have htan : |Real.tan (2 * Real.pi * s)| ≤ 3 / 20 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * holeRadius g)] at him'
    nlinarith [abs_nonneg (Real.tan (2 * Real.pi * s))]
  -- the nearest integer to the angle
  set k : ℤ := round s with hk
  obtain ⟨hl, hr⟩ := abs_le.1 (abs_sub_round s)
  have hang : 2 * Real.pi * (s - k) = 2 * Real.pi * s - k * (2 * Real.pi) := by ring
  have hcos' : Real.cos (2 * Real.pi * (s - k)) = C := by
    rw [hang, Real.cos_sub_int_mul_two_pi]
  have hsin' : Real.sin (2 * Real.pi * (s - k)) = Real.sin (2 * Real.pi * s) := by
    rw [hang, Real.sin_sub_int_mul_two_pi]
  have htan' : Real.tan (2 * Real.pi * (s - k)) = Real.tan (2 * Real.pi * s) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hcos', hsin']
  have hlt : 2 * Real.pi * (s - k) < Real.pi / 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h3 : 2 * Real.pi * (s - k) ≤ Real.pi + Real.pi / 2 := by
      have := mul_nonneg hπ.le (by linarith : (0 : ℝ) ≤ 1 / 2 - (s - k))
      linarith
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hcon h3
    rw [hcos'] at this
    linarith
  have hgt : -(Real.pi / 2) < 2 * Real.pi * (s - k) := by
    by_contra hcon
    rw [not_lt] at hcon
    have h3 : -(2 * Real.pi * (s - k)) ≤ Real.pi + Real.pi / 2 := by
      have := mul_nonneg hπ.le (by linarith : (0 : ℝ) ≤ s - k + 1 / 2)
      linarith
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(2 * Real.pi * (s - k)))
      (by linarith) h3
    rw [Real.cos_neg, hcos'] at this
    linarith
  have harc : Real.arctan (Real.tan (2 * Real.pi * s)) = 2 * Real.pi * (s - k) := by
    rw [← htan']
    exact Real.arctan_tan hgt hlt
  obtain ⟨ht1, ht2⟩ := abs_le.1 htan
  -- the lengthwise parameter
  have hφk : φ (x - k) = s - k := by
    have := SmoothReparam.apply_add_intCast hφper x (-k)
    push_cast at this
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have hq1 : φ (1 / 4) = Real.arctan (3 / 20) / (2 * Real.pi) := by
    rw [hφ (1 / 4) ⟨by norm_num, le_rfl⟩]
    unfold bridgeParam
    norm_num
  have hq2 : φ (-(1 / 4)) = Real.arctan (-(3 / 20)) / (2 * Real.pi) := by
    rw [hφ (-(1 / 4)) ⟨le_rfl, by norm_num⟩]
    unfold bridgeParam
    norm_num
  have hup : x - k ≤ 1 / 4 := by
    rw [← hφm.le_iff_le, hφk, hq1, le_div_iff₀ (by positivity)]
    have := Real.arctan_strictMono.monotone ht2
    rw [harc] at this
    linarith
  have hlo : -(1 / 4) ≤ x - k := by
    rw [← hφm.le_iff_le, hφk, hq2, div_le_iff₀ (by positivity)]
    have := Real.arctan_strictMono.monotone ht1
    rw [harc] at this
    linarith
  refine ⟨k, ?_⟩
  have e : p 0 - k * (2 / (5 * (g : ℝ))) = 2 / (5 * g) * (x - k) := by
    rw [hx]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (5 * g))]
  have h4 : |x - (k : ℝ)| ≤ 1 / 4 := abs_le.2 ⟨hlo, hup⟩
  have e' : 2 / (5 * (g : ℝ)) * (1 / 4) = 1 / (10 * g) := by
    field_simp
    norm_num
  rw [← e']
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-! ### The derivative of the tube chart -/

/-- The tube in sheet coordinates is an immersion on the tube, for a smooth lengthwise parameter
with positive derivative. -/
theorem injective_fderiv_tubeSheet (hg : 0 < g) {φ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφpos : ∀ x, 0 < deriv φ x) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) :
    Injective (fderiv ℝ (tubeSheet g φ) p) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hρ := holeRadius_pos hg
  obtain ⟨h1, h2⟩ := mem_bridgeTube_iff.1 hp
  set x : ℝ := 5 * g / 2 * p 0 with hx
  set a : ℝ × ℝ := (φ x, p 1) with ha
  have hF := (tubeRadius_mem hg h1 h2 (φ x)).1
  have hB := le_bulge (e := 1) abs_one (by norm_num : (0 : ℝ) ≤ 8 / 9)
    (by norm_num : (8 : ℝ) / 9 ≤ 1) (φ x)
  have hPinj : Injective (fderiv ℝ (polarBand (sideCentre g 1 : ℂ) (tubeRadius g)) a) :=
    injective_fderiv_polarBand _ (contDiff_tubeRadius g) (by linarith : tubeRadius g a ≠ 0)
      (by rw [fderiv_tubeRadius_apply]; linarith)
  have hPol : HasFDerivAt (polarBand (sideCentre g 1 : ℂ) (tubeRadius g))
      (fderiv ℝ (polarBand (sideCentre g 1 : ℂ) (tubeRadius g)) a) a :=
    ((contDiff_polarBand _ (contDiff_tubeRadius g)).differentiable (by simp)).differentiableAt
      |>.hasFDerivAt
  -- the triangular part
  have hφd : HasDerivAt φ (deriv φ x) x :=
    ((hφs.differentiable (by simp)).differentiableAt).hasDerivAt
  have h0' : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => 5 * (g : ℝ) / 2 * q 0)
      ((5 * (g : ℝ) / 2) • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) p :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul _
  have hc0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => φ (5 * (g : ℝ) / 2 * q 0))
      (deriv φ x • ((5 * (g : ℝ) / 2) • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) p :=
    hφd.comp_hasFDerivAt p h0'
  have hc1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hc2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => 1 - 2 * q 2)
      (-((2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) p :=
    ((EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.const_mul (2 : ℝ)).const_sub 1
  have hH := (hc0.prodMk hc1).prodMk hc2
  have hcomp := (HasFDerivAt.prodMap (f := polarBand (sideCentre g 1 : ℂ) (tubeRadius g))
    (f₂ := (id : ℝ → ℝ)) (a, 1 - 2 * p 2) hPol (hasFDerivAt_id _)).comp p hH
  have hfun : tubeSheet g φ = Prod.map (polarBand (sideCentre g 1 : ℂ) (tubeRadius g)) id ∘
      fun q : EuclideanSpace ℝ (Fin 3) => ((φ (5 * (g : ℝ) / 2 * q 0), q 1), 1 - 2 * q 2) := rfl
  rw [hfun, hcomp.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : (fderiv ℝ (polarBand (sideCentre g 1 : ℂ) (tubeRadius g)) a
      (deriv φ x * (5 * (g : ℝ) / 2 * v 0), v 1), -(2 * v 2)) = ((0 : ℂ), (0 : ℝ)) := hv
  have hv1' := (injective_iff_map_eq_zero _).1 hPinj _ (congrArg Prod.fst hv')
  have hv2 : -(2 * v 2) = 0 := congrArg Prod.snd hv'
  have e0 : deriv φ x * (5 * (g : ℝ) / 2 * v 0) = 0 := congrArg Prod.fst hv1'
  have e1 : v 1 = 0 := congrArg Prod.snd hv1'
  have e2 : v 2 = 0 := by linarith
  have e0' : v 0 = 0 := by
    rcases mul_eq_zero.1 e0 with h | h
    · exact absurd h (hφpos x).ne'
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' (by positivity)
      · exact h'
  ext i
  fin_cases i
  · exact e0'
  · exact e1
  · exact e2

/-- The tube chart is an immersion on the tube, for a smooth lengthwise parameter with positive
derivative. -/
theorem injective_fderiv_tubeChart (hg : 2 ≤ g) {φ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφpos : ∀ x, 0 < deriv φ x) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) :
    Injective (fderiv ℝ (tubeChart g φ) p) := by
  have hg0 : 0 < g := by omega
  have hδ := isColFactor_bridgeFactor hg0
  -- the map from sheet coordinates and its left inverse
  set Lm : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 q)) with hLm
  set Mm : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun y =>
    colScaleSymm (bridgeFactor g) 1 (boxBendSymm g (1 / 2) 1 (sheetCoord g y)) with hMm
  set W : Set (ℂ × ℝ) := {q | colScale (bridgeFactor g) 1 q ∈ sheetDomain g} with hW
  set D : Set (EuclideanSpace ℝ (Fin 3)) := {y | 0 < profile g (y 0) (y 1)} with hD
  have hcs : ContDiff ℝ ∞ (colScale (bridgeFactor g) 1) :=
    hδ.contDiff_colScale.comp (contDiff_const.prodMk contDiff_id)
  have hcs' : ContDiff ℝ ∞ (colScaleSymm (bridgeFactor g) 1) :=
    hδ.contDiff_colScaleSymm.comp (contDiff_const.prodMk contDiff_id)
  have hbb : ContDiff ℝ ∞ (boxBend g (1 / 2) 1) :=
    (contDiff_boxBend hg (1 / 2)).comp (contDiff_const.prodMk contDiff_id)
  have hbb' : ContDiff ℝ ∞ (boxBendSymm g (1 / 2) 1) :=
    (contDiff_boxBendSymm hg (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  have hWo : IsOpen W := (sheetDomain g).isOpen.preimage hcs.continuous
  have hDo : IsOpen D := isOpen_setOf_profile_pos g
  have hmaps : MapsTo Lm W D := fun q hq => by
    have h := mem_sheetDomain.1 hq
    show 0 < profile g _ _
    simpa [hLm, sheetChart, sheet] using h
  have hLs : ContDiffOn ℝ ∞ Lm W :=
    (contDiffOn_sheetChart g).comp (hbb.comp hcs).contDiffOn fun q hq => hq
  have hMs : ContDiffOn ℝ ∞ Mm D :=
    hcs'.comp_contDiffOn (hbb'.comp_contDiffOn (contDiffOn_sheetCoord g))
  have hright : RightInvOn Lm Mm W := fun q hq => by
    show colScaleSymm (bridgeFactor g) 1 (boxBendSymm g (1 / 2) 1
      (sheetCoord g (sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 q))))) = q
    rw [sheetCoord_sheetChart (p := boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 q)) hq,
      boxBendSymm_boxBend hg (by norm_num), hδ.colScaleSymm_colScale]
  have hpW : tubeSheet g φ p ∈ W := colScale_tubeSheet_mem_sheetDomain hg φ hp
  have hLd : DifferentiableAt ℝ Lm (tubeSheet g φ p) :=
    (hLs.contDiffAt (hWo.mem_nhds hpW)).differentiableAt (by simp)
  have hGd : DifferentiableAt ℝ (tubeSheet g φ) p :=
    ((contDiff_tubeSheet g hφs).differentiable (by simp)).differentiableAt
  have hfun : tubeChart g φ = Lm ∘ tubeSheet g φ := rfl
  rw [hfun, fderiv_comp p hLd hGd]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hne
  have h1 : fderiv ℝ (tubeSheet g φ) p v ≠ 0 := fun h0 =>
    hne ((injective_iff_map_eq_zero _).1 (injective_fderiv_tubeSheet hg0 hφs hφpos hp) v h0)
  exact Skein.Fibred.fderiv_apply_ne_zero_of_rightInvOn hDo hWo hmaps hright hMs hLs hpW h1 hv

/-- The Jacobian determinant of the tube chart does not vanish on the tube. -/
theorem det_fderiv_tubeChart_ne_zero (hg : 2 ≤ g) {φ : ℝ → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφpos : ∀ x, 0 < deriv φ x) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ (tubeChart g φ) p (EuclideanSpace.single j (1 : ℝ))) ≠ 0 := by
  rw [basisFun_det_apply_single]
  intro h0
  have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h0
  have h2 : LinearMap.ker (fderiv ℝ (tubeChart g φ) p :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (injective_fderiv_tubeChart hg hφs hφpos hp)
  rw [h2] at h1
  exact lt_irrefl _ h1

/-! ### The tube chart and the chart of the box -/

/-- **The tube chart meets the image of the box only as the chart of the box.**  If the tube
chart at a point `p` of the tube takes the value of the model chart of the bridge arm at a point
`q` over the straight box, `|q 0| ≤ 1 / (10 g)` and `|q 1| ≤ 1 / (5 g)`, then `p` is `q` up to a
multiple of the period in the height. -/
theorem eq_add_single_of_tubeChart_eq_bridgeModelChart (hg : 2 ≤ g) {φ : ℝ → ℝ}
    (hφm : StrictMono φ) (hφper : ∀ x, φ (x + 1) = φ x + 1)
    (hφ : ∀ x ∈ Icc (-(1 / 4) : ℝ) (1 / 4), φ x = bridgeParam x)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) (hq0 : |q 0| ≤ 1 / (10 * g))
    (hq1 : |q 1| ≤ 1 / (5 * g)) (h : tubeChart g φ p = bridgeModelChart g q) :
    ∃ k : ℤ, p = q + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hρ := holeRadius_pos hg0
  have e5 : 1 / (5 * (g : ℝ)) = 3 / 5 * holeRadius g := by unfold holeRadius; field_simp
  have e10 : 1 / (10 * (g : ℝ)) = 3 / 10 * holeRadius g := by unfold holeRadius; field_simp
  have e1 : 1 / (g : ℝ) = 3 * holeRadius g := by unfold holeRadius; field_simp
  -- the value of the model chart in sheet coordinates
  have hq : bridgeModelChart g q = sheetChart g (boxBend g (1 / 2) 1
      ((⟨neckCentre g + q 1, q 0⟩ : ℂ), 1 - 2 * q 2)) := by
    rw [sheetChart_boxBend_eq_bridgeModelChart hg (by norm_num) (by
      show |neckCentre g + q 1 - neckCentre g| ≤ 1 / (5 * (g : ℝ))
      rwa [add_sub_cancel_left]) (by exact hq0)]
    congr 1
    ext i
    fin_cases i
    · rfl
    · show q 1 = neckCentre g + q 1 - neckCentre g
      ring
    · show q 2 = -(1 / 2 * (1 - 2 * q 2 - 1))
      ring
  have hzq : boxBend g (1 / 2) 1 ((⟨neckCentre g + q 1, q 0⟩ : ℂ), 1 - 2 * q 2) ∈
      sheetDomain g := by
    show 0 < profile g (neckCentre g + q 1) (q 0)
    refine profile_pos_of_abs_sub_neckCentre_lt hg ?_ ?_
    · rw [add_sub_cancel_left]
      rw [e5] at hq1
      linarith
    · rw [e10] at hq0
      linarith
  have h1 := injective_boxBend hg (by norm_num) 1 (injOn_sheetChart g
    (x₁ := boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1 (tubeSheet g φ p)))
    (colScale_tubeSheet_mem_sheetDomain hg φ hp) hzq (h.trans hq))
  -- the height is in the box up to the period
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le_of_colScale_tubeSheet hg hφm hφper hφ hp (by
    rw [h1]
    show neckCentre g - 1 / (g : ℝ) < neckCentre g + q 1
    have := (abs_le.1 hq1).1
    rw [e5] at this
    rw [e1]
    linarith) (by
    rw [h1]
    exact hq0)
  -- the point of the box
  set p' : EuclideanSpace ℝ (Fin 3) :=
    p + EuclideanSpace.single 0 (((-k : ℤ) : ℝ) * (2 / (5 * (g : ℝ)))) with hp'
  have hp'0 : p' 0 = p 0 - k * (2 / (5 * (g : ℝ))) := by
    simp [hp']
    ring
  have hp'1 : p' 1 = p 1 := by simp [hp']
  have hp'2 : p' 2 = p 2 := by simp [hp']
  have hp't : p' ∈ bridgeTube g := by
    obtain ⟨ha, hb⟩ := hp
    exact ⟨by rw [hp'1]; exact ha, by rw [hp'1]; exact hb⟩
  have h2 := colScale_tubeSheet_of_abs_le hg hφ hp't (by rw [hp'0]; exact hk)
  rw [hp', tubeSheet_add_single hg0 hφper p (-k), ← hp', h1, hp'0, hp'1, hp'2] at h2
  have h3 := congrArg (fun z : ℂ × ℝ => z.1.re) h2
  have h4 := congrArg (fun z : ℂ × ℝ => z.1.im) h2
  have h5 := congrArg (fun z : ℂ × ℝ => z.2) h2
  simp only at h3 h4 h5
  refine ⟨k, ?_⟩
  ext i
  fin_cases i
  · simp
    linarith
  · simp
    linarith
  · simp
    linarith

/-! ### The lines of the tube -/

/-- **The lines of the tube are middle curves of ring bands.**  Let `φ` be a continuous
lengthwise parameter of period `1`.  If the middle radius of the ring band about the centre of
the hole `0` between the curves `R₁`, `R₂` is the radius of the tube at `X`, the tube chart
carries the line `p 1 = X`, `p 2 = W` of the model onto the middle curve of the ring band, at the
level `1 - 2 W`, with the columns rescaled and the central box bent. -/
theorem image_tubeChart_line (hg : 0 < g) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφper : ∀ x, φ (x + 1) = φ x + 1) {X W : ℝ} {R₁ R₂ : ℝ → ℝ}
    (hR : ∀ s, ringRadius R₁ R₂ (s, 0) = tubeRadius g (s, X)) :
    tubeChart g φ '' {p | p 1 = X ∧ p 2 = W} = range fun σ : ℝ =>
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (sideCentre g 1 : ℂ) R₁ R₂ (σ, 0), 1 - 2 * W))) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have key : ∀ σ : ℝ, ringBand (sideCentre g 1 : ℂ) R₁ R₂ (σ, 0) =
      polarBand (sideCentre g 1 : ℂ) (tubeRadius g) (σ, X) := fun σ => by
    rw [ringBand_apply, hR]
    rfl
  ext y
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
    refine ⟨φ (5 * g / 2 * p 0), ?_⟩
    show sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
      (ringBand (sideCentre g 1 : ℂ) R₁ R₂ (φ (5 * g / 2 * p 0), 0), 1 - 2 * W))) = _
    rw [key, ← h1, ← h2]
    rfl
  · rintro ⟨σ, rfl⟩
    obtain ⟨x, hx⟩ := SmoothReparam.surjective_of_add_one hφc hφper σ
    refine ⟨!₂[2 / (5 * (g : ℝ)) * x, X, W], ⟨rfl, rfl⟩, ?_⟩
    have e : 5 * (g : ℝ) / 2 * (2 / (5 * (g : ℝ)) * x) = x := by
      field_simp
    show sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
      (polarBand (sideCentre g 1 : ℂ) (tubeRadius g)
        (φ (5 * (g : ℝ) / 2 * (2 / (5 * (g : ℝ)) * x)), X), 1 - 2 * W))) =
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (sideCentre g 1 : ℂ) R₁ R₂ (σ, 0), 1 - 2 * W)))
    rw [e, hx, key]

/-- The line `p 1 = -3 / (20 g)`, `p 2 = 0` of the tube goes onto the middle curve of the ring
band of the strand `out`, at the level of the strand, whatever the half-width `η`. -/
theorem image_tubeChart_line_zero (hg : 0 < g) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφper : ∀ x, φ (x + 1) = φ x + 1) (η : ℝ) :
    tubeChart g φ '' {p | p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0} = range fun σ : ℝ =>
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 0) (bulge (tripleSide 0) (tripleInner g 0) (tripleNear g η 0))
          (bulge (tripleSide 0) (tripleOuter g 0) (tripleFar g η 0)) (σ, 0),
          tripleLevel g 0))) := by
  have e : -(3 / (20 * (g : ℝ))) = -(9 / 20 * holeRadius g) := by unfold holeRadius; ring
  have h := image_tubeChart_line hg hφc hφper (X := -(3 / (20 * (g : ℝ)))) (W := 0)
    (R₁ := bulge 1 (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - η))
    (R₂ := bulge 1 (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + η)) fun s => by
      rw [ringRadius_of_abs_le _ _ s (by norm_num), tubeRadius_apply, e]
      unfold bulge
      ring
  rw [h]
  have e1 : (1 : ℝ) - 2 * 0 = tripleLevel g 0 := by
    show (1 : ℝ) - 2 * 0 = 1
    ring
  rw [e1]
  rfl

/-- The line `p 1 = 0`, `p 2 = 1 / (5 g)` of the tube goes onto the middle curve of the ring
band of the strand `inn`, at the lowered level of the strand, whatever the half-width `η`. -/
theorem image_tubeChart_line_one (hg : 0 < g) {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφper : ∀ x, φ (x + 1) = φ x + 1) (η : ℝ) :
    tubeChart g φ '' {p | p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))} = range fun σ : ℝ =>
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 1) (bulge (tripleSide 1) (tripleInner g 1) (tripleNear g η 1))
          (bulge (tripleSide 1) (tripleOuter g 1) (tripleFar g η 1)) (σ, 0),
          tripleLevel g 1))) := by
  have h := image_tubeChart_line hg hφc hφper (X := 0) (W := 1 / (5 * (g : ℝ)))
    (R₁ := bulge 1 (8 / 5 * holeRadius g) (3 * holeRadius g - η))
    (R₂ := bulge 1 (9 / 5 * holeRadius g) (3 * holeRadius g + η)) fun s => by
      rw [ringRadius_of_abs_le _ _ s (by norm_num), tubeRadius_apply]
      unfold bulge
      ring
  rw [h]
  have e1 : (1 : ℝ) - 2 * (1 / (5 * (g : ℝ))) = tripleLevel g 1 := by
    show (1 : ℝ) - 2 * (1 / (5 * (g : ℝ))) = 1 - 6 / 5 * holeRadius g
    unfold holeRadius
    ring
  rw [e1]
  rfl

/-! ### The tube chart -/

/-- **The tube chart round the hole `0`.**  For `g ≥ 2` there is a smooth map `T` on the tube
`-1/(6g) < p 1 < 1/(30g)` of the model, of period `2 / (5g)` in the height `p 0`, which is the
model chart of the bridge arm at the heights `|p 0| ≤ 1/(10g)`, carries the depths
`0 ≤ p 2 ≤ 1/(5g)` into the closed handlebody, has invertible derivative, is injective up to the
period, meets the image of the straight box under the model chart only as that chart, stays on
the side of the hole `0` of the column `x₀ + 1/(30g)`, and carries the lines `p 1 = -3/(20g)`,
`p 2 = 0` and `p 1 = 0`, `p 2 = 1/(5g)` onto the middle curves of the ring bands of the strands
`out` and `inn` of the three strands across the bridge, for every half-width `η`. -/
theorem exists_bridgeTubeChart (hg : 2 ≤ g) :
    ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ∞ T (bridgeTube g) ∧
      (∀ p, T (p + EuclideanSpace.single 0 (2 / (5 * (g : ℝ)))) = T p) ∧
      (∀ p ∈ bridgeTube g, |p 0| ≤ 1 / (10 * g) → T p = bridgeModelChart g p) ∧
      (∀ p ∈ bridgeTube g, 0 ≤ p 2 → p 2 ≤ 1 / (5 * g) → defect g (T p) ≤ 0) ∧
      (∀ p ∈ bridgeTube g, ∃ e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
        (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ T p) ∧
      (∀ p ∈ bridgeTube g, ∀ q ∈ bridgeTube g, T p = T q →
        ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ))))) ∧
      (∀ p ∈ bridgeTube g, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 1 / (10 * g) →
        |q 1| ≤ 1 / (5 * g) → T p = bridgeModelChart g q →
        ∃ k : ℤ, p = q + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ))))) ∧
      (∀ p ∈ bridgeTube g, T p 0 < neckCentre g + 1 / (30 * g)) ∧
      (∀ η : ℝ, T '' {p | p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0} =
        range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
          (ringBand (tripleCentre g 0) (bulge (tripleSide 0) (tripleInner g 0) (tripleNear g η 0))
            (bulge (tripleSide 0) (tripleOuter g 0) (tripleFar g η 0)) (σ, 0),
            tripleLevel g 0)))) ∧
      ∀ η : ℝ, T '' {p | p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))} =
        range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
          (ringBand (tripleCentre g 1) (bulge (tripleSide 1) (tripleInner g 1) (tripleNear g η 1))
            (bulge (tripleSide 1) (tripleOuter g 1) (tripleFar g η 1)) (σ, 0),
            tripleLevel g 1))) := by
  have hg0 : 0 < g := by omega
  have hδ := isColFactor_bridgeFactor hg0
  obtain ⟨φ, hφs, hφpos, hφper, hφwin, -⟩ := SmoothReparam.exists_periodic_eq_on_Icc
    (a := -(1 / 4)) (b := 1 / 4) (c := -(1 / 2)) (d := 1 / 2) contDiff_bridgeParam
    (fun x _ => deriv_bridgeParam_pos x) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [(abs_lt.1 (abs_bridgeParam_lt (-(1 / 4)))).1])
    (by linarith [(abs_lt.1 (abs_bridgeParam_lt (1 / 4))).2])
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφpos
  have hcs : ContDiff ℝ ∞ (colScale (bridgeFactor g) 1) :=
    hδ.contDiff_colScale.comp (contDiff_const.prodMk contDiff_id)
  have hbb : ContDiff ℝ ∞ (boxBend g (1 / 2) 1) :=
    (contDiff_boxBend hg (1 / 2)).comp (contDiff_const.prodMk contDiff_id)
  refine ⟨tubeChart g φ, ?_, fun p => ?_, fun p hp h0 => tubeChart_of_abs_le hg hφwin hp h0,
    fun p hp h0 h1 => defect_tubeChart_nonpos hg φ hp h0 h1, fun p hp => ?_,
    fun p hp q hq h => eq_add_single_of_tubeChart_eq hg hφm hφper hp hq h,
    fun p hp q hq0 hq1 h =>
      eq_add_single_of_tubeChart_eq_bridgeModelChart hg hφm hφper hφwin hp hq0 hq1 h,
    fun p hp => tubeChart_apply_zero_lt hg0 φ hp,
    fun η => image_tubeChart_line_zero hg0 hφs.continuous hφper η,
    fun η => image_tubeChart_line_one hg0 hφs.continuous hφper η⟩
  · exact (contDiffOn_sheetChart g).comp
      ((hbb.comp hcs).comp (contDiff_tubeSheet g hφs)).contDiffOn
      fun p hp => colScale_tubeSheet_mem_sheetDomain hg φ hp
  · have h := tubeSheet_add_single hg0 hφper p 1
    rw [Int.cast_one, one_mul] at h
    unfold tubeChart
    rw [h]
  · have hdet : (fderiv ℝ (tubeChart g φ) p).det ≠ 0 := by
      have h := det_fderiv_tubeChart_ne_zero hg hφs hφpos hp
      rwa [basisFun_det_apply_single] at h
    exact ⟨(fderiv ℝ (tubeChart g φ) p).toContinuousLinearEquivOfDetNeZero hdet,
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet⟩

end Surface.StandardModel
