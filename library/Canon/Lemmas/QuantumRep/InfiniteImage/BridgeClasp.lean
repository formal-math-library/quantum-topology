/-
The clasp round the bridge of the standard surface: the outer link dual to the bridge twist.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli
import Canon.Lemmas.QuantumRep.InfiniteImage.SheetBrackets
import Canon.Lemmas.QuantumRep.InfiniteImage.Twists

/-!
# The clasp round the bridge

In the plus chart the part of the standard surface of genus `g` over the bridge between the
holes `0` and `1` is a band of the round sphere of radius `2`, and the neighbourhood
`Surface.StandardModel.handleSet g ε` of the handlebody is the ball of squared radius `4 + ε`.
The *bridge clasp* is the preimage under the chart of the round annulus
`2 + ε / 4 ≤ radius ≤ 2 + ε / 2` of the plane `Y = 0`: an annulus in the plane `y = 0` which runs
once round the bridge, outside the neighbourhood.

## Main definitions and results

* `Surface.StandardModel.bridgeClasp g ε`: the band.
* `Surface.StandardModel.isSheetClasp_bridgeClasp`: it is a clasp of the standard surface over
  the segment `[x₀ - 2 ρ - 3 ε / 8, x₀ + 2 ρ + 3 ε / 8]` of the `x`-axis, where `x₀` is the middle
  of the bridge and `ρ` the radius of the holes.
* `Surface.StandardModel.disjoint_handleSet_bridgeClasp`: it lies outside the neighbourhood of
  the handlebody.
-/

open scoped Manifold ContDiff

open Set Real Skein Skein.KauffmanSphere Skein.PlanarAnnuli Skein.CircleBand
  QuantumRep.InfiniteImage

noncomputable section

namespace Surface.StandardModel

variable {g : ℕ} {ε : ℝ}

/-! ### The plus chart in the plane `y = 0` over the bridge -/

/-- The point `0` lies in the interval of the axis coordinate of the bridge arm. -/
theorem zero_mem_bridgeArm (hg : 2 ≤ g) :
    (0 : ℝ) ∈ Ioo (bridgeArm g hg).lo (bridgeArm g hg).hi := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  show (0 : ℝ) ∈ Ioo (-(1 / (6 * (g : ℝ)))) (1 / (6 * (g : ℝ)))
  rw [e]
  constructor <;> linarith

/-- A point of the plane `y = 0` over the bridge lies in the bridge slab. -/
theorem mem_bridgeSlab_of_abs_lt (hg : 2 ≤ g) {x : ℝ} (hx : |x - neckCentre g| < 1 / g)
    (z : ℝ) : (!₂[x, 0, z] : EuclideanSpace ℝ (Fin 3)) ∈ bridgeSlab g := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  refine ⟨?_, hx⟩
  show |(0 : ℝ)| < 1 / (6 * (g : ℝ))
  rw [abs_zero, e]
  linarith

/-- **The plus chart in the plane `y = 0` over the bridge**: the point `(x, 0, z)` goes to
`(X, 0, z / √W)`, where `X` is the fibre coordinate of `x - x₀` and `W` the weight of the bridge
arm at `(0, x - x₀)`. -/
theorem plusChart_slice (hg : 2 ≤ g) {x : ℝ} (hx : |x - neckCentre g| < 1 / g) (z : ℝ) :
    plusChart g !₂[x, 0, z] = !₂[(bridgeArm g hg).fibre 0 (x - neckCentre g), 0,
      z / √((bridgeArm g hg).weight 0 (x - neckCentre g))] := by
  rw [plusChart_of_mem_bridgeSlab hg (mem_bridgeSlab_of_abs_lt hg hx z)]
  ext l
  fin_cases l <;> rfl

/-- The gap of the bridge arm in the plane `y = 0`. -/
theorem bridgeArm_gap_zero (hg : 2 ≤ g) : (bridgeArm g hg).gap 0 = 2 - 2 * holeRadius g := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have h3 : (0 : ℝ) ≤ 1 / (3 * (g : ℝ)) := by
    have e : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    rw [e]
    linarith
  have e1 : bridgeRoot g 0 = 1 / (3 * (g : ℝ)) := by
    rw [bridgeRoot, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq h3]
  have e2 : √((4 : ℝ) - 0 ^ 2) = 2 := by
    rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  show √((4 : ℝ) - 0 ^ 2) - (1 / (g : ℝ) - bridgeRoot g 0) = 2 - 2 * holeRadius g
  rw [e1, e2, holeRadius]
  ring

/-- The fibre coordinate of the bridge arm in the plane `y = 0`, to the right of the step. -/
theorem bridgeArm_fibre_zero_of_ge (hg : 2 ≤ g) {v : ℝ} (hv : 1 / (2 * (g : ℝ)) ≤ v) :
    (bridgeArm g hg).fibre 0 v = v + (2 - 2 * holeRadius g) := by
  rw [Arm.fibre, bridgeArm_gap_zero, (bridgeArm g hg).step_of_ge v hv, mul_one]

/-- The fibre coordinate of the bridge arm in the plane `y = 0`, to the left of the step. -/
theorem bridgeArm_fibre_zero_of_le (hg : 2 ≤ g) {v : ℝ} (hv : v ≤ -(1 / (2 * (g : ℝ)))) :
    (bridgeArm g hg).fibre 0 v = v - (2 - 2 * holeRadius g) := by
  rw [Arm.fibre, bridgeArm_gap_zero, (bridgeArm g hg).step_of_le v hv]
  ring

/-- A point `(X, 0, w)` with `|X| < 2 + ρ` lies in the image of the bridge slab under the plus
chart. -/
theorem mem_bridgeImage_of_abs_lt (hg : 2 ≤ g) {X : ℝ} (hX : |X| < 2 + holeRadius g) (w : ℝ) :
    (!₂[X, 0, w] : EuclideanSpace ℝ (Fin 3)) ∈ bridgeImage g := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e : (1 : ℝ) / (6 * g) = (1 : ℝ) / g / 6 := by ring
  have h3 : (0 : ℝ) ≤ 1 / (3 * (g : ℝ)) := by
    have e : (1 : ℝ) / (3 * g) = (1 : ℝ) / g / 3 := by ring
    rw [e]
    linarith
  refine ⟨?_, ?_⟩
  · show |(0 : ℝ)| < 1 / (6 * (g : ℝ))
    rw [abs_zero, e]
    linarith
  · show |X| < √(4 - (0 : ℝ) ^ 2) + √((1 / (3 * (g : ℝ))) ^ 2 - (0 : ℝ) ^ 2)
    rw [show (4 : ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      zero_pow two_ne_zero, sub_zero, Real.sqrt_sq h3]
    exact hX

/-! ### The inverse of the chart in the plane `Y = 0` -/

/-- The first coordinate of the point of the plane `y = 0` with the chart coordinate `X`. -/
def bridgeAbscissa (g : ℕ) (X : ℝ) : ℝ :=
  plusChartSymm g !₂[X, 0, 0] 0

/-- The factor by which the inverse of the chart stretches the heights over the point with the
chart coordinate `X`. -/
def bridgeStretch (g : ℕ) (hg : 2 ≤ g) (X : ℝ) : ℝ :=
  √((bridgeArm g hg).weight 0 (bridgeAbscissa g X - neckCentre g))

/-- The point with the chart coordinate `X`, `|X| < 2 + ρ`, lies over the bridge, and its fibre
coordinate is `X`. -/
theorem bridgeAbscissa_spec (hg : 2 ≤ g) {X : ℝ} (hX : |X| < 2 + holeRadius g) :
    |bridgeAbscissa g X - neckCentre g| < 1 / g ∧
      (bridgeArm g hg).fibre 0 (bridgeAbscissa g X - neckCentre g) = X := by
  have hI := mem_bridgeImage_of_abs_lt hg hX 0
  have hslab := plusChartSymm_mem_bridgeSlab hg hI
  have hinv := plusChart_plusChartSymm hg (Or.inr hI)
  have h1 : plusChartSymm g !₂[X, 0, 0] 1 = 0 := by
    rw [← plusChart_apply_one_of_mem_bridgeSlab hg hslab, hinv]
    rfl
  have h0 := plusChart_apply_zero_of_mem_bridgeSlab hg hslab
  rw [hinv, h1] at h0
  exact ⟨hslab.2, h0.symm⟩

/-- The weight under the stretch factor is positive. -/
theorem bridgeStretch_pos (hg : 2 ≤ g) {X : ℝ} (hX : |X| < 2 + holeRadius g) :
    0 < bridgeStretch g hg X :=
  Real.sqrt_pos.2 (Arm.weight_pos (zero_mem_bridgeArm hg)
    (abs_lt.1 (bridgeAbscissa_spec hg hX).1))

/-- **The inverse of the plus chart in the plane `Y = 0`**: the point `(X, 0, w)` comes from
`(ξ X, 0, μ X * w)`. -/
theorem plusChartSymm_slice (hg : 2 ≤ g) {X : ℝ} (hX : |X| < 2 + holeRadius g) (w : ℝ) :
    plusChartSymm g !₂[X, 0, w] =
      !₂[bridgeAbscissa g X, 0, bridgeStretch g hg X * w] := by
  obtain ⟨h1, h2⟩ := bridgeAbscissa_spec hg hX
  have hpos := bridgeStretch_pos hg hX
  have hq := mem_bridgeSlab_of_abs_lt hg h1 (bridgeStretch g hg X * w)
  rw [← plusChartSymm_plusChart hg (Or.inr hq), plusChart_slice hg h1, h2]
  congr 2
  ext l
  fin_cases l
  · rfl
  · rfl
  · show w = bridgeStretch g hg X * w / √((bridgeArm g hg).weight 0
      (bridgeAbscissa g X - neckCentre g))
    rw [mul_div_assoc, mul_comm, div_mul_eq_mul_div]
    exact (mul_div_cancel_right₀ w hpos.ne').symm

/-- The abscissa is a smooth function of the chart coordinate. -/
theorem contDiffOn_bridgeAbscissa (hg : 2 ≤ g) :
    ContDiffOn ℝ ∞ (bridgeAbscissa g) (Ioo (-(2 + holeRadius g)) (2 + holeRadius g)) := by
  have hlin : ContDiff ℝ ∞ fun X : ℝ => (!₂[X, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
  have h := (contDiffOn_plusChartSymm hg).comp hlin.contDiffOn
    (fun X hX => Or.inr (mem_bridgeImage_of_abs_lt hg (abs_lt.2 hX) 0) :
      MapsTo (fun X : ℝ => (!₂[X, 0, 0] : EuclideanSpace ℝ (Fin 3)))
        (Ioo (-(2 + holeRadius g)) (2 + holeRadius g)) (neckImage g ∪ bridgeImage g))
  exact contDiffOn_euclidean.1 h 0

/-- The stretch factor is a smooth function of the chart coordinate. -/
theorem contDiffOn_bridgeStretch (hg : 2 ≤ g) :
    ContDiffOn ℝ ∞ (bridgeStretch g hg) (Ioo (-(2 + holeRadius g)) (2 + holeRadius g)) := by
  have hpair : ContDiffOn ℝ ∞ (fun X : ℝ => ((0 : ℝ), bridgeAbscissa g X - neckCentre g))
      (Ioo (-(2 + holeRadius g)) (2 + holeRadius g)) :=
    contDiffOn_const.prodMk ((contDiffOn_bridgeAbscissa hg).sub contDiffOn_const)
  have hw : ContDiffOn ℝ ∞
      (fun X : ℝ => (bridgeArm g hg).weight 0 (bridgeAbscissa g X - neckCentre g))
      (Ioo (-(2 + holeRadius g)) (2 + holeRadius g)) := by
    intro X hX
    have hmem : ((0 : ℝ), bridgeAbscissa g X - neckCentre g) ∈
        Ioo (bridgeArm g hg).lo (bridgeArm g hg).hi ×ˢ
          Ioo (-(bridgeArm g hg).vmax) (bridgeArm g hg).vmax :=
      ⟨zero_mem_bridgeArm hg, abs_lt.1 (bridgeAbscissa_spec hg (abs_lt.2 hX)).1⟩
    exact (Arm.contDiffAt_weight hmem).comp_contDiffWithinAt X (hpair X hX)
  exact hw.sqrt fun X hX => (Arm.weight_pos (zero_mem_bridgeArm hg)
    (abs_lt.1 (bridgeAbscissa_spec hg (abs_lt.2 hX)).1)).ne'

/-- The abscissa increases with the chart coordinate. -/
theorem deriv_bridgeAbscissa_pos (hg : 2 ≤ g) {X : ℝ} (hX : |X| < 2 + holeRadius g) :
    0 < deriv (bridgeAbscissa g) X := by
  have hopen : Ioo (-(2 + holeRadius g)) (2 + holeRadius g) ∈ nhds X :=
    isOpen_Ioo.mem_nhds (abs_lt.1 hX)
  have hd : HasDerivAt (bridgeAbscissa g) (deriv (bridgeAbscissa g) X) X :=
    (((contDiffOn_bridgeAbscissa hg).differentiableOn (by simp)).differentiableAt
      hopen).hasDerivAt
  obtain ⟨hF, hF1⟩ := Arm.hasDerivAt_fibre (zero_mem_bridgeArm hg)
    (bridgeAbscissa g X - neckCentre g)
  have hcomp := hF.comp X (hd.sub_const (neckCentre g))
  have hid : HasDerivAt (fun X : ℝ => X) 1 X := hasDerivAt_id X
  have heq : (fun X : ℝ => X) =ᶠ[nhds X]
      ((bridgeArm g hg).fibre 0 ∘ fun X => bridgeAbscissa g X - neckCentre g) := by
    filter_upwards [hopen] with Y hY
    exact (bridgeAbscissa_spec hg (abs_lt.2 hY)).2.symm
  have h1 := (hcomp.congr_of_eventuallyEq heq).unique hid
  by_contra hcon
  push Not at hcon
  nlinarith

/-- The abscissa of the chart coordinate `v + 2 - 2 ρ`, for `v` to the right of the step. -/
theorem bridgeAbscissa_of_ge (hg : 2 ≤ g) {v : ℝ} (hv : 1 / (2 * (g : ℝ)) ≤ v)
    (hv' : v < 1 / g) : bridgeAbscissa g (v + (2 - 2 * holeRadius g)) = neckCentre g + v := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e3 : holeRadius g = (1 : ℝ) / g / 3 := by
    rw [holeRadius]
    ring
  have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
  rw [e2] at hv
  have hX : |v + (2 - 2 * holeRadius g)| < 2 + holeRadius g := by
    rw [abs_lt, e3]
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := bridgeAbscissa_spec hg hX
  have h4 : (bridgeArm g hg).fibre 0 v = v + (2 - 2 * holeRadius g) :=
    bridgeArm_fibre_zero_of_ge hg (by rw [e2]; exact hv)
  have h3 := (Arm.strictMono_fibre (zero_mem_bridgeArm hg)).injective (h2.trans h4.symm)
  linarith

/-- The abscissa of the chart coordinate `-v - 2 + 2 ρ`, for `-v` to the left of the step. -/
theorem bridgeAbscissa_of_le (hg : 2 ≤ g) {v : ℝ} (hv : 1 / (2 * (g : ℝ)) ≤ v)
    (hv' : v < 1 / g) :
    bridgeAbscissa g (-(v + (2 - 2 * holeRadius g))) = neckCentre g - v := by
  obtain ⟨h0, -⟩ := one_div_nat_mem hg
  have e3 : holeRadius g = (1 : ℝ) / g / 3 := by
    rw [holeRadius]
    ring
  have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
  rw [e2] at hv
  have hX : |-(v + (2 - 2 * holeRadius g))| < 2 + holeRadius g := by
    rw [abs_lt, e3]
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := bridgeAbscissa_spec hg hX
  have h4 : (bridgeArm g hg).fibre 0 (-v) = -(v + (2 - 2 * holeRadius g)) := by
    rw [bridgeArm_fibre_zero_of_le hg (by rw [e2]; linarith)]
    ring
  have h3 := (Arm.strictMono_fibre (zero_mem_bridgeArm hg)).injective (h2.trans h4.symm)
  linarith

/-- In the plane `y = 0` over the bridge, the profile is the square of the stretch factor times
`4 - X²`. -/
theorem profile_bridgeAbscissa (hg : 2 ≤ g) {X : ℝ} (hX : |X| < 2 + holeRadius g) :
    profile g (bridgeAbscissa g X) 0 = bridgeStretch g hg X ^ 2 * (4 - X ^ 2) := by
  obtain ⟨h1, h2⟩ := bridgeAbscissa_spec hg hX
  have hu := zero_mem_bridgeArm hg
  have hW := Arm.weight_pos hu (abs_lt.1 h1)
  have hmul := Arm.weight_mul hu (abs_lt.1 h1)
  rw [h2, bridgeArm_radius_sq hg hu] at hmul
  rw [bridgeStretch, Real.sq_sqrt hW.le]
  have hfn : (bridgeArm g hg).fn 0 (bridgeAbscissa g X - neckCentre g) =
      profile g (neckCentre g + (bridgeAbscissa g X - neckCentre g)) 0 := rfl
  rw [hfn, add_sub_cancel] at hmul
  rw [← hmul]
  norm_num

/-! ### The band -/

/-- The point `(re w, 0, im w)` of the plane `Y = 0` of three-space. -/
def planeSlice (w : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w.re, 0, w.im]

/-- The plane `Y = 0` is smoothly parametrised. -/
theorem contDiff_planeSlice : ContDiff ℝ ∞ planeSlice := by
  rw [contDiff_euclidean]
  intro l
  fin_cases l
  · exact Complex.reCLM.contDiff
  · exact contDiff_const
  · exact Complex.imCLM.contDiff

/-- The squared norm of a point of the plane `Y = 0`. -/
theorem norm_planeSlice_sq (w : ℂ) : ‖planeSlice w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [norm_sq_eq_three, Complex.sq_norm, Complex.normSq_apply]
  show w.re ^ 2 + (0 : ℝ) ^ 2 + w.im ^ 2 = _
  ring

/-- The open strip `|re w| < 2 + ρ` of the plane, whose points of the plane `Y = 0` lie in the
image of the plus chart. -/
def bridgeStrip (g : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨{w | |w.re| < 2 + holeRadius g},
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const⟩

/-- **The bridge clasp**: the band of the preimage under the plus chart of the round annulus
`2 + ε / 4 ≤ radius ≤ 2 + ε / 2` of the plane `Y = 0`. -/
def bridgeClasp (g : ℕ) (ε : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  plusChartSymm g
    (planeSlice (clampBand (PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2)) p))

/-- The points of the plane `Y = 0` over the strip are in the image of the chart and go back to
themselves. -/
theorem plusChart_plusChartSymm_planeSlice (hg : 2 ≤ g) {w : ℂ} (hw : w ∈ bridgeStrip g) :
    plusChart g (plusChartSymm g (planeSlice w)) = planeSlice w :=
  plusChart_plusChartSymm hg (Or.inr (mem_bridgeImage_of_abs_lt hg hw w.im))

/-- The inverse of the chart on the plane `Y = 0` over the strip, in coordinates. -/
theorem plusChartSymm_planeSlice (hg : 2 ≤ g) {w : ℂ} (hw : w ∈ bridgeStrip g) :
    plusChartSymm g (planeSlice w) =
      !₂[bridgeAbscissa g w.re, 0, bridgeStretch g hg w.re * w.im] :=
  plusChartSymm_slice hg hw w.im

/-- The inverse of the chart on the plane `Y = 0` over the strip is smooth. -/
theorem contMDiff_plusChartSymm_planeSlice (hg : 2 ≤ g) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w : bridgeStrip g => plusChartSymm g (planeSlice w) :=
  ((contDiffOn_plusChartSymm hg).comp contDiff_planeSlice.contDiffOn
    (fun w hw => Or.inr (mem_bridgeImage_of_abs_lt hg hw w.im) :
      MapsTo planeSlice (bridgeStrip g : Set ℂ) (neckImage g ∪ bridgeImage g))).contMDiffOn
    |>.comp_contMDiff contMDiff_subtype_val fun w => w.2

/-- The inverse of the chart on the plane `Y = 0` over the strip is injective. -/
theorem injective_plusChartSymm_planeSlice (hg : 2 ≤ g) :
    Function.Injective fun w : bridgeStrip g => plusChartSymm g (planeSlice w) := by
  intro w w' h
  have h' : planeSlice w = planeSlice w' := by
    rw [← plusChart_plusChartSymm_planeSlice hg w.2, ← plusChart_plusChartSymm_planeSlice hg w'.2]
    exact congrArg (plusChart g) h
  have h0 : (w : ℂ).re = (w' : ℂ).re := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h'
    exact this
  have h2 : (w : ℂ).im = (w' : ℂ).im := by
    have := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
    exact this
  exact Subtype.ext (Complex.ext h0 h2)

/-- The inverse of the chart on the plane `Y = 0` over the strip is an immersion. -/
theorem injective_mfderiv_plusChartSymm_planeSlice (hg : 2 ≤ g) (w : bridgeStrip g) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3)
      (fun w : bridgeStrip g => plusChartSymm g (planeSlice w)) w) := by
  have hslab : plusChartSymm g (planeSlice w) ∈ bridgeSlab g :=
    plusChartSymm_mem_bridgeSlab hg (mem_bridgeImage_of_abs_lt hg w.2 _)
  have hc := contDiffAt_plusChart_of_mem_bridgeSlab hg hslab
  have hP : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) =>
      Complex.equivRealProdCLM.symm (plusChart g q 0, plusChart g q 2))
      (plusChartSymm g (planeSlice w)) :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp _ hc).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _ hc))
  refine injective_mfderiv_of_comp_eq_subtype_val
    (P := fun q : EuclideanSpace ℝ (Fin 3) =>
      Complex.equivRealProdCLM.symm (plusChart g q 0, plusChart g q 2))
    ((contMDiff_plusChartSymm_planeSlice hg).mdifferentiableAt (by simp))
    (hP.contMDiffAt.mdifferentiableAt (by simp)) fun y => ?_
  rw [plusChart_plusChartSymm_planeSlice hg y.2]
  apply Complex.ext <;> simp [planeSlice]

/-- The values of the band of the round annulus lie in the strip. -/
theorem clampBand_mem_bridgeStrip (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) (p : ℝ × ℝ) :
    clampBand (PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2)) p ∈ bridgeStrip g := by
  refine Skein.clampBand_mem (T := (bridgeStrip g : Set ℂ)) (fun s t ht => ?_) p
  have h := (annulusBand_mem_wide (c := 0) (ρ₁ := 2 + ε / 4) (ρ₂ := 2 + ε / 2) (by linarith)
    (by linarith) s ht).2
  rw [sub_zero] at h
  show |(PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2) (s, t)).re| < 2 + holeRadius g
  have h2 := Complex.abs_re_le_norm (PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2) (s, t))
  rw [holeRadius]
  linarith

/-- The round annulus of the plane is a band family. -/
theorem isBandFamily_claspAnnulus (hε : 0 < ε) :
    IsBandFamily 𝓘(ℝ, ℂ) fun _ : Fin 1 =>
      clampBand (PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2)) :=
  (isBandFamily_annuli (c := fun _ : Fin 1 => 0) (ρ₁ := fun _ => 2 + ε / 4)
    (ρ₂ := fun _ => 2 + ε / 2) (fun _ => by linarith) (fun _ => by linarith)
    fun i j _ _ _ _ _ => Subsingleton.elim i j).clampBand

/-- **The bridge clasp is a band of `ℝ³`.** -/
theorem isBandFamily_bridgeClasp (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    IsBandFamily (𝓡 3) fun _ : Fin 1 => bridgeClasp g ε :=
  (isBandFamily_claspAnnulus hε).comp_opens (fun _ p => clampBand_mem_bridgeStrip hε hε' p)
    (contMDiff_plusChartSymm_planeSlice hg) (injective_plusChartSymm_planeSlice hg)
    (injective_mfderiv_plusChartSymm_planeSlice hg) fun _ => BoundarylessManifold.isInteriorPoint

/-- The points of the bridge clasp: the points `(X, 0, w)` of the plus chart with
`2 + ε / 4 ≤ √(X² + w²) ≤ 2 + ε / 2`. -/
theorem mem_bandSet_bridgeClasp (hε : 0 < ε) {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ bandSet (fun _ : Fin 1 => bridgeClasp g ε) ↔
      ∃ w : ℂ, 2 + ε / 4 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 + ε / 2 ∧ plusChartSymm g (planeSlice w) = q := by
  have h1 : bandSet (fun _ : Fin 1 => bridgeClasp g ε) =
      (fun w => plusChartSymm g (planeSlice w)) ''
        bandSet (fun _ : Fin 1 =>
          clampBand (PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2))) :=
    bandSet_comp (fun w => plusChartSymm g (planeSlice w)) _
  rw [h1, Skein.bandSet_clampBand, bandSet_annulusBand (c := fun _ : Fin 1 => 0)
    (ρ₁ := fun _ => 2 + ε / 4) (ρ₂ := fun _ => 2 + ε / 2) (fun _ => by linarith)
    (fun _ => by linarith)]
  constructor
  · rintro ⟨w, ⟨-, hw1, hw2⟩, rfl⟩
    rw [sub_zero] at hw1 hw2
    exact ⟨w, hw1, hw2, rfl⟩
  · rintro ⟨w, hw1, hw2, rfl⟩
    exact ⟨w, ⟨0, by rwa [sub_zero], by rwa [sub_zero]⟩, rfl⟩

/-- The points of the round annulus lie in the strip. -/
theorem mem_bridgeStrip_of_norm_le (hg : 2 ≤ g) (hε' : ε ≤ 1 / (3 * g)) {w : ℂ}
    (hw : ‖w‖ ≤ 2 + ε / 2) : w ∈ bridgeStrip g := by
  obtain ⟨h0, -, e3, -, -⟩ := twist_consts hg
  have h2 := Complex.abs_re_le_norm w
  show |w.re| < 2 + holeRadius g
  rw [holeRadius]
  rw [e3] at hε' ⊢
  linarith

/-- **The bridge clasp does not meet the standard surface.** -/
theorem disjoint_standard_bridgeClasp (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    Disjoint (Surface.standard g) (bandSet fun _ : Fin 1 => bridgeClasp g ε) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  obtain ⟨w, h1, h2, rfl⟩ := (mem_bandSet_bridgeClasp hε).1 hq'
  have hw := mem_bridgeStrip_of_norm_le hg hε' h2
  have hslab : plusChartSymm g (planeSlice w) ∈ bridgeSlab g :=
    plusChartSymm_mem_bridgeSlab hg (mem_bridgeImage_of_abs_lt hg hw _)
  have h4 := (mem_standard_iff_norm_plusChart hg (Or.inr hslab)).1 hq
  rw [plusChart_plusChartSymm_planeSlice hg hw, norm_planeSlice_sq] at h4
  nlinarith

/-- **The bridge clasp lies outside the neighbourhood of the handlebody.** -/
theorem disjoint_handleSet_bridgeClasp (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    Disjoint (handleSet g ε) (bandSet fun _ : Fin 1 => bridgeClasp g ε) := by
  obtain ⟨h0, -, e3, -, e12⟩ := twist_consts hg
  obtain ⟨-, -, -, -, e89, -⟩ := cutoff_consts g
  have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
  have eρ : holeRadius g = (1 : ℝ) / g / 3 := by rw [holeRadius, e3]
  rw [Set.disjoint_left]
  intro q hq hq'
  obtain ⟨w, h1, h2, rfl⟩ := (mem_bandSet_bridgeClasp hε).1 hq'
  have hw := mem_bridgeStrip_of_norm_le hg hε' h2
  rw [e3] at hε'
  refine notMem_handleSet_of_le_norm hg (Or.inr ?_) ?_ hq
  · rw [plusChartSymm_planeSlice hg hw]
    obtain ⟨hv1, hv2⟩ := bridgeAbscissa_spec hg hw
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans h2)
    refine ⟨?_, ?_⟩
    · show |(0 : ℝ)| ≤ 1 / (12 * (g : ℝ))
      rw [abs_zero, e12]
      linarith
    · show |bridgeAbscissa g w.re - neckCentre g| ≤ 8 / (9 * (g : ℝ))
      rw [e89]
      by_contra hcon
      rcases lt_abs.1 (not_le.1 hcon) with h | h
      · rw [bridgeArm_fibre_zero_of_ge hg (by rw [e2]; linarith), eρ] at hv2
        linarith [hre.2]
      · rw [bridgeArm_fibre_zero_of_le hg (by rw [e2]; linarith), eρ] at hv2
        linarith [hre.1]
  · rw [plusChart_plusChartSymm_planeSlice hg hw, norm_planeSlice_sq]
    nlinarith

/-- **The bridge clasp is a clasp of the standard surface**, over the segment of the `x`-axis
between the points `x₀ ∓ (2 ρ + 3 ε / 8)` of the two holes next to the bridge. -/
theorem isSheetClasp_bridgeClasp (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g)) :
    IsSheetClasp g (bridgeClasp g ε) (neckCentre g - (2 * holeRadius g + 3 * ε / 8))
      (neckCentre g + (2 * holeRadius g + 3 * ε / 8)) := by
  obtain ⟨h0, -, e3, -, -⟩ := twist_consts hg
  have e2 : (1 : ℝ) / (2 * g) = (1 : ℝ) / g / 2 := by ring
  have eρ : holeRadius g = (1 : ℝ) / g / 3 := by rw [holeRadius, e3]
  have hε3 := hε'
  rw [e3] at hε3
  have hv1 : 1 / (2 * (g : ℝ)) ≤ 2 * holeRadius g + 3 * ε / 8 := by
    rw [e2, eρ]
    linarith
  have hv2 : 2 * holeRadius g + 3 * ε / 8 < 1 / g := by
    rw [eρ]
    linarith
  have hmem : ∀ X ∈ Icc (-(2 + 3 * ε / 8)) (2 + 3 * ε / 8), |X| < 2 + holeRadius g := by
    intro X hX
    rw [abs_lt, eρ]
    constructor <;> linarith [hX.1, hX.2]
  refine ⟨isBandFamily_bridgeClasp hg hε hε', disjoint_standard_bridgeClasp hg hε hε',
    fun p => ?_, bridgeAbscissa g, bridgeStretch g hg,
    Ioo (-(2 + holeRadius g)) (2 + holeRadius g), 2 + 3 * ε / 8, by linarith, isOpen_Ioo,
    fun X hX => abs_lt.1 (hmem X hX), contDiffOn_bridgeAbscissa hg, contDiffOn_bridgeStretch hg,
    fun X hX => deriv_bridgeAbscissa_pos hg (hmem X hX),
    fun X hX => bridgeStretch_pos hg (hmem X hX), ?_, ?_, fun s => ?_, fun X hX => ?_⟩
  · show plusChartSymm g (planeSlice _) 1 = 0
    rw [plusChartSymm_planeSlice hg (clampBand_mem_bridgeStrip hε hε' p)]
    rfl
  · have e : -(2 + 3 * ε / 8) =
        -((2 * holeRadius g + 3 * ε / 8) + (2 - 2 * holeRadius g)) := by ring
    rw [e, bridgeAbscissa_of_le hg hv1 hv2]
  · have e : 2 + 3 * ε / 8 = (2 * holeRadius g + 3 * ε / 8) + (2 - 2 * holeRadius g) := by ring
    rw [e, bridgeAbscissa_of_ge hg hv1 hv2]
  · have hval : clampBand (PlanarAnnuli.annulusBand 0 (2 + ε / 4) (2 + ε / 2)) (s, 0) =
        ((2 + 3 * ε / 8 : ℝ) : ℂ) * curve s := by
      rw [clampBand_apply_of_abs_le _ s (by norm_num), PlanarAnnuli.annulusBand, zero_add,
        radius]
      congr 2
      ring
    have hw := clampBand_mem_bridgeStrip (g := g) hε hε' (s, 0)
    show plusChartSymm g (planeSlice _) = _
    rw [plusChartSymm_planeSlice hg hw, hval, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      re_curve, im_curve]
  · have hX' := hmem X (Ioo_subset_Icc_self hX)
    rw [profile_bridgeAbscissa hg hX']
    have hpos := bridgeStretch_pos hg hX'
    have h4 : (4 : ℝ) - X ^ 2 < (2 + 3 * ε / 8) ^ 2 - X ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_left h4 (pow_pos hpos 2)

end Surface.StandardModel
