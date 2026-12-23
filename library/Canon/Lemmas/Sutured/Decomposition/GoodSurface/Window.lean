/-
Windows in which finger moves of a decomposing surface are carried out.
-/
import Canon.Lemmas.Manifold.CircleBandGerm
import Canon.Lemmas.Manifold.HalfSpaceModelMap
import Canon.Sutured.DecomposingSurface

/-!
# Windows and shears

A window of a decomposing surface is a half-space chart of the manifold in whose coordinates,
depth `r`, position `u` and height `v`, the parts `R±` and the suture are where they are in a
collar, the surface is a few levels `v = c`, and its product neighbourhood runs vertically.  A
bend is a height `G (u)` of compact support, by which the levels are moved: the shear
`(r, u, v) ↦ (r, u, v + G u)`, cut off far out, is the finger move.

## Main definitions

* `Sutured.GoodSurface.Window S`: a window of the surface `S`.
* `Sutured.GoodSurface.Window.Bend`: the data of a finger move in a window.
* `Sutured.GoodSurface.Window.Bend.shear`: the finger move.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The point of the half-space at depth `r` (at least zero), position `u` and height `v`. -/
def point (r u v : ℝ) : EuclideanHalfSpace 3 :=
  (𝓡∂ 3).symm !₂[max r 0, u, v]

@[simp]
theorem val_point (r u v : ℝ) : (point r u v).1 = !₂[max r 0, u, v] :=
  Manifold.HalfSpace.val_symm (by simp)

/-- The point `x` raised by `a`. -/
def raise (x : EuclideanHalfSpace 3) (a : ℝ) : EuclideanHalfSpace 3 :=
  point (x.1 0) (x.1 1) (x.1 2 + a)

theorem point_coords (x : EuclideanHalfSpace 3) : point (x.1 0) (x.1 1) (x.1 2) = x := by
  refine Subtype.ext ?_
  rw [val_point]
  ext i
  fin_cases i <;> simp [max_eq_left x.2]

@[simp]
theorem raise_zero (x : EuclideanHalfSpace 3) : raise x 0 = x := by
  rw [raise, add_zero, point_coords]

theorem raise_raise (x : EuclideanHalfSpace 3) (a b : ℝ) :
    raise (raise x a) b = raise x (a + b) := by
  simp [raise, max_eq_left x.2, add_assoc]

theorem continuous_raise : Continuous fun p : EuclideanHalfSpace 3 × ℝ => raise p.1 p.2 := by
  refine (𝓡∂ 3).continuous_symm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  have h : ∀ j, Continuous fun p : EuclideanHalfSpace 3 × ℝ => p.1.1 j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  fin_cases i
  exacts [(h 0).max continuous_const, h 1, (h 2).add continuous_snd]

/-- A half-space chart in which the surface `S` consists of levels with vertical product
neighbourhood and the boundary of `M` is divided as in a collar. -/
structure Window (S : DecomposingSurface γ) where
  /-- The parametrisation of the window. -/
  chart : EuclideanHalfSpace 3 → M
  isOpenEmbedding : Topology.IsOpenEmbedding chart
  contMDiff : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ chart
  bijective_mfderiv : ∀ x, Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) chart x)
  /-- The heights of the surface. -/
  levels : Finset ℝ
  /-- The height of the unit product neighbourhood. -/
  width : ℝ
  /-- The neighbourhood stays vertical up to this coordinate. -/
  margin : ℝ
  width_pos : 0 < width
  one_lt_margin : 1 < margin
  abs_level_le : ∀ c ∈ levels, |c| ≤ 3
  separated : (levels : Set ℝ).Pairwise fun c c' => 4 * width * margin < |c - c'|
  separated_strata : ∀ c ∈ levels, ∀ b ∈ ({-1, 0, 1} : Set ℝ), 4 * width * margin < |c - b|
  mem_rPlus_iff : ∀ x, chart x ∈ γ.rPlus ↔ x.1 0 = 0 ∧ 1 ≤ x.1 2
  mem_rMinus_iff : ∀ x, chart x ∈ γ.rMinus ↔ x.1 0 = 0 ∧ x.1 2 ≤ -1
  mem_annuli_iff : ∀ x, chart x ∈ γ.annuli ↔ x.1 0 = 0 ∧ |x.1 2| ≤ 1
  mem_suture_iff : ∀ x, (∃ i z, γ.suture i z = chart x) ↔ x.1 0 = 0 ∧ x.1 2 = 0
  mem_carrier_iff : ∀ x, chart x ∈ S.carrier ↔ x.1 2 ∈ levels
  tube_mem_iff : ∀ p t, |t| < margin →
    (S.tube (p, t) ∈ range chart ↔ S.tube (p, 0) ∈ range chart)
  tube_eq : ∀ p x t, |t| < margin → chart x = S.tube (p, 0) →
    S.tube (p, t) = chart (raise x (width * t))

/-- A smooth cutoff, one on `[-1, 1]` and zero outside `(-2, 2)`. -/
def cutoff : ℝ → ℝ :=
  Circle.exists_cutoff.choose

/-- A bound on the slope of the cutoff. -/
def cutoffSlope : ℝ :=
  Circle.exists_cutoff.choose_spec.choose

theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Circle.exists_cutoff.choose_spec.choose_spec.1

theorem cutoff_eq_one {x : ℝ} (h : |x| ≤ 1) : cutoff x = 1 :=
  Circle.exists_cutoff.choose_spec.choose_spec.2.1 x h

theorem cutoff_eq_zero {x : ℝ} (h : 2 ≤ |x|) : cutoff x = 0 :=
  Circle.exists_cutoff.choose_spec.choose_spec.2.2.1 x h

theorem cutoff_nonneg (x : ℝ) : 0 ≤ cutoff x :=
  (Circle.exists_cutoff.choose_spec.choose_spec.2.2.2.1 x).1

theorem cutoff_le_one (x : ℝ) : cutoff x ≤ 1 :=
  (Circle.exists_cutoff.choose_spec.choose_spec.2.2.2.1 x).2

theorem abs_deriv_cutoff_le (x : ℝ) : |deriv cutoff x| ≤ cutoffSlope :=
  Circle.exists_cutoff.choose_spec.choose_spec.2.2.2.2 x

theorem cutoffSlope_nonneg : 0 ≤ cutoffSlope :=
  (abs_nonneg _).trans (abs_deriv_cutoff_le 0)

/-- The height up to which a shear is a translation. -/
def reach : ℝ :=
  5 * cutoffSlope + 10

theorem ten_le_reach : 10 ≤ reach := by
  have := cutoffSlope_nonneg
  unfold reach
  linarith

namespace Window

variable {S : DecomposingSurface γ} (W : Window S)

/-- The data of a finger move in the window: the height by which the levels move and the skew
that makes the moved fibres horizontal where they cross an edge. -/
structure Bend where
  /-- The height by which the levels move. -/
  height : ℝ → ℝ
  /-- The horizontal skew of the fibres. -/
  skew : ℝ → ℝ
  contDiff_height : ContDiff ℝ ∞ height
  contDiff_skew : ContDiff ℝ ∞ skew
  height_eq_zero : ∀ u, 1 ≤ |u| → height u = 0
  skew_eq_zero : ∀ u, 1 ≤ |u| → skew u = 0
  abs_height_le : ∀ u, |height u| ≤ 5
  skew_small : ∀ u, 2 * W.width * |deriv skew u| < 1
  deriv_ne_zero : ∀ c ∈ W.levels, ∀ u s, |s| ≤ W.width →
    c + s + height u ∈ ({-1, 0, 1} : Set ℝ) → deriv height u ≠ 0
  side_stable : ∀ c ∈ W.levels, ∀ u s, |s| ≤ W.width →
    (1 ≤ c + s + height (u - skew u * s) ↔ 1 ≤ c + height u) ∧
      (c + s + height (u - skew u * s) ≤ -1 ↔ c + height u ≤ -1)

variable {W} (B : W.Bend)

/-- The new height of the point at depth `r`, position `u` and height `v`. -/
def Bend.newHeight (r u v : ℝ) : ℝ :=
  v + cutoff (3 * r) * B.height u * cutoff (v / reach)

/-- The shear in the coordinates of the window. -/
def Bend.shearMap (x : EuclideanHalfSpace 3) : EuclideanHalfSpace 3 :=
  point (x.1 0) (x.1 1) (B.newHeight (x.1 0) (x.1 1) (x.1 2))

/-- The finger move: the shear in the window, the identity elsewhere. -/
def Bend.shear : M → M :=
  extend W.chart (W.chart ∘ B.shearMap) id

theorem Bend.shear_chart (x : EuclideanHalfSpace 3) :
    B.shear (W.chart x) = W.chart (B.shearMap x) :=
  W.isOpenEmbedding.injective.extend_apply _ _ x

theorem Bend.shear_of_notMem {p : M} (h : p ∉ range W.chart) : B.shear p = p :=
  extend_apply' _ _ _ h

theorem Bend.newHeight_eq_add {r u v : ℝ} (hr : |3 * r| ≤ 1) (hv : |v| ≤ reach) :
    B.newHeight r u v = v + B.height u := by
  have h : 0 < reach := lt_of_lt_of_le (by norm_num) ten_le_reach
  have hv' : |v / reach| ≤ 1 := by
    rw [abs_div, abs_of_pos h, div_le_one h]
    exact hv
  rw [Bend.newHeight, cutoff_eq_one hr, cutoff_eq_one hv', one_mul, mul_one]

theorem Bend.exists_hasDerivAt_newHeight (r u v : ℝ) :
    ∃ D, HasDerivAt (B.newHeight r u) D v ∧ 0 < D := by
  have hR : 0 < reach := lt_of_lt_of_le (by norm_num) ten_le_reach
  refine ⟨1 + cutoff (3 * r) * B.height u * (deriv cutoff (v / reach) * (1 / reach)), ?_, ?_⟩
  · refine (hasDerivAt_id v).add (HasDerivAt.const_mul _ ?_)
    exact ((contDiff_cutoff.differentiable (by simp)) _).hasDerivAt.comp v
      ((hasDerivAt_id v).div_const reach)
  have h1 : |cutoff (3 * r) * B.height u| ≤ 5 := by
    rw [abs_mul, abs_of_nonneg (cutoff_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _)).trans (B.abs_height_le u)
  have h : |cutoff (3 * r) * B.height u * (deriv cutoff (v / reach) * (1 / reach))| < 1 := by
    calc _ ≤ 5 * (cutoffSlope * (1 / reach)) := by
          rw [abs_mul, abs_mul (deriv _ _), abs_of_pos (by positivity : 0 < 1 / reach)]
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_right (abs_deriv_cutoff_le _) (by positivity))
            (by positivity) (by norm_num)
      _ < 1 := by
        rw [mul_one_div, ← mul_div_assoc, div_lt_one hR]
        simp only [reach]
        linarith
  linarith [(abs_lt.1 h).1]

theorem Bend.strictMono_newHeight (r u : ℝ) : StrictMono (B.newHeight r u) :=
  strictMono_of_deriv_pos fun v => by
    obtain ⟨D, hD, hpos⟩ := B.exists_hasDerivAt_newHeight r u v
    rwa [hD.deriv]

end Window

end Sutured.GoodSurface
