import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Models.PlaneCircles

open Set Function Metric Topology Module Manifold ClosedOrientedManifold PlaneCircles
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E1" => EuclideanSpace ℝ (Fin 1)
local notation "S0" => sphere (0 : EuclideanSpace ℝ (Fin 1)) 1
local notation "HM" => ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)
local notation "t₀" => (Subtype.mk 0 (Iff.mpr left_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)
local notation "t₁" => (Subtype.mk 1 (Iff.mpr right_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)

namespace PantsTrace

/-- The point `(x, y)` of `ℝ²`. -/
def pt (x y : ℝ) : E2 := x • eX + y • eY

/-- The abscissa of the hole centres. -/
def a : ℝ := 6 / 5

/-- The outer radius. -/
def R : ℝ := 5

/-- The centre `(a, 0)` of the right hole. -/
def cP : E2 := a • eX

/-- The centre `(-a, 0)` of the left hole. -/
def cM : E2 := (-a) • eX

/-- The planar pair of pants `{‖w‖ ≤ R} ∖ (B°(cP, 1) ∪ B°(cM, 1))`. -/
def pantsSet : Set E2 := {w | ‖w‖ ≤ R ∧ 1 ≤ dist w cP ∧ 1 ≤ dist w cM}

/-- The pair of pants as a type. -/
abbrev Pants : Type := ↥pantsSet

/-- `(R, 0)` lies in the pants. -/
theorem R_eX_mem : R • eX ∈ pantsSet := by
  have hX : ‖eX‖ = 1 := by simp only [eX, Fin.isValue, PiLp.norm_single, norm_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, hX, Real.norm_eq_abs, abs_of_pos (by norm_num [R])]
    simp only [mul_one, Std.le_refl]
  · rw [dist_eq_norm, cP, ← sub_smul, norm_smul, hX, Real.norm_eq_abs]
    norm_num [R, a, abs_of_pos]
  · rw [dist_eq_norm, cM, ← sub_smul, norm_smul, hX, Real.norm_eq_abs]
    norm_num [R, a, abs_of_pos]

open Classical in
/-- `w` read in `Pants` when `w ∈ pantsSet` (else the point `(R, 0)`). -/
def toPants (w : E2) : Pants := if h : w ∈ pantsSet then ⟨w, h⟩ else ⟨R • eX, R_eX_mem⟩

/-- `toPants` is the identity on the pants. -/
theorem toPants_val {w : E2} (h : w ∈ pantsSet) : (toPants w : E2) = w := by
  simp only [toPants, dif_pos h]

/-- The first coordinate of `pt x y`. -/
@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by
  simp only [pt, PiLp.add_apply, PiLp.smul_apply, eX_zero, eY_zero, smul_eq_mul, mul_one,
    mul_zero, add_zero]

/-- The second coordinate of `pt x y`. -/
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := by
  simp only [pt, PiLp.add_apply, PiLp.smul_apply, eX_one, eY_one, smul_eq_mul, mul_one,
    mul_zero, zero_add]

/-- The squared norm in coordinates. -/
theorem norm_sq_coords (w : E2) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

/-- The squared distance to `cP` in coordinates. -/
theorem dist_cP_sq (w : E2) : dist w cP ^ 2 = (w 0 - a) ^ 2 + w 1 ^ 2 := by
  rw [dist_eq_norm, norm_sq_coords]
  simp only [Fin.isValue, cP, eX, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_eq_same,
    smul_eq_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
    sub_zero]

/-- The squared distance to `cM` in coordinates. -/
theorem dist_cM_sq (w : E2) : dist w cM ^ 2 = (w 0 + a) ^ 2 + w 1 ^ 2 := by
  rw [dist_eq_norm, norm_sq_coords]
  simp only [Fin.isValue, cM, eX, neg_smul, sub_neg_eq_add, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true,
    PiLp.single_eq_of_ne, mul_zero, add_zero]

/-- Membership in the pants in coordinates. -/
theorem mem_pantsSet_iff (w : E2) : w ∈ pantsSet ↔
    w 0 ^ 2 + w 1 ^ 2 ≤ R ^ 2 ∧ 1 ≤ (w 0 - a) ^ 2 + w 1 ^ 2 ∧ 1 ≤ (w 0 + a) ^ 2 + w 1 ^ 2 := by
  have hR : (0 : ℝ) ≤ R := by norm_num [R]
  rw [← norm_sq_coords, ← dist_cP_sq, ← dist_cM_sq]
  change ‖w‖ ≤ R ∧ 1 ≤ dist w cP ∧ 1 ≤ dist w cM ↔ _
  rw [sq_le_sq₀ (norm_nonneg _) hR, one_le_sq_iff₀ dist_nonneg, one_le_sq_iff₀ dist_nonneg]

/-- The three boundary circles: `‖w‖ = R`, `dist w cP = 1`, `dist w cM = 1`. -/
def boundarySet : Set E2 := sphere 0 R ∪ sphere cP 1 ∪ sphere cM 1

/-- The quarter turn `(x, y) ↦ (-y, x)`. -/
def perp (v : E2) : E2 := pt (-v 1) (v 0)

/-- The four kinds of chart: the outer collar, the two hole collars, the interior chart. -/
inductive ChartKind | outer | right | left | inner
  deriving DecidableEq

/-- The kind of the chart at `p`: the outer collar if `‖p‖ > 4`, the right (left) hole collar if
`dist p cP < 21/20` (`dist p cM < 21/20`), the interior chart otherwise. -/
def chartKind (p : E2) : ChartKind :=
  if 4 < ‖p‖ then .outer else if dist p cP < 21 / 20 then .right
  else if dist p cM < 21 / 20 then .left else .inner

/-- The centre of the circle of a collar (`0` for the interior chart). -/
def kindCentre : ChartKind → E2
  | .outer => 0 | .right => cP | .left => cM | .inner => 0

/-- The unit direction `u = (p - c) / ‖p - c‖` of `p` from the centre of its collar. -/
def chartDir (p : E2) : E2 := ‖p - kindCentre (chartKind p)‖⁻¹ • (p - kindCentre (chartKind p))

/-- The source of the chart at `p`, in `ℝ²`: for a collar about `c`, the points `q` of the pants
with `⟪q - c, u⟫ > 0` and `3 < ‖q‖` (outer) or `‖q - c‖ < 11/10` (holes); for the interior
chart, the pants minus the three circles. -/
def chartSrc (p : E2) : Set E2 :=
  match chartKind p with
  | .outer => {q | q ∈ pantsSet ∧ 0 < inner ℝ q (chartDir p) ∧ 3 < ‖q‖}
  | .right => {q | q ∈ pantsSet ∧ 0 < inner ℝ (q - cP) (chartDir p) ∧ dist q cP < 11 / 10}
  | .left => {q | q ∈ pantsSet ∧ 0 < inner ℝ (q - cM) (chartDir p) ∧ dist q cM < 11 / 10}
  | .inner => pantsSet \ boundarySet

/-- The extended chart at `p`, in `ℝ¹ × ℝ¹`: for a collar about `c` with radius `ρ`,
`q ↦ (⟪q - c, u^⊥⟫, ±(‖q - c‖² - ρ²))`, the sign making the second coordinate `≥ 0` on the
pants (the boundary at `0`, outward where it decreases); for the interior chart
`q ↦ (q₀, q₁ + 6)`. -/
def chartFormula (p q : E2) : E1 × E1 :=
  match chartKind p with
  | .outer => (EuclideanSpace.single 0 (inner ℝ q (perp (chartDir p))),
      EuclideanSpace.single 0 (R ^ 2 - ‖q‖ ^ 2))
  | .right => (EuclideanSpace.single 0 (inner ℝ (q - cP) (perp (chartDir p))),
      EuclideanSpace.single 0 (‖q - cP‖ ^ 2 - 1))
  | .left => (EuclideanSpace.single 0 (inner ℝ (q - cM) (perp (chartDir p))),
      EuclideanSpace.single 0 (‖q - cM‖ ^ 2 - 1))
  | .inner => (EuclideanSpace.single 0 (q 0), EuclideanSpace.single 0 (q 1 + 6))

/-- `inclIn` in `ℝ²`: `(3, 0) + (cos θ, sin θ) ↦ R (sin θ, -cos θ)`, the rotation by `-π/2`
and scaling by `R` of `q - (3, 0)` (onto the outer circle, counterclockwise). -/
def inclInAmb (q : E2) : E2 := pt (R * q 1) (-(R * (q 0 - 3)))

/-- `inclOut` in `ℝ²`: on the first circle of `Σ₂` the point reflection
`(3, 0) + e^{iψ} ↦ cP - e^{iψ}`, on the second the translation `(6, 0) + e^{iψ} ↦ cM + e^{iψ}`. -/
def inclOutAmb (q : E2) : E2 :=
  if q 0 < 9 / 2 then pt (a + 3 - q 0) (-q 1) else pt (q 0 - 6 - a) (q 1)

/-- The incoming end `Σ₁ → ∂W` (the outer circle). -/
def inclIn (q : sigmaCircles 1) : Pants := toPants (inclInAmb q.1)

/-- The outgoing end `Σ₂ → ∂W` (the two hole circles). -/
def inclOut (q : sigmaCircles 2) : Pants := toPants (inclOutAmb q.1)

/-- The incoming end lands on the outer circle of the pants. -/
theorem inclInAmb_mem {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) :
    inclInAmb q ∈ pantsSet ∧ ‖inclInAmb q‖ = R := by
  have h1' : |q 1| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨hl, hr⟩ := abs_le.1 h1'
  have hn : ‖inclInAmb q‖ ^ 2 = R ^ 2 := by
    rw [norm_sq_coords]; simp only [inclInAmb, pt_zero, pt_one]; linear_combination R ^ 2 * hq
  refine ⟨(mem_pantsSet_iff _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← norm_sq_coords, hn]
  · simp only [inclInAmb, pt_zero, pt_one, R, a]; nlinarith
  · simp only [inclInAmb, pt_zero, pt_one, R, a]; nlinarith
  · exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num [R])).1 hn

/-- The outgoing end carries the first circle of `Σ₂` onto the right hole circle. -/
theorem inclOutAmb_mem_one {q : E2} (hq : (q 0 - 3) ^ 2 + q 1 ^ 2 = 1) :
    inclOutAmb q ∈ pantsSet ∧ dist (inclOutAmb q) cP = 1 := by
  have h0 : |q 0 - 3| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨hl, hr⟩ := abs_le.1 h0
  have hx : inclOutAmb q = pt (a + 3 - q 0) (-q 1) := if_pos (by linarith)
  have hd : dist (inclOutAmb q) cP ^ 2 = 1 := by
    rw [dist_cP_sq, hx, pt_zero, pt_one]; linear_combination hq
  refine ⟨(mem_pantsSet_iff _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hx, pt_zero, pt_one]; simp only [R, a]; nlinarith
  · rw [← dist_cP_sq, hd]
  · rw [hx, pt_zero, pt_one]; simp only [a]; nlinarith
  · exact (sq_eq_sq₀ dist_nonneg zero_le_one).1 (hd.trans (one_pow 2).symm)

/-- The outgoing end carries the second circle of `Σ₂` onto the left hole circle. -/
theorem inclOutAmb_mem_two {q : E2} (hq : (q 0 - 6) ^ 2 + q 1 ^ 2 = 1) :
    inclOutAmb q ∈ pantsSet ∧ dist (inclOutAmb q) cM = 1 := by
  have h0 : |q 0 - 6| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨hl, hr⟩ := abs_le.1 h0
  have hx : inclOutAmb q = pt (q 0 - 6 - a) (q 1) := if_neg (by linarith)
  have hd : dist (inclOutAmb q) cM ^ 2 = 1 := by
    rw [dist_cM_sq, hx, pt_zero, pt_one]; linear_combination hq
  refine ⟨(mem_pantsSet_iff _).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hx, pt_zero, pt_one]; simp only [R, a]; nlinarith
  · rw [hx, pt_zero, pt_one]; simp only [a]; nlinarith
  · rw [← dist_cM_sq, hd]
  · exact (sq_eq_sq₀ dist_nonneg zero_le_one).1 (hd.trans (one_pow 2).symm)

/-- The core in `ℝ²`: `(x, y) ↦ (y (a - cos x), -sin x)`. The edges `y = ±1` are the belt arcs
`cP - e^{ix}`, `cM + e^{-ix}` (`|x| ≤ 1`); the edges `x = ±1` the segments at height `∓ sin 1`. -/
def coreAmb (x y : ℝ) : E2 := pt (y * (a - Real.cos x)) (-Real.sin x)

/-- The core `D¹ × D¹ → W`. -/
def core (w : E1 × E1) : Pants := toPants (coreAmb (w.1 0) (w.2 0))

/-- The band `core(D¹ × D¹)`, in `ℝ²`. -/
def bandSet : Set E2 := (fun w : E1 × E1 => coreAmb (w.1 0) (w.2 0)) '' (closedBall 0 1 ×ˢ
  closedBall 0 1)

/-- The attaching edges `core(S⁰ × D¹)` of the band (heights `∓ sin 1`), in `ℝ²`. -/
def bandEdges : Set E2 := (fun w : E1 × E1 => coreAmb (w.1 0) (w.2 0)) '' (sphere 0 1 ×ˢ
  closedBall 0 1)

/-- The top edge of the cylinder in `ℝ²`, at `q = (3, 0) + e^{iθ} ∈ Σ₁`: on the attaching arcs
`S(±1, y)` (`cos θ ≥ cos (1/2)`, resp. `≤ -cos (1/2)`, `y = 2 arcsin q₁`) the core `core(±1, y)`;
elsewhere `inclOut (q - (3, 0))²`, into the first circle for `q₁ > 0`, the second for `q₁ ≤ 0`. -/
def cylTopAmb (q : E2) : E2 :=
  if Real.cos (1 / 2) ≤ q 0 - 3 then coreAmb 1 (2 * Real.arcsin (q 1))
  else if q 0 - 3 ≤ -Real.cos (1 / 2) then coreAmb (-1) (2 * Real.arcsin (q 1))
  else inclOutAmb (if 0 < q 1 then sqAmb 3 q else sqAmb 6 q)

/-- The top edge `Σ₁ → W` of the cylinder. -/
def cylTop (q : sigmaCircles 1) : Pants := toPants (cylTopAmb q.1)

/-- The range of the cylinder, in `ℝ²`: the pants minus the band, plus the band's attaching
edges (`{ρ_K(arg w) ≤ ‖w‖ ≤ R}`, `K = hole₊ ∪ band ∪ hole₋` star-shaped from `0`). -/
def cylRange : Set E2 := pantsSet \ (bandSet \ bandEdges)

/-- The smoothed maximum `smax ε f g = (f + g)/2 + √(((f - g)/2)² + ε²)`: equal to `max f g` at
`ε = 0`, jointly smooth off `f = g, ε = 0`, with `∂ε ∈ [0, 1)`. -/
def smax (ε f g : ℝ) : ℝ := (f + g) / 2 + √(((f - g) / 2) ^ 2 + ε ^ 2)

/-- The radial function of `K = hole₊ ∪ band ∪ hole₋` at the polar angle `φ`: the `max` of the
far root `a |cos φ| + √(1 - a² sin² φ)` of a hole (where `a² sin² φ ≤ 1`) and of the distance
`sin 1 / |sin φ|` to the band's edge at height `± sin 1` (where the ray meets that edge,
`sin 1 |cos φ| ≤ (a - cos 1) |sin φ|`). Then `cylRange = {w | ρK (arg w) ≤ ‖w‖ ≤ R}`. -/
def ρK (φ : ℝ) : ℝ :=
  max (if a ^ 2 * Real.sin φ ^ 2 ≤ 1 then a * |Real.cos φ| + √(1 - a ^ 2 * Real.sin φ ^ 2) else 0)
    (if Real.sin φ ≠ 0 ∧ Real.sin 1 * |Real.cos φ| ≤ (a - Real.cos 1) * |Real.sin φ| then
      Real.sin 1 / |Real.sin φ| else 0)

/-- The point `(3, 0) + e^{iθ}` of `Σ₁`. -/
def circPt (θ : ℝ) : E2 := pt (3 + Real.cos θ) (Real.sin θ)

/-- The polar angle of the top edge at `(3, 0) + e^{iθ}`, lifted to `ℝ` about the angle
`θ - π/2` of `inclIn` (`ψK 0 = -π/2`, `ψK (θ + 2π) = ψK θ + 2π`); it has a kink at each of the
four corners `θ = ±1/2, π ± 1/2`. -/
def ψK (θ : ℝ) : ℝ :=
  θ - Real.pi / 2 + Complex.arg (⟨cylTopAmb (circPt θ) 0, cylTopAmb (circPt θ) 1⟩ *
    Complex.exp (-((θ - Real.pi / 2 : ℝ) : ℂ) * Complex.I))

/-- The specification of an atlas on `Pants`: the chart at `p` has source `chartSrc p` and reads
`chartFormula p` in `ℝ¹ × ℝ¹` (so any two such atlases have the same charts). -/
def ChartSpec [ChartedSpace HM Pants] : Prop :=
  ∀ p : Pants, Subtype.val '' (chartAt HM p).source = chartSrc p.1 ∧
    ∀ q ∈ (chartAt HM p).source, extChartAt (𝓑 1) p q = chartFormula p.1 q.1

/-- The atlas: the charted space of `Pants` with the chart formulas of this file, and
`IsManifold`. -/
structure PantsAtlas where
  /-- The atlas. -/
  charted : ChartedSpace HM Pants
  isManifold : letI := charted; IsManifold (𝓑 1) ∞ Pants
  chartSpec : letI := charted; ChartSpec

/-- The bridge: a map into `Pants` is smooth (within a set, at a point, from any manifold with
corners) iff its planar formula is; and `d val` is injective (so an immersion into `ℝ²` is one
into `Pants`). -/
def PantsBridge [ChartedSpace HM Pants] : Prop :=
  (∀ {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') {X : Type} [TopologicalSpace X] [ChartedSpace H' X]
    (f : X → Pants) (s : Set X) (x : X),
    ContMDiffWithinAt I' (𝓑 1) ∞ f s x ↔
      ContMDiffWithinAt I' 𝓘(ℝ, E2) ∞ (fun y => (f y : E2)) s x) ∧
  ∀ p : Pants, Injective (mfderiv (𝓑 1) 𝓘(ℝ, E2) Subtype.val p)

/-- The boundary: for any atlas as in `ChartSpec`, the boundary is the three circles, `Pants` is
compact, and the bridge holds. -/
def PantsBoundary : Prop :=
  ∀ [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants], ChartSpec →
    (𝓑 1).boundary Pants = Subtype.val ⁻¹' boundarySet ∧ CompactSpace Pants ∧ PantsBridge

/-- The ends are smooth embeddings, with disjoint ranges whose union is the boundary. -/
def PantsEnds : Prop :=
  ∀ [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants], ChartSpec → PantsBridge →
    IsSmoothEmbedding (𝓡 1) (𝓑 1) ∞ inclIn ∧ IsSmoothEmbedding (𝓡 1) (𝓑 1) ∞ inclOut ∧
      Disjoint (range inclIn) (range inclOut) ∧
      range inclIn ∪ range inclOut = (𝓑 1).boundary Pants

/-- An orientation of `Pants` (the planar one is meant) inducing `-o_{Σ₁}` on the in-end and
`o_{Σ₂}` on the out-end, outward normal last. -/
structure PantsOrientation [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants] where
  /-- The orientation. -/
  o : TangentOrientation (𝓑 1) Pants 2
  isBoundaryOrientation_in :
    o.IsBoundaryOrientation inclIn fun y => -(sigmaCircles 1).orientation.toFun y
  isBoundaryOrientation_out : o.IsBoundaryOrientation inclOut (sigmaCircles 2).orientation.toFun

/-- A cylinder `Σ₁ × I → Pants` from `inclIn` (at `0`) to `cylTop` (at `1`), continuous,
injective, a smooth immersion off the four corners `S(S⁰ × S⁰) × 1`, with range `cylRange`. -/
structure PantsCyl [ChartedSpace HM Pants] [IsManifold (𝓑 1) ∞ Pants] where
  /-- The cylinder. -/
  cyl : sigmaCircles 1 × Icc (0 : ℝ) 1 → Pants
  continuous_cyl : Continuous cyl
  injective_cyl : Injective cyl
  contMDiffOn_cyl : ContMDiffOn (𝓑 1) (𝓑 1) ∞ cyl
    {z : sigmaCircles 1 × Icc (0 : ℝ) 1 | z.2 = t₁ → z.1 ∉ sMap '' (univ ×ˢ sphere 0 1)}
  mfderiv_cyl : ∀ z : sigmaCircles 1 × Icc (0 : ℝ) 1,
    (z.2 = t₁ → z.1 ∉ sMap '' (univ ×ˢ sphere 0 1)) →
      Injective (mfderiv (𝓑 1) (𝓑 1) cyl z)
  cyl_zero : ∀ x, cyl (x, t₀) = inclIn x
  cyl_one : ∀ x, cyl (x, t₁) = cylTop x
  range_cyl : range (fun z => (cyl z : E2)) = cylRange

/-- On the square, `core` is `coreAmb` once the band lies in the pants. -/
theorem core_val {w : E1 × E1} (hw : w ∈ closedBall (0 : E1) 1 ×ˢ closedBall (0 : E1) 1)
    (hb : bandSet ⊆ pantsSet) : (core w : E2) = coreAmb (w.1 0) (w.2 0) := by
  have h : coreAmb (w.1 0) (w.2 0) ∈ pantsSet := hb ⟨w, hw, rfl⟩
  simp only [core, toPants, dif_pos h]

/-- Helper (`cover`): the cylinder's range and the band cover the pants. -/
theorem cover_of {cyl : sigmaCircles 1 × Icc (0 : ℝ) 1 → Pants} (hb : bandSet ⊆ pantsSet)
    (hr : range (fun z => (cyl z : E2)) = cylRange) :
    range cyl ∪ core '' (closedBall 0 1 ×ˢ closedBall 0 1) = univ := by
  refine eq_univ_of_forall fun p => ?_
  by_cases hp : (p : E2) ∈ bandSet
  · obtain ⟨w, hw, he⟩ := hp
    exact Or.inr ⟨w, hw, Subtype.ext ((core_val hw hb).trans he)⟩
  · have : (p : E2) ∈ cylRange := ⟨p.2, fun h => hp h.1⟩
    rw [← hr] at this
    obtain ⟨z, hz⟩ := this
    exact Or.inl ⟨z, Subtype.ext hz⟩

end PantsTrace
