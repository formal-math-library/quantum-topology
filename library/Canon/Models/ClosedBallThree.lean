import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section

open Set Metric
open scoped Manifold

namespace ClosedBallThree

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "B3" => closedBall (0 : E3) 1
local notation "H3" => EuclideanHalfSpace 3

/-- The point `(a, b, c)` of `ℝ³`. -/
def v3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

/-- The first coordinate of `(a, b, c)` is `a`. -/
@[simp] lemma v3_zero (a b c : ℝ) : v3 a b c 0 = a := rfl
/-- The second coordinate of `(a, b, c)` is `b`. -/
@[simp] lemma v3_one (a b c : ℝ) : v3 a b c 1 = b := rfl
/-- The third coordinate of `(a, b, c)` is `c`. -/
@[simp] lemma v3_two (a b c : ℝ) : v3 a b c 2 = c := rfl

/-- A point of `ℝ³` is the point built from its three coordinates. -/
lemma v3_eta (x : E3) : v3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

/-- The squared norm of a point of `ℝ³` is the sum of the squares of its coordinates. -/
lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- A point whose coordinates have square sum `ρ²`, `ρ ≥ 0`, has norm `ρ`. -/
lemma norm_eq_of_sq (x : E3) {ρ : ℝ} (hρ : 0 ≤ ρ) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2) :
    ‖x‖ = ρ := by
  rw [← norm_sq_eq] at h
  exact (pow_left_inj₀ (norm_nonneg x) hρ two_ne_zero).1 h

/-- A point of `ℝ³` with continuous coordinates depends continuously on the parameter. -/
lemma continuous_v3 {α : Type*} [TopologicalSpace α] {a b c : α → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) : Continuous fun t => v3 (a t) (b t) (c t) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc)

/-- A point of `ℝ³` with coordinates continuous on `s` depends continuously on `s`. -/
lemma continuousOn_v3 {α : Type*} [TopologicalSpace α] {s : Set α} {a b c : α → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun t => v3 (a t) (b t) (c t)) s :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc)

/-- The scaling factor `max 1 ‖x‖` is positive. -/
lemma max_pos' (x : E3) : 0 < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)

/-- The radial retraction `ℝ³ → B³`, `x ↦ x / max 1 ‖x‖`. -/
def ret (x : E3) : B3 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (max_pos' x).le]
    rw [inv_mul_le_iff₀ (max_pos' x), mul_one]; exact le_max_right _ _⟩

/-- The radial retraction fixes the points of the closed ball. -/
lemma ret_of_norm_le {x : E3} (h : ‖x‖ ≤ 1) : (ret x : E3) = x := by
  simp [ret, max_eq_left h]

/-- The radial retraction is continuous. -/
lemma continuous_ret : Continuous ret :=
  Continuous.subtype_mk (Continuous.smul
    (Continuous.inv₀ (continuous_const.max continuous_norm) fun x => (max_pos' x).ne')
    continuous_id) _

/-- Every coordinate of a point of the closed unit ball has absolute value at most `1`. -/
lemma abs_coord_le (x : B3) (i : Fin 3) : |(x : E3) i| ≤ 1 :=
  (PiLp.norm_apply_le (x : E3) i).trans (mem_closedBall_zero_iff.1 x.2)

/-- The interior chart lands in the half-space: `x₀ + 2 ≥ 0` on the closed ball. -/
lemma coord_add_two_nonneg (x : B3) : 0 ≤ v3 ((x : E3) 0 + 2) ((x : E3) 1) ((x : E3) 2) 0 := by
  have := abs_le.1 (abs_coord_le x 0); simp only [v3_zero]; linarith

/-- The interior chart `x ↦ x + 2e₀` of `B³`, on the open ball. -/
def chartIn : OpenPartialHomeomorph B3 H3 where
  source := {x | ‖(x : E3)‖ < 1}
  target := {y | (y.1 0 - 2) ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 < 1}
  toFun x := ⟨v3 ((x : E3) 0 + 2) ((x : E3) 1) ((x : E3) 2), coord_add_two_nonneg x⟩
  invFun y := ret (v3 (y.1 0 - 2) (y.1 1) (y.1 2))
  map_source' x hx := by
    simp only [mem_ofPred_eq, v3_zero, v3_one, v3_two, add_sub_cancel_right]
    have hx' : ‖(x : E3)‖ < 1 := hx
    rw [← norm_sq_eq]; nlinarith [norm_nonneg (x : E3)]
  map_target' y hy := by
    have h : ‖v3 (y.1 0 - 2) (y.1 1) (y.1 2)‖ ^ 2 < 1 := by
      rw [norm_sq_eq]; simpa using hy
    have h1 : ‖v3 (y.1 0 - 2) (y.1 1) (y.1 2)‖ < 1 := by
      nlinarith [norm_nonneg (v3 (y.1 0 - 2) (y.1 1) (y.1 2))]
    simp only [mem_ofPred_eq]; rw [ret_of_norm_le h1.le]; exact h1
  left_inv' x hx := by
    apply Subtype.ext
    simp only [v3_zero, v3_one, v3_two, add_sub_cancel_right, v3_eta]
    exact ret_of_norm_le (mem_closedBall_zero_iff.1 x.2)
  right_inv' y hy := by
    have h : ‖v3 (y.1 0 - 2) (y.1 1) (y.1 2)‖ ^ 2 < 1 := by
      rw [norm_sq_eq]; simpa using hy
    have h1 : ‖v3 (y.1 0 - 2) (y.1 1) (y.1 2)‖ ≤ 1 := by
      nlinarith [norm_nonneg (v3 (y.1 0 - 2) (y.1 1) (y.1 2))]
    apply Subtype.ext
    simp only [ret_of_norm_le h1, v3_zero, v3_one, v3_two, sub_add_cancel]
    exact v3_eta _
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := (Continuous.subtype_mk (continuous_v3 (by fun_prop) (by fun_prop)
    (by fun_prop)) coord_add_two_nonneg).continuousOn
  continuousOn_invFun := (continuous_ret.comp (continuous_v3 (by fun_prop) (by fun_prop)
    (by fun_prop))).continuousOn

/-- The inverse of the boundary chart: `y ↦ (1 - y₀) σ_s⁻¹(y₁, y₂)`, `σ_s⁻¹` the inverse
stereographic projection of `S²` from `s e₀`. -/
def bdInv (s : ℝ) (y : E3) : E3 :=
  v3 ((1 - y 0) * (s * (y 1 ^ 2 + y 2 ^ 2 - 1) / (y 1 ^ 2 + y 2 ^ 2 + 1)))
    ((1 - y 0) * (2 * y 1 / (y 1 ^ 2 + y 2 ^ 2 + 1)))
    ((1 - y 0) * (2 * y 2 / (y 1 ^ 2 + y 2 ^ 2 + 1)))

/-- For `s = ±1`, the inverse boundary chart sends `y` to a point of squared norm `(1 - y₀)²`. -/
lemma bdInv_sq {s : ℝ} (hs : s * s = 1) (y : E3) :
    bdInv s y 0 ^ 2 + bdInv s y 1 ^ 2 + bdInv s y 2 ^ 2 = (1 - y 0) ^ 2 := by
  have hq : 0 < y 1 ^ 2 + y 2 ^ 2 + 1 := by positivity
  simp only [bdInv, v3_zero, v3_one, v3_two]
  field_simp
  linear_combination (1 - y 0) ^ 2 * (y 1 ^ 2 + y 2 ^ 2 - 1) ^ 2 * hs

/-- For `s = ±1` and `y₀ ≤ 1`, the inverse boundary chart sends `y` to a point of norm `1 - y₀`. -/
lemma norm_bdInv {s : ℝ} (hs : s * s = 1) {y : E3} (hy : y 0 ≤ 1) : ‖bdInv s y‖ = 1 - y 0 :=
  norm_eq_of_sq _ (by linarith) (bdInv_sq hs y)

/-- The inverse boundary chart is continuous on all of `ℝ³`. -/
lemma continuous_bdInv (s : ℝ) : Continuous (bdInv s) :=
  continuous_v3 (by fun_prop (disch := intros; positivity))
    (by fun_prop (disch := intros; positivity)) (by fun_prop (disch := intros; positivity))

/-- The boundary chart lands in the half-space: `1 - ‖x‖ ≥ 0` on the closed ball. -/
lemma one_sub_norm_nonneg (x : B3) (b c : ℝ) : 0 ≤ v3 (1 - ‖(x : E3)‖) b c 0 := by
  have := mem_closedBall_zero_iff.1 x.2; simp only [v3_zero]; linarith

/-- The boundary chart `x ↦ (1 - ‖x‖, σ_s(x / ‖x‖))` of `B³` on `{½ < ‖x‖, s x₀ < ‖x‖}`, `σ_s` the
stereographic projection of `S²` from `s e₀` (`s = ±1`). -/
def chartBd (s : ℝ) (hs : s * s = 1) : OpenPartialHomeomorph B3 H3 where
  source := {x | 1 / 2 < ‖(x : E3)‖ ∧ s * (x : E3) 0 < ‖(x : E3)‖}
  target := {y | y.1 0 < 1 / 2}
  toFun x := ⟨v3 (1 - ‖(x : E3)‖) ((x : E3) 1 / (‖(x : E3)‖ - s * (x : E3) 0))
    ((x : E3) 2 / (‖(x : E3)‖ - s * (x : E3) 0)), one_sub_norm_nonneg x _ _⟩
  invFun y := ret (bdInv s y.1)
  map_source' x hx := by
    have hx' : 1 / 2 < ‖(x : E3)‖ := hx.1
    change 1 - ‖(x : E3)‖ < 1 / 2; linarith
  map_target' y hy := by
    have hy' : y.1 0 < 1 / 2 := hy
    have h0 : 0 ≤ y.1 0 := y.2
    have hn := norm_bdInv hs (y := y.1) (by linarith)
    have hq : 0 < y.1 1 ^ 2 + y.1 2 ^ 2 + 1 := by positivity
    change 1 / 2 < ‖(ret (bdInv s y.1) : E3)‖ ∧
      s * (ret (bdInv s y.1) : E3) 0 < ‖(ret (bdInv s y.1) : E3)‖
    rw [ret_of_norm_le (by rw [hn]; linarith), hn]
    refine ⟨by linarith, ?_⟩
    have e : s * bdInv s y.1 0 = (1 - y.1 0) *
        ((y.1 1 ^ 2 + y.1 2 ^ 2 - 1) / (y.1 1 ^ 2 + y.1 2 ^ 2 + 1)) := by
      simp only [bdInv, v3_zero]; rw [mul_div_assoc]
      linear_combination (1 - y.1 0) * ((y.1 1 ^ 2 + y.1 2 ^ 2 - 1) /
        (y.1 1 ^ 2 + y.1 2 ^ 2 + 1)) * hs
    rw [e]
    have hlt : (y.1 1 ^ 2 + y.1 2 ^ 2 - 1) / (y.1 1 ^ 2 + y.1 2 ^ 2 + 1) < 1 := by
      rw [div_lt_one hq]; linarith
    nlinarith
  left_inv' x hx := by
    obtain ⟨hr, hd⟩ := hx
    have hd' : 0 < ‖(x : E3)‖ - s * (x : E3) 0 := sub_pos.2 hd
    have hdne := hd'.ne'
    have hr2 : (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = ‖(x : E3)‖ ^ 2 :=
      (norm_sq_eq _).symm
    have hx1 : ‖(x : E3)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    apply Subtype.ext
    change (ret (bdInv s (v3 (1 - ‖(x : E3)‖) ((x : E3) 1 / (‖(x : E3)‖ - s * (x : E3) 0))
      ((x : E3) 2 / (‖(x : E3)‖ - s * (x : E3) 0)))) : E3) = x
    rw [ret_of_norm_le]
    swap
    · rw [norm_bdInv hs (by simp only [v3_zero]; linarith)]
      simp only [v3_zero]; linarith
    have key2 : (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 + (‖(x : E3)‖ - s * (x : E3) 0) ^ 2 =
        2 * ‖(x : E3)‖ * (‖(x : E3)‖ - s * (x : E3) 0) := by
      linear_combination hr2 + (x : E3) 0 ^ 2 * hs
    have key : ‖(x : E3)‖ * s * ((x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 -
        (‖(x : E3)‖ - s * (x : E3) 0) ^ 2) =
        (x : E3) 0 * ((x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 + (‖(x : E3)‖ - s * (x : E3) 0) ^ 2) := by
      linear_combination (‖(x : E3)‖ * s - (x : E3) 0) * hr2 -
        ((x : E3) 0 ^ 3 - 2 * ‖(x : E3)‖ ^ 2 * (x : E3) 0 + ‖(x : E3)‖ * s * (x : E3) 0 ^ 2) * hs
    refine Eq.trans ?_ (v3_eta (x : E3))
    simp only [bdInv, v3_zero, v3_one, v3_two, sub_sub_cancel]
    congr 1
    · field_simp
      linear_combination key
    · field_simp
      linear_combination (-(x : E3) 1) * key2
    · field_simp
      linear_combination (-(x : E3) 2) * key2
  right_inv' y hy := by
    have hy' : y.1 0 < 1 / 2 := hy
    have h0 : 0 ≤ y.1 0 := y.2
    have hn := norm_bdInv hs (y := y.1) (by linarith)
    have hq : 0 < y.1 1 ^ 2 + y.1 2 ^ 2 + 1 := by positivity
    have hρ : 0 < 1 - y.1 0 := by linarith
    apply Subtype.ext
    change v3 (1 - ‖(ret (bdInv s y.1) : E3)‖) _ _ = y.1
    rw [ret_of_norm_le (by rw [hn]; linarith), hn]
    have hden : 1 - y.1 0 - s * bdInv s y.1 0 =
        2 * (1 - y.1 0) / (y.1 1 ^ 2 + y.1 2 ^ 2 + 1) := by
      simp only [bdInv, v3_zero]
      field_simp
      linear_combination (1 - (y.1 1 ^ 2 + y.1 2 ^ 2)) * hs
    rw [hden]
    ext i; fin_cases i
    · simp
    · simp only [bdInv, v3_one]; field_simp; rfl
    · simp only [bdInv, v3_two]; field_simp; rfl
  open_source := by
    have h1 : IsOpen {x : B3 | 1 / 2 < ‖(x : E3)‖} := isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {x : B3 | s * (x : E3) 0 < ‖(x : E3)‖} := isOpen_lt (by fun_prop) (by fun_prop)
    exact h1.inter h2
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    refine (Topology.IsInducing.subtypeVal (t := {x : E3 | 0 ≤ x 0})).continuousOn_iff.2 ?_
    change ContinuousOn (fun x : B3 => v3 (1 - ‖(x : E3)‖)
      ((x : E3) 1 / (‖(x : E3)‖ - s * (x : E3) 0)) ((x : E3) 2 / (‖(x : E3)‖ - s * (x : E3) 0))) _
    have hd : ∀ x ∈ {x : B3 | 1 / 2 < ‖(x : E3)‖ ∧ s * (x : E3) 0 < ‖(x : E3)‖},
        ‖(x : E3)‖ - s * (x : E3) 0 ≠ 0 := fun x hx => (sub_pos.2 hx.2).ne'
    exact continuousOn_v3 (by fun_prop) ((by fun_prop : Continuous _).continuousOn.div
      (by fun_prop : Continuous _).continuousOn hd)
      ((by fun_prop : Continuous _).continuousOn.div (by fun_prop : Continuous _).continuousOn hd)
  continuousOn_invFun := (continuous_ret.comp ((continuous_bdInv s).comp
    continuous_subtype_val)).continuousOn

/-- The preferred chart at `x ∈ B³`: the interior chart on the open ball, else the boundary chart
from the pole `e₀` (if `x₀ ≤ 0`) or `-e₀` (if `x₀ > 0`). -/
def ballChartAt (x : B3) : OpenPartialHomeomorph B3 H3 :=
  if ‖(x : E3)‖ < 1 then chartIn
  else if (x : E3) 0 ≤ 0 then chartBd 1 (by norm_num) else chartBd (-1) (by norm_num)

/-- The closed unit ball of `ℝ³` is a topological 3-manifold with boundary. -/
local instance ballChartedSpace : ChartedSpace H3 B3 where
  atlas := {chartIn, chartBd 1 (by norm_num), chartBd (-1) (by norm_num)}
  chartAt := ballChartAt
  mem_chart_source x := by
    have hx : ‖(x : E3)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    unfold ballChartAt
    split_ifs with h1 h2
    · exact h1
    · have : ‖(x : E3)‖ = 1 := le_antisymm hx (not_lt.1 h1)
      exact ⟨by rw [this]; norm_num, by rw [this]; linarith⟩
    · have : ‖(x : E3)‖ = 1 := le_antisymm hx (not_lt.1 h1)
      exact ⟨by rw [this]; norm_num, by rw [this]; linarith⟩
  chart_mem_atlas x := by
    unfold ballChartAt
    split_ifs <;> simp

/-- A point of `B³` lies on the manifold boundary exactly when it has norm `1`. -/
lemma mem_boundary_iff (x : B3) : x ∈ (𝓡∂ 3).boundary B3 ↔ ‖(x : E3)‖ = 1 := by
  have hx : ‖(x : E3)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  change extChartAt (𝓡∂ 3) x x ∈ frontier (range (𝓡∂ 3)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_coe]
  change 0 = (ballChartAt x x).1 0 ↔ _
  unfold ballChartAt
  split_ifs with h1 h2
  · change 0 = (x : E3) 0 + 2 ↔ _
    have := abs_le.1 (abs_coord_le x 0)
    constructor <;> intro h <;> linarith
  · change 0 = 1 - ‖(x : E3)‖ ↔ _
    constructor <;> intro h <;> linarith
  · change 0 = 1 - ‖(x : E3)‖ ↔ _
    constructor <;> intro h <;> linarith

/-- The inclusion `S² ↪ B³` of the unit sphere into the closed unit ball. -/
def sphereIncl : C(sphere (0 : E3) 1, B3) :=
  ⟨fun p => ⟨p.1, sphere_subset_closedBall p.2⟩, by fun_prop⟩

/-- The inclusion of the unit sphere into the closed unit ball is a closed embedding. -/
lemma isClosedEmbedding_sphereIncl : Topology.IsClosedEmbedding sphereIncl :=
  sphereIncl.continuous.isClosedEmbedding fun _ _ h =>
    Subtype.ext (congrArg Subtype.val h : _)

/-- The unit sphere is exactly the manifold boundary of the closed unit ball. -/
lemma range_sphereIncl : range sphereIncl = (𝓡∂ 3).boundary B3 := by
  ext x
  rw [mem_boundary_iff]
  constructor
  · rintro ⟨p, rfl⟩; exact mem_sphere_zero_iff_norm.1 p.2
  · intro h; exact ⟨⟨x.1, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩

end ClosedBallThree
