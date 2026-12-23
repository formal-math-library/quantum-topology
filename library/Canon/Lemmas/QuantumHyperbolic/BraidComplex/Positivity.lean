/-
A tetrahedron of the complex of a closed braid near the south pole of the sphere.
-/
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Bijective
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Signs
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Triangulation
import Canon.Lemmas.QuantumHyperbolic.InteriorSign
import Canon.Lemmas.QuantumHyperbolic.SouthFrame

/-!
# The positive tetrahedra of a closed braid complex

The tetrahedron on the inner side of an edge of the last slot has the middle of its edge of the
poles at the south pole.  In stereographic coordinates it is homotopic, off a point near the south
pole on the boundary, to a linear tetrahedron, which fixes its sign.

## Main definitions

* `QuantumHyperbolic.BraidComplex.centreMatrix`: the linear tetrahedron at an edge.

## Main results

* `QuantumHyperbolic.BraidComplex.isPositive_dTriangulation_iff`: the positive tetrahedra are
  those with `isPos`.
-/

noncomputable section

open Real Set Metric Matrix AlgebraicTopology TuraevViro

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The turn by an angle about the last axis. -/
def axisTurn (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos α, -sin α, 0; sin α, cos α, 0; 0, 0, 1]

/-- The angle of the middle of an edge. -/
def midAngle (e : Edge w) : ℝ := timeAngle w (edgeTime w e (1 / 2))

/-- `1` where the vertices at the ends of an edge come in the order source, target. -/
def orderSign (e : Edge w) : ℝ := if reversed w e then -1 else 1

/-- The linear tetrahedron at an edge of the last slot: the poles up and down behind the pole,
the two ends ahead. -/
def centreMatrix (e : Edge w) : Matrix (Fin 3) (Fin 3) ℝ :=
  axisTurn (midAngle w e) * !![-1, 1, 1; 0, -orderSign w e, orderSign w e; -1, 0, 0]

/-- The weights at the two ends, in the order source, target. -/
def endWeights (e : Edge w) (x : Fin 4 → ℝ) : Fin 3 → ℝ := sourceFirst w e ![0, x 2, x 3]

variable {w}

/-- The sign of the linear tetrahedron. -/
theorem det_centreMatrix (e : Edge w) : (centreMatrix w e).det = -2 * orderSign w e := by
  have h1 : (axisTurn (midAngle w e)).det = 1 := by
    simp [axisTurn, Matrix.det_fin_three]
    linear_combination cos_sq_add_sin_sq (midAngle w e)
  rw [centreMatrix, det_mul, h1, one_mul]
  simp [Matrix.det_fin_three]
  ring

/-- Turning by the sum of angles. -/
theorem axisTurn_mulVec_polar (α β c z : ℝ) :
    axisTurn α *ᵥ ![c * cos β, c * sin β, z] = ![c * cos (α + β), c * sin (α + β), z] := by
  funext i
  fin_cases i <;> simp [axisTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cos_add,
    sin_add] <;>
    ring

/-- A turn keeps apart. -/
theorem axisTurn_mulVec_injective (α : ℝ) : Function.Injective fun v => axisTurn α *ᵥ v := by
  intro u v h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [axisTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  funext i
  fin_cases i
  · show u 0 = v 0
    linear_combination cos α * h0 + sin α * h1 - (u 0 - v 0) * cos_sq_add_sin_sq α
  · show u 1 = v 1
    linear_combination cos α * h1 - sin α * h0 - (u 1 - v 1) * cos_sq_add_sin_sq α
  · exact h2

/-- The place along an edge by the weights of its two ends. -/
theorem middleWall_bounds (k₀ k₁ : Bool) {y : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3))
    (hpos : 0 < y 1 + y 2) :
    (y 2 ≤ y 1 → (middleWall k₀ k₁ y).1 ≤ 5 / 8) ∧ (y 1 ≤ y 2 → 3 / 8 ≤ (middleWall k₀ k₁ y).1) ∧
      (y 1 = 0 → 3 / 4 ≤ (middleWall k₀ k₁ y).1) ∧ (y 2 = 0 → (middleWall k₀ k₁ y).1 ≤ 1 / 4) := by
  obtain ⟨a, p1, p2, hsum⟩ := stdSimplex_three hy
  obtain ⟨m0, m0'⟩ := margin_mem k₀ a (by linarith)
  obtain ⟨m1, m1'⟩ := margin_mem k₁ a (by linarith)
  simp only [middleWall, show 1 - y 0 = y 1 + y 2 by linarith]
  set W := 1 - margin k₀ (y 0) - margin k₁ (y 0) with hW
  have hσ : y 2 / (y 1 + y 2) * (y 1 + y 2) = y 2 := div_mul_cancel₀ _ hpos.ne'
  set σ := y 2 / (y 1 + y 2)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [show σ ≤ 1 / 2 by nlinarith]
  · nlinarith [show 1 / 2 ≤ σ by nlinarith]
  · nlinarith [show 1 ≤ σ by nlinarith]
  · nlinarith [show σ ≤ 0 by nlinarith]

variable (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)

include hgen in
/-- The inner tetrahedron of an edge of the last slot is in the central face. -/
theorem tetFace_centre {e : Edge w} (he : slot w (source w e) + 1 = n) :
    tetFace w (.inr (e, true)) = .inr true := by
  rcases tetFace_lane hgen (e, true) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨s, hs, -⟩
  · simp [laneStrip] at h
  · exact h
  · have := gen_succ_lt s
    simp [laneStrip] at hs
    omega

include hgen in
/-- A point on a ray in the inner tetrahedron of an edge of the last slot, by its height, angle
and colatitude. -/
theorem exists_columnPoint_centre {e : Edge w} (he : slot w (source w e) + 1 = n) (z : Bool)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) {y : Fin 3 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 3)) :
    ∃ C, -1 ≤ C ∧ C < 1 ∧
      ((columnPoint (chart w (tetFace w (.inr (e, true)))) (chart_apply_two _)
          (μ • tetTriangle w (.inr (e, true)) z y)).1).ofLp =
        ![√(1 - (μ * (tetTriangle w (.inr (e, true)) z y).1) ^ 2) * (√(1 - C ^ 2) *
            cos (timeAngle w (edgeTime w e (wallCoord w (.inr (e, true)) z y).1))),
          √(1 - (μ * (tetTriangle w (.inr (e, true)) z y).1) ^ 2) * (√(1 - C ^ 2) *
            sin (timeAngle w (edgeTime w e (wallCoord w (.inr (e, true)) z y).1))),
          μ * (tetTriangle w (.inr (e, true)) z y).1,
          √(1 - (μ * (tetTriangle w (.inr (e, true)) z y).1) ^ 2) * C] ∧
      (μ * (1 - |(tetTriangle w (.inr (e, true)) z y).1|) = 0 → C = -1) ∧
      (0 < μ → |(tetTriangle w (.inr (e, true)) z y).1| < 1 → -1 < C) := by
  have hF := tetFace_centre hgen he
  have hw : 0 < w.length := e.1.pos
  have hn : 0 < n := by omega
  have hL : (0 : ℝ) < w.length := by exact_mod_cast hw
  obtain ⟨hs, hA0, hA1⟩ := wallCoord_mem (.inr (e, true)) z hy
  set s := (wallCoord w (.inr (e, true)) z y).1 with hsdef
  set A := (wallCoord w (.inr (e, true)) z y).2 with hAdef
  set H := (tetTriangle w (.inr (e, true)) z y).1 with hH
  have hH1 : |H| ≤ 1 := by
    linarith [norm_tetTriangle (.inr (e, true)) z hy,
      norm_nonneg (tetTriangle w (.inr (e, true)) z y).2]
  set α := timeAngle w (edgeTime w e s) with hα
  have hlane : lanePlace w (e, true) s = Complex.exp (α * Complex.I) := by
    rw [lanePlace, hF]
  have hsnd : (tetTriangle w (.inr (e, true)) z y).2 = (1 - |H|) • Complex.exp (α * Complex.I) := by
    rw [← hlane, hH, tetTriangle_eq]
    rfl
  set Z := μ * H with hZ
  have hZ1 : |Z| ≤ 1 := by
    rw [hZ, abs_mul, abs_of_nonneg hμ0]
    exact mul_le_one₀ hμ1 (abs_nonneg _) hH1
  have hZH : 1 - |Z| = 1 - μ * |H| := by rw [hZ, abs_mul, abs_of_nonneg hμ0]
  set r := (1 - |Z|)⁻¹ * (μ * (1 - |H|)) with hr
  have hr0 : 0 ≤ r :=
    mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hZ1)) (mul_nonneg hμ0 (sub_nonneg.2 hH1))
  have hr1 : r ≤ 1 := inv_mul_le_one_of_le₀ (by rw [hZH]; nlinarith) (sub_nonneg.2 hZ1)
  set v : ℂ := r • Complex.exp (α * Complex.I) with hv
  have hnv : ‖v‖ = r := by
    rw [hv, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hr0]
  set C := polarColat w true v with hC
  have hm : polarSlot (n := n) true < n := by simp [polarSlot]; omega
  obtain ⟨sc0, sc1⟩ := abs_lt.1 (abs_slotColat_lt_one (w := w) hm (polarTime w v))
  have hC' : C = -1 + r * (1 + slotColat w (polarSlot (n := n) true) (polarTime w v)) := by
    simp [hC, polarColat, polarSign, hnv]; ring
  have hC0 : -1 ≤ C := by rw [hC']; nlinarith
  have hC1 : C < 1 := by rw [hC']; nlinarith
  have hq : √(1 - Z ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hD : 0 < 1 - √(1 - Z ^ 2) * C := by
    rcases le_or_gt C 0 with h | h
    · nlinarith [Real.sqrt_nonneg (1 - Z ^ 2)]
    · nlinarith [Real.sqrt_nonneg (1 - Z ^ 2)]
  obtain ⟨z0, z1⟩ := abs_le.1 hZ1
  have hp : ((columnPoint (chart w (tetFace w (.inr (e, true)))) (chart_apply_two _)
      (μ • tetTriangle w (.inr (e, true)) z y)).1).ofLp =
      ![√(1 - Z ^ 2) * (√(1 - C ^ 2) * cos α), √(1 - Z ^ 2) * (√(1 - C ^ 2) * sin α), Z,
        √(1 - Z ^ 2) * C] := by
    have hd : (1 - |Z|)⁻¹ • (μ • (tetTriangle w (.inr (e, true)) z y).2) = v := by
      rw [hsnd, smul_smul, smul_smul, hv, hr, mul_assoc]
    have ht : timeAngle w (polarTime w v) = v.arg := by
      unfold timeAngle polarTime
      field_simp
    have htrig : √(1 - C ^ 2) * cos v.arg = √(1 - C ^ 2) * cos α ∧
        √(1 - C ^ 2) * sin v.arg = √(1 - C ^ 2) * sin α := by
      rcases hr0.eq_or_lt with h | h
      · have : C = -1 := by rw [hC', ← h]; ring
        simp [this]
      · have hv0 : v ≠ 0 := norm_pos_iff.1 (hnv ▸ h)
        rw [Complex.cos_arg hv0, Complex.sin_arg, hnv, hv, Complex.smul_re, Complex.smul_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, smul_eq_mul, smul_eq_mul,
          mul_div_cancel_left₀ _ h.ne', mul_div_cancel_left₀ _ h.ne']
        exact ⟨rfl, rfl⟩
    funext i
    simp only [columnPoint, joinVec, hF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← hH, ← hZ, hd,
      min_eq_left z1, max_eq_right z0, chart, diagramPoint, suspensionPoint, suspensionVec, ← hC,
      min_eq_left hC1.le, max_eq_right hC0, ht]
    fin_cases i <;> simp [htrig]
  refine ⟨C, hC0, hC1, hp, fun h => by rw [hC', hr, h]; simp, fun h hlt => ?_⟩
  have hrpos : 0 < r :=
    mul_pos (inv_pos.2 (by rw [hZH]; nlinarith)) (mul_pos h (sub_pos.2 hlt))
  rw [hC']
  nlinarith

include hgen in
/-- **Stereographic coordinates of the inner tetrahedron of an edge of the last slot**: a distance
from the axis, a height and the angle of a place along the edge, fixed by the weights of its
ends. -/
theorem exists_polar {e : Edge w} (he : slot w (source w e) + 1 = n) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    (tetPoint w (.inr (e, true)) x).1 3 < 1 ∧
    ∃ c k Z s : ℝ, 0 ≤ c ∧ 0 < k ∧ s ∈ Icc (0 : ℝ) 1 ∧
      (Knot.stereoProj (tetPoint w (.inr (e, true)) x).1).ofLp =
        ![c * cos (timeAngle w (edgeTime w e s)), c * sin (timeAngle w (edgeTime w e s)), k * Z] ∧
      (x 2 = 0 → x 3 = 0 → c = 0 ∧ Z = x 0 - x 1) ∧
      (coneRadius x = 1 → 0 < x 2 + x 3 → 0 < c) ∧
      (0 < x 2 + x 3 → ∃ k₀ k₁ : Bool, ∃ y ∈ stdSimplex ℝ (Fin 3), 0 < y 1 + y 2 ∧
        s = (middleWall k₀ k₁ y).1 ∧
        ∃ μ, 0 < μ ∧ endWeights w e x 1 = μ * y 1 ∧ endWeights w e x 2 = μ * y 2) := by
  obtain ⟨μ, z, y, hμ0, hμ1, hy, rfl⟩ := exists_coneVec hx
  obtain ⟨C, hC0, hC1, hp, hCr, hCμ⟩ := exists_columnPoint_centre hgen he z hμ0 hμ1 hy
  rw [tetPoint_coneVec hgen _ hμ0 z hy]
  obtain ⟨hs, hA0, hA1⟩ := wallCoord_mem (.inr (e, true)) z hy
  set s := (wallCoord w (.inr (e, true)) z y).1 with hsdef
  set A := (wallCoord w (.inr (e, true)) z y).2 with hAdef
  set H := (tetTriangle w (.inr (e, true)) z y).1 with hH
  set Z := μ * H with hZ
  set α := timeAngle w (edgeTime w e s) with hα
  have hq : √(1 - Z ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hD : 0 < 1 - √(1 - Z ^ 2) * C := by
    rcases le_or_gt C 0 with h | h
    · nlinarith [Real.sqrt_nonneg (1 - Z ^ 2)]
    · nlinarith [Real.sqrt_nonneg (1 - Z ^ 2)]
  constructor
  · rw [hp]
    simp
    linarith
  refine ⟨√(1 - Z ^ 2) * √(1 - C ^ 2) / (1 - √(1 - Z ^ 2) * C), (1 - √(1 - Z ^ 2) * C)⁻¹,
    Z, s, by positivity, inv_pos.2 hD, hs, ?_, ?_, ?_, ?_⟩
  · rw [Knot.stereoProj]
    funext i
    simp only [PiLp.smul_apply, smul_eq_mul, hp]
    fin_cases i <;> simp <;> ring
  · intro h2 h3
    have h2' : μ * y 1 = 0 := h2
    have h3' : μ * y 2 = 0 := h3
    have hsum := (stdSimplex_three hy).2.2.2
    rcases eq_or_ne μ 0 with rfl | hμ
    · have : C = -1 := hCr (by simp)
      refine ⟨by simp [this], ?_⟩
      cases z <;> simp [hZ, coneVec]
    · have hy1 := (mul_eq_zero.1 h2').resolve_left hμ
      have hy2 := (mul_eq_zero.1 h3').resolve_left hμ
      have hy0 : y 0 = 1 := by linarith
      have hHz : H = poleValue z := by
        rw [hH, tetTriangle_eq, halfWall_top _ _ (le_antisymm hA1 (hy0 ▸ le_wallCoord _ z hy))]
      have : C = -1 := hCr (by simp [hHz, abs_poleValue])
      refine ⟨by simp [this], ?_⟩
      cases z <;> simp [hZ, hHz, coneVec, poleValue, hy0]
  · intro hrad hpos
    have hμ : μ = 1 := by
      have : coneRadius (coneVec μ z y) = μ := by
        have := mul_nonneg hμ0 (hy.1 0)
        cases z <;> simp [coneRadius, coneVec, this] <;> ring
      linarith
    have hpos' : 0 < μ * y 1 + μ * y 2 := hpos
    have hAlt : A < 1 := by
      refine lt_of_le_of_ne hA1 fun h => ?_
      have := eq_pole_of_wallCoord (.inr (e, true)) z hy h
      simp [this] at hpos'
    have hHlt : |H| < 1 := by
      rw [hH, tetTriangle_eq]
      exact (halfWall_place _ z hA0 hAlt).1
    have hZH' : Z = H := by rw [hZ, hμ, one_mul]
    have h1 : 0 < 1 - Z ^ 2 := by
      rw [hZH']; nlinarith [abs_lt.1 hHlt]
    have h2 : 0 < 1 - C ^ 2 := by nlinarith [hCμ (hμ.symm ▸ one_pos) hHlt]
    exact div_pos (mul_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2)) hD
  · intro hpos
    have hpos' : 0 < μ * y 1 + μ * y 2 := hpos
    have hμ : 0 < μ := lt_of_le_of_ne hμ0 fun h => by simp [← h] at hpos'
    have hlt : 0 < sourceFirst w e y 1 + sourceFirst w e y 2 := by
      have e0 := sourceFirst_zero e y
      have := (stdSimplex_three (sourceFirst_mem e hy)).2.2.2
      have := (stdSimplex_three hy).2.2.2
      nlinarith
    have hse : s = (middleWall (hasCorner w z (source w e)) (hasCorner w z (target w e))
        (sourceFirst w e y)).1 := hsdef.trans (by simp only [wallCoord])
    refine ⟨hasCorner w z (source w e), hasCorner w z (target w e), sourceFirst w e y,
      sourceFirst_mem e hy, hlt, hse, μ, hμ, ?_, ?_⟩ <;>
      unfold endWeights sourceFirst <;> cases reversed w e <;>
      simp [coneVec]

include hgen in
/-- The angle about the axis stays within half a turn of the middle, on the sides of the ends. -/
theorem exists_angle {e : Edge w} (he : slot w (source w e) + 1 = n) {x : Fin 4 → ℝ}
    (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    ∃ c k Z β : ℝ, 0 ≤ c ∧ 0 < k ∧
      (Knot.stereoProj (tetPoint w (.inr (e, true)) x).1).ofLp =
        axisTurn (midAngle w e) *ᵥ ![c * cos β, c * sin β, k * Z] ∧
      (x 2 = 0 → x 3 = 0 → c = 0 ∧ Z = x 0 - x 1) ∧
      (coneRadius x = 1 → 0 < x 2 + x 3 → 0 < c) ∧
      (0 < x 2 + x 3 → |β| ≤ π ∧
        (endWeights w e x 2 ≤ endWeights w e x 1 → β ≤ π / 4) ∧
        (endWeights w e x 1 ≤ endWeights w e x 2 → -(π / 4) ≤ β) ∧
        (endWeights w e x 1 = 0 → 0 < β) ∧ (endWeights w e x 2 = 0 → β < 0)) := by
  obtain ⟨-, c, k, Z, s, hc, hk, hs, hG, hax, hrim, hmid⟩ := exists_polar hgen he hx
  refine ⟨c, k, Z, timeAngle w (edgeTime w e s) - midAngle w e, hc, hk, ?_, hax, hrim, ?_⟩
  · rw [axisTurn_mulVec_polar, add_sub_cancel, hG]
  intro hpos
  obtain ⟨k₀, k₁, y, hy, hy12, hse, μ, hμ, e1, e2⟩ := hmid hpos
  obtain ⟨b1, b2, b3, b4⟩ := middleWall_bounds k₀ k₁ hy hy12
  rw [← hse] at b1 b2 b3 b4
  set Δ := 2 * π * offset w e / w.length with hΔdef
  have hL : (0 : ℝ) < w.length := by exact_mod_cast e.1.pos
  have hΔ : 0 < Δ ∧ Δ ≤ 2 * π := by
    have h1 : (1 : ℝ) ≤ offset w e := by exact_mod_cast one_le_offset w e
    have h2 : (offset w e : ℝ) ≤ w.length := by exact_mod_cast offset_le w e
    refine ⟨by positivity, ?_⟩
    rw [hΔdef, div_le_iff₀ hL]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hβ : timeAngle w (edgeTime w e s) - midAngle w e = Δ * (s - 1 / 2) := by
    rw [hΔdef, midAngle, timeAngle, timeAngle, edgeTime, edgeTime]
    field_simp
    ring
  rw [hβ, e1, e2]
  refine ⟨abs_le.2 ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩
  · nlinarith [b1 (le_of_mul_le_mul_left h hμ)]
  · nlinarith [b2 (le_of_mul_le_mul_left h hμ)]
  · nlinarith [b3 ((mul_eq_zero.1 h).resolve_left hμ.ne')]
  · nlinarith [b4 ((mul_eq_zero.1 h).resolve_left hμ.ne')]

/-- The linear tetrahedron at an edge, by its turned coordinates. -/
theorem linearSimplex_centreMatrix (e : Edge w) (x : stdSimplex ℝ (Fin 4)) :
    linearSimplex (centreMatrix w e) x = axisTurn (midAngle w e) *ᵥ
      ![x.1 2 + x.1 3 - (x.1 0 + x.1 1), endWeights w e x.1 2 - endWeights w e x.1 1,
        x.1 0 - x.1 1] := by
  show centreMatrix w e *ᵥ ![x.1 1 - x.1 0, x.1 2 - x.1 0, x.1 3 - x.1 0] = _
  rw [centreMatrix, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  unfold orderSign endWeights sourceFirst
  fin_cases i <;> cases reversed w e <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The two weights at the ends are those at the last two places. -/
theorem endWeights_add (e : Edge w) (x : Fin 4 → ℝ) :
    endWeights w e x 1 + endWeights w e x 2 = x 2 + x 3 := by
  unfold endWeights sourceFirst
  cases reversed w e <;> simp [add_comm]

/-- The weights at the ends are not negative, and one is zero with one at the last two places. -/
theorem endWeights_of_face (e : Edge w) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    (0 ≤ endWeights w e x 1 ∧ 0 ≤ endWeights w e x 2) ∧
      (x 2 = 0 ∨ x 3 = 0 → endWeights w e x 1 = 0 ∨ endWeights w e x 2 = 0) := by
  unfold endWeights sourceFirst
  cases reversed w e <;> simp [hx.1 2, hx.1 3, or_comm]

/-- The forward and sideways coordinates on the way from a point to the linear tetrahedron. -/
theorem planar_ne {c β σ t f p : ℝ} (hc : 0 ≤ c) (hc0 : t = 0 → 0 < c) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hσ : 0 < σ) (hβ : |β| ≤ π) (hf : f = (1 - t) * (c * cos β) + t * σ) {d : ℝ}
    (hd1 : d ≤ 0 → β ≤ π / 4) (hd2 : 0 ≤ d → -(π / 4) ≤ β)
    (hp : p = (1 - t) * (c * sin β) + t * d) : f ≠ 0 ∨ p ≠ 0 := by
  by_contra h
  simp only [ne_eq, not_or, not_not] at h
  obtain ⟨hf0, hp0⟩ := h
  rcases ht0.eq_or_lt with rfl | ht
  · have hc' := hc0 rfl
    have h1 : cos β = 0 := by
      rw [hf] at hf0; simpa [hc'.ne'] using hf0
    have h2 : sin β = 0 := by
      rw [hp] at hp0; simpa [hc'.ne'] using hp0
    have := sin_sq_add_cos_sq β
    rw [h1, h2] at this
    norm_num at this
  obtain ⟨b0, b1⟩ := abs_le.1 hβ
  rcases le_or_gt |β| (π / 2) with hb | hb
  · have hcos := cos_nonneg_of_mem_Icc (x := β) ⟨(abs_le.1 hb).1, (abs_le.1 hb).2⟩
    have : 0 < f := by
      rw [hf]
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (mul_nonneg hc hcos), mul_pos ht hσ]
    linarith
  rcases lt_or_ge 0 β with hpos | hneg
  · rw [abs_of_pos hpos] at hb
    have hd : 0 < d := not_le.1 fun h => by linarith [hd1 h, pi_pos]
    have := sin_nonneg_of_nonneg_of_le_pi hpos.le b1
    have : 0 < p := by
      rw [hp]
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) (mul_nonneg hc this), mul_pos ht hd]
    linarith
  · rw [abs_of_nonpos hneg] at hb
    have hd : d < 0 := not_le.1 fun h => by linarith [hd2 h, pi_pos]
    have := sin_nonpos_of_nonpos_of_neg_pi_le hneg b0
    have : p < 0 := by
      rw [hp]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1)
        (mul_nonpos_of_nonneg_of_nonpos hc this), mul_neg_of_pos_of_neg ht hd]
    linarith

/-- A planar vector turned is `0` or on the middle half plane only with its coordinates. -/
theorem axisTurn_eq_middle {α f p z a b : ℝ}
    (h : axisTurn α *ᵥ ![f, p, z] = axisTurn α *ᵥ ![a, 0, b]) :
    f = a ∧ p = 0 := by
  have e := axisTurn_mulVec_injective α h
  exact ⟨congrFun e 0, congrFun e 1⟩

/-- A turned vector is `0` only for coordinates `0`. -/
theorem axisTurn_eq_zero {α f p z : ℝ} (h : axisTurn α *ᵥ ![f, p, z] = 0) :
    f = 0 ∧ p = 0 ∧ z = 0 := by
  have e := axisTurn_mulVec_injective α (a₁ := ![f, p, z]) (a₂ := 0) (by simpa using h)
  exact ⟨congrFun e 0, congrFun e 1, congrFun e 2⟩

include hgen in
/-- **The inner tetrahedron is the linear one near the south pole**, up to a homotopy off the
middle half plane near the pole on the boundary. -/
theorem exists_homotopy {e : Edge w} (he : slot w (source w e) + 1 = n) :
    ∃ (G : C(stdSimplex ℝ (Fin 4), Fin 3 → ℝ))
      (H₁ H₂ : C(stdSimplex ℝ (Fin 4) × unitInterval, Fin 3 → ℝ)) (δ : ℝ), 0 < δ ∧
      (∀ x, southChart (G x) = tetPoint w (.inr (e, true)) x.1) ∧
      (∀ x, G x = (Knot.stereoProj (tetPoint w (.inr (e, true)) x.1).1).ofLp) ∧
      (∀ x, H₁ (x, 0) = G x) ∧ (∀ x, H₂ (x, 0) = H₁ (x, 1)) ∧
      (∀ x, H₂ (x, 1) = linearSimplex (centreMatrix w e) x) ∧
      ∀ x ∈ simplexBoundary, ∀ t, ∀ a b : ℝ, 0 < a →
        ‖axisTurn (midAngle w e) *ᵥ ![a, 0, b]‖ ≤ δ →
          H₁ (x, t) ≠ axisTurn (midAngle w e) *ᵥ ![a, 0, b] ∧
            H₂ (x, t) ≠ axisTurn (midAngle w e) *ᵥ ![a, 0, b] := by
  have hC : ∀ j : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  have hne : ∀ x : stdSimplex ℝ (Fin 4), (tetPoint w (.inr (e, true)) x.1).1 3 < 1 := fun x =>
    (exists_polar hgen he x.2).1
  have hp : Continuous fun x : stdSimplex ℝ (Fin 4) => (tetPoint w (.inr (e, true)) x.1).1 :=
    continuous_subtype_val.comp ((continuousOn_tetPoint hgen _).comp_continuous
      continuous_subtype_val fun x => x.2)
  have hpj : ∀ j : Fin 4,
      Continuous fun x : stdSimplex ℝ (Fin 4) => (tetPoint w (.inr (e, true)) x.1).1 j :=
    fun j => (PiLp.continuous_apply 2 _ j).comp hp
  let G : C(stdSimplex ℝ (Fin 4), Fin 3 → ℝ) :=
    ⟨fun x => (Knot.stereoProj (tetPoint w (.inr (e, true)) x.1).1).ofLp, by
      refine continuous_pi fun i => ?_
      have hd := ((continuous_const (y := (1 : ℝ))).sub (hpj 3)).inv₀
        fun x => (sub_pos.2 (hne x)).ne'
      simp only [Knot.stereoProj, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp <;> exact hd.mul (hpj _)⟩
  let L : C(stdSimplex ℝ (Fin 4) × unitInterval, Fin 3 → ℝ) :=
    ⟨fun p => axisTurn (midAngle w e) *ᵥ ![p.1.1 2 + p.1.1 3 - p.2.1 * (p.1.1 0 + p.1.1 1),
        endWeights w e p.1.1 2 - endWeights w e p.1.1 1, p.1.1 0 - p.1.1 1], by
      refine Continuous.matrix_mulVec continuous_const (continuous_pi fun i => ?_)
      have h : ∀ j : Fin 4, Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => p.1.1 j :=
        fun j => (hC j).comp continuous_fst
      have ht : Continuous fun p : stdSimplex ℝ (Fin 4) × unitInterval => (p.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      unfold endWeights sourceFirst
      fin_cases i <;> cases reversed w e <;> simp
      all_goals first
        | exact ((h 2).add (h 3)).sub (ht.mul ((h 0).add (h 1)))
        | exact (h _).sub (h _)⟩
  let H₁ : C(stdSimplex ℝ (Fin 4) × unitInterval, Fin 3 → ℝ) :=
    ⟨fun p => (1 - (p.2 : ℝ)) • G p.1 + (p.2 : ℝ) • L (p.1, 0),
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (G.continuous.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_snd).smul
          (L.continuous.comp (continuous_fst.prodMk continuous_const)))⟩
  set α := midAngle w e with hα
  -- the coordinates during the first homotopy
  have hform : ∀ x : stdSimplex ℝ (Fin 4), ∃ c k Z β : ℝ, 0 ≤ c ∧ 0 < k ∧
      (∀ t, H₁ (x, t) = axisTurn α *ᵥ ![(1 - (t : ℝ)) * (c * cos β) + t * (x.1 2 + x.1 3),
        (1 - (t : ℝ)) * (c * sin β) + t * (endWeights w e x.1 2 - endWeights w e x.1 1),
        (1 - (t : ℝ)) * (k * Z) + t * (x.1 0 - x.1 1)]) ∧
      (x.1 2 = 0 → x.1 3 = 0 → c = 0 ∧ Z = x.1 0 - x.1 1) ∧
      (coneRadius x.1 = 1 → 0 < x.1 2 + x.1 3 → 0 < c) ∧
      (0 < x.1 2 + x.1 3 → |β| ≤ π ∧
        (endWeights w e x.1 2 ≤ endWeights w e x.1 1 → β ≤ π / 4) ∧
        (endWeights w e x.1 1 ≤ endWeights w e x.1 2 → -(π / 4) ≤ β) ∧
        (endWeights w e x.1 1 = 0 → 0 < β) ∧ (endWeights w e x.1 2 = 0 → β < 0)) := by
    intro x
    obtain ⟨c, k, Z, β, hc, hk, hG, h1, h2, h3⟩ := exists_angle hgen he x.2
    refine ⟨c, k, Z, β, hc, hk, fun t => ?_, h1, h2, h3⟩
    show (1 - (t : ℝ)) • G x + (t : ℝ) • L (x, 0) = _
    rw [show G x = axisTurn α *ᵥ ![c * cos β, c * sin β, k * Z] from hG,
      show L (x, 0) = axisTurn α *ᵥ ![x.1 2 + x.1 3 - (0 : ℝ) * (x.1 0 + x.1 1),
        endWeights w e x.1 2 - endWeights w e x.1 1, x.1 0 - x.1 1] from rfl,
      ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
    simp
  -- the rim, where neither homotopy is at the pole
  have : CompactSpace (stdSimplex ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  set S : Set (stdSimplex ℝ (Fin 4) × unitInterval) := {p | p.1.1 0 = 0 ∨ p.1.1 1 = 0} with hS
  have hSc : IsCompact S :=
    ((isClosed_eq ((hC 0).comp continuous_fst) continuous_const).union
      (isClosed_eq ((hC 1).comp continuous_fst) continuous_const)).isCompact
  have hrim : ∀ p ∈ S, H₁ p ≠ 0 ∧ L p ≠ 0 := by
    rintro ⟨x, t⟩ hp
    have hs := x.2.2
    rw [Fin.sum_univ_four] at hs
    have h0 := x.2.1 0; have h1 := x.2.1 1; have h2 := x.2.1 2; have h3 := x.2.1 3
    constructor
    · intro h
      obtain ⟨c, k, Z, β, hc, hk, hH, hax, hr, hang⟩ := hform x
      obtain ⟨hf, hp', hz⟩ := axisTurn_eq_zero ((hH t).symm.trans h)
      rcases eq_or_lt_of_le (add_nonneg h2 h3) with h23 | h23
      · obtain ⟨-, hZ⟩ := hax (by linarith) (by linarith)
        rw [hZ] at hz
        have hx : x.1 0 - x.1 1 ≠ 0 := by
          rcases hp with h | h <;> simp only at h <;> rw [h] <;> intro <;> linarith
        have hcoef : 0 < (1 - (t : ℝ)) * k + t := by
          rcases t.2.2.eq_or_lt with ht | ht
          · rw [ht]; norm_num
          · nlinarith [t.2.1, mul_pos (sub_pos.2 ht) hk]
        exact mul_ne_zero hcoef.ne' hx (by linear_combination hz)
      · have hrad : coneRadius x.1 = 1 := by
          rcases hp with h | h <;> simp only at h <;> simp [coneRadius, h, h0, h1]
        obtain ⟨hβ, b1, b2, -⟩ := hang h23
        rcases planar_ne hc (fun _ => hr hrad h23) t.2.1 t.2.2 h23 hβ rfl
          (d := endWeights w e x.1 2 - endWeights w e x.1 1)
          (fun h => b1 (sub_nonpos.1 h)) (fun h => b2 (sub_nonneg.1 h)) rfl with h | h
        exacts [h hf, h hp']
    · intro h
      obtain ⟨hf, -, hz⟩ := axisTurn_eq_zero (h : axisTurn α *ᵥ _ = 0)
      rcases hp with hp | hp <;> simp only at hp <;> rw [hp] at hf hz hs <;>
        nlinarith [t.2.1, t.2.2]
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ, 0 < δ ∧ ∀ p ∈ S, δ < ‖H₁ p‖ ∧ δ < ‖L p‖ := by
    have hne : S.Nonempty :=
      ⟨(stdSimplex.vertex 0, 0), Or.inr (by simp)⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hSc.exists_isMinOn hne
      (H₁.continuous.norm.min L.continuous.norm).continuousOn
    have hpos : 0 < min ‖H₁ p₀‖ ‖L p₀‖ :=
      lt_min (norm_pos_iff.2 (hrim p₀ hp₀).1) (norm_pos_iff.2 (hrim p₀ hp₀).2)
    refine ⟨min ‖H₁ p₀‖ ‖L p₀‖ / 2, half_pos hpos, fun p hp => ?_⟩
    have := (half_lt_self hpos).trans_le (hmin hp)
    exact ⟨this.trans_le (min_le_left _ _), this.trans_le (min_le_right _ _)⟩
  refine ⟨G, H₁, L, δ, hδ, fun x => ?_, fun x => rfl, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · refine Subtype.ext ?_
    show (Knot.stereoInv (WithLp.toLp 2 (G x)) : EuclideanSpace ℝ (Fin 4)) = _
    exact Knot.stereoInv_stereoProj (mem_sphere_zero_iff_norm.1 (tetPoint w _ x.1).2) (hne x).ne
  · show (1 - ((0 : unitInterval) : ℝ)) • G x + ((0 : unitInterval) : ℝ) • L (x, 0) = G x
    simp
  · show L (x, 0) = (1 - ((1 : unitInterval) : ℝ)) • G x + ((1 : unitInterval) : ℝ) • L (x, 0)
    simp
  · rw [linearSimplex_centreMatrix]
    show axisTurn α *ᵥ ![x.1 2 + x.1 3 - (1 : ℝ) * (x.1 0 + x.1 1), _, _] = _
    rw [one_mul]
  rintro x ⟨i, hi⟩ t a b ha hq
  by_cases hx01 : x.1 0 = 0 ∨ x.1 1 = 0
  · obtain ⟨g1, g2⟩ := hgap (x, t) hx01
    exact ⟨fun h => by rw [h] at g1; linarith, fun h => by rw [h] at g2; linarith⟩
  have hx23 : x.1 2 = 0 ∨ x.1 3 = 0 := by
    fin_cases i <;> simp at hi
    exacts [absurd (Or.inl hi) hx01, absurd (Or.inr hi) hx01, Or.inl hi, Or.inr hi]
  obtain ⟨⟨w1, w2⟩, hface⟩ := endWeights_of_face e x.2
  have hadd := endWeights_add e x.1
  constructor
  · intro h
    obtain ⟨c, k, Z, β, hc, hk, hH, hax, -, hang⟩ := hform x
    obtain ⟨hf, hp⟩ := axisTurn_eq_middle ((hH t).symm.trans h)
    rcases eq_or_lt_of_le (add_nonneg (x.2.1 2) (x.2.1 3)) with h23 | h23
    · obtain ⟨hc0, -⟩ := hax (by linarith [x.2.1 2, x.2.1 3]) (by linarith [x.2.1 2, x.2.1 3])
      rw [hc0, ← h23] at hf
      linarith
    obtain ⟨hβ, -, -, b3, b4⟩ := hang h23
    obtain ⟨β0, β1⟩ := abs_le.1 hβ
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht] at hf hp
      simp at hf hp
      rcases hp with hp | hp
      · rw [hp] at hf; linarith
      · have hab : β = π ∨ β = -π := by
          rcases hface hx23 with h0 | h0
          · exact Or.inl <| β1.eq_of_not_lt fun hlt =>
              (sin_pos_of_pos_of_lt_pi (b3 h0) hlt).ne' hp
          · exact Or.inr <| (β0.eq_of_not_lt fun hlt =>
              (sin_neg_of_neg_of_neg_pi_lt (b4 h0) hlt).ne hp).symm
        rcases hab with rfl | rfl <;> simp at hf <;> linarith
    have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    rcases hface hx23 with h0 | h0
    · rw [h0] at hp hadd
      have := sin_nonneg_of_nonneg_of_le_pi (b3 h0).le β1
      nlinarith [mul_nonneg h1t (mul_nonneg hc this),
        mul_pos ht (show 0 < endWeights w e x.1 2 by linarith)]
    · rw [h0] at hp hadd
      have := sin_nonpos_of_nonpos_of_neg_pi_le (b4 h0).le β0
      nlinarith [mul_nonpos_of_nonneg_of_nonpos h1t (mul_nonpos_of_nonneg_of_nonpos hc this),
        mul_pos ht (show 0 < endWeights w e x.1 1 by linarith)]
  · intro h
    obtain ⟨hf, hp⟩ := axisTurn_eq_middle (h : axisTurn α *ᵥ _ = _)
    have := mul_nonneg t.2.1 (add_nonneg (x.2.1 0) (x.2.1 1))
    rcases hface hx23 with h0 | h0 <;> rw [h0] at hp hadd <;> nlinarith

include hgen in
/-- Points near the pole in the middle half plane inside the tetrahedron. -/
theorem exists_inner_point {e : Edge w} (he : slot w (source w e) + 1 = n) {δ : ℝ} (hδ : 0 < δ)
    (G : C(stdSimplex ℝ (Fin 4), Fin 3 → ℝ))
    (hG : ∀ x, G x = (Knot.stereoProj (tetPoint w (.inr (e, true)) x.1).1).ofLp) :
    ∃ x : stdSimplex ℝ (Fin 4), (∀ a, 0 < x.1 a) ∧ ‖G x‖ ≤ δ ∧
      ∃ a b : ℝ, 0 < a ∧ G x = axisTurn (midAngle w e) *ᵥ ![a, 0, b] := by
  set y : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2] with hy
  have hyΔ : y ∈ stdSimplex ℝ (Fin 3) :=
    ⟨fun i => by fin_cases i <;> simp [hy], by simp [hy, Fin.sum_univ_three]; norm_num⟩
  let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun u =>
    ⟨coneVec u true y, coneVec_mem u.2.1 u.2.2 true hyΔ⟩
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hu : Continuous fun u : unitInterval => (u : ℝ) := continuous_subtype_val
    fin_cases i <;> simp [coneVec, hy] <;> fun_prop
  have hq : ∀ u : unitInterval, ∃ a b : ℝ,
      G (γ u) = axisTurn (midAngle w e) *ᵥ ![a, 0, b] ∧ (0 < (u : ℝ) → 0 < a) ∧
        ((u : ℝ) = 0 → a = 0 ∧ b = 0) := by
    intro u
    obtain ⟨C, hC0, hC1, hp, hCr, hCp⟩ :=
      exists_columnPoint_centre hgen he true u.2.1 u.2.2 hyΔ
    have hs : (wallCoord w (.inr (e, true)) true y).1 = 1 / 2 := by
      have hm : ∀ k, margin k 0 = 0 := fun k => by cases k <;> simp [margin]
      simp only [wallCoord, middleWall, sourceFirst]
      cases reversed w e <;> simp [hy, hm, Equiv.swap_apply_of_ne_of_ne]
    have hA : (wallCoord w (.inr (e, true)) true y).2 < 1 := by
      simp [wallCoord, middleWall, sourceFirst_zero, hy]
    have hH : |(tetTriangle w (.inr (e, true)) true y).1| < 1 := by
      rw [tetTriangle_eq]
      exact (halfWall_place _ _ (wallCoord_mem _ _ hyΔ).2.1 hA).1
    rw [hs] at hp
    set Z := (u : ℝ) * (tetTriangle w (.inr (e, true)) true y).1 with hZ
    have hZ1 : |Z| < 1 := by
      rw [hZ, abs_mul, abs_of_nonneg u.2.1]
      nlinarith [u.2.2, abs_nonneg (tetTriangle w (.inr (e, true)) true y).1]
    have hsq : 0 < √(1 - Z ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [abs_lt.1 hZ1])
    have hq1 : √(1 - Z ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have hD : 0 < 1 - √(1 - Z ^ 2) * C := by
      rcases le_or_gt C 0 with h | h <;> nlinarith
    refine ⟨√(1 - Z ^ 2) * √(1 - C ^ 2) / (1 - √(1 - Z ^ 2) * C),
      (1 - √(1 - Z ^ 2) * C)⁻¹ * Z, ?_, fun h => ?_, fun h => ?_⟩
    · rw [hG, tetPoint_coneVec hgen _ u.2.1 true hyΔ, Knot.stereoProj]
      funext i
      simp only [PiLp.smul_apply, smul_eq_mul, hp, midAngle]
      fin_cases i <;> simp [axisTurn, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    · have := hCp h hH
      exact div_pos (mul_pos hsq (Real.sqrt_pos.2 (by nlinarith))) hD
    · have : C = -1 := hCr (by rw [h, zero_mul])
      simp [this, hZ, h]
  have h0 : G (γ 0) = 0 := by
    obtain ⟨a, b, e0, -, hz⟩ := hq 0
    obtain ⟨rfl, rfl⟩ := hz rfl
    rw [e0]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hU : IsOpen {u : unitInterval | ‖G (γ u)‖ < δ} :=
    isOpen_lt (G.continuous.comp hγc).norm continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU 0 (by simp [h0, hδ])
  set u : unitInterval := ⟨min (r / 2) (1 / 2), le_min (by linarith) (by norm_num),
    (min_le_right _ _).trans (by norm_num)⟩ with hu
  have hu0 : (0 : ℝ) < u := lt_min (by linarith) (by norm_num)
  have hu1 : (u : ℝ) ≤ 1 / 2 := min_le_right _ _
  have hur : u ∈ ball (0 : unitInterval) r := by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_pos hu0]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨a, b, eq, ha, -⟩ := hq u
  refine ⟨γ u, fun j => ?_, (hball hur).le, a, b, ha hu0, eq⟩
  fin_cases j <;> simp [γ, coneVec, hy] <;>
    first | linarith | exact (show (u : ℝ) < 1 by linarith) | exact hu0

/-- **The positive tetrahedra** of the triangulation of the sphere from a closed braid are those
with `isPos`, for the orientation that is not outward first. -/
theorem isPositive_dTriangulation_iff (hn : 2 ≤ n) {a : ℕ → ℝ} (ha : IsGeneric w a)
    (φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hφ : ⇑φ = sphereMap w hgen)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {μ : TopManifold.ROrientation ℤ 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hμ : ¬ IsOutwardFirstOrientation μ) (t : Tet w) :
    IsPositive (dTriangulation w φ hn hgen ha x₀) μ t ↔ isPos w t = true := by
  set T := dTriangulation w φ hn hgen ha x₀
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Subtype.preconnectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one).isPreconnected
  have hε : SignPattern.Cancels T (isPos w) := by
    intro f
    have h := isPos_cancels w f
    exact h
  obtain ⟨c, hc⟩ := hgen (n - 2) (by omega)
  set e : Edge w := (c, true) with he'
  have he : slot w (source w e) + 1 = n := by
    simp [he', slot, source, hc]; omega
  obtain ⟨G, H₁, H₂, δ, hδ, hG, hGe, hH0, hH12, hH1, hoff⟩ := exists_homotopy hgen he
  have hdet : (centreMatrix w e).det ≠ 0 := by
    rw [det_centreMatrix, orderSign]; split_ifs <;> norm_num
  obtain ⟨δ', hδ', -, hball⟩ := exists_ball_ofSimplex_linear μ hμ (centreMatrix w e) hdet
  obtain ⟨x, hx, hxδ, p, q, hp, hpq⟩ :=
    exists_inner_point hgen he (lt_min hδ hδ') G hGe
  have hsimp : T.simplex (.inr (e, true)) = southChart.comp G := by
    refine ContinuousMap.ext fun y => ?_
    rw [ContinuousMap.comp_apply, hG, ← sphereMap_pointAt hgen _ y.2, pointAt_of_mem _ y.2]
    refine (congrArg φ (congrArg (Quot.mk _) ?_)).trans (congrFun hφ _)
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    show (stdSimplex.map (id : Fin 4 → Fin 4) y).1 = y.1
    rw [stdSimplex.map_id_apply]
  have key : relativeHomology.ofSimplex ℤ univ
      ({T.simplex (.inr (e, true)) x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (subset_univ _) 3 (T.simplex (.inr (e, true))) =
      if (centreMatrix w e).det < 0 then (μ.toFun (T.simplex (.inr (e, true)) x)).val
      else -(μ.toFun (T.simplex (.inr (e, true)) x)).val := by
    rw [hsimp, ContinuousMap.comp_apply, ← hball (G x) (hxδ.trans (min_le_right _ _))]
    have hmiss : ∀ y ∈ simplexBoundary, ∀ s, H₁ (y, s) ≠ G x ∧ H₂ (y, s) ≠ G x := fun y hy s => by
      rw [hpq]
      exact hoff y hy s p q hp (hpq ▸ hxδ.trans (min_le_left _ _))
    refine (ofSimplex_eq_of_homotopy (B := {southChart (G x)}ᶜ) (southChart.comp H₁)
      (g := southChart.comp ⟨fun y => H₁ (y, 1), by fun_prop⟩)
      (fun y => by simp [hH0]) (fun y => rfl) fun y hy s h =>
        (hmiss y hy s).1 (isOpenEmbedding_southChart.injective h)).trans ?_
    exact ofSimplex_eq_of_homotopy (B := {southChart (G x)}ᶜ) (southChart.comp H₂)
      (fun y => by simp [hH12]) (fun y => by simp [hH1]) fun y hy s h =>
        (hmiss y hy s).2 (isOpenEmbedding_southChart.injective h)
  have ht₀ : IsPositive T μ (.inr (e, true)) ↔ isPos w (.inr (e, true)) = true := by
    rw [← ofSimplex_interior_eq_iff T μ hε (.inr (e, true)) hx, key, det_centreMatrix, orderSign]
    have hne : -(μ.toFun (T.simplex (.inr (e, true)) x)).val ≠
        (μ.toFun (T.simplex (.inr (e, true)) x)).val :=
      SpineCalculus.DoubledSphere.neg_val_ne μ _
    cases hr : reversed w e <;> simp [isPos, hr, hne]
  rcases forall_isPositive_iff_or T μ (isPos w) hε with h | h
  · exact h t
  · exact absurd (ht₀.symm.trans (h _)) (by simp)

end QuantumHyperbolic.BraidComplex

end
