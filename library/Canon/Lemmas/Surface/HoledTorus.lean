/-
A one-holed torus: the standard surface of genus one cut by a half-space.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.SphereStereo

/-!
# A torus with one hole

The standard surface of genus one is the torus of revolution `z² = (1 - x² - y²) (x² + y² - 1/9)`.
The half-space `x > √8 / 3` cuts from it an open disc, the part of the graph of
`x = √(5 + √(16 - 81 z²) - 9 y²) / 3` over an oval of the `(y, z)`-plane, and what is left, the
part `x ≤ √8 / 3` of the torus, is a surface of genus one with one boundary circle.

## Main results

* `Surface.isOpenEmbedding_of_continuousOn_leftInverse`: a continuous map with a continuous
  inverse on an open set is an open embedding.
* `Surface.exists_isOpenEmbedding_of_chart`: a local parametrization `ψ` of a subset `S` of a
  space, defined on the disc of radius `3 / 2` of the plane and inverted by a continuous map on
  an open set, yields an open embedding of the whole plane into `S` that carries the open and
  the closed unit disc onto their images under `ψ`.
* `Surface.isOfType_standard_one_cut`: the part `x ≤ √8 / 3` of the standard surface of genus
  one has type `(1, 1, 0)`.
-/

noncomputable section

namespace Surface

open Metric

/-- **An open embedding from a continuous inverse.**  A continuous map `f` with values in an open
set `W`, which has a map `g`, continuous on `W`, as a two-sided inverse there, is an open
embedding. -/
theorem isOpenEmbedding_of_continuousOn_leftInverse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {g : Y → X} {W : Set Y} (hW : IsOpen W) (hf : Continuous f)
    (hg : ContinuousOn g W) (hfW : ∀ x, f x ∈ W) (hgf : ∀ x, g (f x) = x)
    (hfg : ∀ y ∈ W, f (g y) = y) : Topology.IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hf (Function.LeftInverse.injective hgf) fun U hU => ?_
  have h : f '' U = W ∩ g ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hfW x, by rwa [Set.mem_preimage, hgf]⟩
    · rintro ⟨hy, hyU⟩
      exact ⟨g y, hyU, hfg y hy⟩
  rw [h]
  exact hg.isOpen_inter_preimage hW hU

section Radial

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The radial map `p ↦ 3 p / (1 + 2 ‖p‖)`: it contracts the whole space onto the open ball of
radius `3 / 2` and maps the unit ball onto itself. -/
def radialShrink (p : V) : V := (3 / (1 + 2 * ‖p‖)) • p

/-- The radial map `v ↦ v / (3 - 2 ‖v‖)`, the inverse of `radialShrink` on the open ball of
radius `3 / 2`. -/
def radialStretch (v : V) : V := (1 / (3 - 2 * ‖v‖)) • v

/-- The norm of `3 p / (1 + 2 ‖p‖)`. -/
theorem norm_radialShrink (p : V) : ‖radialShrink p‖ = 3 * ‖p‖ / (1 + 2 * ‖p‖) := by
  have h : (0 : ℝ) < 1 + 2 * ‖p‖ := by positivity
  rw [radialShrink, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

/-- The radial contraction takes its values in the open ball of radius `3 / 2`. -/
theorem norm_radialShrink_lt (p : V) : ‖radialShrink p‖ < 3 / 2 := by
  have h : (0 : ℝ) < 1 + 2 * ‖p‖ := by positivity
  rw [norm_radialShrink, div_lt_iff₀ h]
  linarith [norm_nonneg p]

/-- The radial contraction maps exactly the open unit ball into the open unit ball. -/
theorem norm_radialShrink_lt_one_iff (p : V) : ‖radialShrink p‖ < 1 ↔ ‖p‖ < 1 := by
  have h : (0 : ℝ) < 1 + 2 * ‖p‖ := by positivity
  rw [norm_radialShrink, div_lt_one h]
  constructor <;> intro h' <;> linarith

/-- The radial contraction maps exactly the closed unit ball into the closed unit ball. -/
theorem norm_radialShrink_le_one_iff (p : V) : ‖radialShrink p‖ ≤ 1 ↔ ‖p‖ ≤ 1 := by
  have h : (0 : ℝ) < 1 + 2 * ‖p‖ := by positivity
  rw [norm_radialShrink, div_le_one h]
  constructor <;> intro h' <;> linarith

/-- The radial dilation undoes the radial contraction. -/
theorem radialStretch_radialShrink (p : V) : radialStretch (radialShrink p) = p := by
  have h : (0 : ℝ) < 1 + 2 * ‖p‖ := by positivity
  have h2 : 3 - 2 * ‖radialShrink p‖ = 3 / (1 + 2 * ‖p‖) := by
    rw [norm_radialShrink]
    field_simp
    ring
  rw [radialStretch, h2, radialShrink, smul_smul]
  have h3 : 1 / (3 / (1 + 2 * ‖p‖)) * (3 / (1 + 2 * ‖p‖)) = 1 := by
    field_simp
  rw [h3, one_smul]

/-- On the open ball of radius `3 / 2` the radial contraction undoes the radial dilation. -/
theorem radialShrink_radialStretch {v : V} (hv : ‖v‖ < 3 / 2) :
    radialShrink (radialStretch v) = v := by
  have h : (0 : ℝ) < 3 - 2 * ‖v‖ := by linarith
  have h1 : ‖radialStretch v‖ = ‖v‖ / (3 - 2 * ‖v‖) := by
    rw [radialStretch, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have h2 : 1 + 2 * ‖radialStretch v‖ = 3 / (3 - 2 * ‖v‖) := by
    rw [h1]
    field_simp
    ring
  rw [radialShrink, h2, radialStretch, smul_smul]
  have h3 : 3 / (3 / (3 - 2 * ‖v‖)) * (1 / (3 - 2 * ‖v‖)) = 1 := by
    field_simp
  rw [h3, one_smul]

/-- The radial contraction is continuous. -/
theorem continuous_radialShrink : Continuous (radialShrink : V → V) := by
  unfold radialShrink
  refine Continuous.smul (continuous_const.div (by fun_prop) fun p => ?_) continuous_id
  positivity

/-- The radial dilation is continuous on the open ball of radius `3 / 2`. -/
theorem continuousOn_radialStretch :
    ContinuousOn (radialStretch : V → V) {v | ‖v‖ < 3 / 2} := by
  unfold radialStretch
  refine ContinuousOn.smul (ContinuousOn.div continuousOn_const (by fun_prop) fun v hv => ?_)
    continuousOn_id
  have hv' : ‖v‖ < 3 / 2 := hv
  exact ne_of_gt (by linarith)

end Radial

/-- **A disc in a chart.**  Let `S` be a subset of a space `E` and `ψ` a continuous map of the
plane into `E` which sends the open disc of radius `3 / 2` into `S` and into an open set `W`.
If a continuous map `φ` inverts `ψ` on that disc and `ψ` inverts `φ` on `S ∩ W`, then some open
embedding of the whole plane into `S` carries the open unit disc onto its image under `ψ`, and
likewise the closed unit disc. -/
theorem exists_isOpenEmbedding_of_chart {E : Type*} [TopologicalSpace E] {S W : Set E}
    (hW : IsOpen W) {ψ : EuclideanSpace ℝ (Fin 2) → E} {φ : E → EuclideanSpace ℝ (Fin 2)}
    (hψ : Continuous ψ) (hφ : Continuous φ)
    (hψS : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 3 / 2 → ψ v ∈ S ∩ W)
    (hφψ : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < 3 / 2 → φ (ψ v) = v)
    (hψφ : ∀ q ∈ S ∩ W, ψ (φ q) = q) :
    ∃ D : EuclideanSpace ℝ (Fin 2) → S, Topology.IsOpenEmbedding D ∧
      D '' ball 0 1 = {q : S | (q : E) ∈ ψ '' ball 0 1} ∧
      D '' closedBall 0 1 = {q : S | (q : E) ∈ ψ '' closedBall 0 1} := by
  let D : EuclideanSpace ℝ (Fin 2) → S := fun p =>
    ⟨ψ (radialShrink p), (hψS _ (norm_radialShrink_lt p)).1⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · have hW' : IsOpen {q : S | (q : E) ∈ W ∧ ‖φ q‖ < 3 / 2} :=
      (hW.preimage continuous_subtype_val).inter
        (isOpen_lt (hφ.comp continuous_subtype_val).norm continuous_const)
    refine isOpenEmbedding_of_continuousOn_leftInverse (g := fun q : S => radialStretch (φ q))
      hW' ?_ ?_ ?_ ?_ ?_
    · exact Continuous.subtype_mk (hψ.comp continuous_radialShrink) _
    · exact continuousOn_radialStretch.comp (hφ.comp continuous_subtype_val).continuousOn
        fun q hq => hq.2
    · intro p
      refine ⟨(hψS _ (norm_radialShrink_lt p)).2, ?_⟩
      change ‖φ (ψ (radialShrink p))‖ < 3 / 2
      rw [hφψ _ (norm_radialShrink_lt p)]
      exact norm_radialShrink_lt p
    · intro p
      change radialStretch (φ (ψ (radialShrink p))) = p
      rw [hφψ _ (norm_radialShrink_lt p), radialStretch_radialShrink]
    · rintro q ⟨hqW, hq⟩
      apply Subtype.ext
      change ψ (radialShrink (radialStretch (φ q))) = q
      rw [radialShrink_radialStretch hq, hψφ q ⟨q.2, hqW⟩]
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_ball_zero_iff] at hp
      exact ⟨radialShrink p, mem_ball_zero_iff.2 ((norm_radialShrink_lt_one_iff p).2 hp), rfl⟩
    · rintro ⟨v, hv, hvq⟩
      rw [mem_ball_zero_iff] at hv
      have hv' : ‖v‖ < 3 / 2 := by linarith
      refine ⟨radialStretch v, ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← norm_radialShrink_lt_one_iff, radialShrink_radialStretch hv']
        exact hv
      · apply Subtype.ext
        change ψ (radialShrink (radialStretch v)) = q
        rw [radialShrink_radialStretch hv', hvq]
  · ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_closedBall_zero_iff] at hp
      exact ⟨radialShrink p, mem_closedBall_zero_iff.2 ((norm_radialShrink_le_one_iff p).2 hp),
        rfl⟩
    · rintro ⟨v, hv, hvq⟩
      rw [mem_closedBall_zero_iff] at hv
      have hv' : ‖v‖ < 3 / 2 := by linarith
      refine ⟨radialStretch v, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, ← norm_radialShrink_le_one_iff,
          radialShrink_radialStretch hv']
        exact hv
      · apply Subtype.ext
        change ψ (radialShrink (radialStretch v)) = q
        rw [radialShrink_radialStretch hv', hvq]

/-- The point `(a, b)` of the plane. -/
def planePoint (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

/-- The first coordinate of `(a, b)`. -/
@[simp] theorem planePoint_zero (a b : ℝ) : planePoint a b 0 = a := rfl

/-- The second coordinate of `(a, b)`. -/
@[simp] theorem planePoint_one (a b : ℝ) : planePoint a b 1 = b := rfl

/-- A point of the plane is determined by its two coordinates. -/
theorem planePoint_eta (v : EuclideanSpace ℝ (Fin 2)) : planePoint (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

/-- The point `(a, b)` depends continuously on a parameter when its coordinates do. -/
theorem continuous_planePoint {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => planePoint (a x) (b x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact ha
  · exact hb

/-- Membership in the standard surface of genus one: the torus of revolution
`z² = (1 - x² - y²) (x² + y² - 1/9)`. -/
theorem mem_standard_one_iff {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 1 ↔ q 2 ^ 2 = (1 - q 0 ^ 2 - q 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - 1 / 9) := by
  simp only [standard, Set.mem_ofPred_eq, Finset.univ_unique, Finset.prod_singleton]
  norm_num

/-- The parametrization of the outer front of the torus of revolution by the plane: the point
`(x, y)` goes to `(√(5 + √(16 - y² (7 + x²)) - x²) / 3, x / 3, y √(7 + x²) / 9)`.  It carries the
unit circle onto the section of the torus by the plane `x = √8 / 3`. -/
def capParam (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (√(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) / 3) (v 0 / 3)
    (v 1 * √(7 + v 0 ^ 2) / 9)

/-- The chart of the torus of revolution that inverts `capParam`: the point `(x, y, z)` goes to
`(3 y, 9 z / √(7 + 9 y²))`. -/
def capChart (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (3 * q 1) (9 * q 2 / √(7 + 9 * q 1 ^ 2))

/-- The parametrization of the outer front of the torus is continuous. -/
theorem continuous_capParam : Continuous capParam := by
  have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  refine continuous_point₃ ?_ ?_ ?_
  · exact (((continuous_const.add
      (continuous_const.sub ((h1.pow 2).mul (continuous_const.add (h0.pow 2)))).sqrt).sub
      (h0.pow 2)).sqrt).div_const 3
  · exact h0.div_const 3
  · exact (h1.mul (continuous_const.add (h0.pow 2)).sqrt).div_const 9

/-- The chart of the torus is continuous. -/
theorem continuous_capChart : Continuous capChart := by
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  refine continuous_planePoint (continuous_const.mul h1) ?_
  refine (continuous_const.mul h2).div (continuous_const.add (continuous_const.mul (h1.pow 2))).sqrt
    fun q => ?_
  exact (Real.sqrt_pos.2 (by positivity)).ne'

/-- The chart inverts the parametrization. -/
theorem capChart_capParam (v : EuclideanSpace ℝ (Fin 2)) : capChart (capParam v) = v := by
  have h7 : (0 : ℝ) < 7 + v 0 ^ 2 := by positivity
  have hs : √(7 + v 0 ^ 2) ≠ 0 := (Real.sqrt_pos.2 h7).ne'
  refine Eq.trans ?_ (planePoint_eta v)
  have e1 : 7 + 9 * (v 0 / 3) ^ 2 = 7 + v 0 ^ 2 := by ring
  simp only [capChart, capParam, point₃_one, point₃_two]
  rw [e1]
  congr 1
  · ring
  · field_simp

/-- On the open disc of radius `3 / 2` the parametrization takes its values in the part of the
standard surface of genus one where `x > 0` and `x² + y² > 5 / 9`. -/
theorem capParam_mem {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) :
    capParam v ∈ standard 1 ∩ {q | 0 < q 0 ∧ 5 / 9 < q 0 ^ 2 + q 1 ^ 2} := by
  have hn : v 0 ^ 2 + v 1 ^ 2 < 9 / 4 := by
    rw [← norm_sq_fin_two]
    nlinarith [norm_nonneg v]
  have h7 : (0 : ℝ) < 7 + v 0 ^ 2 := by positivity
  have hw : 0 < 16 - v 1 ^ 2 * (7 + v 0 ^ 2) := by
    nlinarith [mul_pos (sub_pos.2 hn) h7, sq_nonneg (v 0), sq_nonneg (v 0 ^ 2)]
  have hsw : 0 < √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) := Real.sqrt_pos.2 hw
  have hsw2 : √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) ^ 2 = 16 - v 1 ^ 2 * (7 + v 0 ^ 2) :=
    Real.sq_sqrt hw.le
  have hm : 0 < 5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2 := by
    nlinarith [sq_nonneg (v 1)]
  have hsm : 0 < √(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) := Real.sqrt_pos.2 hm
  have hsm2 : √(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) ^ 2 =
      5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2 := Real.sq_sqrt hm.le
  have hs72 : √(7 + v 0 ^ 2) ^ 2 = 7 + v 0 ^ 2 := Real.sq_sqrt h7.le
  have hu : (√(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) / 3) ^ 2 + (v 0 / 3) ^ 2 =
      (5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2))) / 9 := by
    rw [div_pow, hsm2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_standard_one_iff]
    simp only [capParam, point₃_zero, point₃_one, point₃_two]
    have e : 1 - (√(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) / 3) ^ 2 - (v 0 / 3) ^ 2 =
        1 - ((√(5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2) / 3) ^ 2 + (v 0 / 3) ^ 2) := by
      ring
    rw [e, hu, div_pow, mul_pow, hs72]
    linear_combination (1 / 81 : ℝ) * hsw2
  · simp only [capParam, point₃_zero]
    positivity
  · simp only [capParam, point₃_zero, point₃_one]
    rw [hu]
    linarith

/-- On the part of the standard surface of genus one where `x > 0` and `x² + y² > 5 / 9` the
parametrization inverts the chart. -/
theorem capParam_capChart {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ standard 1 ∩ {q | 0 < q 0 ∧ 5 / 9 < q 0 ^ 2 + q 1 ^ 2}) :
    capParam (capChart q) = q := by
  obtain ⟨hT, h0, hu⟩ := hq
  rw [mem_standard_one_iff] at hT
  have h7 : (0 : ℝ) < 7 + 9 * q 1 ^ 2 := by positivity
  have hs : 0 < √(7 + 9 * q 1 ^ 2) := Real.sqrt_pos.2 h7
  have hs2 : √(7 + 9 * q 1 ^ 2) ^ 2 = 7 + 9 * q 1 ^ 2 := Real.sq_sqrt h7.le
  have e7 : 7 + (3 * q 1) ^ 2 = 7 + 9 * q 1 ^ 2 := by ring
  have ey : (9 * q 2 / √(7 + 9 * q 1 ^ 2)) ^ 2 * (7 + (3 * q 1) ^ 2) = 81 * q 2 ^ 2 := by
    rw [e7, div_pow, hs2]
    field_simp
    ring
  have ew : 16 - (9 * q 2 / √(7 + 9 * q 1 ^ 2)) ^ 2 * (7 + (3 * q 1) ^ 2) =
      (9 * (q 0 ^ 2 + q 1 ^ 2) - 5) ^ 2 := by
    rw [ey]
    linear_combination (-81 : ℝ) * hT
  have esw : √(16 - (9 * q 2 / √(7 + 9 * q 1 ^ 2)) ^ 2 * (7 + (3 * q 1) ^ 2)) =
      9 * (q 0 ^ 2 + q 1 ^ 2) - 5 := by
    rw [ew, Real.sqrt_sq (by linarith)]
  have em : 5 + √(16 - (9 * q 2 / √(7 + 9 * q 1 ^ 2)) ^ 2 * (7 + (3 * q 1) ^ 2)) -
      (3 * q 1) ^ 2 = (3 * q 0) ^ 2 := by
    rw [esw]
    ring
  have esm : √(5 + √(16 - (9 * q 2 / √(7 + 9 * q 1 ^ 2)) ^ 2 * (7 + (3 * q 1) ^ 2)) -
      (3 * q 1) ^ 2) = 3 * q 0 := by
    rw [em, Real.sqrt_sq (by linarith)]
  refine Eq.trans ?_ (point₃_eta q)
  simp only [capParam, capChart, planePoint_zero, planePoint_one]
  rw [esm, e7]
  congr 1
  · ring
  · ring
  · field_simp

/-- The parametrization sends exactly the open unit disc into the half-space `x > √8 / 3`. -/
theorem lt_capParam_zero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    √8 / 3 < capParam v 0 ↔ ‖v‖ < 1 := by
  have h7 : (0 : ℝ) < 7 + v 0 ^ 2 := by positivity
  have hn : ‖v‖ < 1 ↔ v 0 ^ 2 + v 1 ^ 2 < 1 := by
    rw [← norm_sq_fin_two]
    constructor
    · intro h
      nlinarith [norm_nonneg v]
    · intro h
      nlinarith [norm_nonneg v]
  have e1 : √8 / 3 < capParam v 0 ↔
      8 < 5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2 := by
    simp only [capParam, point₃_zero]
    rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3),
      Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 8)]
  have e2 : 8 < 5 + √(16 - v 1 ^ 2 * (7 + v 0 ^ 2)) - v 0 ^ 2 ↔
      (3 + v 0 ^ 2) ^ 2 < 16 - v 1 ^ 2 * (7 + v 0 ^ 2) := by
    rw [← Real.lt_sqrt (by positivity)]
    constructor <;> intro h <;> linarith
  rw [e1, e2, hn]
  constructor
  · intro h
    by_contra hge
    rw [not_lt] at hge
    nlinarith [mul_nonneg h7.le (sub_nonneg.2 hge)]
  · intro h
    nlinarith [mul_pos h7 (sub_pos.2 h)]

/-- The image of the open unit disc under the parametrization is the part `x > √8 / 3` of the
standard surface of genus one. -/
theorem mem_image_capParam_ball_iff {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standard 1) :
    q ∈ capParam '' ball 0 1 ↔ √8 / 3 < q 0 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (lt_capParam_zero_iff v).2 (mem_ball_zero_iff.1 hv)
  · intro h
    have h8 : (0 : ℝ) < √8 := Real.sqrt_pos.2 (by norm_num)
    have h8' : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have h0 : 0 < q 0 := lt_trans (by positivity) h
    have hu : 5 / 9 < q 0 ^ 2 + q 1 ^ 2 := by
      have : (√8 / 3) ^ 2 < q 0 ^ 2 := by
        apply pow_lt_pow_left₀ h (by positivity) (by norm_num)
      rw [div_pow, h8'] at this
      nlinarith [sq_nonneg (q 1)]
    have hc := capParam_capChart ⟨hq, h0, hu⟩
    refine ⟨capChart q, ?_, hc⟩
    rw [mem_ball_zero_iff, ← lt_capParam_zero_iff, hc]
    exact h

/-- **A torus with one hole.**  The part `x ≤ √8 / 3` of the standard surface of genus one, the
torus of revolution `z² = (1 - x² - y²) (x² + y² - 1/9)`, is a surface of genus one with one
boundary circle and no puncture. -/
theorem isOfType_standard_one_cut :
    IsOfType ↥{q : EuclideanSpace ℝ (Fin 3) | q ∈ standard 1 ∧ q 0 ≤ √8 / 3} 1 1 0 := by
  have hW : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < q 0 ∧ 5 / 9 < q 0 ^ 2 + q 1 ^ 2} := by
    have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    exact (isOpen_lt continuous_const h0).inter
      (isOpen_lt continuous_const ((h0.pow 2).add (h1.pow 2)))
  obtain ⟨D, hD, hball, -⟩ := exists_isOpenEmbedding_of_chart (S := standard 1) hW
    continuous_capParam continuous_capChart (fun v hv => capParam_mem hv)
    (fun v _ => capChart_capParam v) (fun q hq => capParam_capChart hq)
  have hcompl : ((⋃ _j : Fin 1, D '' ball 0 1) ∪
      ((∅ : Finset (standard 1)) : Set (standard 1)))ᶜ =
      {q : standard 1 | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ √8 / 3} := by
    rw [Set.iUnion_const, Finset.coe_empty, Set.union_empty, hball]
    ext q
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      mem_image_capParam_ball_iff q.2, not_lt]
  refine ⟨fun _ => D, ∅, fun _ => hD, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => by simp, rfl, ⟨Homeomorph.trans ?_ (Homeomorph.setCongr hcompl.symm)⟩⟩
  exact
    { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun q => rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end Surface
