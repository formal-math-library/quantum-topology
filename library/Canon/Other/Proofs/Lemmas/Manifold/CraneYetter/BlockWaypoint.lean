import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockEye
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockPolygon
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockStage

/-!
# Waypoints of the isotopy of the graph of centres of a block

A waypoint has linear charts at the five nodes, and each tube follows a rounded polygon of sixteen
edges that leaves and reaches its nodes along their legs. Away from the nodes the cross section is
the frame of the eye turned by a rounded polygon of complex numbers. Two waypoints are interpolated
vertex by vertex.

## Main definitions

* `Canon.CraneYetter.BlockWaypoint`, `BlockWaypoint.stage`, `BlockWaypoint.mix`;
* `Canon.CraneYetter.frameMap`: a linear map from the images of the coordinate vectors.

## Main results

* `Canon.CraneYetter.exists_roundedPolygon_piece`, `exists_roundedPolygon_velocity`;
* `Canon.CraneYetter.BlockWaypoint.carried`: the criterion for the interpolation.
-/

open Set Filter Metric Real
open scoped ContDiff Topology

noncomputable section

namespace Canon.CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The linear map with the given images of the coordinate vectors. -/
def frameMap (N : Fin 3 → E) (x : E) : E := x 0 • N 0 + x 1 • N 1 + x 2 • N 2

/-- The vertex at an end of the polygon of an arc. -/
def endIndex (e : Bool) : ℕ := if e then 16 else 0

/-- The vertex next to an end of the polygon of an arc. -/
def nextIndex (e : Bool) : ℕ := if e then 15 else 1

/-- The share of the frame of the eye at a time from an end. -/
def endFade (x : ℝ) : ℝ := smoothTransition (4 * x - 1)

theorem endFade_mem (x : ℝ) : endFade x ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem endFade_of_le {x : ℝ} (h : x ≤ 1 / 4) : endFade x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem endFade_of_ge {x : ℝ} (h : 1 / 2 ≤ x) : endFade x = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem contDiff_endFade : ContDiff ℝ ∞ endFade :=
  smoothTransition.contDiff.comp (by fun_prop)

theorem frameMap_add (N : Fin 3 → E) (x y : E) :
    frameMap N (x + y) = frameMap N x + frameMap N y := by
  simp [frameMap]; module

theorem frameMap_smul (N : Fin 3 → E) (t : ℝ) (x : E) : frameMap N (t • x) = t • frameMap N x := by
  simp [frameMap]; module

/-- A cross section is linear in the place across. -/
theorem legSection_eq (m : Fin 4) (w : ℂ) :
    legSection m w = w.re • legSection m 1 + w.im • legSection m Complex.I := by
  ext i
  fin_cases i <;> fin_cases m <;>
    simp [legSection, nodeVector, triangleLift, strandFace, Fin.insertNth, Fin.succAboveCases,
      Fin.castPred, Fin.castLT] <;> ring

theorem frameMap_legPoint (N : Fin 3 → E) (m : Fin 4) (p : E) :
    frameMap N (legPoint m p) = p 0 • frameMap N (legDir m) +
      p 1 • frameMap N (legSection m 1) + p 2 • frameMap N (legSection m Complex.I) := by
  rw [legPoint, legSection_eq m (tubeAcross p), frameMap_add, frameMap_add, frameMap_smul,
    frameMap_smul, frameMap_smul, tubeAcross, ← add_assoc]

/-! ### Rounded polygons of sixteen edges -/

section Polygon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : ℕ → V)

/-- The rounded polygon is linear in its vertices. -/
theorem roundedPolygon_mix (Q : ℕ → V) (v x : ℝ) :
    roundedPolygon (fun i => (1 - v) • P i + v • Q i) 16 x =
      (1 - v) • roundedPolygon P 16 x + v • roundedPolygon Q 16 x := by
  simp only [roundedPolygon, Finset.sum_range_succ, Finset.sum_range_zero]
  module

theorem deriv_roundedPolygon_mix (Q : ℕ → V) (v x : ℝ) :
    deriv (roundedPolygon (fun i => (1 - v) • P i + v • Q i) 16) x =
      (1 - v) • deriv (roundedPolygon P 16) x + v • deriv (roundedPolygon Q 16) x := by
  rw [funext (roundedPolygon_mix P Q v)]
  exact ((((hasDerivAt_roundedPolygon P 16 x).differentiableAt.hasDerivAt).const_smul (1 - v)).add
    (((hasDerivAt_roundedPolygon Q 16 x).differentiableAt.hasDerivAt).const_smul v)).deriv

/-- The curve depends only on the first seventeen vertices. -/
theorem roundedPolygon_congr {Q : ℕ → V} (h : ∀ i ≤ 16, P i = Q i) (x : ℝ) :
    roundedPolygon P 16 x = roundedPolygon Q 16 x := by
  simp only [roundedPolygon]
  rw [h 0 (by norm_num), h 1 (by norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega)]

/-- Near the first vertex the polygon is straight. -/
theorem roundedPolygon_first {x : ℝ} (h : x ≤ 3 / 4) :
    roundedPolygon P 16 x = P 0 + x • (P 1 - P 0) := by
  simpa using roundedPolygon_edge P 16 (k := 0) (x := x) (by norm_num) (.inl rfl) (.inr (by simpa))

/-- Near the last vertex the polygon is straight. -/
theorem roundedPolygon_last {x : ℝ} (h : 15 + 1 / 4 ≤ x) :
    roundedPolygon P 16 x = P 15 + (x - 15) • (P 16 - P 15) := by
  simpa using roundedPolygon_edge P 16 (k := 15) (x := x) (by norm_num)
    (.inr (by push_cast; linarith))
    (.inl rfl)

theorem deriv_roundedPolygon_first {x : ℝ} (h : x < 3 / 4) :
    deriv (roundedPolygon P 16) x = P 1 - P 0 := by
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem (Iio_mem_nhds h)
    fun y hy => roundedPolygon_first P (le_of_lt hy))).deriv
  simpa using ((hasDerivAt_id x).smul_const (P 1 - P 0)).const_add (P 0)

theorem deriv_roundedPolygon_last {x : ℝ} (h : 15 + 1 / 4 < x) :
    deriv (roundedPolygon P 16) x = P 16 - P 15 := by
  refine (HasDerivAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem (Ioi_mem_nhds h)
    fun y hy => roundedPolygon_last P (le_of_lt hy))).deriv
  simpa using (((hasDerivAt_id x).sub_const 15).smul_const (P 16 - P 15)).const_add (P 15)

/-- The corners of the piece of a polygon round the vertex `i`: the middle of the edge before,
the vertex, and the middle of the edge after. -/
def pieceCorner (i : ℕ) : Fin 3 → V :=
  ![(1 / 2 : ℝ) • (P (i - 1) + P i), P i,
    if i < 16 then (1 / 2 : ℝ) • (P i + P (i + 1)) else P i]

/-- Within half a unit of time of a vertex the point is a convex combination of the corners of
its piece, with weights depending on the time alone. -/
theorem exists_roundedPolygon_piece {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ (i : ℕ) (l : Fin 3 → ℝ), i ≤ 16 ∧ |x - i| ≤ 1 / 2 ∧ (∀ a, 0 ≤ l a) ∧ ∑ a, l a = 1 ∧
      ∀ (Q : ℕ → V), roundedPolygon Q 16 x = ∑ a, l a • pieceCorner Q i a := by
  simp only [Fin.sum_univ_three]
  rcases le_or_gt x (1 / 2) with h | h
  · refine ⟨0, ![0, 1 - 2 * x, 2 * x], by norm_num, by rw [abs_le]; constructor <;> simp <;>
      linarith [hx.1], fun a => ?_, by simp, fun Q => ?_⟩
    · fin_cases a <;> simp <;> linarith [hx.1]
    · rw [roundedPolygon_first Q (by linarith)]
      simp [pieceCorner]
      module
  rcases le_or_gt (15 + 1 / 2) x with h' | h'
  · refine ⟨16, ![2 * (16 - x), 1 - 2 * (16 - x), 0], le_rfl, by rw [abs_le]; constructor <;>
      simp <;> linarith [hx.2], fun a => ?_, by simp, fun Q => ?_⟩
    · fin_cases a <;> simp <;> linarith [hx.2]
    · rw [roundedPolygon_last Q (by linarith)]
      simp [pieceCorner]
      module
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, k + 1 < 16 ∧ x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊x - 1 / 2⌋₊ := ⟨_, rfl⟩
    have h1 := Nat.floor_le (show 0 ≤ x - 1 / 2 by linarith)
    have h2 := Nat.lt_floor_add_one (x - 1 / 2)
    rw [← hk] at h1 h2
    refine ⟨k, ?_, by constructor <;> linarith⟩
    have : (k : ℝ) < 15 := by linarith
    have : k < 15 := by exact_mod_cast this
    omega
  have hy : x - (k + 1) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
  set a : ℝ := 2 * (cornerRamp (x - (k + 1)) - (x - (k + 1))) with ha
  set b : ℝ := 2 * cornerRamp (x - (k + 1)) with hb
  refine ⟨k + 1, ![a, 1 - a - b, b], by omega, ?_, fun i => ?_, by simp; ring, fun Q => ?_⟩
  · push_cast
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2]
  · have := two_mul_cornerRamp_sub_le hy
    fin_cases i <;> simp [ha, hb] <;>
      linarith [le_cornerRamp (x - (k + 1)), cornerRamp_nonneg (x - (k + 1))]
  · rw [roundedPolygon_eq_ramps Q 16 (by omega) hy]
    simp [pieceCorner, hk, ha, hb]
    module

/-- The velocity is between those of two neighbouring edges, in shares depending on the time. -/
theorem exists_roundedPolygon_velocity {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 16) :
    ∃ (k : ℕ) (σ : ℝ), k < 15 ∧ |x - (k + 1)| ≤ 1 ∧ σ ∈ Icc (0 : ℝ) 1 ∧
      deriv (roundedPolygon P 16) x =
        (1 - σ) • (P (k + 1) - P k) + σ • (P (k + 2) - P (k + 1)) := by
  rcases lt_or_ge x (1 / 2) with h | h
  · refine ⟨0, 0, by norm_num, by rw [abs_le]; constructor <;> simp <;> linarith [hx.1],
      ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [deriv_roundedPolygon_first P (by linarith)]
    simp
  rcases lt_or_ge (15 + 1 / 2) x with h' | h'
  · refine ⟨14, 1, by norm_num, by rw [abs_le]; constructor <;> simp <;> linarith [hx.2],
      ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [deriv_roundedPolygon_last P (by linarith)]
    simp
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℕ, k < 15 ∧ x ∈ Icc ((k : ℝ) + 1 / 2) (k + 3 / 2) := by
    rcases eq_or_lt_of_le h' with rfl | h'
    · exact ⟨14, by norm_num, by constructor <;> norm_num⟩
    refine ⟨⌊x - 1 / 2⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (by linarith)]
      push_cast
      linarith
    · have h1 := Nat.floor_le (show 0 ≤ x - 1 / 2 by linarith)
      have h2 := Nat.lt_floor_add_one (x - 1 / 2)
      constructor <;> linarith
  obtain ⟨a, b, σ, -, -, -, hσ, -, he⟩ := exists_roundedPolygon_corner P 16 (by omega) hk'
  exact ⟨k, σ, hk, by rw [abs_le]; constructor <;> linarith [hk'.1, hk'.2], hσ, he⟩

end Polygon

/-- Linear charts at the nodes and two polygons for each tube: of the places and of the turns. -/
@[ext]
structure BlockWaypoint where
  /-- The centre of a node. -/
  centre : Fin 5 → E
  /-- The images of the coordinate vectors of a node. -/
  frame : Fin 5 → Fin 3 → E
  /-- The vertices of the polygon of a tube. -/
  vertex : Fin 10 → ℕ → E
  /-- The numbers that turn the frame of the eye. -/
  turn : Fin 10 → ℕ → ℂ
  vertex_end : ∀ j e, vertex j (endIndex e) = centre (arcEnd true j e).1
  vertex_next : ∀ j e, vertex j (nextIndex e) = centre (arcEnd true j e).1 +
    frameMap (frame (arcEnd true j e).1) (legDir (endSlot j e))
  turn_end : ∀ j e, turn j (endIndex e) = turn j (nextIndex e)

namespace BlockWaypoint

variable (W W' : BlockWaypoint)

/-- The chart of a node. -/
def nodeMap (k : Fin 5) (x : E) : E := W.centre k + frameMap (W.frame k) x

/-- The axis of a tube. -/
def axis (j : Fin 10) : ℝ → E := roundedPolygon (W.vertex j) 16

/-- The turn of the frame of the eye along a tube. -/
def turnAt (j : Fin 10) : ℝ → ℂ := roundedPolygon (W.turn j) 16

/-- A vector across a tube at an end, in the chart of the node. -/
def endField (j : Fin 10) (e : Bool) (w : ℂ) : E :=
  frameMap (W.frame (arcEnd true j e).1) (legSection (endSlot j e) w)

/-- The velocity of a tube at an end. -/
def endVelocity (j : Fin 10) (e : Bool) : E :=
  (if e then (-1 : ℝ) else 1) • frameMap (W.frame (arcEnd true j e).1) (legDir (endSlot j e))

/-- A vector across a tube. -/
def across (j : Fin 10) (w : ℂ) (x : ℝ) : E :=
  (1 - endFade x) • W.endField j false w + (1 - endFade (16 - x)) • W.endField j true w +
    (endFade x + endFade (16 - x) - 1) • eyeFrame (W.turnAt j x * w) (deriv (W.axis j) x)

/-- The chart of a tube. -/
def tubeMap (j : Fin 10) : E → E :=
  axisChart (W.axis j) (W.across j 1) (W.across j Complex.I)

theorem contDiff_axis (j : Fin 10) : ContDiff ℝ ∞ (W.axis j) := contDiff_roundedPolygon _ _

theorem contDiff_across (j : Fin 10) (w : ℂ) : ContDiff ℝ ∞ (W.across j w) := by
  have hd : ContDiff ℝ ∞ (deriv (W.axis j)) :=
    (contDiff_infty_iff_deriv.1 (W.contDiff_axis j)).2
  have hg : ContDiff ℝ ∞ (W.turnAt j) := contDiff_roundedPolygon _ _
  have hre : ContDiff ℝ ∞ fun x => (W.turnAt j x * w).re :=
    Complex.reCLM.contDiff.comp (hg.mul contDiff_const)
  have him : ContDiff ℝ ∞ fun x => (W.turnAt j x * w).im :=
    Complex.imCLM.contDiff.comp (hg.mul contDiff_const)
  have hd' := (contDiff_piLp 2).1 hd
  have h0 := hd' 0
  have h1 := hd' 1
  have hf := contDiff_endFade
  have hf' : ContDiff ℝ ∞ fun x => endFade (16 - x) := hf.comp (by fun_prop)
  have he : ContDiff ℝ ∞ fun x => eyeFrame (W.turnAt j x * w) (deriv (W.axis j) x) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [eyeFrame, shadowLeft] <;> fun_prop
  exact (((contDiff_const.sub hf).smul contDiff_const).add
    ((contDiff_const.sub hf').smul contDiff_const)).add (((hf.add hf').sub contDiff_const).smul he)

/-- Within a quarter of a unit of time of an end the tube is linear in the chart of the node. -/
theorem tubeMap_eq_nodeMap (j : Fin 10) (e : Bool) {p : E} (hp : p 0 ≤ 1 / 4) :
    W.tubeMap j (fromEnd e p) =
      W.nodeMap (arcEnd true j e).1 (legPoint (endSlot j e) p) := by
  rw [nodeMap, frameMap_legPoint]
  have h0 := W.vertex_end j e
  have h1 := W.vertex_next j e
  cases e
  · simp only [endIndex, nextIndex, Bool.false_eq_true, ↓reduceIte] at h0 h1
    simp only [tubeMap, axisChart, across, fromEnd, endField, axis, Bool.false_eq_true,
      ↓reduceIte, endFade_of_le hp, endFade_of_ge (show 1 / 2 ≤ 16 - p 0 by linarith),
      Matrix.cons_val, roundedPolygon_first (W.vertex j) (show p 0 ≤ 3 / 4 by linarith)]
    simp [h0, h1]
    module
  · simp only [endIndex, nextIndex, ↓reduceIte] at h0 h1
    simp only [tubeMap, axisChart, across, fromEnd, endField, axis, ↓reduceIte, stageLength,
      Matrix.cons_val, sub_sub_cancel, endFade_of_le hp,
      endFade_of_ge (show 1 / 2 ≤ 16 - p 0 by linarith),
      roundedPolygon_last (W.vertex j) (show 15 + 1 / 4 ≤ 16 - p 0 by linarith)]
    simp [h0, h1]
    module

/-- The stage of a waypoint. -/
def stage : BlockStage where
  node := W.nodeMap
  tube := W.tubeMap
  contDiffOn_node k := by
    refine ContDiff.contDiffOn ?_
    have h : ∀ i, ContDiff ℝ ∞ fun p : E => p i := fun i => by fun_prop
    exact contDiff_const.add ((((h 0).smul contDiff_const).add
      ((h 1).smul contDiff_const)).add ((h 2).smul contDiff_const))
  contDiffOn_tube j :=
    (contDiff_axisChart (W.contDiff_axis j) (W.contDiff_across j _)
      (W.contDiff_across j _)).contDiffOn
  tube_eq_node j e := by
    have h : ∀ᶠ p : E in 𝓝 0, p 0 ≤ 1 / 4 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (ge_mem_nhds (by norm_num))
    exact h.mono fun p hp => W.tubeMap_eq_nodeMap j e hp

/-- The stage depends only on the first seventeen vertices and turns. -/
theorem stage_congr (hc : W.centre = W'.centre) (hN : W.frame = W'.frame)
    (hP : ∀ j, ∀ i ≤ 16, W.vertex j i = W'.vertex j i)
    (hg : ∀ j, ∀ i ≤ 16, W.turn j i = W'.turn j i) : W.stage = W'.stage := by
  have hax : ∀ j, W.axis j = W'.axis j := fun j => funext (roundedPolygon_congr _ (hP j))
  have hturn : ∀ j, W.turnAt j = W'.turnAt j := fun j => funext (roundedPolygon_congr _ (hg j))
  have hn : W.nodeMap = W'.nodeMap := funext fun k => funext fun x => by
    simp only [nodeMap, hc, hN]
  have ht : W.tubeMap = W'.tubeMap := funext fun j => funext fun p => by
    simp only [tubeMap, across, endField, axisChart, hax, hturn, hN]
  simp only [stage, hn, ht]

/-- The interpolation of two waypoints. -/
def mix (v : ℝ) : BlockWaypoint where
  centre k := (1 - v) • W.centre k + v • W'.centre k
  frame k i := (1 - v) • W.frame k i + v • W'.frame k i
  vertex j i := (1 - v) • W.vertex j i + v • W'.vertex j i
  turn j i := (1 - v) • W.turn j i + v • W'.turn j i
  vertex_end j e := by rw [W.vertex_end, W'.vertex_end]
  vertex_next j e := by
    rw [W.vertex_next, W'.vertex_next]
    simp [frameMap]
    module
  turn_end j e := by rw [W.turn_end, W'.turn_end]

theorem mix_zero : W.mix W' 0 = W := by ext <;> simp [mix]

theorem mix_one : W.mix W' 1 = W' := by ext <;> simp [mix]

/-- A linear combination of two vectors in the time. -/
private theorem contDiff_timeMix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun q : ℝ × E => (1 - q.1) • f q + q.1 • g q :=
  ((contDiff_const.sub contDiff_fst).smul hf).add (contDiff_fst.smul hg)

/-- The interpolated frames of the eye are smooth in the time and the point. -/
private theorem contDiff_mix_across (j : Fin 10) (w : ℂ) :
    ContDiff ℝ ∞ fun q : ℝ × E => (W.mix W' q.1).across j w (q.2 0) := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × E => q.2 0 := by fun_prop
  have hend : ∀ e, ContDiff ℝ ∞ fun q : ℝ × E => (W.mix W' q.1).endField j e w := fun e => by
    have h : ContDiff ℝ ∞ fun q : ℝ × E =>
        (1 - q.1) • W.endField j e w + q.1 • W'.endField j e w :=
      contDiff_timeMix contDiff_const contDiff_const
    convert h using 2 with q
    simp only [endField]
    generalize legSection (endSlot j e) w = x
    simp only [mix, frameMap]
    module
  have hd : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E =>
      deriv ((W.mix W' q.1).axis j) (q.2 0) i := fun i => by
    have h := (contDiff_piLp 2).1 (contDiff_timeMix
      ((contDiff_infty_iff_deriv.1 (W.contDiff_axis j)).2.comp hx)
      ((contDiff_infty_iff_deriv.1 (W'.contDiff_axis j)).2.comp hx)) i
    convert h using 2 with q
    exact congrArg (fun y : E => y i) (deriv_roundedPolygon_mix _ _ _ _)
  have hg : ContDiff ℝ ∞ fun q : ℝ × E => (W.mix W' q.1).turnAt j (q.2 0) * w := by
    have e : ∀ v x, (W.mix W' v).turnAt j x = (1 - v) • W.turnAt j x + v • W'.turnAt j x :=
      fun v x => roundedPolygon_mix _ _ _ _
    simp only [e]
    exact (contDiff_timeMix ((contDiff_roundedPolygon (W.turn j) 16).comp hx)
      ((contDiff_roundedPolygon (W'.turn j) 16).comp hx)).mul contDiff_const
  have hre := Complex.reCLM.contDiff.comp hg
  have him := Complex.imCLM.contDiff.comp hg
  have hd0 := hd 0
  have hd1 := hd 1
  have he : ContDiff ℝ ∞ fun q : ℝ × E =>
      eyeFrame ((W.mix W' q.1).turnAt j (q.2 0) * w) (deriv ((W.mix W' q.1).axis j) (q.2 0)) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · simpa [eyeFrame, shadowLeft] using hre.mul hd1.neg
    · simpa [eyeFrame, shadowLeft] using hre.mul hd0
    · simpa [eyeFrame, shadowLeft] using him.mul contDiff_const
  have hf : ContDiff ℝ ∞ fun q : ℝ × E => endFade (q.2 0) := contDiff_endFade.comp hx
  have hf' : ContDiff ℝ ∞ fun q : ℝ × E => endFade (16 - q.2 0) :=
    contDiff_endFade.comp (contDiff_const.sub hx)
  exact (((contDiff_const.sub hf).smul (hend false)).add
    ((contDiff_const.sub hf').smul (hend true))).add (((hf.add hf').sub contDiff_const).smul he)

/-- The interpolated tubes are smooth in the time and the point. -/
private theorem contDiff_mix_tubeMap (j : Fin 10) :
    ContDiff ℝ ∞ fun q : ℝ × E => (W.mix W' q.1).tubeMap j q.2 := by
  have hi : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => q.2 i := fun i => by fun_prop
  have ha : ContDiff ℝ ∞ fun q : ℝ × E => (W.mix W' q.1).axis j (q.2 0) := by
    have h := contDiff_timeMix ((W.contDiff_axis j).comp (hi 0))
      ((W'.contDiff_axis j).comp (hi 0))
    convert h using 2 with q
    exact roundedPolygon_mix _ _ _ _
  exact (ha.add ((hi 1).smul (contDiff_mix_across W W' j 1))).add
    ((hi 2).smul (contDiff_mix_across W W' j Complex.I))

/-- A waypoint whose end frames mix with those of the eye, with regular shadow and turn, has
immersed tubes. -/
theorem fderiv_tubeMap_injective (j : Fin 10)
    (hframe : ∀ e, 0 < tripleVolume (W.endVelocity j e) (W.endField j e 1)
        (W.endField j e Complex.I) ∧
      0 ≤ mixedVolume (W.endVelocity j e) (W.endField j e 1) (W.endField j e Complex.I)
        (W.turn j (endIndex e)))
    {x : ℝ} (hc : deriv (W.axis j) x 0 ≠ 0 ∨ deriv (W.axis j) x 1 ≠ 0) (hg : W.turnAt j x ≠ 0) :
    Function.Injective (fderiv ℝ (W.tubeMap j) !₂[x, 0, 0]) := by
  have hd : ∀ {f : ℝ → E}, ContDiff ℝ ∞ f → DifferentiableAt ℝ f x := fun {f} hf =>
    (hf.differentiable (by simp)).differentiableAt
  refine fderiv_axisChart_injective (hd (W.contDiff_axis j)) (hd (W.contDiff_across j _))
    (hd (W.contDiff_across j _)) (ne_of_gt ?_)
  -- the frame of the eye, faded into that of the node
  have blend : ∀ (e : Bool) (τ : ℝ), τ ∈ Icc (0 : ℝ) 1 → deriv (W.axis j) x = W.endVelocity j e →
      W.turnAt j x = W.turn j (endIndex e) →
      (∀ w, W.across j w x =
        (1 - τ) • W.endField j e w + τ • eyeFrame (W.turnAt j x * w) (deriv (W.axis j) x)) →
      0 < tripleVolume (deriv (W.axis j) x) (W.across j 1 x) (W.across j Complex.I x) := by
    intro e τ hτ hd hge hac
    obtain ⟨hv1, hv2⟩ := hframe e
    rw [hac, hac, mul_one]
    refine tripleVolume_blend_pos hτ ?_ ?_ hg hc <;> rw [hd]
    · exact hv1
    · rw [hge]; exact hv2
  rcases le_or_gt x (1 / 2) with h | h
  · have h0 := W.vertex_end j false
    have h1 := W.vertex_next j false
    have g1 := W.turn_end j false
    simp only [endIndex, nextIndex, Bool.false_eq_true, ↓reduceIte] at h0 h1 g1
    refine blend false (endFade x) (endFade_mem x) ?_ ?_ fun w => ?_
    · rw [axis, deriv_roundedPolygon_first _ (by linarith), h0, h1]
      simp [endVelocity]
    · rw [turnAt, roundedPolygon_first _ (by linarith), ← g1]
      simp [endIndex]
    · simp [across, endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]
  rcases le_or_gt x (15 + 1 / 2) with h' | h'
  · have e : ∀ w, W.across j w x = eyeFrame (W.turnAt j x * w) (deriv (W.axis j) x) := fun w => by
      simp [across, endFade_of_ge h.le, endFade_of_ge (show 1 / 2 ≤ 16 - x by linarith)]
    rw [e, e, mul_one, tripleVolume_eye]
    refine mul_pos (mul_pos (Complex.normSq_pos.2 hg) ?_) (by norm_num [eyeHeight])
    rcases hc with h | h <;> positivity
  · have h0 := W.vertex_end j true
    have h1 := W.vertex_next j true
    have g1 := W.turn_end j true
    simp only [endIndex, nextIndex, ↓reduceIte] at h0 h1 g1
    refine blend true (endFade (16 - x)) (endFade_mem _) ?_ ?_ fun w => ?_
    · rw [axis, deriv_roundedPolygon_last _ (by linarith), h0, h1]
      simp [endVelocity]
    · rw [turnAt, roundedPolygon_last _ (by linarith), g1]
      simp [endIndex, g1]
    · simp [across, endFade_of_ge h.le]

/-- The criterion: along the interpolation the frames of the nodes mix with those of the eye at
both ends of every tube, shadows and turns are regular, and the axes meet only at nodes. -/
theorem carried
    (hframe : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j e,
      let U := W.mix W' v
      0 < tripleVolume (U.endVelocity j e) (U.endField j e 1) (U.endField j e Complex.I) ∧
        0 ≤ mixedVolume (U.endVelocity j e) (U.endField j e 1) (U.endField j e Complex.I)
          (U.turn j (endIndex e)))
    (hshadow : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ x ∈ Icc (0 : ℝ) 16,
      deriv ((W.mix W' v).axis j) x 0 ≠ 0 ∨ deriv ((W.mix W' v).axis j) x 1 ≠ 0)
    (hturn : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ x ∈ Icc (0 : ℝ) 16, (W.mix W' v).turnAt j x ≠ 0)
    (hmeet : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ x ∈ Icc (0 : ℝ) 16, ∀ y ∈ Icc (0 : ℝ) 16,
      (W.mix W' v).axis i x = (W.mix W' v).axis j y →
        i = j ∧ x = y ∨ ∃ e e', (arcEnd true i e).1 = (arcEnd true j e').1 ∧
          x = endIndex e ∧ y = endIndex e') :
    W.stage.Carried W'.stage := by
  have key := BlockStage.carried_of_family (fun v => (W.mix W' v).stage) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [mix_zero, mix_one] using key
  · intro k
    refine ContDiff.contDiffOn ?_
    have h : ∀ i, ContDiff ℝ ∞ fun q : ℝ × E => q.2 i := fun i => by fun_prop
    have hl : ∀ a b : E, ContDiff ℝ ∞ fun q : ℝ × E => (1 - q.1) • a + q.1 • b := fun a b =>
      ((contDiff_const.sub contDiff_fst).smul contDiff_const).add
        (contDiff_fst.smul contDiff_const)
    exact (hl _ _).add ((((h 0).smul (hl _ _)).add ((h 1).smul (hl _ _))).add ((h 2).smul (hl _ _)))
  · exact fun j => (contDiff_mix_tubeMap W W' j).contDiffOn
  · intro j e
    have h : ∀ᶠ p : E in 𝓝 0, p 0 ≤ 1 / 4 :=
      ((show Continuous fun p : E => p 0 by fun_prop).tendsto' 0 0 rfl).eventually
        (ge_mem_nhds (by norm_num))
    exact h.mono fun p hp v _ => (W.mix W' v).tubeMap_eq_nodeMap j e hp
  · intro v hv k
    obtain ⟨j, e, rfl⟩ := BlockStage.exists_arcEnd_eq k
    set U := W.mix W' v
    set N := U.frame (arcEnd true j e).1
    have hdet : tripleVolume (frameMap N (legDir (endSlot j e))) (U.endField j e 1)
        (U.endField j e Complex.I) ≠ 0 := fun h0 => by
      have h := (hframe v hv j e).1
      have : tripleVolume (U.endVelocity j e) (U.endField j e 1) (U.endField j e Complex.I) =
          (if e then (-1 : ℝ) else 1) * tripleVolume (frameMap N (legDir (endSlot j e)))
            (U.endField j e 1) (U.endField j e Complex.I) := by
        cases e
        · simp [endVelocity, tripleVolume, N, U]
        · simp [endVelocity, tripleVolume, N, U]
          ring
      rw [this, h0, mul_zero] at h
      exact lt_irrefl _ h
    have hF : HasFDerivAt (U.nodeMap (arcEnd true j e).1)
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (N 0) +
          (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight (N 1) +
          (EuclideanSpace.proj (𝕜 := ℝ) 2).smulRight (N 2)) 0 :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.smul_const _).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.smul_const _)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt.smul_const _)).const_add _
    show Function.Injective (fderiv ℝ (U.nodeMap _) 0)
    rw [hF.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have hz' : frameMap N (legPoint (endSlot j e) (legInv (endSlot j e) z)) = 0 := by
      rw [legPoint_legInv]
      simpa [frameMap] using hz
    rw [frameMap_legPoint] at hz'
    obtain ⟨a, b, c⟩ := eq_zero_of_tripleVolume_ne_zero hdet hz'
    have : legInv (endSlot j e) z = 0 := by ext i; fin_cases i <;> simp [a, b, c]
    rw [← legPoint_legInv (endSlot j e) z, this, legPoint_zero]
  · exact fun v hv j x hx => fderiv_tubeMap_injective _ j (hframe v hv j)
      (hshadow v hv j x (by simpa [stageLength] using hx))
      (hturn v hv j x (by simpa [stageLength] using hx))
  · intro v hv i j x hx y hy he
    simp only [stageLength] at hx hy
    have e0 : ∀ U : BlockWaypoint, ∀ j x, U.stage.tube j (tubeAxis x) = U.axis j x := fun U j x =>
      axisChart_axis _ _ _ x
    rw [e0, e0] at he
    rcases hmeet v hv i j x hx y hy he with h | ⟨e, e', hk, rfl, rfl⟩
    · exact .inl h
    · refine .inr ⟨e, e', hk, ?_, ?_⟩ <;> rw [fromEnd_zero] <;> congr 1 <;>
        simp [endIndex, stageLength]

end BlockWaypoint

end Canon.CraneYetter

end
