import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.BlockPlane
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The model of a tetrahedron's block in space

A tetrahedron goes radially into space about its centre: the point two thirds of the way to a
boundary point `β` goes two thirds of the way to the image of `β`. The four faces leave along four
straight legs in the horizontal plane, the faces `2`, `1`, `3`, `0` to the south, west, north and
east, and the surfaces of constant height are multiples of one smooth surface about the centre, a
sphere with the four legs as cylinders.

## Main definitions

* `Canon.ChainMail.blockShape`: that surface, as a function of the direction;
* `Canon.ChainMail.positiveModel`, `Canon.ChainMail.blockMap`: the map for a positive
  tetrahedron and, with its mirror image, for either sign;
* `Canon.ChainMail.blockFace`: the face at a hole;
* `Canon.ChainMail.faceDisc`: the place of a face in the end disc of its leg.

## Main results

* `Canon.ChainMail.continuousOn_blockMap`, `Canon.ChainMail.blockMap_injOn`.
-/

open Set Real
open scoped Topology ContDiff

noncomputable section

namespace Canon.ChainMail

/-- The share of the sphere in the surface at the sine `s` of the angle with the axis of a leg. -/
def legShare (s : ℝ) : ℝ := smoothTransition ((s - 1 / 10) / (1 / 40))

/-- How far the surface is beyond the sphere at the squared sine `s` of the angle with an axis. -/
def legBulge (s : ℝ) : ℝ := (1 - legShare √s) * (1 / (8 * √s) - 1)

/-- The distance from the centre of the surface of height one in the direction of `x`. -/
def blockShape (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + legBulge ((x 1 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2) + legBulge ((x 0 ^ 2 + x 2 ^ 2) / ‖x‖ ^ 2)

/-- The direction of the leg of a face. -/
def legAxis : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, -1, 0], !₂[0, 1, 0]]

/-- The right hand side of a leg, looking along it. -/
def legRight : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, -1, 0], !₂[0, 1, 0], !₂[-1, 0, 0], !₂[1, 0, 0]]

/-- The upright direction. -/
def upright : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

/-- The kind of the hole of a face. -/
def legTurn : Fin 4 → ℝ := ![-1, 1, 0, 0]

/-- The centred coordinates (right, up) of the part of `u` in a face, homogeneous in the distance
from the centre of the tetrahedron. -/
def faceCoord (i : Fin 4) (u : Fin 4 → ℝ) : ℝ × ℝ :=
  ![(u 3 - u 2, -(2 / 3) * (2 * u 1 - u 2 - u 3)),
    (u 2 - u 3, -(2 / 3) * (2 * u 0 - u 2 - u 3)),
    (u 0 - u 1, 2 / 3 * (2 * u 3 - u 0 - u 1)),
    (u 1 - u 0, 2 / 3 * (2 * u 2 - u 0 - u 1))] i

/-- The boundary point of the tetrahedron at the point `e` of a cell. -/
def cellWeights (i : Fin 4) (e : ℝ × ℝ) : Fin 4 → ℝ :=
  ![![0, 1 / 2 - e.2 / 2, 1 / 4 - e.1 / 2 + e.2 / 4, 1 / 4 + e.1 / 2 + e.2 / 4],
    ![1 / 2 - e.2 / 2, 0, 1 / 4 + e.1 / 2 + e.2 / 4, 1 / 4 - e.1 / 2 + e.2 / 4],
    ![1 / 4 + e.1 / 2 - e.2 / 4, 1 / 4 - e.1 / 2 - e.2 / 4, 0, 1 / 2 + e.2 / 2],
    ![1 / 4 - e.1 / 2 - e.2 / 4, 1 / 4 + e.1 / 2 - e.2 / 4, 1 / 2 + e.2 / 2, 0]] i

/-- The tetrahedron about the centre of space: the vertices `0`, `1` below along the first axis,
`2`, `3` above along the second. -/
def realisePoint (w : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[w 1 - w 0, w 2 - w 3, w 2 + w 3 - w 0 - w 1]

/-- The direction of a point of a cell. -/
def cellVector (i : Fin 4) (e : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • realisePoint (cellWeights i e)

/-- The share of the straight leg at the gauge `g`: the gauge divided by that of the cap. -/
def axialShare (g : ℝ) : ℝ := 1 / (1 + capShift g / g)

/-- The image of a point of a face, given in its coordinates. -/
def faceImage (i : Fin 4) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (if faceGauge (legTurn i) p ≤ 9 / 10 then
      2 * axialShare (faceGauge (legTurn i) p) /
        (1 + apexSign (legTurn i) * (cellPoint (legTurn i) p).2)
    else faceGauge (legTurn i) p * blockShape (cellVector i (cellPoint (legTurn i) p)) /
      ‖cellVector i (cellPoint (legTurn i) p)‖) •
    cellVector i (cellPoint (legTurn i) p)

/-- The image of a point whose least coordinate is the `i`-th. -/
def conePoint (i : Fin 4) (u : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - 4 * u i) • faceImage i ((1 - 4 * u i)⁻¹ • faceCoord i u)

/-- A face nearest to a point. -/
def nearestFace (u : Fin 4 → ℝ) : Fin 4 :=
  (Finset.exists_min_image Finset.univ u Finset.univ_nonempty).choose

/-- The model of a positive tetrahedron. -/
def positiveModel (u : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) := conePoint (nearestFace u) u

/-- The reflection in the plane of the south and north legs. -/
def mirrorPoint (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-x 0, x 1, x 2]

/-- The model of a tetrahedron of either sign: that of a negative one is the mirror image. -/
def blockMap (positive : Bool) (u : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if positive then positiveModel u else mirrorPoint (positiveModel u)

/-- The faces at the holes south, west, north, east. -/
def blockFace (positive : Bool) : Fin 4 → Fin 4 :=
  if positive then ![2, 1, 3, 0] else ![2, 0, 3, 1]

/-- The coordinates (right, up) in its leg's end disc of the point with the coordinates `w` of a
face, on the positive side `b = true` of its triangle or the other, which sees the mirror image. -/
def faceDisc (b : Bool) (w : Fin 3 → ℝ) : ℝ × ℝ :=
  let q : ℝ × ℝ := (w 0 - w 1, 2 / 3 * (2 * w 2 - w 0 - w 1))
  let e := (faceGauge 0 q / 8) • cellDirection 0 0 q
  (if b then e.1 else -e.1, e.2)

/-! ### Faces and cells -/

lemma legTurn_cases (i : Fin 4) : legTurn i = 0 ∨ legTurn i = 1 ∨ legTurn i = -1 := by
  fin_cases i <;> simp [legTurn]

lemma nearestFace_le (u : Fin 4 → ℝ) (k : Fin 4) : u (nearestFace u) ≤ u k :=
  (Finset.exists_min_image Finset.univ u Finset.univ_nonempty).choose_spec.2 k (Finset.mem_univ k)

lemma cellWeights_self (i : Fin 4) (e : ℝ × ℝ) : cellWeights i e i = 0 := by
  fin_cases i <;> simp [cellWeights]

lemma sum_cellWeights (i : Fin 4) (e : ℝ × ℝ) : ∑ k, cellWeights i e k = 1 := by
  fin_cases i <;> simp [cellWeights, Fin.sum_univ_four] <;> ring

lemma cellWeights_nonneg {i : Fin 4} {e : ℝ × ℝ} (h : planeGauge (legTurn i) e ≤ 1) (k : Fin 4) :
    0 ≤ cellWeights i e k := by
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  obtain ⟨a, b⟩ : e.1 ≤ |e.1| ∧ -e.1 ≤ |e.1| := ⟨le_abs_self _, neg_le_abs _⟩
  fin_cases i <;> fin_cases k <;>
    simp [cellWeights, legTurn, apexSign] at * <;> linarith

lemma eq_of_cellWeights {i : Fin 4} {e e' : ℝ × ℝ} (h : cellWeights i e = cellWeights i e') :
    e = e' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  fin_cases i <;> simp [cellWeights] at * <;> exact Prod.ext (by linarith) (by linarith)

/-- On the edge of its cell a point has a second coordinate zero. -/
lemma planeGauge_eq_one_of_eq_zero {i k : Fin 4} (hk : k ≠ i) {e : ℝ × ℝ}
    (h : planeGauge (legTurn i) e ≤ 1) (h0 : cellWeights i e k = 0) :
    planeGauge (legTurn i) e = 1 := by
  refine le_antisymm h ?_
  rw [planeGauge, le_max_iff]
  obtain ⟨a, b⟩ : e.1 ≤ |e.1| ∧ -e.1 ≤ |e.1| := ⟨le_abs_self _, neg_le_abs _⟩
  fin_cases i <;> fin_cases k <;>
    simp [cellWeights, legTurn, apexSign] at * <;>
    first | exact .inl (by linarith) | exact .inr (by linarith)

lemma eq_of_realisePoint {w w' : Fin 4 → ℝ} (hs : ∑ k, w k = ∑ k, w' k)
    (h : realisePoint w = realisePoint w') : w = w' := by
  have h0 : realisePoint w 0 = realisePoint w' 0 := by rw [h]
  have h1 : realisePoint w 1 = realisePoint w' 1 := by rw [h]
  have h2 : realisePoint w 2 = realisePoint w' 2 := by rw [h]
  simp [realisePoint] at h0 h1 h2
  simp only [Fin.sum_univ_four] at hs
  funext k
  fin_cases k <;> simp <;> linarith

/-- In axis coordinates the direction of a cell point. -/
lemma cellVector_eq (i : Fin 4) (e : ℝ × ℝ) :
    cellVector i e = (1 + apexSign (legTurn i) * e.2) • legAxis i + (2 * e.1) • legRight i +
      (2 * e.2) • upright := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [cellVector, realisePoint, cellWeights, legAxis, legRight, upright, legTurn, apexSign] <;>
    ring

/-- Two points of cells on one ray are the same boundary point. -/
lemma cellWeights_eq_of_smul {i j : Fin 4} {e e' : ℝ × ℝ} (he : planeGauge (legTurn i) e ≤ 1)
    (he' : planeGauge (legTurn j) e' ≤ 1) {t : ℝ} (ht : 0 < t)
    (h : cellVector i e = t • cellVector j e') : t = 1 ∧ cellWeights i e = cellWeights j e' := by
  have h' : cellWeights i e = fun k => 1 / 4 + t * (cellWeights j e' k - 1 / 4) := by
    refine eq_of_realisePoint ?_ ?_
    · simp only [sum_cellWeights, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp
    · have e1 := congrArg (fun x => (2 : ℝ)⁻¹ • x) h
      simp only [cellVector, smul_smul] at e1
      norm_num at e1
      rw [e1]
      ext k
      fin_cases k <;> simp [realisePoint] <;> ring
  have ht1 : t = 1 := by
    have a := congrFun h' i
    have b := congrFun h' j
    simp only [cellWeights_self] at a b
    have ha := cellWeights_nonneg he' i
    have hb := cellWeights_nonneg he j
    nlinarith
  refine ⟨ht1, ?_⟩
  rw [h', ht1]
  funext k
  ring

lemma cellVector_ne_zero (i : Fin 4) (e : ℝ × ℝ) :
    cellVector i e ≠ 0 := by
  intro h
  have h' : cellWeights i e = fun _ => 1 / 4 := by
    refine eq_of_realisePoint (by simp [sum_cellWeights]) ?_
    have := smul_eq_zero.1 h
    rw [this.resolve_left (by norm_num)]
    ext k
    fin_cases k <;> simp [realisePoint]
  have := congrFun h' i
  rw [cellWeights_self] at this
  norm_num at this

/-- The height in terms of the coordinates. -/
lemma faceGauge_faceCoord (i : Fin 4) {u : Fin 4 → ℝ} (hu : ∑ k, u k = 1) :
    (∀ k, k ≠ i → 1 - u i - 3 * u k ≤ faceGauge (legTurn i) (faceCoord i u)) ∧
      ∃ k, k ≠ i ∧ faceGauge (legTurn i) (faceCoord i u) = 1 - u i - 3 * u k := by
  simp only [Fin.sum_univ_four] at hu
  constructor
  · intro k hk
    rw [faceGauge, le_max_iff]
    have a₁ := le_abs_self (u 3 - u 2)
    have a₂ := neg_le_abs (u 3 - u 2)
    have a₃ := le_abs_self (u 2 - u 3)
    have a₄ := neg_le_abs (u 2 - u 3)
    have a₅ := le_abs_self (u 0 - u 1)
    have a₆ := neg_le_abs (u 0 - u 1)
    have a₇ := le_abs_self (u 1 - u 0)
    have a₈ := neg_le_abs (u 1 - u 0)
    fin_cases i <;> fin_cases k <;> simp [faceCoord, legTurn, apexSign] at hk ⊢ <;>
      first | exact .inl (by linarith) | exact .inr (by linarith)
  · rw [faceGauge]
    rcases max_choice (-(3 / 2 * (apexSign (legTurn i) * (faceCoord i u).2)))
      (3 / 4 * (apexSign (legTurn i) * (faceCoord i u).2) + 3 / 2 * |(faceCoord i u).1|) with h | h
    · rw [h]
      refine ⟨![1, 0, 3, 2] i, ?_, ?_⟩ <;> fin_cases i <;>
        simp [faceCoord, legTurn, apexSign] <;> linarith
    · rw [h]
      rcases abs_choice (faceCoord i u).1 with ha | ha <;> rw [ha]
      · refine ⟨![2, 3, 1, 0] i, ?_, ?_⟩ <;> fin_cases i <;>
          simp [faceCoord, legTurn, apexSign] <;> linarith
      · refine ⟨![3, 2, 0, 1] i, ?_, ?_⟩ <;> fin_cases i <;>
          simp [faceCoord, legTurn, apexSign] <;> linarith

/-- The point of the face on the ray through `u`. -/
lemma faceGauge_scaled_le {i : Fin 4} {u : Fin 4 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 4))
    (hi : ∀ k, u i ≤ u k) :
    0 ≤ 1 - 4 * u i ∧ faceGauge (legTurn i) (faceCoord i u) ≤ 1 - 4 * u i ∧
      faceGauge (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u) ≤ 1 := by
  have h4 : 4 * u i ≤ 1 := by
    have := hu.2
    simp only [Fin.sum_univ_four] at this
    linarith [hi 0, hi 1, hi 2, hi 3]
  obtain ⟨k, -, hk⟩ := (faceGauge_faceCoord i hu.2).2
  have hle : faceGauge (legTurn i) (faceCoord i u) ≤ 1 - 4 * u i := by linarith [hi k]
  refine ⟨by linarith, hle, ?_⟩
  rw [faceGauge_smul (inv_nonneg.2 (by linarith)), mul_comm]
  rcases eq_or_lt_of_le (show 0 ≤ 1 - 4 * u i by linarith) with h | h
  · rw [← h, inv_zero, mul_zero]; exact zero_le_one
  · rw [← div_eq_mul_inv, div_le_one h]; exact hle

/-! ### The image of a face -/

variable (i : Fin 4)

lemma planeGauge_cellPoint_le {p : ℝ × ℝ} (hp : faceGauge (legTurn i) p ≤ 1) :
    planeGauge (legTurn i) (cellPoint (legTurn i) p) ≤ 1 ∧
      (faceGauge (legTurn i) p < 1 → planeGauge (legTurn i) (cellPoint (legTurn i) p) < 1) := by
  set σ := legTurn i
  have hσ := legTurn_cases i
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [cellPoint_zero, show planeGauge σ 0 = 0 by simp [planeGauge]]
    exact ⟨zero_le_one, fun _ => zero_lt_one⟩
  have hg : faceGauge σ p ∈ Icc (0 : ℝ) 1 := ⟨faceGauge_nonneg σ p, hp⟩
  set v := cellDirection σ (faceGauge σ p) p with hv
  have hlen := planeLength_cellDirection hσ (faceGauge σ p) hp0
  have hr := (cellRadius_nonneg hσ hlen hg).1
  obtain ⟨hG, -⟩ := planeGauge_bounds hσ hlen
  have e : planeGauge σ (cellPoint σ p) = cellRadius σ (faceGauge σ p) v * planeGauge σ v := by
    have h0 : 0 ≤ cellRadius σ (faceGauge σ p) v := le_trans (by linarith [hg.1]) hr
    simp only [cellPoint, ← hv, planeGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      abs_of_nonneg h0, mul_max_of_nonneg _ _ h0]
    ring_nf
  have hle := cellRadius_le hσ hlen hg
  rw [e]
  refine ⟨(mul_le_mul_of_nonneg_right hle hG.le).trans_eq (inv_mul_cancel₀ hG.ne'), fun hlt => ?_⟩
  have h1 := cellRadius_strictMonoOn hσ hlen hg ⟨zero_le_one, le_rfl⟩ hlt
  have h2 := cellRadius_le hσ hlen (g := 1) ⟨zero_le_one, le_rfl⟩
  exact (mul_lt_mul_of_pos_right (h1.trans_le h2) hG).trans_eq (inv_mul_cancel₀ hG.ne')

lemma legBulge_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ legBulge s := by
  have h := sqrt_pos.2 hs
  rcases le_or_gt √s (1 / 8) with h' | h'
  · refine mul_nonneg (sub_nonneg.2 (smoothTransition.le_one _)) (sub_nonneg.2 ?_)
    rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [legBulge, legShare, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

lemma legBulge_of_large {s : ℝ} (hs : 1 / 5 ≤ s) : legBulge s = 0 := by
  have : 1 / 8 ≤ √s := le_sqrt_of_sq_le (le_trans (by norm_num) hs)
  rw [legBulge, legShare, smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

/-- Inside the cap a leg of the surface is a cylinder of radius an eighth about its axis. -/
lemma blockShape_leg {e : ℝ × ℝ} (ha : 0 < 1 + apexSign (legTurn i) * e.2) (he : e ≠ 0)
    (hsmall : 20 * planeLength e ≤ 1 + apexSign (legTurn i) * e.2) :
    blockShape (cellVector i e) = ‖cellVector i e‖ / (16 * planeLength e) := by
  set x := cellVector i e with hx
  have hl := planeLength_pos he
  set a := 1 + apexSign (legTurn i) * e.2
  set l := planeLength e
  have hl2 := planeLength_sq e
  have hn : ‖x‖ ^ 2 = a ^ 2 + 4 * l ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx, cellVector_eq, hl2]
    simp only [Real.norm_eq_abs, sq_abs]
    fin_cases i <;> simp [a, legAxis, legRight, upright, legTurn, apexSign] <;> ring
  have hpos : 0 < ‖x‖ ^ 2 := by rw [hn]; positivity
  have hcases : ((x 1 ^ 2 + x 2 ^ 2) = 4 * l ^ 2 ∧ (x 0 ^ 2 + x 2 ^ 2) = a ^ 2 + 4 * e.2 ^ 2) ∨
      ((x 1 ^ 2 + x 2 ^ 2) = a ^ 2 + 4 * e.2 ^ 2 ∧ (x 0 ^ 2 + x 2 ^ 2) = 4 * l ^ 2) := by
    rw [hx, cellVector_eq, hl2]
    fin_cases i <;> simp [a, legAxis, legRight, upright, legTurn, apexSign] <;>
      first
        | (refine .inl ⟨?_, ?_⟩ <;> ring1)
        | (refine .inr ⟨?_, ?_⟩ <;> ring1)
  have hlarge : legBulge ((a ^ 2 + 4 * e.2 ^ 2) / ‖x‖ ^ 2) = 0 := by
    refine legBulge_of_large ?_
    rw [le_div_iff₀ hpos, hn]
    nlinarith
  have hthin : legBulge (4 * l ^ 2 / ‖x‖ ^ 2) = ‖x‖ / (16 * l) - 1 := by
    have hnorm : 0 < ‖x‖ := by
      rcases (norm_nonneg x).lt_or_eq with h | h
      · exact h
      · rw [← h] at hpos; norm_num at hpos
    have hs : √(4 * l ^ 2 / ‖x‖ ^ 2) = 2 * l / ‖x‖ := by
      rw [show 4 * l ^ 2 / ‖x‖ ^ 2 = (2 * l / ‖x‖) ^ 2 by ring, sqrt_sq (by positivity)]
    have h3 : 2 * l / ‖x‖ ≤ 1 / 10 := by
      rw [div_le_iff₀ hnorm]
      nlinarith [sq_nonneg (a - ‖x‖)]
    rw [legBulge, hs, legShare, smoothTransition.zero_of_nonpos (by linarith), sub_zero, one_mul]
    field_simp
    ring
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [blockShape, h1, h2, hlarge, hthin] <;> ring

/-- Off the axes the surface is not inside the sphere. -/
lemma one_le_blockShape {x : EuclideanSpace ℝ (Fin 3)} (h1 : 0 < x 1 ^ 2 + x 2 ^ 2)
    (h2 : 0 < x 0 ^ 2 + x 2 ^ 2) : 1 ≤ blockShape x := by
  have hn : 0 < ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (x 0)]
  rw [blockShape]
  linarith [legBulge_nonneg _ (div_pos h1 hn), legBulge_nonneg _ (div_pos h2 hn)]

lemma cellPoint_ne_zero {p : ℝ × ℝ} (hp : faceGauge (legTurn i) p ≤ 1)
    (h0 : 0 < faceGauge (legTurn i) p) : cellPoint (legTurn i) p ≠ 0 := by
  intro h
  have : p = 0 := cellPoint_injOn (legTurn_cases i) hp
    (show faceGauge (legTurn i) (0 : ℝ × ℝ) ≤ 1 by norm_num [faceGauge])
    (h.trans (cellPoint_zero _).symm)
  rw [this] at h0
  norm_num [faceGauge] at h0

lemma axis_part_pos {p : ℝ × ℝ} (hp : faceGauge (legTurn i) p < 1) :
    0 < 1 + apexSign (legTurn i) * (cellPoint (legTurn i) p).2 := by
  have h := (le_max_left _ _).trans_lt ((planeGauge_cellPoint_le i hp.le).2 hp)
  linarith

lemma cellVector_zero : cellVector i 0 = legAxis i := by simp [cellVector_eq]

lemma eq_zero_of_cellWeights {j : Fin 4} {e : ℝ × ℝ}
    (h : cellWeights i 0 = cellWeights j e) : j = i ∧ e = 0 := by
  have hj : j = i := by
    have := congrFun h j
    rw [cellWeights_self] at this
    by_contra hne
    fin_cases i <;> fin_cases j <;> simp [cellWeights] at this hne
  exact ⟨hj, by subst hj; exact (eq_of_cellWeights h).symm⟩

/-- Only the middle of a cell lies on the axis of a leg. -/
lemma cellVector_off_axes {e : ℝ × ℝ} (he : planeGauge (legTurn i) e ≤ 1) (h0 : e ≠ 0) :
    0 < cellVector i e 1 ^ 2 + cellVector i e 2 ^ 2 ∧
      0 < cellVector i e 0 ^ 2 + cellVector i e 2 ^ 2 := by
  set x := cellVector i e with hx
  have key : ∀ (j : Fin 4) (t : ℝ), 0 < t → x = t • legAxis j → False := fun j t ht h => by
    rw [← cellVector_zero j] at h
    obtain ⟨-, hw⟩ := cellWeights_eq_of_smul he
      (show planeGauge (legTurn j) (0 : ℝ × ℝ) ≤ 1 by norm_num [planeGauge]) ht h
    exact h0 (eq_zero_of_cellWeights j hw.symm).2
  have hne := cellVector_ne_zero i e
  constructor <;> by_contra! hle
  · have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 1)]
    rcases lt_trichotomy (x 0) 0 with h | h | h
    · exact key 1 (-(x 0)) (by linarith) (by ext k; fin_cases k <;> simp [legAxis, h1, h2])
    · exact hne (by ext k; fin_cases k <;> simp [← hx, h, h1, h2])
    · exact key 0 (x 0) h (by ext k; fin_cases k <;> simp [legAxis, h1, h2])
  · have h1 : x 0 = 0 := by nlinarith [sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0)]
    rcases lt_trichotomy (x 1) 0 with h | h | h
    · exact key 2 (-(x 1)) (by linarith) (by ext k; fin_cases k <;> simp [legAxis, h1, h2])
    · exact hne (by ext k; fin_cases k <;> simp [← hx, h, h1, h2])
    · exact key 3 (x 1) h (by ext k; fin_cases k <;> simp [legAxis, h1, h2])

/-- Off the middle of the face the image is on the surface of its height. -/
lemma faceImage_eq {p : ℝ × ℝ} (hp : faceGauge (legTurn i) p ≤ 1)
    (h0 : 0 < faceGauge (legTurn i) p) :
    faceImage i p = (faceGauge (legTurn i) p * blockShape (cellVector i (cellPoint (legTurn i) p)) /
      ‖cellVector i (cellPoint (legTurn i) p)‖) • cellVector i (cellPoint (legTurn i) p) := by
  rw [faceImage]
  split_ifs with h
  swap; · rfl
  congr 1
  have hσ := legTurn_cases i
  set e := cellPoint (legTurn i) p with hedef
  have ha : 0 < 1 + apexSign (legTurn i) * e.2 := axis_part_pos i (by linarith)
  obtain ⟨k1, k2, k3⟩ := capGauge_bounds h0.le
  have hd := congrArg planeLength (cellPoint_disc hσ (p := p) h)
  rw [← hedef, planeLength_smul zero_le_two, planeLength_smul
    (mul_nonneg (show 0 ≤ 1 + apexSign (legTurn i) * e.2 from ha.le) (by linarith)),
    planeLength_cellDirection hσ _ (fun hb => h0.ne (by rw [hb]; norm_num [faceGauge]))] at hd
  have hpos := norm_pos_iff.2 (cellVector_ne_zero i e)
  rw [blockShape_leg i ha (cellPoint_ne_zero i hp h0) (by nlinarith),
    show 16 * planeLength e =
      (1 + apexSign (legTurn i) * e.2) * (capGauge (faceGauge (legTurn i) p) / 2) by linarith,
    axialShare, show 1 + capShift (faceGauge (legTurn i) p) / faceGauge (legTurn i) p =
      capGauge (faceGauge (legTurn i) p) / faceGauge (legTurn i) p by
        rw [capGauge]; field_simp]
  have : capGauge (faceGauge (legTurn i) p) ≠ 0 := by linarith
  field_simp

lemma continuousAt_blockShape {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (h1 : 0 < x 1 ^ 2 + x 2 ^ 2) (h2 : 0 < x 0 ^ 2 + x 2 ^ 2) : ContinuousAt blockShape x := by
  have hb : ∀ s, 0 < s → ContinuousAt legBulge s := fun s hs => by
    have := (sqrt_pos.2 hs).ne'
    unfold legBulge legShare
    fun_prop (disch := simp [this])
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  unfold blockShape
  refine ContinuousAt.add (continuousAt_const.add ?_) ?_ <;>
  · refine (hb _ ?_).comp (f := fun y : EuclideanSpace ℝ (Fin 3) => _)
      (by fun_prop (disch := exact hn))
    exact div_pos ‹_› (by positivity)

lemma continuous_cellVector : Continuous (cellVector i) := by
  rw [funext (cellVector_eq i)]
  fun_prop

lemma axialShare_of_le {g : ℝ} (h : g ≤ 67 / 100) : axialShare g = 1 := by
  simp [axialShare, capShift_of_le h]

lemma axialShare_mul_capGauge {g : ℝ} (h : 0 ≤ g) : axialShare g * capGauge g = g := by
  rcases h.eq_or_lt with rfl | h
  · simp [capGauge, capShift_of_le (show (0 : ℝ) ≤ 67 / 100 by norm_num)]
  · have := capShift_nonneg g
    have h1 : 1 + capShift g / g ≠ 0 := by positivity
    rw [axialShare, capGauge]
    field_simp

lemma continuous_axialShare : Continuous axialShare := by
  refine continuous_iff_continuousAt.2 fun g => ?_
  rcases lt_or_ge g (67 / 100) with h | h
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    exact (axialShare_of_le hx.le).symm
  · have := capShift_nonneg g
    have hg : g ≠ 0 := by linarith
    refine continuousAt_const.div
      (continuousAt_const.add (ContinuousAt.div ?_ continuousAt_id hg)) ?_
    · unfold capShift
      fun_prop
    · have : 0 ≤ capShift g / g := div_nonneg this (by linarith)
      intro e
      linarith

/-- The image of a face is continuous. -/
theorem continuousOn_faceImage :
    ContinuousOn (faceImage i) {p | faceGauge (legTurn i) p ≤ 1} := by
  have hσ := legTurn_cases i
  set σ := legTurn i
  have hg := continuous_faceGauge σ
  have hv : ContinuousOn (fun p => cellVector i (cellPoint σ p)) {p | faceGauge σ p ≤ 1} :=
    (continuous_cellVector i).comp_continuousOn (continuousOn_cellPoint hσ)
  rw [show {p | faceGauge σ p ≤ 1} =
    {p | faceGauge σ p ≤ 9 / 10} ∪ {p | 9 / 10 ≤ faceGauge σ p ∧ faceGauge σ p ≤ 1} by
      ext p; simp only [mem_union, mem_ofPred_eq]; constructor
      · intro h; exact (le_total (faceGauge σ p) (9 / 10)).imp id (⟨·, h⟩)
      · rintro (h | h) <;> linarith [h]]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hg continuous_const)
    ((isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const))
  · have hsub : {p | faceGauge σ p ≤ 9 / 10} ⊆ {p | faceGauge σ p ≤ 1} :=
      fun p (h : faceGauge σ p ≤ 9 / 10) => h.trans (by norm_num)
    refine ((((continuousOn_const (c := (2 : ℝ))).mul
      (continuous_axialShare.comp hg).continuousOn).div (continuousOn_const.add
      (continuousOn_const.mul ((continuousOn_cellPoint hσ).mono hsub).snd))
      fun p hp => (axis_part_pos i (hp.trans_lt (by norm_num))).ne').smul (hv.mono hsub)).congr
      fun p (hp : faceGauge σ p ≤ 9 / 10) => ?_
    rw [faceImage, if_pos hp]
    rfl
  · refine ContinuousOn.congr ?_ fun p hp => faceImage_eq i hp.2 (by linarith [hp.1])
    intro p hp
    have hne := cellVector_ne_zero i (cellPoint σ p)
    obtain ⟨h1, h2⟩ := cellVector_off_axes i (planeGauge_cellPoint_le i hp.2).1
      (cellPoint_ne_zero i hp.2 (by linarith [hp.1]))
    have hv' := (hv p hp.2).mono (fun q (hq : 9 / 10 ≤ faceGauge σ q ∧ _) => hq.2)
    have hn : ‖cellVector i (cellPoint σ p)‖ ≠ 0 := norm_ne_zero_iff.2 hne
    exact (((hg.continuousWithinAt.mul (ContinuousAt.comp_continuousWithinAt
      (f := fun q => cellVector i (cellPoint σ q)) (continuousAt_blockShape hne h1 h2) hv')).div
      hv'.norm hn).smul hv')

lemma faceImage_ne_zero {p : ℝ × ℝ} (hp : faceGauge (legTurn i) p ≤ 1) :
    ∃ t : ℝ, 0 < t ∧ faceImage i p = t • cellVector i (cellPoint (legTurn i) p) := by
  rcases (faceGauge_nonneg (legTurn i) p).eq_or_lt with h | h
  · refine ⟨2 * axialShare (faceGauge (legTurn i) p) / _, div_pos (by
      rw [← h, axialShare_of_le (by norm_num)]; norm_num) (axis_part_pos i (h ▸ zero_lt_one)), ?_⟩
    rw [faceImage, if_pos (h ▸ by norm_num)]
  · refine ⟨_, ?_, faceImage_eq i hp h⟩
    obtain ⟨h1, h2⟩ := cellVector_off_axes i (planeGauge_cellPoint_le i hp).1
      (cellPoint_ne_zero i hp h)
    exact div_pos (mul_pos h (zero_lt_one.trans_le (one_le_blockShape h1 h2)))
      (norm_pos_iff.2 (cellVector_ne_zero i _))

/-! ### The whole tetrahedron -/

lemma eq_of_faceCoord {u v : Fin 4 → ℝ} (hu : ∑ k, u k = 1) (hv : ∑ k, v k = 1) (hi : u i = v i)
    (h : faceCoord i u = faceCoord i v) : u = v := by
  simp only [Fin.sum_univ_four] at hu hv
  funext k
  fin_cases i <;> simp [faceCoord] at h hi <;> fin_cases k <;> simp <;> linarith [h.1, h.2]

lemma eq_quarter {u : Fin 4 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 4)) (hi : ∀ k, u i ≤ u k)
    (h : 1 - 4 * u i = 0) : u = fun _ => 1 / 4 := by
  have := hu.2
  simp only [Fin.sum_univ_four] at this
  funext k
  fin_cases k <;> simp <;> linarith [hi 0, hi 1, hi 2, hi 3]

/-- A point with two least coordinates is on the rims, where its image is the boundary point. -/
lemma rim_of_min {u : Fin 4 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 4)) (hi : ∀ k, u i ≤ u k)
    (hpos : 0 < 1 - 4 * u i) (h : faceGauge (legTurn i) (faceCoord i u) = 1 - 4 * u i) :
    faceGauge (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u) = 1 ∧
      cellWeights i (cellPoint (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u)) =
        fun k => (u k - u i) / (1 - 4 * u i) := by
  have hg : faceGauge (legTurn i) ((1 - 4 * u i)⁻¹ • faceCoord i u) = 1 := by
    rw [faceGauge_smul (inv_nonneg.2 hpos.le), h, inv_mul_cancel₀ hpos.ne']
  refine ⟨hg, ?_⟩
  rw [cellPoint_rim (legTurn_cases i) (by rw [hg]; norm_num), hg, one_smul]
  have hs := hu.2
  simp only [Fin.sum_univ_four] at hs
  funext k
  rw [show (u k - u i) / (1 - 4 * u i) = (1 - 4 * u i)⁻¹ * (u k - u i) from div_eq_inv_mul _ _]
  set a := (1 - 4 * u i)⁻¹ with ha
  have hm : a * (1 - 4 * u i) = 1 := inv_mul_cancel₀ hpos.ne'
  have e : a * (u 0 + u 1 + u 2 + u 3) = a := by rw [hs, mul_one]
  clear_value a
  fin_cases i <;> fin_cases k <;> simp [cellWeights, faceCoord, legTurn, apexSign] at hm ⊢ <;>
    ring_nf at hm e ⊢ <;> linarith

lemma conePoint_eq_conePoint {j : Fin 4} {u : Fin 4 → ℝ} (hu : u ∈ stdSimplex ℝ (Fin 4))
    (hi : ∀ k, u i ≤ u k) (hj : ∀ k, u j ≤ u k) : conePoint i u = conePoint j u := by
  rcases eq_or_ne i j with rfl | hne
  · rfl
  have e : u i = u j := le_antisymm (hi j) (hj i)
  obtain ⟨hpos, hle, -⟩ := faceGauge_scaled_le hu hi
  rw [conePoint, conePoint, ← e]
  rcases hpos.eq_or_lt with h | h
  · simp [← h]
  have gi : faceGauge (legTurn i) (faceCoord i u) = 1 - 4 * u i :=
    le_antisymm hle (by linarith [(faceGauge_faceCoord i hu.2).1 j hne.symm])
  have gj : faceGauge (legTurn j) (faceCoord j u) = 1 - 4 * u j :=
    le_antisymm (faceGauge_scaled_le hu hj).2.1 (by
      linarith [(faceGauge_faceCoord j hu.2).1 i hne])
  obtain ⟨gi', wi⟩ := rim_of_min i hu hi h gi
  obtain ⟨gj', wj⟩ := rim_of_min j hu hj (e ▸ h) gj
  rw [← e] at gj' wj
  rw [faceImage_eq i gi'.le (by rw [gi']; exact one_pos),
    faceImage_eq j gj'.le (by rw [gj']; exact one_pos), gi', gj']
  simp only [cellVector, wi, wj]

theorem continuousOn_conePoint :
    ContinuousOn (conePoint i) (stdSimplex ℝ (Fin 4) ∩ {u | ∀ k, u i ≤ u k}) := by
  set S := {p | faceGauge (legTurn i) p ≤ 1}
  have hS : IsCompact S := by
    refine (isCompact_Icc (a := ((-2 : ℝ), (-2 : ℝ))) (b := (2, 2))).of_isClosed_subset
      (isClosed_le (continuous_faceGauge _) continuous_const) fun p hp => ?_
    have hp' : faceGauge (legTurn i) p ≤ 1 := hp
    have h1 := (le_max_left _ _).trans hp'
    have h2 := (le_max_right _ _).trans hp'
    obtain ⟨a, b⟩ := abs_le.1 (le_refl |p.1|)
    rcases legTurn_cases i with h | h | h <;> simp [h, apexSign] at h1 h2 <;>
      simp only [mem_Icc, Prod.le_def] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      linarith [abs_nonneg p.1]
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (continuousOn_faceImage i)
  have hP : Continuous (faceCoord i) := by
    unfold faceCoord
    fin_cases i <;> simp <;> constructor <;> fun_prop
  have hmu : Continuous fun u : Fin 4 → ℝ => 1 - 4 * u i := by fun_prop
  intro u hu
  obtain ⟨hpos, -, hg⟩ := faceGauge_scaled_le hu.1 hu.2
  rcases hpos.eq_or_lt with h | h
  · rw [ContinuousWithinAt, show conePoint i u = 0 by simp [conePoint, ← h]]
    refine squeeze_zero_norm' ?_ (((hmu.mul (continuous_const (y := C))).tendsto' u 0
      (by simp [← h])).mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with v hv
    obtain ⟨h0, -, h1⟩ := faceGauge_scaled_le hv.1 hv.2
    rw [conePoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hC _ h1) h0
  · refine hmu.continuousWithinAt.smul (((continuousOn_faceImage i) _ hg).comp
      (f := fun v : Fin 4 → ℝ => (1 - 4 * v i)⁻¹ • faceCoord i v)
      ((hmu.continuousWithinAt.inv₀ h.ne').smul hP.continuousWithinAt) fun v hv => ?_)
    exact (faceGauge_scaled_le hv.1 hv.2).2.2

/-- The model is continuous. -/
theorem continuousOn_positiveModel : ContinuousOn positiveModel (stdSimplex ℝ (Fin 4)) := by
  have h : stdSimplex ℝ (Fin 4) = ⋃ i, stdSimplex ℝ (Fin 4) ∩ {u | ∀ k, u i ≤ u k} := by
    ext u
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hu => ⟨nearestFace u, hu, nearestFace_le u⟩, fun ⟨_, hu, _⟩ => hu⟩
  rw [h]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => ?_) fun i => ?_
  · refine (isClosed_stdSimplex ℝ (Fin 4)).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (continuous_apply i) (continuous_apply k)
  · exact (continuousOn_conePoint i).congr fun u hu =>
      conePoint_eq_conePoint _ hu.1 (nearestFace_le u) hu.2

/-- The model is injective. -/
theorem positiveModel_injOn : InjOn positiveModel (stdSimplex ℝ (Fin 4)) := by
  intro u hu v hv h
  have hui := nearestFace_le u
  have hvj := nearestFace_le v
  set i := nearestFace u
  set j := nearestFace v
  obtain ⟨hu0, -, hpu⟩ := faceGauge_scaled_le hu hui
  obtain ⟨hv0, -, hpv⟩ := faceGauge_scaled_le hv hvj
  change conePoint i u = conePoint j v at h
  rw [conePoint, conePoint] at h
  set p := (1 - 4 * u i)⁻¹ • faceCoord i u with hp
  set q := (1 - 4 * v j)⁻¹ • faceCoord j v with hq
  obtain ⟨t, ht, et⟩ := faceImage_ne_zero i hpu
  obtain ⟨s, hs, es⟩ := faceImage_ne_zero j hpv
  obtain ⟨hx, -⟩ := planeGauge_cellPoint_le i hpu
  obtain ⟨hy, -⟩ := planeGauge_cellPoint_le j hpv
  rcases hu0.eq_or_lt with hμ | hμ <;> rcases hv0.eq_or_lt with hν | hν
  · rw [eq_quarter i hu hui hμ.symm, eq_quarter j hv hvj hν.symm]
  · rw [← hμ, zero_smul, es, smul_smul, eq_comm, smul_eq_zero] at h
    exact absurd (h.resolve_left (mul_pos hν hs).ne') (cellVector_ne_zero _ _)
  · rw [← hν, zero_smul, et, smul_smul, smul_eq_zero] at h
    exact absurd (h.resolve_left (mul_pos hμ ht).ne') (cellVector_ne_zero _ _)
  rw [et, es, smul_smul, smul_smul] at h
  obtain ⟨hr, hw⟩ := cellWeights_eq_of_smul hx hy
    (t := (1 - 4 * v j) * s / ((1 - 4 * u i) * t))
    (div_pos (mul_pos hν hs) (mul_pos hμ ht)) (by
      rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ (mul_pos hμ ht).ne'])
  rw [div_eq_one_iff_eq (mul_pos hμ ht).ne'] at hr
  have hvec : cellVector i (cellPoint (legTurn i) p) = cellVector j (cellPoint (legTurn j) q) :=
    congrArg (fun w => (2 : ℝ) • realisePoint w) hw
  -- the common height
  have height : 0 < faceGauge (legTurn i) p → 0 < faceGauge (legTurn j) q →
      (1 - 4 * u i) * faceGauge (legTurn i) p = (1 - 4 * v j) * faceGauge (legTurn j) q := by
    intro h1 h2
    have e := hr.symm
    have t' := smul_left_injective ℝ (cellVector_ne_zero _ _)
      (et.symm.trans (faceImage_eq i hpu h1))
    have s' := smul_left_injective ℝ (cellVector_ne_zero _ _)
      (es.symm.trans (faceImage_eq j hpv h2))
    rw [t', s', hvec, mul_div, mul_div, div_left_inj'
      (norm_ne_zero_iff.2 (cellVector_ne_zero _ _)), ← mul_assoc, ← mul_assoc] at e
    obtain ⟨n1, n2⟩ := cellVector_off_axes j hy (cellPoint_ne_zero j hpv h2)
    exact mul_right_cancel₀ (zero_lt_one.trans_le (one_le_blockShape n1 n2)).ne' e
  rcases eq_or_ne i j with hij | hij
  · clear_value i j
    subst hij
    have hpq : p = q := cellPoint_injOn (legTurn_cases i) hpu hpv (eq_of_cellWeights hw)
    have hmu : 1 - 4 * u i = 1 - 4 * v i := by
      rcases (faceGauge_nonneg (legTurn i) p).eq_or_lt with h0 | h0
      · have t' := smul_left_injective ℝ (cellVector_ne_zero _ _)
          (et.symm.trans ((congrArg (faceImage i) hpq).trans es |>.trans (by rw [hpq])))
        rw [t'] at hr
        exact (mul_right_cancel₀ hs.ne' hr).symm
      · have := height h0 (hpq ▸ h0)
        rw [← hpq] at this
        exact mul_right_cancel₀ h0.ne' this
    refine eq_of_faceCoord i hu.2 hv.2 (by linarith) ?_
    rw [← smul_inv_smul₀ hμ.ne' (faceCoord i u), ← hp, hpq, hq, hmu, smul_inv_smul₀ hν.ne']
  · have gi : faceGauge (legTurn i) p = 1 := hpu.antisymm (not_lt.1 fun hlt => by
      have := planeGauge_eq_one_of_eq_zero hij.symm hx (by rw [hw, cellWeights_self])
      linarith [(planeGauge_cellPoint_le i hpu).2 hlt])
    have gj : faceGauge (legTurn j) q = 1 := hpv.antisymm (not_lt.1 fun hlt => by
      have := planeGauge_eq_one_of_eq_zero hij hy (by rw [← hw, cellWeights_self])
      linarith [(planeGauge_cellPoint_le j hpv).2 hlt])
    have hmu := height (by rw [gi]; exact one_pos) (by rw [gj]; exact one_pos)
    rw [gi, gj, mul_one, mul_one] at hmu
    rw [hp, faceGauge_smul (inv_nonneg.2 hμ.le), inv_mul_eq_one₀ hμ.ne'] at gi
    rw [hq, faceGauge_smul (inv_nonneg.2 hν.le), inv_mul_eq_one₀ hν.ne'] at gj
    obtain ⟨-, wi⟩ := rim_of_min i hu hui hμ gi.symm
    obtain ⟨-, wj⟩ := rim_of_min j hv hvj hν gj.symm
    rw [wi, wj] at hw
    funext k
    have := congrFun hw k
    rw [← hmu, div_left_inj' hμ.ne'] at this
    linarith

lemma mirrorPoint_mirrorPoint (x : EuclideanSpace ℝ (Fin 3)) : mirrorPoint (mirrorPoint x) = x := by
  ext k
  fin_cases k <;> simp [mirrorPoint]

lemma continuous_mirrorPoint : Continuous mirrorPoint := by
  unfold mirrorPoint
  fun_prop

theorem continuousOn_blockMap (positive : Bool) :
    ContinuousOn (blockMap positive) (stdSimplex ℝ (Fin 4)) := by
  cases positive
  · exact continuous_mirrorPoint.comp_continuousOn continuousOn_positiveModel
  · exact continuousOn_positiveModel

theorem blockMap_injOn (positive : Bool) : InjOn (blockMap positive) (stdSimplex ℝ (Fin 4)) := by
  cases positive
  · exact fun u hu v hv h => positiveModel_injOn hu hv
      (Function.LeftInverse.injective mirrorPoint_mirrorPoint h)
  · exact positiveModel_injOn

end Canon.ChainMail

end
