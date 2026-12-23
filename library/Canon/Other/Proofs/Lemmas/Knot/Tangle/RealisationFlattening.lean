import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationSlices
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepLevels

/-!
# The flattened picture of a graph that a closed diagram draws

The realisation of a diagram has heights along the third axis and is seen from the side of
negative second coordinate. An affine map takes it into the cube of drawings, where heights run
along the second axis and the eye is on the positive third. The image of a plane framed graph is
framed to the left, and branches in one layer of the realisation are then strands of a drawing.

## Main definitions

* `Canon.SlicedTangle.flatten`: the affine map into the cube.
* `Canon.SlicedTangle.flatPicture`: the picture of a graph moved by it.

## Main results

* `Canon.SlicedTangle.Flattens.isStrands`
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.SlicedTangle

open Skein Skein.RibbonExamples Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-! ### The affine map -/

/-- The linear part of `flatten`. -/
def flattenLinear (W N : ℝ) : Space →L[ℝ] Space :=
  ((2 / W) • EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
    ((2 / N) • EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 1 1) +
      ((-(1 / 2) : ℝ) • EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1)

/-- The affine map of space that takes positions in `(0, W)` and heights in `[0, N]` to the first
two coordinates in the cube, and depths, towards the eye, to the third. -/
def flatten (W N : ℝ) (p : Space) : Space := flattenLinear W N p + !₂[-1, -1, 0]

lemma flattenLinear_apply (W N : ℝ) (v : Space) :
    flattenLinear W N v = !₂[2 / W * v 0, 2 / N * v 2, -(v 1) / 2] := by
  ext i
  fin_cases i <;> simp [flattenLinear, div_eq_inv_mul]

lemma flatten_zero (W N : ℝ) (p : Space) : flatten W N p 0 = 2 / W * p 0 - 1 := by
  simp [flatten, flattenLinear_apply, sub_eq_add_neg]

lemma flatten_one (W N : ℝ) (p : Space) : flatten W N p 1 = 2 / N * p 2 - 1 := by
  simp [flatten, flattenLinear_apply, sub_eq_add_neg]

lemma flatten_two (W N : ℝ) (p : Space) : flatten W N p 2 = -(p 1) / 2 := by
  simp [flatten, flattenLinear_apply]

lemma contDiff_flatten (W N : ℝ) : ContDiff ℝ ∞ (flatten W N) :=
  (flattenLinear W N).contDiff.add contDiff_const

lemma continuous_flatten (W N : ℝ) : Continuous (flatten W N) :=
  (contDiff_flatten W N).continuous

lemma injective_flatten {W N : ℝ} (hW : W ≠ 0) (hN : N ≠ 0) :
    Function.Injective (flatten W N) := fun p q h => by
  have h0 := congrArg (fun z : Space => z 0) h
  have h1 := congrArg (fun z : Space => z 1) h
  have h2 := congrArg (fun z : Space => z 2) h
  simp [flatten_zero, flatten_one, flatten_two, hW, hN] at h0 h1 h2
  ext i
  fin_cases i <;> simp <;> linarith

/-- The differential of the affine map. -/
lemma tangentMap_flatten (W N : ℝ) (w : TangentBundle (𝓡 3) Space) :
    tangentMap (𝓡 3) (𝓡 3) (flatten W N) w =
      framedPoint (flatten W N w.proj) (flattenLinear W N w.2) := by
  have h : HasFDerivAt (flatten W N) (flattenLinear W N) w.proj :=
    (flattenLinear W N).hasFDerivAt.add_const _
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv (𝓡 3) (𝓡 3) (flatten W N) w.proj w.2 = flattenLinear W N w.2
  rw [mfderiv_eq_fderiv, h.fderiv]
  rfl

/-- The height in the cube of the height `z` of the realisation. -/
def cubeHeight (N z : ℝ) : ℝ := 2 / N * z - 1

/-- The height above line `k` of the height `y` in the cube. -/
def layerHeight (N k y : ℝ) : ℝ := (y + 1) * (N / 2) - k

lemma layerHeight_cubeHeight {N : ℝ} (hN : N ≠ 0) (k z : ℝ) :
    layerHeight N k (cubeHeight N z) = z - k := by
  unfold layerHeight cubeHeight
  field_simp
  ring

lemma cubeHeight_layerHeight {N : ℝ} (hN : N ≠ 0) (k y : ℝ) :
    cubeHeight N (k + layerHeight N k y) = y := by
  unfold layerHeight cubeHeight
  field_simp
  ring

lemma cubeHeight_lt_cubeHeight {N : ℝ} (hN : 0 < N) {a b : ℝ} :
    cubeHeight N a < cubeHeight N b ↔ a < b := by
  have : (0 : ℝ) < 2 / N := by positivity
  simp [cubeHeight, mul_lt_mul_iff_of_pos_left this]

lemma cubeHeight_le_cubeHeight {N : ℝ} (hN : 0 < N) {a b : ℝ} :
    cubeHeight N a ≤ cubeHeight N b ↔ a ≤ b := by
  have : (0 : ℝ) < 2 / N := by positivity
  simp [cubeHeight, mul_le_mul_iff_of_pos_left this]

lemma flatten_mem_Icc {N : ℝ} (hN : 0 < N) (W : ℝ) (p : Space) {a b : ℝ} :
    flatten W N p 1 ∈ Icc (cubeHeight N a) (cubeHeight N b) ↔ p 2 ∈ Icc a b := by
  rw [flatten_one]
  exact and_congr (cubeHeight_le_cubeHeight hN) (cubeHeight_le_cubeHeight hN)

/-! ### The picture -/

/-- The picture of a graph moved into the cube. -/
def flatPicture (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space) (W N : ℝ) :
    SpacePicture κ Coupon :=
  (RibbonPicture.ofGraph T).map (flatten W N)

/-- The graph is plane framed and covers what the diagram draws, and the affine map into the cube
has positive parameters, the first an upper bound of all positions. -/
structure Flattens (d : SlicedTangle κ Coupon [] [])
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space) (W N : ℝ) : Prop where
  /-- The framing is parallel to the plane. -/
  framed : T.IsPlaneFramed
  /-- The strands agree. -/
  strands : T.drawnStrands = d.drawnStrands
  /-- The coupons agree. -/
  coupons : T.drawnCoupons = d.drawnCoupons
  /-- The height parameter exceeds the number of slices. -/
  length_lt : (d.slices.length : ℝ) < N
  /-- The width parameter exceeds the widths of the slices. -/
  width_lt : ∀ (k : ℕ) (x : Slice κ Coupon), d.slices[k]? = some x → (x.width : ℝ) < W
  /-- The width parameter is positive. -/
  width_pos : 0 < W

namespace Flattens

variable {d : SlicedTangle κ Coupon [] []} {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
  {W N : ℝ} (h : Flattens d T W N)
include h

lemma height_pos : 0 < N := (Nat.cast_nonneg _).trans_lt h.length_lt

/-- A ribbon point of the picture. -/
lemma mem_ribbons {r : RibbonPoint κ (𝓡 3) Space} (hr : r ∈ (flatPicture T W N).ribbons) :
    ∃ (p v : Space) (s : ℝ), 0 < s ∧ (v 0 ≠ 0 ∨ v 2 ≠ 0) ∧
      (r.colour, p, directionOf v) ∈ d.drawnStrands ∧
      r.framed = framedPoint (flatten W N p) (flattenLinear W N (planeFraming v)) ∧
      r.direction = framedPoint (flatten W N p) (s • flattenLinear W N v) := by
  obtain ⟨_, ⟨e, t, ht, s, hs, rfl⟩, rfl⟩ := hr
  refine ⟨T.curve e t, T.velocity e t, s, hs, ?_, h.strands ▸ ⟨e, t, ht, rfl⟩, ?_, ?_⟩
  · by_contra h0
    push Not at h0
    have hl := T.linearIndependent_band e ht
    rw [h.framed e t ht] at hl
    refine hl.ne_zero 1 ?_
    ext i
    fin_cases i <;> simp [planeFraming, h0.1, h0.2]
  · show tangentMap (𝓡 3) (𝓡 3) (flatten W N) (T.band e t) = _
    rw [tangentMap_flatten]
    exact congrArg _ (congrArg _ (h.framed e t ht))
  · show tangentMap (𝓡 3) (𝓡 3) (flatten W N) ⟨T.curve e t, s • T.velocity e t⟩ = _
    rw [tangentMap_flatten]
    exact congrArg _ (map_smul (flattenLinear W N) s (T.velocity e t))

/-- The framing of the picture is to the left in the plane. -/
lemma isFramedLeft {r : RibbonPoint κ (𝓡 3) Space} (hr : r ∈ (flatPicture T W N).ribbons) :
    IsFramedLeft r := by
  obtain ⟨p, v, s, hs, hv, -, hf, hd⟩ := h.mem_ribbons hr
  have hW := h.width_pos
  have hN := h.height_pos
  refine ⟨by simp [hf, flattenLinear_apply, planeFraming], ?_⟩
  simp [hf, hd, flattenLinear_apply, planeFraming]
  have hsum : 0 < v 0 ^ 2 + v 2 ^ 2 := by
    rcases hv with hv | hv <;> positivity
  have hpos : 0 < s * (2 / W) * (2 / N) * (v 0 ^ 2 + v 2 ^ 2) := by positivity
  linarith

/-- The points of the ribbons of the picture. -/
lemma ribbonSet_eq :
    (flatPicture T W N).ribbonSet = (fun q => flatten W N q.2.1) '' d.drawnStrands := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨e, t, ht, s, hs, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(T.strandColour e, T.curve e t, directionOf (T.velocity e t)), ?_, rfl⟩
    rw [← h.strands]
    exact ⟨e, t, ht, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    rw [← h.strands] at hq
    obtain ⟨e, t, ht, rfl⟩ := hq
    exact ⟨_, ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, rfl⟩, rfl⟩

/-- The coupons of the picture. -/
lemma coupons_eq :
    (flatPicture T W N).coupons = (fun q => (flatten W N ∘ q.2, q.1)) '' d.drawnCoupons := by
  rw [← h.coupons]
  ext z
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, rfl⟩

/-- The picture consists of arcs. -/
lemma isOfArcs : (flatPicture T W N).IsOfArcs :=
  (RibbonPicture.isOfArcs_ofGraph T).map (contDiff_flatten W N).contMDiff
    (injective_flatten h.width_pos.ne' h.height_pos.ne')

/-- A family of branches in the layer above line `k` is a family of strands of the part of the
picture in a region, when they give what the diagram draws there and only meet at their ends. -/
theorem isStrands {U : Set Space} {m : ℕ} {B : Fin m → Branch κ} (k : ℕ)
    (hcont : ∀ i, Continuous (B i).pos ∧ Continuous (B i).depth)
    (hU : ∀ q ∈ d.drawnStrands, flatten W N q.2.1 ∈ U → ∃ i, (B i).Shows k q)
    (hdrawn : ∀ i, ∀ t ∈ Icc (B i).lo (B i).hi, flatten W N ((B i).point k t) ∈ U ∧
      ∃ q ∈ d.drawnStrands, q.2.1 = (B i).point k t)
    (huniq : ∀ i i' t, t ∈ Ioo (B i).lo (B i).hi → t ∈ Icc (B i').lo (B i').hi →
      (B i).point k t = (B i').point k t → i = i') :
    IsStrands ((flatPicture T W N).restrict U) (fun i => (B i).orientedEnd)
      (fun i => cubeHeight N (k + (B i).lo)) (fun i => cubeHeight N (k + (B i).hi))
      fun i y => flatten W N ((B i).point k (layerHeight N k y)) := by
  have hN := h.height_pos
  have hinj := injective_flatten h.width_pos.ne' hN.ne'
  have hh : ∀ t, layerHeight N k (cubeHeight N (k + t)) = t := fun t => by
    rw [layerHeight_cubeHeight hN.ne', add_sub_cancel_left]
  refine ⟨fun i => ?_, fun i y _ => ?_, ?_, fun r hr => ⟨h.isFramedLeft hr.1, fun i y hy e => ?_⟩⟩
  · refine ((continuous_flatten W N).comp ?_).continuousOn
    have hl : Continuous (layerHeight (N : ℝ) k) := by unfold layerHeight; fun_prop
    obtain ⟨hp, hd⟩ := hcont i
    unfold Branch.point
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    exacts [hp.comp hl, hd.comp hl, continuous_const.add hl]
  · simp [flatten_one, Branch.point]
    exact cubeHeight_layerHeight hN.ne' k y
  · rw [restrict_ribbonSet, h.ribbonSet_eq]
    ext z
    simp only [mem_inter_iff, mem_image, mem_iUnion]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hz⟩
      obtain ⟨i, t, ht, e, -⟩ := hU q hq hz
      exact ⟨i, cubeHeight N (k + t), ⟨(cubeHeight_le_cubeHeight hN).2 (by linarith [ht.1]),
        (cubeHeight_le_cubeHeight hN).2 (by linarith [ht.2])⟩, by rw [hh, e]⟩
    · rintro ⟨i, y, hy, rfl⟩
      have hy' : layerHeight N k y ∈ Icc (B i).lo (B i).hi := by
        rw [← cubeHeight_layerHeight hN.ne' k y] at hy
        exact ⟨by linarith [(cubeHeight_le_cubeHeight hN).1 hy.1],
          by linarith [(cubeHeight_le_cubeHeight hN).1 hy.2]⟩
      obtain ⟨hz, q, hq, e⟩ := hdrawn i _ hy'
      exact ⟨⟨q, hq, by rw [e]⟩, hz⟩
  · obtain ⟨p, v, s, hs, -, hq, hf, hd⟩ := h.mem_ribbons hr.1
    have hp : p = (B i).point k (layerHeight N k y) := hinj (by simpa [hf] using e)
    have hy' : layerHeight N k y ∈ Ioo (B i).lo (B i).hi := by
      rw [← cubeHeight_layerHeight hN.ne' k y] at hy
      exact ⟨by linarith [(cubeHeight_lt_cubeHeight hN).1 hy.1],
        by linarith [(cubeHeight_lt_cubeHeight hN).1 hy.2]⟩
    have hz : flatten W N p ∈ U := by simpa [hf] using hr.2
    obtain ⟨i', t, ht, e', hshow⟩ := hU _ hq hz
    have het : layerHeight N k y = t := by
      have := congrArg (fun w : Space => w 2) (hp.symm.trans e')
      simpa [Branch.point] using this
    subst het
    obtain rfl := huniq i i' _ hy' ht (hp.symm.trans e')
    obtain ⟨hc, hdir⟩ := hshow
    replace hdir := hdir hy'
    refine ⟨hc, ?_⟩
    have hN2 : 0 < s * (2 / N) := by positivity
    have hcoord : coord 1 r.direction = s * (2 / N) * v 2 := by
      rw [hd]; simp [flattenLinear_apply]; ring
    have hsign : directionOf v 2 = ‖v‖⁻¹ * v 2 := rfl
    rw [hcoord]
    cases hb : (B i).orientedEnd.2 <;> simp only [hb, cond_true, cond_false, hsign] at hdir ⊢
    · exact mul_neg_of_pos_of_neg hN2 (by
        by_contra hc0
        push Not at hc0
        linarith [mul_nonneg (inv_nonneg.2 (norm_nonneg v)) hc0])
    · exact mul_pos hN2 (pos_of_mul_pos_right hdir (inv_nonneg.2 (norm_nonneg v)))

end Flattens

end Canon.SlicedTangle

end
