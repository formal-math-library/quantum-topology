/-
Families of moving points in the square and the isomorphisms they give in the category of
ribbon diagrams over the square (Cooke, Excision of skein categories and factorisation
homology, Definition 1.5).
-/
import Canon.Lemmas.RibbonGraph.StrandIsotopy
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Lemmas.RibbonGraph.PathHom

/-!
# Moving points there and back

A family of framed points that move in the square without collisions sweeps out a ribbon
diagram. This file shows that such a diagram gives an isomorphism of the category of ribbon
diagrams: followed by the diagram of the family run backwards it is isotopic to the vertical
ribbons.

## Main definitions and results

* `RibbonGraphB.MovingPoints.rev`: a family of moving points run backwards.
* `RibbonGraphB.MovingPoints.ofSegments`: the family of points that move along segments while
  their framing vectors run along two segments.
* `RibbonGraphB.MovingPoints.stackHom_toHom_rev`: a family followed by its reverse is the
  identity.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace RibbonGraphB

/-! ### There and back -/

/-- A smooth change of the time that runs from `0` to `1` and back: it is `0` near the times
`0` and `1`, it is `2 * τ` on most of the first half of `[0, 1]` and `2 - 2 * τ` on most of the
second half, and it differs from these only where they are within `δ` of `0` or of `1`. -/
def roundTrip (δ τ : ℝ) : ℝ :=
  (smoothStep (δ / 8) (δ / 4) τ - smoothStep (1 - δ / 4) (1 - δ / 8) τ) *
    (2 * τ * (1 - smoothStep (1 / 2 - δ / 4) (1 / 2 + δ / 4) τ) +
      (2 - 2 * τ) * smoothStep (1 / 2 - δ / 4) (1 / 2 + δ / 4) τ)

/-- The round trip is smooth. -/
theorem contDiff_roundTrip (δ : ℝ) : ContDiff ℝ ∞ (roundTrip δ) := by
  have h1 := contDiff_smoothStep (δ / 8) (δ / 4)
  have h2 := contDiff_smoothStep (1 - δ / 4) (1 - δ / 8)
  have h3 := contDiff_smoothStep (1 / 2 - δ / 4) (1 / 2 + δ / 4)
  unfold roundTrip
  fun_prop

/-- The round trip rests at `0` near the times `0` and `1`. -/
theorem roundTrip_of_le_or_ge {δ τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (h : τ ≤ δ / 8 ∨ 1 - δ / 8 ≤ τ) : roundTrip δ τ = 0 := by
  unfold roundTrip
  rcases h with h | h
  · rw [smoothStep_of_le (by linarith) h, smoothStep_of_le (by linarith) (by linarith)]
    simp
  · rw [smoothStep_of_ge (by linarith) (by linarith), smoothStep_of_ge (by linarith) h]
    simp

/-- On the first half of `[0, 1]` the round trip is `2 * τ`, unless both are within `δ` of `0`
or both are within `δ` of `1`. -/
theorem roundTrip_first {δ τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (h0 : 0 ≤ τ) (h1 : τ ≤ 1 / 2) :
    roundTrip δ τ = 2 * τ ∨ (roundTrip δ τ ≤ δ ∧ 2 * τ ≤ δ) ∨
      (1 - δ ≤ roundTrip δ τ ∧ 1 - δ ≤ 2 * τ) := by
  unfold roundTrip
  have hb0 := smoothStep_nonneg (δ / 8) (δ / 4) τ
  have hb1 := smoothStep_le_one (δ / 8) (δ / 4) τ
  have hs0 := smoothStep_nonneg (1 / 2 - δ / 4) (1 / 2 + δ / 4) τ
  have hs1 := smoothStep_le_one (1 / 2 - δ / 4) (1 / 2 + δ / 4) τ
  rw [smoothStep_of_le (by linarith : 1 - δ / 4 < 1 - δ / 8) (by linarith)]
  rcases le_total τ (δ / 4) with h | h
  · rw [smoothStep_of_le (by linarith : 1 / 2 - δ / 4 < 1 / 2 + δ / 4) (by linarith)]
    refine Or.inr (Or.inl ⟨?_, by linarith⟩)
    nlinarith
  · rw [smoothStep_of_ge (by linarith : δ / 8 < δ / 4) h]
    rcases le_total τ (1 / 2 - δ / 4) with h' | h'
    · rw [smoothStep_of_le (by linarith) h']
      left
      ring
    · refine Or.inr (Or.inr ⟨?_, by linarith⟩)
      nlinarith

/-- On the second half of `[0, 1]` the round trip is `2 - 2 * τ`, unless both are within `δ` of
`0` or both are within `δ` of `1`. -/
theorem roundTrip_second {δ τ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (h0 : 1 / 2 ≤ τ) (h1 : τ ≤ 1) :
    roundTrip δ τ = 2 - 2 * τ ∨ (roundTrip δ τ ≤ δ ∧ 2 - 2 * τ ≤ δ) ∨
      (1 - δ ≤ roundTrip δ τ ∧ 1 - δ ≤ 2 - 2 * τ) := by
  unfold roundTrip
  have hb0 := smoothStep_nonneg (1 - δ / 4) (1 - δ / 8) τ
  have hb1 := smoothStep_le_one (1 - δ / 4) (1 - δ / 8) τ
  have hs0 := smoothStep_nonneg (1 / 2 - δ / 4) (1 / 2 + δ / 4) τ
  have hs1 := smoothStep_le_one (1 / 2 - δ / 4) (1 / 2 + δ / 4) τ
  rw [smoothStep_of_ge (by linarith : δ / 8 < δ / 4) (by linarith)]
  rcases le_total (1 - δ / 4) τ with h | h
  · rw [smoothStep_of_ge (by linarith : 1 / 2 - δ / 4 < 1 / 2 + δ / 4) (by linarith)]
    refine Or.inr (Or.inl ⟨?_, by linarith⟩)
    nlinarith
  · rw [smoothStep_of_le (by linarith : 1 - δ / 4 < 1 - δ / 8) h]
    rcases le_total (1 / 2 + δ / 4) τ with h' | h'
    · rw [smoothStep_of_ge (by linarith) h']
      left
      ring
    · refine Or.inr (Or.inr ⟨?_, by linarith⟩)
      nlinarith

namespace MovingPoints

variable {C : Type u} {ι : Type w}

/-- The family of moving points run backwards: at the time `t` the points are where they were
at the time `1 - t`. -/
def rev (W : MovingPoints ι C) : MovingPoints ι C where
  pos i t := W.pos i (1 - t)
  frame i t := W.frame i (1 - t)
  colour := W.colour
  dir := W.dir
  pos_contDiff i := (W.pos_contDiff i).comp (contDiff_const.sub contDiff_id)
  frame_contDiff i := (W.frame_contDiff i).comp (contDiff_const.sub contDiff_id)
  pos_mem i t := W.pos_mem i (1 - t)
  frame_ne_zero i t := W.frame_ne_zero i (1 - t)
  pos_injective i j t h := W.pos_injective i j (1 - t) h
  const_near := by
    obtain ⟨δ, hδ, h⟩ := W.const_near
    refine ⟨δ, hδ, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simpa using (h i (1 - t)).2 (by linarith)
    · simpa using (h i (1 - t)).1 (by linarith)

/-- A family of moving points and the same family after a change of the time that is the
identity except within `δ` of the two ends: the points and framing vectors agree. -/
theorem pos_frame_eq_of_near (W : MovingPoints ι C) {δ : ℝ}
    (hδ : ∀ i t, (t ≤ δ → W.pos i t = W.pos i 0 ∧ W.frame i t = W.frame i 0) ∧
      (1 - δ ≤ t → W.pos i t = W.pos i 1 ∧ W.frame i t = W.frame i 1)) (i : ι) {s t : ℝ}
    (h : s = t ∨ (s ≤ δ ∧ t ≤ δ) ∨ (1 - δ ≤ s ∧ 1 - δ ≤ t)) :
    W.pos i s = W.pos i t ∧ W.frame i s = W.frame i t := by
  rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨((hδ i s).1 h1).1.trans ((hδ i t).1 h2).1.symm,
      ((hδ i s).1 h1).2.trans ((hδ i t).1 h2).2.symm⟩
  · exact ⟨((hδ i s).2 h1).1.trans ((hδ i t).2 h2).1.symm,
      ((hδ i s).2 h1).2.trans ((hδ i t).2 h2).2.symm⟩

/-- A convex combination of two numbers strictly between `0` and `1` is strictly between `0`
and `1`. -/
theorem combo_mem_Ioo {a b s : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : (1 - s) * a + s * b ∈ Ioo (0 : ℝ) 1 := by
  rcases le_total a b with h | h
  · exact ⟨by nlinarith [mul_nonneg h0 (sub_nonneg.2 h), ha.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h), hb.2]⟩
  · exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h), hb.1],
      by nlinarith [mul_nonneg h0 (sub_nonneg.2 h), ha.2]⟩

/-- A convex combination of two points of the open square is a point of the open square. -/
theorem combo_mem_openSquare {p q : ℝ × ℝ} (hp : p ∈ openSquare) (hq : q ∈ openSquare) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) : (1 - s) • p + s • q ∈ openSquare :=
  ⟨combo_mem_Ioo hp.1 hq.1 h0 h1, combo_mem_Ioo hp.2 hq.2 h0 h1⟩

/-- The family of points that move along segments: the point `i` moves straight from `p i` to
`q i` between the times `1 / 3` and `2 / 3`, while its framing vector runs along the segment
from `v i` to `m i` between the times `1 / 6` and `1 / 3` and along the segment from `m i` to
`w i` between the times `2 / 3` and `5 / 6`. The points must not meet on their way and the
segments of framing vectors must avoid the zero vector. -/
def ofSegments (p q v m w : ι → ℝ × ℝ) (X : ι → C) (d : ι → Bool)
    (hp : ∀ i, p i ∈ openSquare) (hq : ∀ i, q i ∈ openSquare)
    (hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p i + t • q i = (1 - t) • p j + t • q j → i = j)
    (hvm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • v i + t • m i ≠ 0)
    (hmw : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • m i + t • w i ≠ 0) : MovingPoints ι C where
  pos i t := (1 - smoothStep (1 / 3) (2 / 3) t) • p i + smoothStep (1 / 3) (2 / 3) t • q i
  frame i t := (1 - smoothStep (1 / 6) (1 / 3) t) • v i +
    (smoothStep (1 / 6) (1 / 3) t - smoothStep (2 / 3) (5 / 6) t) • m i +
    smoothStep (2 / 3) (5 / 6) t • w i
  colour := X
  dir := d
  pos_contDiff i := by
    have h := contDiff_smoothStep (1 / 3) (2 / 3)
    exact ((contDiff_const.sub h).smul contDiff_const).add (h.smul contDiff_const)
  frame_contDiff i := by
    have h1 := contDiff_smoothStep (1 / 6) (1 / 3)
    have h2 := contDiff_smoothStep (2 / 3) (5 / 6)
    exact (((contDiff_const.sub h1).smul contDiff_const).add
      ((h1.sub h2).smul contDiff_const)).add (h2.smul contDiff_const)
  pos_mem i t := combo_mem_openSquare (hp i) (hq i) (smoothStep_nonneg _ _ _)
    (smoothStep_le_one _ _ _)
  frame_ne_zero i t := by
    rcases le_total t (1 / 2) with h | h
    · rw [smoothStep_of_le (by norm_num) (by linarith : t ≤ 2 / 3)]
      simpa using hvm i _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    · rw [smoothStep_of_ge (by norm_num) (by linarith : (1 : ℝ) / 3 ≤ t)]
      simpa using hmw i _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  pos_injective i j t h := hinj i j _ ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩ h
  const_near := by
    refine ⟨1 / 6, by norm_num, fun i t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · rw [smoothStep_of_le (by norm_num) (by linarith : t ≤ 1 / 3),
        smoothStep_of_le (by norm_num) (by linarith : t ≤ 1 / 6),
        smoothStep_of_le (by norm_num) (by linarith : t ≤ 2 / 3),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 3),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 6),
        smoothStep_of_le (by norm_num) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      exact ⟨rfl, rfl⟩
    · rw [smoothStep_of_ge (by norm_num) (by linarith : (2 : ℝ) / 3 ≤ t),
        smoothStep_of_ge (by norm_num) (by linarith : (1 : ℝ) / 3 ≤ t),
        smoothStep_of_ge (by norm_num) (by linarith : (5 : ℝ) / 6 ≤ t),
        smoothStep_of_ge (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 1),
        smoothStep_of_ge (by norm_num) (by norm_num : (1 : ℝ) / 3 ≤ 1),
        smoothStep_of_ge (by norm_num) (by norm_num : (5 : ℝ) / 6 ≤ 1)]
      exact ⟨rfl, rfl⟩

/-- At the time `0` the reversed family is the family at the time `1`. -/
theorem boundary_rev_zero [Finite ι] (W : MovingPoints ι C) :
    (W.rev.boundary 0).pts = (W.boundary 1).pts := by
  simp [boundary, rev]

/-- At the time `1` the reversed family is the family at the time `0`. -/
theorem boundary_rev_one [Finite ι] (W : MovingPoints ι C) :
    (W.rev.boundary 1).pts = (W.boundary 0).pts := by
  simp [boundary, rev]

/-- The points that move along segments start at the points `p i` framed by `v i`. -/
theorem boundary_ofSegments_zero [Finite ι] (p q v m w : ι → ℝ × ℝ) (X : ι → C) (d : ι → Bool)
    (hp : ∀ i, p i ∈ openSquare) (hq : ∀ i, q i ∈ openSquare)
    (hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p i + t • q i = (1 - t) • p j + t • q j → i = j)
    (hvm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • v i + t • m i ≠ 0)
    (hmw : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • m i + t • w i ≠ 0) :
    ((ofSegments p q v m w X d hp hq hinj hvm hmw).boundary 0).pts =
      range fun i => (p i, v i, X i, d i) := by
  have e1 : smoothStep (1 / 3) (2 / 3) (0 : ℝ) = 0 :=
    smoothStep_of_le (by norm_num) (by norm_num)
  have e2 : smoothStep (1 / 6) (1 / 3) (0 : ℝ) = 0 :=
    smoothStep_of_le (by norm_num) (by norm_num)
  have e3 : smoothStep (2 / 3) (5 / 6) (0 : ℝ) = 0 :=
    smoothStep_of_le (by norm_num) (by norm_num)
  simp only [boundary, ofSegments, e1, e2, e3, sub_zero, one_smul, zero_smul, add_zero]

/-- The points that move along segments end at the points `q i` framed by `w i`. -/
theorem boundary_ofSegments_one [Finite ι] (p q v m w : ι → ℝ × ℝ) (X : ι → C) (d : ι → Bool)
    (hp : ∀ i, p i ∈ openSquare) (hq : ∀ i, q i ∈ openSquare)
    (hinj : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p i + t • q i = (1 - t) • p j + t • q j → i = j)
    (hvm : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • v i + t • m i ≠ 0)
    (hmw : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • m i + t • w i ≠ 0) :
    ((ofSegments p q v m w X d hp hq hinj hvm hmw).boundary 1).pts =
      range fun i => (q i, w i, X i, d i) := by
  have e1 : smoothStep (1 / 3) (2 / 3) (1 : ℝ) = 1 :=
    smoothStep_of_ge (by norm_num) (by norm_num)
  have e2 : smoothStep (1 / 6) (1 / 3) (1 : ℝ) = 1 :=
    smoothStep_of_ge (by norm_num) (by norm_num)
  have e3 : smoothStep (2 / 3) (5 / 6) (1 : ℝ) = 1 :=
    smoothStep_of_ge (by norm_num) (by norm_num)
  simp only [boundary, ofSegments, e1, e2, e3, sub_self, one_smul, zero_smul, zero_add]

variable [Category.{v} C]

/-- The figure swept out by a family of moving points is the union of the ribbons along the
world lines of the points. -/
theorem figure_eq_iSup_curveFigure (W : MovingPoints ι C) :
    W.figure = ⨆ i, curveFigure (W.curve i) (W.normal i) (outward (W.dir i)) (W.colour i) := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · simp only [figure, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, curveFigure, curveFigureOn,
      mem_ofPred_eq, W.deriv_curve]
  · simp [figure, curveFigure, curveFigureOn, Prod.snd_iSup]


/-- The world line of a point that is carried along the path of a family of moving points up to
the time `u` and back: at the height `τ` the point is where the family has it at the time
`u * roundTrip δ τ`. -/
def tripCurve (W : MovingPoints ι C) (δ : ℝ) (i : ι) (u τ : ℝ) : ℝ × ℝ × ℝ :=
  ((W.pos i (u * roundTrip δ τ)).1, (W.pos i (u * roundTrip δ τ)).2, τ)

/-- The framing vector of a point that is carried along the path of a family of moving points
up to the time `u` and back. -/
def tripNormal (W : MovingPoints ι C) (δ : ℝ) (i : ι) (u τ : ℝ) : ℝ × ℝ × ℝ :=
  ((W.frame i (u * roundTrip δ τ)).1, (W.frame i (u * roundTrip δ τ)).2, 0)

omit [Category.{v} C] in
/-- The world lines of the points carried there and back depend smoothly on the time and the
height. -/
theorem contDiff_tripCurve (W : MovingPoints ι C) (δ : ℝ) (i : ι) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => W.tripCurve δ i z.1 z.2 := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => W.pos i (z.1 * roundTrip δ z.2) :=
    (W.pos_contDiff i).comp (contDiff_fst.mul ((contDiff_roundTrip δ).comp contDiff_snd))
  exact h.fst.prodMk (h.snd.prodMk contDiff_snd)

omit [Category.{v} C] in
/-- The framing vectors of the points carried there and back depend smoothly on the time and
the height. -/
theorem contDiff_tripNormal (W : MovingPoints ι C) (δ : ℝ) (i : ι) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => W.tripNormal δ i z.1 z.2 := by
  have h : ContDiff ℝ ∞ fun z : ℝ × ℝ => W.frame i (z.1 * roundTrip δ z.2) :=
    (W.frame_contDiff i).comp (contDiff_fst.mul ((contDiff_roundTrip δ).comp contDiff_snd))
  exact h.fst.prodMk (h.snd.prodMk contDiff_const)

omit [Category.{v} C] in
/-- The velocity of the world line of a point carried there and back has vertical component
`1`, so it is independent of the horizontal framing vector. -/
theorem linearIndependent_tripCurve (W : MovingPoints ι C) (δ : ℝ) (i : ι) (u τ : ℝ) :
    LinearIndependent ℝ ![deriv (W.tripCurve δ i u) τ, W.tripNormal δ i u τ] := by
  have hf : DifferentiableAt ℝ (fun τ => W.pos i (u * roundTrip δ τ)) τ :=
    ((W.pos_contDiff i).comp (contDiff_const.mul (contDiff_roundTrip δ))).differentiable
      (by simp) τ
  have h : HasDerivAt (W.tripCurve δ i u)
      ((deriv (fun τ => W.pos i (u * roundTrip δ τ)) τ).1,
        (deriv (fun τ => W.pos i (u * roundTrip δ τ)) τ).2, (1 : ℝ)) τ :=
    hf.hasDerivAt.fst.prodMk (hf.hasDerivAt.snd.prodMk (hasDerivAt_id τ))
  rw [h.deriv, LinearIndependent.pair_iff]
  intro a b hab
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hab
  simp only [tripNormal, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero, add_zero,
    Prod.snd_zero] at h3
  subst h3
  have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) hab
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hab
  simp only [tripNormal, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
    zero_mul, zero_add, Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine ⟨rfl, ?_⟩
  by_contra hb
  exact W.frame_ne_zero i (u * roundTrip δ τ)
    (Prod.ext ((mul_eq_zero.1 h1).resolve_left hb) ((mul_eq_zero.1 h2).resolve_left hb))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A family of moving points followed by the same family run backwards is the identity: the
stack of a diagram swept out by the family below a diagram swept out by the reversed family is
isomorphic to the vertical ribbons, so the composite of their morphisms is the identity. -/
theorem stackHom_toHom_rev [Finite ι] (k : Type*) [CommRing k] (W : MovingPoints ι C)
    {X Y : Boundary C} (hX : X.pts = (W.boundary 0).pts) {E : Diagram X Y} {E' : Diagram Y X}
    (hE : E.figure = W.figure) (hE' : E'.figure = W.rev.figure) :
    RibbonCat.stackHom k (E.toHom k) (E'.toHom k) = RibbonCat.idHom k X := by
  obtain ⟨V, hV⟩ := X.exists_isVertical
  obtain ⟨S, hS⟩ := E.exists_isStack E'
  rw [RibbonCat.idHom_eq k hV, RibbonCat.stackHom_toHom k hS]
  obtain ⟨δ₀, hδ₀, hc⟩ := W.const_near
  obtain ⟨δ, hδ, hδ', hδc⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧
      ∀ i t, (t ≤ δ → W.pos i t = W.pos i 0 ∧ W.frame i t = W.frame i 0) ∧
        (1 - δ ≤ t → W.pos i t = W.pos i 1 ∧ W.frame i t = W.frame i 1) :=
    ⟨min δ₀ (1 / 2), lt_min hδ₀ (by norm_num), min_le_right _ _, fun i t =>
      ⟨fun h => (hc i t).1 (h.trans (min_le_left _ _)), fun h => (hc i t).2 (by
        have := min_le_left δ₀ (1 / 2 : ℝ)
        linarith)⟩⟩
  obtain ⟨D', hD', hiso⟩ := V.exists_isotopic_of_curves (fun i => outward (W.dir i))
    (fun i => by cases W.dir i <;> simp [outward]) W.colour (W.tripCurve δ) (W.tripNormal δ)
    (W.contDiff_tripCurve δ) (W.contDiff_tripNormal δ) (by
      rw [hV, Boundary.cylinder_eq_iSup_curveFigure, hX]
      show (⨆ a ∈ range fun i => (W.pos i 0, W.frame i 0, W.colour i, W.dir i), _) = _
      rw [iSup_range]
      refine iSup_congr fun i => ?_
      have e1 : W.tripCurve δ i 0 = fun τ => ((W.pos i 0).1, (W.pos i 0).2, τ) := by
        funext τ
        simp only [tripCurve, zero_mul]
      have e2 : W.tripNormal δ i 0 = fun _ => ((W.frame i 0).1, (W.frame i 0).2, 0) := by
        funext τ
        simp only [tripNormal, zero_mul]
      rw [e1, e2])
    (fun i τ => rfl) (fun i => ((W.frame i 0).1, (W.frame i 0).2, 0)) (fun i => rfl)
    (fun i τ => by simp only [tripNormal, zero_mul])
    ⟨δ / 8, by positivity, fun i u τ h => by
      simp only [tripCurve, tripNormal, roundTrip_of_le_or_ge hδ hδ' h, mul_zero, and_self]⟩
    (fun u _ i j τ _ τ' _ h => by
      have hτ : τ = τ' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      subst hτ
      exact ⟨W.pos_injective i j _ (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h)
        (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h)), rfl⟩)
    (fun u _ i τ _ => W.linearIndependent_tripCurve δ i u τ)
    (fun u _ i τ hτ => ⟨W.pos_mem i _, hτ⟩)
  refine ((Diagram.toHom_eq_of_isomorphic k (Relation.EqvGen.rel _ _ (.inl hiso))).trans
    (Diagram.toHom_eq_of_figure_eq k ?_)).symm
  have hS' : S.figure = E.figure.map (squeeze false) ⊔ E'.figure.map (squeeze true) :=
    Prod.ext hS.1 hS.2
  rw [hD', hS', hE, hE', figure_eq_iSup_curveFigure, figure_eq_iSup_curveFigure, Figure.map_iSup,
    Figure.map_iSup, ← iSup_sup_eq]
  refine iSup_congr fun i => ?_
  have e : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  have hd : Differentiable ℝ (W.tripCurve δ i 1) :=
    ((W.contDiff_tripCurve δ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have e₁ : (fun s : ℝ => 1 / 2 * s + 0) '' Icc (0 : ℝ) 1 = Icc 0 (1 / 2) := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have e₂ : (fun s : ℝ => 1 / 2 * s + 1 / 2) '' Icc (0 : ℝ) 1 = Icc (1 / 2) 1 := by
    rw [Set.image_affine_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  conv_rhs => rw [curveFigure, e, curveFigureOn_union]
  congr 1
  · rw [← e₁, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      curveFigure, curveFigureOn_map_squeeze false ((W.contDiff_curve i).differentiable (by simp))]
    refine curveFigureOn_congr (by norm_num) ?_ ?_ ?_ ?_ _ _
    · exact fun s => (hasDerivAt_squeeze_comp false ((W.contDiff_curve i).differentiable
        (by simp) s).hasDerivAt).differentiableAt
    · exact hd.comp (by fun_prop)
    · intro s hs
      have h := W.pos_frame_eq_of_near hδc i (s := 1 * roundTrip δ (1 / 2 * s + 0)) (t := s) (by
        have := roundTrip_first hδ hδ' (τ := 1 / 2 * s + 0) (by linarith [hs.1])
          (by linarith [hs.2])
        rw [one_mul]
        rcases this with h | h | h
        · left; rw [h]; ring
        · right; left; exact ⟨h.1, by linarith [h.2]⟩
        · right; right; exact ⟨h.1, by linarith [h.2]⟩)
      simp only [Function.comp_apply, squeeze, curve, tripCurve, level, h.1]
      norm_num
      ring
    · intro s hs
      have h := W.pos_frame_eq_of_near hδc i (s := 1 * roundTrip δ (1 / 2 * s + 0)) (t := s) (by
        have := roundTrip_first hδ hδ' (τ := 1 / 2 * s + 0) (by linarith [hs.1])
          (by linarith [hs.2])
        rw [one_mul]
        rcases this with h | h | h
        · left; rw [h]; ring
        · right; left; exact ⟨h.1, by linarith [h.2]⟩
        · right; right; exact ⟨h.1, by linarith [h.2]⟩)
      simp only [normal, tripNormal, h.2, zero_div]
  · rw [← e₂, ← curveFigureOn_comp_affine_of_pos _ _ _ _ _ (by norm_num : (0 : ℝ) < 1 / 2),
      curveFigure, curveFigureOn_map_squeeze true
        ((W.rev.contDiff_curve i).differentiable (by simp))]
    refine curveFigureOn_congr (by norm_num) ?_ ?_ ?_ ?_ _ _
    · exact fun s => (hasDerivAt_squeeze_comp true ((W.rev.contDiff_curve i).differentiable
        (by simp) s).hasDerivAt).differentiableAt
    · exact hd.comp (by fun_prop)
    · intro s hs
      have h := W.pos_frame_eq_of_near hδc i (s := 1 * roundTrip δ (1 / 2 * s + 1 / 2))
        (t := 1 - s) (by
        have := roundTrip_second hδ hδ' (τ := 1 / 2 * s + 1 / 2) (by linarith [hs.1])
          (by linarith [hs.2])
        rw [one_mul]
        rcases this with h | h | h
        · left; rw [h]; ring
        · right; left; exact ⟨h.1, by linarith [h.2]⟩
        · right; right; exact ⟨h.1, by linarith [h.2]⟩)
      simp only [Function.comp_apply, squeeze, curve, rev, tripCurve, level, h.1]
      norm_num
      ring
    · intro s hs
      have h := W.pos_frame_eq_of_near hδc i (s := 1 * roundTrip δ (1 / 2 * s + 1 / 2))
        (t := 1 - s) (by
        have := roundTrip_second hδ hδ' (τ := 1 / 2 * s + 1 / 2) (by linarith [hs.1])
          (by linarith [hs.2])
        rw [one_mul]
        rcases this with h | h | h
        · left; rw [h]; ring
        · right; left; exact ⟨h.1, by linarith [h.2]⟩
        · right; right; exact ⟨h.1, by linarith [h.2]⟩)
      simp only [normal, rev, tripNormal, h.2, zero_div]

end MovingPoints

end RibbonGraphB

end
