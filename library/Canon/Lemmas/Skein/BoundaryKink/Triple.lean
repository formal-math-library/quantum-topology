/-
The kink at the boundary of the half-plane and its two smoothings form a skein triple.
-/
import Canon.Lemmas.Skein.BoundaryKink.Pieces
import Canon.Lemmas.Skein.BoundaryKink.Slide
import Canon.Lemmas.Skein.BoundaryKink.Arcs
import Canon.Lemmas.Skein.BoundaryKink.Loop
import Canon.Lemmas.Skein.BigonTriangleExchange

/-!
# The skein triple of the kink at the boundary

The kink at the boundary of the half-plane is a stated tangle with one crossing.  Its
`A`-smoothing is the union of an arc and of a loop, and is built as a layered tangle: the arc,
raised by `1`, above the loop; so it is isotopic to the stack of the arc above the loop.  Its
`B`-smoothing is an arc.  The three stated tangles form a skein triple.

## Main definitions and statements

* `Skein.isStatedTangle_raise_union`: a stated boundary tangle raised by `1` and a second one
  without a common height form a stated boundary tangle.
* `Skein.BoundaryKink.outTangle`, `Skein.BoundaryKink.loopTangle`,
  `Skein.BoundaryKink.turnTangle`: the arc and the loop of the `A`-smoothing, and the arc of the
  `B`-smoothing, as stated tangles.
* `Skein.BoundaryKink.smoothingA`: the `A`-smoothing;
  `Skein.BoundaryKink.isotopic_stack_smoothingA`: it is isotopic to the stack of its arc above
  its loop.
* `Skein.BoundaryKink.isSkeinTriple_kinkTangle`: the skein triple.
-/

open scoped Manifold ContDiff
open Set Real

noncomputable section

namespace Skein

section Raise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {X : Set S}
  {L : Type*}

/-- The union of a stated boundary tangle raised by `1` and of a second stated boundary tangle is
a stated boundary tangle, when no point of the first one, raised, has the height of a point of
the second one; the ends keep their labels. -/
theorem isStatedTangle_raise_union {T₁ T₂ : StatedTangle I X L}
    (hsep : ∀ p ∈ T₁.1.1, ∀ q ∈ T₂.1.1, p.2 + 1 ≠ q.2) :
    IsStatedTangle I X L
      (Prod.map (id : S → S) (fun h : ℝ => h + 1) '' T₁.1.1 ∪
        Prod.map (id : S → S) (id : ℝ → ℝ) '' T₂.1.1)
      (fun l => Prod.map (id : S → S) (fun h : ℝ => h + 1) '' T₁.1.2 l ∪
        Prod.map (id : S → S) (id : ℝ → ℝ) '' T₂.1.2 l) := by
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, ht₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨n₂, m₂, c₂, a₂, σ₂, ht₂, hB₂, he₂⟩ := T₂.2
  have hadd : ContDiff ℝ ∞ (fun h : ℝ => h + (1 : ℝ)) := by fun_prop
  have hdadd : ∀ t : ℝ, 0 < deriv (fun h : ℝ => h + (1 : ℝ)) t := fun t => by simp
  refine ⟨n₁ + n₂, m₁ + m₂, _, _, Fin.append σ₁ σ₂,
    TangleStack.isTangleParam_layers ht₁ ht₂ hadd hdadd contDiff_id Height.deriv_id_pos ?_,
    ?_, ?_⟩
  · intro p hp q hq
    rw [← hB₁] at hp
    rw [← hB₂] at hq
    exact hsep p hp q hq
  · rw [hB₁, hB₂, TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp]
  · funext l
    rw [he₁, he₂, TangleStack.bandEnds_append, TangleStack.bandEnds_comp,
      TangleStack.bandEnds_comp]

end Raise

namespace BoundaryKink

open HalfPlaneBand HalfPlaneCrossing

variable {L : Type*}

/-! ### Ribbons -/

/-- A ribbon raised by `1` is the ribbon over the same curve with the heights raised by `1`. -/
theorem image_raise_ribbon (X Y H : ℝ → ℝ) (p q : ℝ) :
    Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (fun h : ℝ => h + 1) ''
        ribbon X Y H p q = ribbon X Y (fun w => H w + 1) p q := by
  ext x
  constructor
  · rintro ⟨y, ⟨w, hw, h0, h1, h2⟩, rfl⟩
    refine ⟨w, hw, h0, h1, ?_⟩
    have e : y.2 + 1 - (H w + 1) = y.2 - H w := by ring
    change |y.2 + 1 - (H w + 1)| ≤ 1 / 4
    rw [e]
    exact h2
  · rintro ⟨w, hw, h0, h1, h2⟩
    refine ⟨(x.1, x.2 - 1), ⟨w, hw, h0, h1, ?_⟩, Prod.ext rfl (sub_add_cancel _ _)⟩
    have e : x.2 - 1 - H w = x.2 - (H w + 1) := by ring
    change |x.2 - 1 - H w| ≤ 1 / 4
    rw [e]
    exact h2

/-- The ends with a given label of the tangle of one ribbon: the end segments over the two end
points of the curve. -/
theorem mem_arcTangle_ribbonBand_ends {Z : Set (EuclideanHalfSpace 2)} {X Y H : ℝ → ℝ}
    {p q : ℝ}
    (h : IsTangleParam (𝓡∂ 2) Z (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => ribbonBand X Y H p q)) (μ ν l : L) (x : EuclideanHalfSpace 2 × ℝ) :
    x ∈ (arcTangle h μ ν).1.2 l ↔
      (μ = l ∧ x ∈ endSeg (Y p) (H p)) ∨ (ν = l ∧ x ∈ endSeg (Y q) (H q)) := by
  rw [mem_arcTangle_ends, ← exists_ribbonBand_zero_eq X Y H p q,
    ← exists_ribbonBand_one_eq X Y H p q]
  constructor
  · rintro ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨h1, s, hs, h2⟩
    · exact Or.inr ⟨h1, s, hs, h2⟩
  · rintro (⟨h1, s, hs, h2⟩ | ⟨h1, s, hs, h2⟩)
    · exact ⟨s, hs, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨s, hs, Or.inr ⟨h1, h2⟩⟩

/-! ### The three tangles -/

/-- The arc of the `A`-smoothing of the kink, lowered by `1`, as a stated tangle: its end over
the lower boundary point has the label `μ`, the other one the label `ν`. -/
def outTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_outBand μ ν

variable (L) in
/-- The loop of the `A`-smoothing of the kink as a stated tangle. -/
def loopTangle : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  linkTangle ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L isBandFamily_loopBand

/-- The arc of the `B`-smoothing of the kink as a stated tangle: its end over the lower boundary
point has the label `μ`, the other one the label `ν`. -/
def turnTangle (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  arcTangle isTangleParam_turnBand μ ν

/-- The first parameter of the kink. -/
theorem slideP_zero : slideP 0 = -8 := by
  norm_num [slideP]

/-- The last parameter of the kink. -/
theorem slideQ_zero : slideQ 0 = 71 := by
  norm_num [slideQ]

/-- The points of the kink. -/
theorem kinkTangle_zero_bands (μ ν : L) :
    (kinkTangle (τ := 0) ⟨le_rfl, zero_le_one⟩ μ ν).1.1 = ribbon kinkX kinkY kinkH (-8) 71 := by
  refine (arcTangle_bands _ μ ν).trans ?_
  rw [image_ribbonBand (fun w => (kinkX_pos w).le) (by rw [slideP_zero, slideQ_zero]; norm_num),
    slideP_zero, slideQ_zero]

/-- The points of the arc of the `A`-smoothing, lowered by `1`. -/
theorem outTangle_bands (μ ν : L) : (outTangle μ ν).1.1 = ribbon outX outY outH (-8) 7 := by
  rw [outTangle, arcTangle_bands, image_ribbonBand (fun w => (outX_pos w).le) (by norm_num)]

/-- The points of the loop of the `A`-smoothing. -/
theorem loopTangle_bands : (loopTangle L).1.1 = loopSet := by
  change bandSet (fun _ : Fin 1 => verticalBand loopCurve loopHeight (1 / 4)) = loopSet
  rw [bandSet_verticalBand_fin_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  ext x
  constructor
  · rintro ⟨t, h1, h2⟩
    exact ⟨32 - 64 * t, mem_univ _, h1, h2⟩
  · rintro ⟨w, -, h1, h2⟩
    have e : 32 - 64 * ((32 - w) / 64) = w := by ring
    refine ⟨(32 - w) / 64, ?_, ?_⟩
    · change x.1 = cyl (smoothAbs (zag (32 - 64 * ((32 - w) / 64)))) (32 - 64 * ((32 - w) / 64))
      rw [e]
      exact h1
    · change |x.2 - -smoothAbs (zag (32 - 64 * ((32 - w) / 64)))| ≤ 1 / 4
      rw [e]
      exact h2

/-- The points of the arc of the `B`-smoothing. -/
theorem turnTangle_bands (μ ν : L) :
    (turnTangle μ ν).1.1 = ribbon turnX turnY turnH (-8) 71 := by
  rw [turnTangle, arcTangle_bands, image_ribbonBand (fun w => (turnX_pos w).le) (by norm_num)]

/-- The arc of the `A`-smoothing, lowered by `1`, lies above the height `-1/4`. -/
theorem outTangle_height (μ ν : L) (p : EuclideanHalfSpace 2 × ℝ) (hp : p ∈ (outTangle μ ν).1.1) :
    -(1 / 4 : ℝ) ≤ p.2 := by
  rw [outTangle_bands] at hp
  obtain ⟨w, -, -, -, h2⟩ := hp
  have h3 := (abs_le.1 h2).1
  have h4 := one_le_smoothAbs w
  rw [outH] at h3
  linarith

/-- The loop of the `A`-smoothing lies below the height `-3/4`. -/
theorem loopTangle_height (q : EuclideanHalfSpace 2 × ℝ) (hq : q ∈ (loopTangle L).1.1) :
    q.2 ≤ -(3 / 4 : ℝ) := by
  rw [loopTangle_bands] at hq
  obtain ⟨w, -, -, h2⟩ := hq
  have h3 := (abs_le.1 h2).2
  have h4 := one_le_smoothAbs (zag w)
  linarith

/-- The `A`-smoothing of the kink as a stated tangle: its arc, at its own height, and its loop
below.  It is the layered union of the arc `outTangle μ ν`, raised by `1`, and of the loop. -/
def smoothingA (μ ν : L) :
    StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) L :=
  ⟨(Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (fun h : ℝ => h + 1) ''
        (outTangle μ ν).1.1 ∪
      Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (id : ℝ → ℝ) ''
        (loopTangle L).1.1,
    fun l => Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (fun h : ℝ => h + 1) ''
        (outTangle μ ν).1.2 l ∪
      Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (id : ℝ → ℝ) ''
        (loopTangle L).1.2 l),
    isStatedTangle_raise_union fun p hp q hq => by
      have h1 := outTangle_height μ ν p hp
      have h2 := loopTangle_height q hq
      linarith⟩

/-- The points of the `A`-smoothing. -/
theorem smoothingA_bands (μ ν : L) :
    (smoothingA μ ν).1.1 = ribbon outX outY (fun w => outH w + 1) (-8) 7 ∪ loopSet := by
  change Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (fun h : ℝ => h + 1) ''
      (outTangle μ ν).1.1 ∪
    Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (id : ℝ → ℝ) ''
      (loopTangle L).1.1 = _
  rw [outTangle_bands, loopTangle_bands, image_raise_ribbon, Prod.map_id, image_id]

/-- The stack of the arc of the `A`-smoothing above its loop is isotopic to the
`A`-smoothing. -/
theorem isotopic_stack_smoothingA (μ ν : L) :
    ((outTangle μ ν).stack (loopTangle L)).IsotopicB (smoothingA μ ν) :=
  StatedTangle.isotopic_stack_of_le (outTangle_height μ ν)
    (fun q hq => by linarith [loopTangle_height q hq]) rfl

/-! ### The ends -/

/-- The ends with the label `l` of the kink and of its two smoothings: the end segments over
the two end points, at the heights `8` and `7`, with the labels `μ` and `ν`. -/
def kinkEnds (μ ν l : L) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {x | (μ = l ∧ x ∈ endSeg (cylY (-8) (-8)) 8) ∨ (ν = l ∧ x ∈ endSeg (cylY (-7) 7) 7)}

/-- A point lies in a set raised by `1` when the point below it at distance `1` lies in the
set. -/
theorem mem_image_raise {A : Set (EuclideanHalfSpace 2 × ℝ)} (x : EuclideanHalfSpace 2 × ℝ) :
    x ∈ Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (fun h : ℝ => h + 1) '' A ↔
      (x.1, x.2 - 1) ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨(x.1, x.2 - 1), h, by simp⟩

/-- An end segment raised by `1`. -/
theorem mem_endSeg_sub_one {y h : ℝ} {x : EuclideanHalfSpace 2 × ℝ} :
    (x.1, x.2 - 1) ∈ endSeg y h ↔ x ∈ endSeg y (h + 1) := by
  have e : x.2 - 1 - h = x.2 - (h + 1) := by ring
  change _ ∧ _ ∧ |x.2 - 1 - h| ≤ 1 / 4 ↔ _ ∧ _ ∧ |x.2 - (h + 1)| ≤ 1 / 4
  rw [e]

/-- The ends of the kink. -/
theorem kinkTangle_zero_ends (μ ν : L) :
    (kinkTangle (τ := 0) ⟨le_rfl, zero_le_one⟩ μ ν).1.2 = kinkEnds μ ν := by
  have hz1 : zag (-8) = -8 := zag_of_abs_le (abs_le.2 ⟨by norm_num, by norm_num⟩)
  have hz2 : zag 71 = -7 := by
    rw [zag_of_abs_sub_le (abs_le.2 ⟨by norm_num, by norm_num⟩)]
    norm_num
  have e1 : kinkY (-8) = cylY (-8) (-8) := by rw [kinkY, hz1]
  have e2 : kinkH (-8) = 8 := by
    rw [kinkH_of_le (by norm_num), hz1, hill_of_le_neg (by norm_num)]
    norm_num
  have e3 : kinkY 71 = cylY (-7) 7 := by
    rw [kinkY, hz2, ← cylY_sub (-7) 71]
    norm_num
  have e4 : kinkH 71 = 7 := by
    rw [kinkH_of_ge (by norm_num), hz2, hill_of_ge (by norm_num)]
    norm_num
  funext l
  ext x
  refine (mem_arcTangle_ribbonBand_ends _ μ ν l x).trans ?_
  rw [slideP_zero, slideQ_zero, e1, e2, e3, e4]
  rfl

/-- The `A`-smoothing has the ends of the kink, with the same labels. -/
theorem smoothingA_ends (μ ν : L) : (smoothingA μ ν).1.2 = kinkEnds μ ν := by
  have hs1 : smoothAbs (-8) = 8 := by
    rw [smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hs2 : smoothAbs 7 = 7 := smoothAbs_of_ge (by norm_num)
  have e1 : outY (-8) = cylY (-8) (-8) := by rw [outY, hs1]
  have e2 : outH (-8) + 1 = 8 := by
    rw [outH, hs1]
    norm_num
  have e3 : outY 7 = cylY (-7) 7 := by rw [outY, hs2]
  have e4 : outH 7 + 1 = 7 := by
    rw [outH, hs2]
    norm_num
  funext l
  ext x
  change x ∈ Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (fun h : ℝ => h + 1) ''
      (outTangle μ ν).1.2 l ∪
    Prod.map (id : EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (id : ℝ → ℝ) '' ∅ ↔ _
  rw [image_empty, union_empty, mem_image_raise, outTangle, mem_arcTangle_ribbonBand_ends,
    mem_endSeg_sub_one, mem_endSeg_sub_one, e1, e2, e3, e4]
  rfl

/-- The `B`-smoothing has the ends of the kink, with the same labels. -/
theorem turnTangle_ends (μ ν : L) : (turnTangle μ ν).1.2 = kinkEnds μ ν := by
  have hz1 : zag (-8) = -8 := zag_of_abs_le (abs_le.2 ⟨by norm_num, by norm_num⟩)
  have hz2 : zag 71 = -7 := by
    rw [zag_of_abs_sub_le (abs_le.2 ⟨by norm_num, by norm_num⟩)]
    norm_num
  have hb1 : turnB (-8) = -8 := by
    rw [turnB_eq_of_le (by norm_num), smoothAbs_of_le_neg (by norm_num)]
    norm_num
  have hb2 : turnB 71 = 7 - 64 := by
    rw [turnB_eq_of_ge (by norm_num), smoothAbs_of_ge (by norm_num)]
    norm_num
  have e1 : turnY (-8) = cylY (-8) (-8) := by rw [turnY, hz1, hb1]
  have e2 : turnH (-8) = 8 := by
    rw [turnH, hz1]
    norm_num
  have e3 : turnY 71 = cylY (-7) 7 := by rw [turnY, hz2, hb2, cylY_sub]
  have e4 : turnH 71 = 7 := by
    rw [turnH, hz2]
    norm_num
  funext l
  ext x
  refine (mem_arcTangle_ribbonBand_ends _ μ ν l x).trans ?_
  rw [e1, e2, e3, e4]
  rfl

/-! ### The skein triple -/

/-- If the points of the coordinate ball of the kink lying on `T` are those of the picture `P`,
then `T` meets the image of the standard ball in the image of `P`. -/
theorem inter_image_kinkBall {T : Set (EuclideanHalfSpace 2 × ℝ)}
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p ∈ standardBall, kinkBall p ∈ T ↔ p ∈ P) :
    T ∩ kinkBall '' standardBall = kinkBall '' (P ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨p, ⟨(h p hp).1 hx, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hpP, hp⟩, rfl⟩
    exact ⟨(h p hp).2 hpP, p, hp, rfl⟩

/-- **The skein triple of the kink at the boundary.**  In the thickened half-plane, the kink,
its `A`-smoothing (an arc and a loop) and its `B`-smoothing (an arc) form a skein triple, for
the standard orientation of the half-plane and all labels of the two ends. -/
theorem isSkeinTriple_kinkTangle (μ ν : L) :
    (kinkTangle (τ := 0) ⟨le_rfl, zero_le_one⟩ μ ν).IsSkeinTriple halfPlaneOrientation
      (smoothingA μ ν) (turnTangle μ ν) := by
  refine ⟨kinkBall, isOrientedBall_kinkBall,
    ⟨0, 1, _, _, isTangleParam_kinkBand ⟨le_rfl, zero_le_one⟩, rfl, Or.inr ?_, Or.inr ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, 8 / 79, 1 / 79, 1, by norm_num, by norm_num, fun t ht s hs => ?_⟩
    have hpar : param (slideP 0) (slideQ 0) (8 / 79 + 1 / 79 * t) = t := by
      rw [slideP_zero, slideQ_zero]
      unfold param
      ring
    have hz : zag t = t := zag_of_abs_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    refine ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩
    change ribbonBand kinkX kinkY kinkH (slideP 0) (slideQ 0) (8 / 79 + 1 / 79 * t, 1 * s) =
      kinkBall (overRibbon (t, s))
    rw [ribbonBand_apply, curve, hpar, slideP_zero, slideQ_zero,
      cut_eq_one (by linarith [ht.1]) (by linarith [ht.2]), mul_one,
      kinkH_of_le (by linarith [ht.2]), kinkX, kinkY, hz]
    refine Prod.ext ?_ ?_
    · change cyl t t = cyl (overRibbon (t, s) 0 - overRibbon (t, s) 1)
        (overRibbon (t, s) 0 + overRibbon (t, s) 1)
      simp [overRibbon]
    · change -t + hill t + 1 / 4 * (1 * s) =
        overRibbon (t, s) 2 + (overRibbon (t, s) 1 - overRibbon (t, s) 0)
      simp [overRibbon]
      ring
  · refine ⟨0, 72 / 79, 1 / 79, 1, by norm_num, by norm_num, fun t ht s hs => ?_⟩
    have hpar : param (slideP 0) (slideQ 0) (72 / 79 + 1 / 79 * t) = t + 64 := by
      rw [slideP_zero, slideQ_zero]
      unfold param
      ring
    have hz : zag (t + 64) = -t := by
      rw [zag_add, zag_of_abs_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    refine ⟨by linarith [ht.1], by linarith [ht.2], ?_⟩
    change ribbonBand kinkX kinkY kinkH (slideP 0) (slideQ 0) (72 / 79 + 1 / 79 * t, 1 * s) =
      kinkBall (underRibbon (t, s))
    rw [ribbonBand_apply, curve, hpar, slideP_zero, slideQ_zero,
      cut_eq_one (by linarith [ht.1]) (by linarith [ht.2]), mul_one,
      kinkH_of_ge (by linarith [ht.1]), kinkX, kinkY, hz, add_sub_cancel_right]
    refine Prod.ext ?_ ?_
    · change cyl (-t) (t + 64) = cyl (underRibbon (t, s) 0 - underRibbon (t, s) 1)
        (underRibbon (t, s) 0 + underRibbon (t, s) 1)
      rw [cyl_add]
      simp [underRibbon]
    · change - -t - hill t + 1 / 4 * (1 * s) =
        underRibbon (t, s) 2 + (underRibbon (t, s) 1 - underRibbon (t, s) 0)
      simp [underRibbon]
      ring
  · rw [kinkTangle_zero_bands]
    refine inter_image_kinkBall fun p hp => ?_
    rw [kinkBall_mem_kink hp]
    rfl
  · rw [smoothingA_bands]
    refine inter_image_kinkBall fun p hp => ?_
    rw [mem_union, kinkBall_mem_out hp, kinkBall_mem_loop hp]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)
    rw [abs_eq (smoothAbs_pos _).le]
    tauto
  · rw [turnTangle_bands]
    refine inter_image_kinkBall fun p hp => ?_
    rw [kinkBall_mem_turn hp]
    change _ ↔ |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)
    rw [abs_eq (smoothAbs_pos _).le]
  · rw [kinkTangle_zero_bands, smoothingA_bands]
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨((kink_subset hx).resolve_left hxB).1, hxB⟩
    · rintro ⟨hx | hx, hxB⟩
      · exact ⟨(out_subset hx).resolve_left hxB, hxB⟩
      · exact ⟨(loop_subset hx).resolve_left hxB, hxB⟩
  · rw [kinkTangle_zero_bands, turnTangle_bands]
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      exact ⟨((kink_subset hx).resolve_left hxB).2, hxB⟩
    · rintro ⟨hx, hxB⟩
      exact ⟨(turn_subset hx).resolve_left hxB, hxB⟩
  · rw [kinkTangle_zero_ends, smoothingA_ends]
  · rw [kinkTangle_zero_ends, turnTangle_ends]

end BoundaryKink

end Skein
