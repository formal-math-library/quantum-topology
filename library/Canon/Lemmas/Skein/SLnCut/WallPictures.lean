/-
The strands of the wall pictures in coordinates, and their images in sub-boxes.
-/
import Canon.Lemmas.Skein.SLnCut.Staged

/-!
# The strands of the wall pictures in coordinates

## Main results

* `Skein.WebPicture.wallStrand_eq`: a strand ending on the wall as points with upward framing.
* `Skein.WallTangle.SubBox.modelPoint_mem_iff`: the points of a sub-box.
* `Skein.WallTangle.SubBox.image_oriented_wallStrand`: the image of such a strand in a sub-box.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein

namespace WebPicture

/-- The position of the strand `Skein.WebPicture.wallStrand a b h` at the time `t`. -/
def wallStrandPoint (a b h t : ℝ) : ModelVec :=
  (!₂[t, a + (b - a) * smoothTransition (t - 1)], h * smoothTransition (5 / 2 - t))

/-- A strand ending on the wall is smooth. -/
theorem contDiff_wallStrandPoint (a b h : ℝ) : ContDiff ℝ ∞ (wallStrandPoint a b h) := by
  refine ContDiff.prodMk ?_ (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_const.add (contDiff_const.mul
      (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- A strand ending on the wall consists of its upward framed points. -/
theorem wallStrand_eq (a b h : ℝ) :
    wallStrand a b h = ⋃ t ∈ Ici (0 : ℝ),
      upPairs (wallStrandPoint a b h t) (deriv (wallStrandPoint a b h) t) :=
  framedPoints_modelCurve_up (g := wallStrandPoint a b h)
    (fun t _ => ((contDiff_wallStrandPoint a b h).differentiable (by simp) t).hasDerivAt
      |>.hasDerivWithinAt) (fun _ ht => ht) (uniqueDiffOn_Ici 0)

/-- The sign of the direction of a picture oriented by `b`. -/
theorem oriented_upPairs (b : Bool) (p w : ModelVec) :
    oriented b (upPairs p w) = upPairs p ((bif b then (1 : ℝ) else -1) • w) := by
  cases b
  · simp [oriented, reverseDirection_upPairs]
  · simp [oriented]

/-- A framed point is in a picture with reversed orientation when the reversed point is in the
picture. -/
theorem mem_oriented_iff {b : Bool}
    {A : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    x ∈ oriented b A ↔ (bif b then x else ⟨x.1, -x.2.1, x.2.2⟩) ∈ A := by
  cases b <;> rfl

/-- A directed wall strand consists of its upward framed points in that direction. -/
theorem oriented_wallStrand (b : Bool) (a c h : ℝ) :
    oriented b (wallStrand a c h) = ⋃ t ∈ Ici (0 : ℝ), upPairs (wallStrandPoint a c h t)
      ((bif b then (1 : ℝ) else -1) • deriv (wallStrandPoint a c h) t) := by
  ext x
  rw [wallStrand_eq, mem_oriented_iff]
  simp only [mem_iUnion, ← oriented_upPairs, mem_oriented_iff]

end WebPicture

namespace WallTangle

open WebPicture

namespace SubBox

variable (B : SubBox)

/-- A sub-box keeps the half-space. -/
theorem toModel_nonneg {q : ModelVec} (hq : 0 ≤ q.1 0) : 0 ≤ (B.toModel q).1 0 :=
  mul_nonneg B.lam_pos.le hq

/-- The points of a sub-box in coordinates. -/
theorem modelPoint_mem_iff {p : ModelVec} (hp : 0 ≤ p.1 0) :
    modelPoint p ∈ B.map '' standardHalfBall ↔ ∃ q ∈ box, B.toModel q = p := by
  constructor
  · rintro ⟨r, ⟨hr, hh⟩, hpr⟩
    refine ⟨(r.1.1, r.2), ⟨r.1.2, hr, abs_le.2 ⟨hh.1, hh.2⟩⟩, ?_⟩
    refine modelPoint_injOn (B.toModel_nonneg r.1.2) hp ?_
    rw [← B.map_modelPoint r.1.2, modelPoint_coe, hpr]
  · rintro ⟨q, ⟨hq0, hql, hqh⟩, rfl⟩
    refine ⟨modelPoint q, ⟨fun l => ?_, abs_le.1 hqh⟩, B.map_modelPoint hq0⟩
    rw [show (modelPoint q).1.1 = q.1 from congrArg Prod.fst (coe_modelPoint hq0)]
    exact hql l

/-- A wall strand up to the time three with coordinates within three of zero stays in the box. -/
theorem wallStrandPoint_mem_box {a b h t : ℝ} (ha : |a| ≤ 3) (hb : |b| ≤ 3) (hh : |h| ≤ 3)
    (ht : t ∈ Icc (0 : ℝ) 3) : wallStrandPoint a b h t ∈ box := by
  refine ⟨ht.1, fun l => ?_, ?_⟩
  · fin_cases l
    · show |t| ≤ 3
      rw [abs_of_nonneg ht.1]
      exact ht.2
    · show |a + (b - a) * smoothTransition (t - 1)| ≤ 3
      rw [abs_le] at *
      constructor <;>
        nlinarith [smoothTransition.nonneg (t - 1), smoothTransition.le_one (t - 1)]
  · show |h * smoothTransition (5 / 2 - t)| ≤ 3
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (smoothTransition.le_one _)).trans hh

/-- The image in a sub-box of a strand ending on the wall. -/
theorem image_oriented_wallStrand {a c h : ℝ} (ha : |a| ≤ 3) (hc : |c| ≤ 3) (hh : |h| ≤ 3)
    (b : Bool) :
    tangentPairMap B.map '' (oriented b (wallStrand a c h) ∩ pairsOver standardHalfBall) =
      ⋃ t ∈ Icc (0 : ℝ) 3, upPairs (B.toModel (wallStrandPoint a c h t))
        ((bif b then (1 : ℝ) else -1) • B.linear (deriv (wallStrandPoint a c h) t)) := by
  have hl : ∀ (r : ℝ) (w : ModelVec), B.linear (r • w) = r • B.linear w := by
    intro r w
    refine Prod.ext ?_ (by simp [SubBox.linear, mul_left_comm])
    ext i
    fin_cases i <;> simp [SubBox.linear, mul_left_comm]
  ext x
  simp only [oriented_wallStrand, mem_image, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
    obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
    have h3 : t ≤ 3 := by
      change y.1 ∈ standardHalfBall at hyK
      rw [fst_of_mem_upPairs hy] at hyK
      have h0 := hyK.1 0
      rw [show (modelPoint (wallStrandPoint a c h t)).1.1 = (wallStrandPoint a c h t).1 from
        congrArg Prod.fst (coe_modelPoint (x := wallStrandPoint a c h t) ht)] at h0
      exact le_of_abs_le h0
    refine ⟨t, ⟨ht, h3⟩, ?_⟩
    rw [← hl, ← B.image_upPairs (p := wallStrandPoint a c h t) ht]
    exact mem_image_of_mem _ hy
  · rintro ⟨t, ht, hx⟩
    rw [← hl, ← B.image_upPairs (p := wallStrandPoint a c h t) ht.1] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ⟨mem_iUnion₂.2 ⟨t, ht.1, hy⟩, ?_⟩, rfl⟩
    show y.1 ∈ standardHalfBall
    rw [fst_of_mem_upPairs hy]
    obtain ⟨h0, hl', hh'⟩ := wallStrandPoint_mem_box ha hc hh ht
    refine ⟨fun l => ?_, abs_le.1 hh'⟩
    rw [show (modelPoint (wallStrandPoint a c h t)).1.1 = (wallStrandPoint a c h t).1 from
      congrArg Prod.fst (coe_modelPoint h0)]
    exact hl' l

end SubBox

end WallTangle

end Skein
