/-
Straight collars of the boundary hyperplane of the Euclidean half-space.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# Straight collars of the boundary of the half-space

For a vector `v` parallel to the boundary hyperplane of the half-space `ℝⁿ₊ = {y | 0 ≤ y₀}` and
a speed `a > 0`, the map `(x, t) ↦ x + v + a t e₀` from `∂ℝⁿ₊ × [0, 1)` to `ℝⁿ₊` is an open
embedding onto the strip `{y | y₀ < a}`; for `v = 0` it restricts to the inclusion of the boundary
at `t = 0`. We also record that the half-space is not compact.
-/

open scoped Manifold
open Set Topology

noncomputable section

namespace Manifold.HalfSpaceCollar

variable {n : ℕ} [NeZero n]

/-- The first coordinate of a boundary point of the half-space vanishes. -/
theorem boundary_coord_zero (x : (𝓡∂ n).boundary (EuclideanHalfSpace n)) : x.1.val 0 = 0 :=
  (mem_boundary_euclideanHalfSpace_iff x.1).1 x.2

/-- The first coordinate is a continuous function on the half-space. -/
theorem continuous_coord : Continuous fun y : EuclideanHalfSpace n => y.val 0 :=
  (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)

/-- The zero vector is parallel to the boundary hyperplane. -/
theorem zero_coord : (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := rfl

/-- The straight push `(x, t) ↦ x + v + a t e₀` of the boundary of the half-space into the
half-space, for `v` parallel to the boundary and `a ≥ 0`. -/
def push (v : EuclideanSpace ℝ (Fin n)) (hv : v 0 = 0) (a : ℝ) (ha : 0 ≤ a)
    (p : (𝓡∂ n).boundary (EuclideanHalfSpace n) × Ico (0 : ℝ) 1) : EuclideanHalfSpace n :=
  ⟨p.1.1.val + v + (a * p.2) • EuclideanSpace.single 0 1, by
    have h := boundary_coord_zero p.1
    simp [h, hv, mul_nonneg ha p.2.2.1]⟩

variable (v : EuclideanSpace ℝ (Fin n)) (hv : v 0 = 0) (a : ℝ) (ha : 0 ≤ a)

/-- The push of `(x, t)` is the point `x + v + a t e₀`. -/
theorem push_val (p : (𝓡∂ n).boundary (EuclideanHalfSpace n) × Ico (0 : ℝ) 1) :
    (push v hv a ha p).val = p.1.1.val + v + (a * p.2) • EuclideanSpace.single 0 1 := rfl

/-- The first coordinate of the push of `(x, t)` is `a * t`. -/
theorem push_coord (p : (𝓡∂ n).boundary (EuclideanHalfSpace n) × Ico (0 : ℝ) 1) :
    (push v hv a ha p).val 0 = a * p.2 := by
  have h := boundary_coord_zero p.1
  simp [push, h, hv]

/-- With `v = 0`, the push starts at the boundary point itself. -/
theorem push_zero (x : (𝓡∂ n).boundary (EuclideanHalfSpace n)) :
    push 0 zero_coord a ha (x, ⟨0, left_mem_Ico.2 zero_lt_one⟩) = x := by
  ext1
  simp [push]

/-- The push is continuous. -/
theorem continuous_push : Continuous (push v hv a ha) := by
  have h : Continuous fun p : (𝓡∂ n).boundary (EuclideanHalfSpace n) × Ico (0 : ℝ) 1 =>
      a * (p.2 : ℝ) := continuous_const.mul (continuous_subtype_val.comp continuous_snd)
  exact Continuous.subtype_mk
    (((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).add
      continuous_const).add (h.smul continuous_const)) _

/-- A continuous left inverse of the push, up to the inclusions of its two factors. -/
def retract (y : EuclideanHalfSpace n) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (y.val - v - y.val 0 • EuclideanSpace.single 0 1, y.val 0 / a)

/-- The map `retract` is continuous. -/
theorem continuous_retract : Continuous (retract v a (n := n)) :=
  ((continuous_subtype_val.sub continuous_const).sub
    (continuous_coord.smul continuous_const)).prodMk (continuous_coord.div_const a)

/-- For `a > 0`, the map `retract` sends the push of `(x, t)` back to `(x, t)`. -/
theorem retract_push (ha' : 0 < a)
    (p : (𝓡∂ n).boundary (EuclideanHalfSpace n) × Ico (0 : ℝ) 1) :
    retract v a (push v hv a ha p) = (p.1.1.val, (p.2 : ℝ)) := by
  refine Prod.ext ?_ ?_
  · change (push v hv a ha p).val - v -
      (push v hv a ha p).val 0 • EuclideanSpace.single 0 1 = p.1.1.val
    rw [push_coord, push_val]
    abel
  · change (push v hv a ha p).val 0 / a = p.2
    rw [push_coord]
    exact mul_div_cancel_left₀ _ ha'.ne'

/-- For `a > 0`, the push is a topological embedding. -/
theorem isEmbedding_push (ha' : 0 < a) : IsEmbedding (push v hv a ha) := by
  refine .of_comp (continuous_push v hv a ha) (continuous_retract v a) ?_
  have e : retract v a ∘ push v hv a ha = Prod.map (fun x => x.1.val) Subtype.val :=
    funext fun p => retract_push v hv a ha ha' p
  rw [e]
  exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal

/-- The push covers exactly the strip of points of height less than `a`. -/
theorem range_push (ha' : 0 < a) : range (push v hv a ha) = {y | y.val 0 < a} := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    change (push v hv a ha p).val 0 < a
    rw [push_coord]
    calc a * (p.2 : ℝ) < a * 1 := mul_lt_mul_of_pos_left p.2.2.2 ha'
      _ = a := mul_one a
  · intro hy
    have hy0 : 0 ≤ y.val 0 := y.2
    have hx : (y.val - v - y.val 0 • EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin n)) 0 = 0 := by
      simp [hv]
    refine ⟨(⟨⟨y.val - v - y.val 0 • EuclideanSpace.single 0 1, hx.ge⟩,
      (mem_boundary_euclideanHalfSpace_iff _).2 hx⟩,
      ⟨y.val 0 / a, div_nonneg hy0 ha'.le, (div_lt_one ha').2 hy⟩), ?_⟩
    ext1
    rw [push_val]
    change y.val - v - y.val 0 • EuclideanSpace.single 0 1 + v +
      (a * (y.val 0 / a)) • EuclideanSpace.single 0 1 = y.val
    rw [mul_div_cancel₀ _ ha'.ne']
    abel

/-- For `a > 0`, the push is an open embedding. -/
theorem isOpenEmbedding_push (ha' : 0 < a) : IsOpenEmbedding (push v hv a ha) :=
  ⟨isEmbedding_push v hv a ha ha', by
    rw [range_push v hv a ha ha']
    exact isOpen_lt continuous_coord continuous_const⟩

/-- The origin lies on the boundary of the half-space. -/
theorem zero_mem_boundary :
    (0 : EuclideanHalfSpace n) ∈ (𝓡∂ n).boundary (EuclideanHalfSpace n) :=
  (mem_boundary_euclideanHalfSpace_iff _).2 rfl

/-- A point of the half-line is determined by its coordinate. -/
theorem halfLine_ext {y z : EuclideanHalfSpace 1} (h : y.val 0 = z.val 0) : y = z :=
  Subtype.ext (PiLp.ext fun i => by rwa [Subsingleton.elim i 0])

/-- The boundary of the half-line is a single point. -/
instance subsingleton_boundary_halfLine :
    Subsingleton ((𝓡∂ 1).boundary (EuclideanHalfSpace 1)) :=
  ⟨fun x y => Subtype.ext (halfLine_ext
    ((boundary_coord_zero x).trans (boundary_coord_zero y).symm))⟩

/-- The point of the half-space at height `a` above the origin. -/
def heightPoint (a : ℝ) (ha : 0 ≤ a) : EuclideanHalfSpace n :=
  ⟨a • EuclideanSpace.single 0 1, by simp [ha]⟩

/-- The first coordinate of the point at height `a` is `a`. -/
theorem heightPoint_coord (a : ℝ) (ha : 0 ≤ a) : (heightPoint (n := n) a ha).val 0 = a := by
  simp [heightPoint]

/-- The strip of points of height less than `a` is not closed in the half-space. -/
theorem not_isClosed_setOf_coord_lt {a : ℝ} (ha : 0 < a) :
    ¬ IsClosed {y : EuclideanHalfSpace n | y.val 0 < a} := by
  intro h
  have hc : IsClopen {y : EuclideanHalfSpace n | y.val 0 < a} :=
    ⟨h, isOpen_lt continuous_coord continuous_const⟩
  have hu := hc.eq_univ ⟨0, show (0 : EuclideanHalfSpace n).val 0 < a from ha⟩
  have hm : heightPoint (n := n) a ha.le ∈ {y : EuclideanHalfSpace n | y.val 0 < a} :=
    hu ▸ mem_univ _
  rw [mem_ofPred_eq, heightPoint_coord] at hm
  exact lt_irrefl a hm

/-- The half-space is not compact: its first coordinate is unbounded. -/
theorem not_compactSpace : ¬ CompactSpace (EuclideanHalfSpace n) := by
  intro h
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn
    (univ_nonempty (α := EuclideanHalfSpace n)) (continuous_coord (n := n)).continuousOn
  have h0 : 0 ≤ y.val 0 := y.2
  have h1 := hy (mem_univ (⟨y.val + EuclideanSpace.single 0 1, by simp; linarith⟩ :
    EuclideanHalfSpace n))
  simp at h1
  linarith

/-- No nonempty compact space embeds onto an open subset of the half-space. -/
theorem not_isOpenEmbedding_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] (f : X → EuclideanHalfSpace n) : ¬ IsOpenEmbedding f := by
  intro hf
  have : T2Space (EuclideanHalfSpace n) :=
    Topology.IsEmbedding.subtypeVal.t2Space
  have hc : IsClopen (range f) :=
    ⟨(isCompact_range hf.continuous).isClosed, hf.isOpen_range⟩
  have hu := hc.eq_univ (range_nonempty f)
  exact not_compactSpace (n := n) (isCompact_univ_iff.1 (hu ▸ isCompact_range hf.continuous))

end Manifold.HalfSpaceCollar
