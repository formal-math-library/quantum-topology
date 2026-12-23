/-
Tests for outward pointing vectors and spin boundaries.
-/
import Canon.Manifold.SpinBoundary
import Canon.Manifold.Models.BoundaryFrame
import Canon.Manifold.Models.CircleDiscSpin
import Canon.Lemmas.Manifold.FrameBundlePoint
import Canon.Lemmas.Manifold.ImmersionSpin
import Canon.Lemmas.Manifold.SpinHalfPlane
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.Manifold.FrameVectorHomotopy
import Canon.Lemmas.Manifold.SpinReverse
import Canon.Lemmas.Manifold.CircleSpinCount

/-!
# Tests for spin boundaries

Outward pointing vectors:

* they sit at boundary points only, so there are none on a manifold without boundary;
* at each point they form a convex cone that contains neither zero nor the opposite of any of its
  vectors;
* on the closed half-space `{x | 0 ≤ x 0}` a vector points outward exactly at the points of the
  hyperplane `x 0 = 0` and when its first coordinate is negative; at the origin of the half-plane
  `(-1, 0)` and `(-1, 5)` point outward, `(1, 0)` and `(0, 1)` do not.

Spin boundaries:

* a spin boundary has one dimension less, is the whole boundary with each point once, and its
  spin structure is the pull-back, so it is determined by the spin structure of the manifold it
  bounds; it is compact when that manifold is; in positive dimension the condition on the points
  that carry a frame holds of itself;
* a spin boundary stays one when the base frame is moved along a path of frames, the two spin
  structures being moved with it;
* the map of frame bundles is a harmless choice: a spin boundary by one such map is a spin
  boundary by every other map that puts an outward vector in front of the frames, the spin
  structure of the bounding manifold being moved along a path between the two base frames;
* a spin boundary stays one when both orientations are reversed, the spin structures being
  carried over by negating one vector of the frames;
* nothing is the spin boundary of a manifold without boundary;
* twisting the spin structure of the manifold by a class modulo `2` twists the spin structure of
  the boundary by the restricted class;
* the closed half-plane has a spin structure, the parity of the winding number of the first
  vector of a frame, and for each of its spin structures the line, embedded by `x ↦ (0, -x)`, is
  its spin boundary;
* the line embedded by `x ↦ (0, s x)` with `s > 0` is not a spin boundary of the half-plane for
  the standard orientations: the rule is outward normal first; nor is the line collapsed to a
  point of the edge;
* the unit sphere `Sⁿ`, `n ≥ 1`, with its standard orientation, is the spin boundary of the
  closed unit ball of `ℝⁿ⁺¹` for the spin structure induced by any spin structure of the ball,
  and the circle is a spin boundary of the closed unit disc;
* a spin structure of the circle that is a spin boundary of the disc takes the value `-1` on the
  loop of unit tangent vectors, so the trivial homomorphism, which is a spin structure of the
  circle, is not a spin boundary of the disc: of the two spin structures of the circle exactly
  one bounds the disc.
-/

namespace Manifold

open scoped Manifold ContDiff
open Module Set

section Outward

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]

/-- Property. Outward vectors sit at boundary points only: at an interior point of the manifold
no tangent vector points outward. -/
theorem not_isOutwardPointing_of_isInteriorPoint {p : W} (hp : J.IsInteriorPoint p)
    (v : TangentSpace J p) : ¬ IsOutwardPointing J p v := fun h =>
  (J.isBoundaryPoint_iff_not_isInteriorPoint p).1 h.1 hp

/-- Non-example. On a manifold without boundary no tangent vector points outward. -/
theorem not_isOutwardPointing_of_boundaryless [BoundarylessManifold J W] (p : W)
    (v : TangentSpace J p) : ¬ IsOutwardPointing J p v :=
  not_isOutwardPointing_of_isInteriorPoint (BoundarylessManifold.isInteriorPoint' p) v

/-- Non-example. The zero vector never points outward. -/
theorem not_isOutwardPointing_zero (p : W) : ¬ IsOutwardPointing J p (0 : TangentSpace J p) := by
  rintro ⟨hb, ε, hε, h⟩
  have h1 := h (ε / 2) (by positivity) (by linarith)
  have h2 : extChartAt J p p - (ε / 2) • @id E' (0 : TangentSpace J p) = extChartAt J p p := by
    change extChartAt J p p - (ε / 2) • (0 : E') = _
    rw [smul_zero, sub_zero]
  rw [h2] at h1
  exact (ModelWithCorners.isBoundaryPoint_iff.1 hb).2 h1

/-- Property. A positive multiple of an outward vector points outward. -/
theorem IsOutwardPointing.smul {p : W} {v : TangentSpace J p} (h : IsOutwardPointing J p v)
    {c : ℝ} (hc : 0 < c) : IsOutwardPointing J p (c • v) := by
  obtain ⟨hb, ε, hε, h⟩ := h
  refine ⟨hb, ε / c, by positivity, fun t ht htε => ?_⟩
  have h1 := h (t * c) (by positivity) (by rwa [lt_div_iff₀ hc] at htε)
  have h2 : extChartAt J p p - t • @id E' (c • v) = extChartAt J p p - (t * c) • @id E' v := by
    change extChartAt J p p - t • (c • @id E' v) = extChartAt J p p - (t * c) • @id E' v
    rw [smul_smul]
  rw [h2]
  exact h1

/-- Property. The sum of two outward vectors points outward: the outward vectors at a point form
a convex cone. -/
theorem IsOutwardPointing.add {p : W} {v w : TangentSpace J p} (hv : IsOutwardPointing J p v)
    (hw : IsOutwardPointing J p w) : IsOutwardPointing J p (v + w) := by
  obtain ⟨hb, ε, hε, h⟩ := hv
  obtain ⟨-, ε', hε', h'⟩ := hw
  refine ⟨hb, min ε ε' / 2, by positivity, fun t ht htε => ?_⟩
  have hc : Convex ℝ (interior (range J)) := J.convex_range.interior
  have ht1 : 2 * t < ε := by
    have := min_le_left ε ε'
    linarith
  have ht2 : 2 * t < ε' := by
    have := min_le_right ε ε'
    linarith
  have h1 := h (2 * t) (by positivity) ht1
  have h2 := h' (2 * t) (by positivity) ht2
  have h3 := hc h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h4 : extChartAt J p p - t • @id E' (v + w) =
      (1 / 2 : ℝ) • (extChartAt J p p - (2 * t) • @id E' v) +
        (1 / 2 : ℝ) • (extChartAt J p p - (2 * t) • @id E' w) := by
    change extChartAt J p p - t • (@id E' v + @id E' w) =
      (1 / 2 : ℝ) • (extChartAt J p p - (2 * t) • @id E' v) +
        (1 / 2 : ℝ) • (extChartAt J p p - (2 * t) • @id E' w)
    module
  rw [h4]
  exact h3

/-- Non-example. The opposite of an outward vector does not point outward. -/
theorem IsOutwardPointing.not_neg {p : W} {v : TangentSpace J p} (hv : IsOutwardPointing J p v) :
    ¬ IsOutwardPointing J p (-v) := fun hn => by
  have h := hv.add hn
  rw [add_neg_cancel] at h
  exact not_isOutwardPointing_zero p h

/-- Value. On the closed half-space `{x | 0 ≤ x 0}` a tangent vector `v` at `x` points outward
exactly when `x` lies on the boundary hyperplane `x 0 = 0` and the first coordinate of `v` is
negative. -/
theorem isOutwardPointing_halfSpace_iff {n : ℕ} [NeZero n] (x : EuclideanHalfSpace n)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsOutwardPointing (𝓡∂ n) x v ↔ x.1 0 = 0 ∧ v 0 < 0 := by
  unfold IsOutwardPointing
  rw [EuclideanHalfSpace.isBoundaryPoint_iff]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, (EuclideanHalfSpace.exists_forall_sub_smul_mem_interior_iff x v h0).1 h⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, (EuclideanHalfSpace.exists_forall_sub_smul_mem_interior_iff x v h0).2 h⟩

/-- Example. At the origin of the closed half-plane the vector `(-1, 0)` points outward, and so
does `(-1, 5)`. -/
theorem isOutwardPointing_halfPlane_origin :
    IsOutwardPointing (𝓡∂ 2) (0 : EuclideanHalfSpace 2) (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) ∧
      IsOutwardPointing (𝓡∂ 2) (0 : EuclideanHalfSpace 2)
        (!₂[-1, 5] : EuclideanSpace ℝ (Fin 2)) := by
  constructor <;>
  · rw [isOutwardPointing_halfSpace_iff]
    exact ⟨rfl, by simp⟩

/-- Non-example. At the origin of the closed half-plane neither the inward vector `(1, 0)` nor
the vector `(0, 1)` along the edge points outward. -/
theorem not_isOutwardPointing_halfPlane_origin :
    ¬ IsOutwardPointing (𝓡∂ 2) (0 : EuclideanHalfSpace 2)
        (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∧
      ¬ IsOutwardPointing (𝓡∂ 2) (0 : EuclideanHalfSpace 2)
        (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  constructor <;>
  · rw [isOutwardPointing_halfSpace_iff]
    simp

end Outward

namespace SpinStructureB

open OrientedFrameBundle

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  [ConnectedSpace M] [ConnectedSpace W]
  {oM : Orientation I M} {oW : Orientation J W} {p₀ : OrientedFrameBundle oM}
  {σ σ' : SpinStructureB oM p₀} {j : M → W}
  {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} {τ : SpinStructureB oW (F p₀)}

/-- Property. A spin boundary has one dimension less than the manifold it bounds. -/
theorem IsBoundaryOf.finrank_add_one (h : σ.IsBoundaryOf j F τ) :
    finrank ℝ E + 1 = finrank ℝ E' := by
  obtain ⟨-, -, -, ⟨h1, -⟩, -⟩ := h
  exact h1

/-- Property. Every point of a spin boundary is sent to a boundary point. -/
theorem IsBoundaryOf.isBoundaryPoint (h : σ.IsBoundaryOf j F τ) (x : M) :
    J.IsBoundaryPoint (j x) := by
  obtain ⟨-, -, h1, -, -⟩ := h
  have h2 : j x ∈ J.boundary W := h1 ▸ mem_range_self x
  exact h2

/-- Property. A spin boundary is the whole boundary, each point once: every boundary point of
the manifold is the image of exactly one point.  So neither a proper part of the boundary nor a
map onto the boundary that identifies two points is a spin boundary. -/
theorem IsBoundaryOf.existsUnique_eq (h : σ.IsBoundaryOf j F τ) {w : W}
    (hw : J.IsBoundaryPoint w) : ∃! x : M, j x = w := by
  obtain ⟨-, h1, h2, -, -⟩ := h
  have hw' : w ∈ Set.range j := h2 ▸ hw
  obtain ⟨x, rfl⟩ := hw'
  exact ⟨x, rfl, fun y hy => h1.injective hy⟩

/-- Property. A spin boundary has the topology of the boundary: when the manifold it bounds is
compact, it is compact.  So a half-open interval wrapped once around the boundary of a disc is not
a spin boundary of the disc. -/
theorem IsBoundaryOf.compactSpace [CompactSpace W] (h : σ.IsBoundaryOf j F τ) :
    CompactSpace M := by
  obtain ⟨-, h1, h2, -, -⟩ := h
  have h3 : IsClosed (Set.range j) := h2 ▸ J.isClosed_boundary one_ne_zero
  exact (Topology.IsClosedEmbedding.mk h1 h3).compactSpace
/-- Property. A spin boundary is homeomorphic to the boundary of the manifold it bounds.  So a
half-open interval wound once around the circle is not a spin boundary of the disc: the map is
injective, an immersion and onto the boundary, but no embedding. -/
theorem nonempty_homeomorph_of_isBoundaryOf (h : σ.IsBoundaryOf j F τ) :
    Nonempty (M ≃ₜ J.boundary W) := by
  obtain ⟨-, h1, h2, -, -⟩ := h
  exact ⟨h1.toHomeomorph.trans (Homeomorph.setCongr h2)⟩

/-- Property. The map of frame bundles of a spin boundary covers the map of manifolds. -/
theorem IsBoundaryOf.proj_apply (h : σ.IsBoundaryOf j F τ) (p : OrientedFrameBundle oM) :
    OrientedFrameBundle.proj (F p) = j (OrientedFrameBundle.proj p) := by
  obtain ⟨-, -, -, ⟨h1, h2, -⟩, -⟩ := h
  exact (h2 p).1

/-- Property. In a spin boundary, a point of `M` over which some positively oriented frame of
`W` begins with an outward vector carries a positively oriented frame.  In dimension zero this
makes a point positive when its outward vectors are positive, so that with the frame condition
the orientation of a spin boundary is the boundary orientation in every dimension. -/
theorem IsBoundaryOf.exists_frame_of_isOutwardPointing (h : σ.IsBoundaryOf j F τ) (x : M)
    (q : OrientedFrameBundle oW) (hq : q.1.1 = j x)
    (hout : IsOutwardPointing J q.1.1
      (OrientedFrameBundle.vec q (Fin.cast h.finrank_add_one 0))) :
    ∃ p : OrientedFrameBundle oM, p.1.1 = x := by
  obtain ⟨h1, -, h2⟩ := h.2.2.2.1
  exact h2 x q hq hout

/-- Property. In positive dimension the third condition holds of itself, since every point of
`M` carries a positively oriented frame: a continuously differentiable embedding `j` onto the
boundary and a map `F` of frame bundles that puts an outward vector in front of the images of
the frames of `M` make `M`, with the pull-back of `τ` along `F`, a spin boundary. -/
theorem isBoundaryOf_of_finrank_pos (hE : 0 < finrank ℝ E) (hj : ContMDiff I J 1 j)
    (hemb : Topology.IsEmbedding j) (hrange : Set.range j = J.boundary W)
    (hd : finrank ℝ E + 1 = finrank ℝ E')
    (hF : ∀ p : OrientedFrameBundle oM, (F p).1.1 = j p.1.1 ∧
      IsOutwardPointing J (F p).1.1 (OrientedFrameBundle.vec (F p) (Fin.cast hd 0)) ∧
      ∀ i : Fin (finrank ℝ E), (F p).1.2 (Fin.cast hd i.succ) =
        ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩)
    (hσ : σ.1 = τ.1.comp (FundamentalGroup.map F p₀)) : σ.IsBoundaryOf j F τ :=
  ⟨hj, hemb, hrange, ⟨hd, hF, fun x _ _ _ => OrientedFrameBundle.exists_proj_eq oM hE x⟩,
    fun g => by rw [hσ]; rfl⟩

/-- Non-example. Nothing is the spin boundary of a manifold without boundary. -/
theorem not_isBoundaryOf_of_boundaryless [BoundarylessManifold J W] :
    ¬ σ.IsBoundaryOf j F τ := fun h =>
  (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (BoundarylessManifold.isInteriorPoint' _)
    (h.isBoundaryPoint p₀.1.1)

/-- Property. The spin structure of a spin boundary is the pull-back of the spin structure of
the manifold it bounds along the map of frame bundles. -/
theorem IsBoundaryOf.eq_comp (h : σ.IsBoundaryOf j F τ) :
    σ.1 = τ.1.comp (FundamentalGroup.map F p₀) := by
  obtain ⟨-, -, -, -, h1⟩ := h
  exact MonoidHom.ext h1

/-- Property. Two spin structures that are spin boundaries of the same spin manifold, by the same
maps, are equal. -/
theorem IsBoundaryOf.unique (h : σ.IsBoundaryOf j F τ) (h' : σ'.IsBoundaryOf j F τ) : σ = σ' :=
  Subtype.ext (h.eq_comp.trans h'.eq_comp.symm)

/-- Property. Twisting the spin structure of the manifold by a class `α` in its first cohomology
modulo `2` twists the spin structure of the boundary by the restriction of `α`: the boundary
structure is multiplied by `α` composed with the maps induced by the map of frame bundles and by
the projection to the manifold. -/
theorem IsBoundaryOf.twist (h : σ.IsBoundaryOf j F τ)
    (α : FundamentalGroup W (OrientedFrameBundle.proj (F p₀)) →* ℤˣ) :
    ∃ σ₁ : SpinStructureB oM p₀,
      σ₁.1 = σ.1 * α.comp ((FundamentalGroup.map OrientedFrameBundle.proj (F p₀)).comp
        (FundamentalGroup.map F p₀)) ∧
      σ₁.IsBoundaryOf j F (SpinStructureB.twist α τ) := by
  have hspin : IsSpinClass (σ.1 * α.comp ((FundamentalGroup.map OrientedFrameBundle.proj
      (F p₀)).comp (FundamentalGroup.map F p₀))) := by
    intro p i k hik g hg
    have h1 : FundamentalGroup.map OrientedFrameBundle.proj (F p₀)
        (FundamentalGroup.map F p₀ g) = 1 := by
      refine ((hg.map F).map OrientedFrameBundle.proj).eq_one_iff_nullhomotopic.2
        ⟨j p.1.1, ?_⟩
      have h2 : OrientedFrameBundle.proj.comp
          (F.comp (OrientedFrameBundle.rotationLoop p i k hik)) =
          ContinuousMap.const Circle (j p.1.1) := by
        ext z
        exact h.proj_apply _
      rw [h2]
    rw [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, mul_one]
    exact σ.2 p i k hik g hg
  refine ⟨⟨_, hspin⟩, rfl, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun g => ?_⟩
  change σ.1 g * α _ = τ.1 _ * α _
  rw [h5 g]
  rfl

/-- Choice of the base frame. A spin boundary stays a spin boundary when the base frame is moved
along a path of frames: both spin structures are moved, that of the bounding manifold along the
image of the path. -/
theorem IsBoundaryOf.of_path (h : σ.IsBoundaryOf j F τ) {p₁ : OrientedFrameBundle oM}
    (γ : Path p₀ p₁) :
    (σ.transport γ).IsBoundaryOf j F (τ.transport (γ.map F.continuous)) :=
  h.transport γ

/-- Choice of the map of frame bundles. The relation does not depend on the map of frame
bundles: if `(M, σ)` is the spin boundary of `(W, τ)` by `j` and `F`, then for every other map
`F'` of frame bundles that puts an outward vector in front of the images of the frames of `M`,
and for every path `γ` of frames of `W` from `F p₀` to `F' p₀`, it is the spin boundary by `j`
and `F'` as well, the spin structure `τ` being moved to the base frame `F' p₀` along `γ`. -/
theorem IsBoundaryOf.of_frameMap (h : σ.IsBoundaryOf j F τ)
    (F' : C(OrientedFrameBundle oM, OrientedFrameBundle oW))
    (hF' : ∀ p : OrientedFrameBundle oM,
      (F' p).1.1 = j p.1.1 ∧
        IsOutwardPointing J (F' p).1.1
          (OrientedFrameBundle.vec (F' p) (Fin.cast h.finrank_add_one 0)) ∧
        ∀ i : Fin (finrank ℝ E), (F' p).1.2 (Fin.cast h.finrank_add_one i.succ) =
          ⟨j p.1.1, mfderiv I J j p.1.1 (OrientedFrameBundle.vec p i)⟩)
    (γ : Path (F p₀) (F' p₀)) : σ.IsBoundaryOf j F' (τ.transport γ) := by
  have hd := h.finrank_add_one
  obtain ⟨hd', hF, -⟩ := h.2.2.2.1
  have hhom : F.Homotopic F' := by
    refine OrientedFrameBundle.homotopic_of_eq_off F F' (Fin.cast hd 0)
      (fun p => (hF p).1.trans (hF' p).1.symm) fun p i hi => ?_
    obtain ⟨i', rfl⟩ : ∃ i' : Fin (finrank ℝ E), i = Fin.cast hd i'.succ := by
      have h0 : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
      refine ⟨⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, Fin.ext ?_⟩
      change (i : ℕ) = (i : ℕ) - 1 + 1
      omega
    rw [(hF p).2.2 i', (hF' p).2.2 i']
  obtain ⟨K⟩ := hhom
  rw [transport_eq γ (K.evalAt p₀)]
  exact h.of_homotopy K hd hF'

/-- Property. A spin boundary stays a spin boundary when both orientations are reversed: if `M`
with the orientation `-oM` and the spin structure `σ` is the spin boundary of `W` with the
orientation `oW`, then `M` with the orientation `oM` and the corresponding spin structure, got
by negating the `k`-th vector of the frames, is the spin boundary, by the same map `j`, of `W`
with the orientation `-oW` and some spin structure. -/
theorem IsBoundaryOf.opposite (k : Fin (finrank ℝ E))
    {σ : SpinStructureB (-oM) (OrientedFrameBundle.negVec k p₀)}
    {F : C(OrientedFrameBundle (-oM), OrientedFrameBundle oW)}
    {τ : SpinStructureB oW (F (OrientedFrameBundle.negVec k p₀))} (h : σ.IsBoundaryOf j F τ) :
    ∃ (F' : C(OrientedFrameBundle oM, OrientedFrameBundle (-oW)))
      (τ' : SpinStructureB (-oW) (F' p₀)), (reverse k σ).IsBoundaryOf j F' τ' :=
  h.exists_reverse k

end General

section HalfPlane

/-- The edge maps of the closed half-plane `{y | 0 ≤ y 0}` used below: `x ↦ (0, s x)`. -/
theorem coe_edge_eq (s : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (HalfPlane.edge s x).1 = !₂[0, s * x 0] := by
  ext i
  fin_cases i
  · exact HalfPlane.edgeLinear_apply_zero s x
  · exact HalfPlane.edgeLinear_apply_one s x

/-- The orientation of the closed half-plane used below is, at every point, the standard
orientation of the plane. -/
theorem halfPlane_orientation_toFun (y : EuclideanHalfSpace 2) :
    HalfPlane.orientation.toFun y = (Orientation.euclidean 2).toFun 0 := rfl

/-- The map of frame bundles used below sends the frame `(v)` of the line at `x` to the frame
`((-1, 0), (0, -v))` of the half-plane at `(0, -x)`. -/
theorem edgeFrame_apply (p : OrientedFrameBundle (Orientation.euclidean 1))
    (i₀ i₁ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (h₀ : i₀.val = 0) (h₁ : i₁.val = 1)
    (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    (HalfPlane.edgeFrame p).1.1 = HalfPlane.edge (-1) p.1.1 ∧
      modelVec (HalfPlane.edgeFrame p) i₀ = !₂[-1, 0] ∧
      modelVec (HalfPlane.edgeFrame p) i₁ = !₂[0, -(modelVec p k 0)] := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [HalfPlane.modelVec_edgeFrame_zero p h₀]
    ext i
    fin_cases i <;> simp
  · have h := congrArg (fun v : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2) =>
      (tangentBundleModelSpaceHomeomorph (𝓡∂ 2) v).2) (HalfPlane.edgeFrame_one p h₁ k)
    have h2 : modelVec (HalfPlane.edgeFrame p) i₁ =
        HalfPlane.edgeLinear (-1) (modelVec p k) := h.trans (HalfPlane.mfderiv_edge (-1) _ _)
    rw [h2]
    ext i
    fin_cases i
    · simpa using HalfPlane.edgeLinear_apply_zero (-1) (modelVec p k)
    · simpa using HalfPlane.edgeLinear_apply_one (-1) (modelVec p k)

/-- Example. A model space of dimension two, for instance the plane or the closed half-plane,
has a spin structure for every orientation and base frame: a loop of frames goes to `-1` to the
power of the winding number of the direction of its first vectors. -/
theorem exists_spinStructure_plane {H : Type*} [TopologicalSpace H] [ConnectedSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H} (o : Orientation I H)
    (p₀ : OrientedFrameBundle o) :
    ∃ σ : SpinStructureB o p₀, ∀ g, σ.1 g = (-1 : ℤˣ) ^
      Multiplicative.toAdd (Circle.fundamentalGroupEquiv (firstDirection o p₀)
        (FundamentalGroup.map (firstDirection o) p₀ g)) :=
  ⟨planeSpin o p₀, fun _ => rfl⟩

/-- Example. For every spin structure `τ` of the closed half-plane, the line with the spin
structure pulled back from `τ` is the spin boundary of the half-plane, by the embedding
`x ↦ (0, -x)` and the map of frame bundles that puts the outward vector `(-1, 0)` first. -/
theorem isBoundaryOf_line_halfPlane (p₀ : OrientedFrameBundle (Orientation.euclidean 1))
    (τ : SpinStructureB HalfPlane.orientation (HalfPlane.edgeFrame p₀)) :
    (HalfPlane.lineSpin p₀ τ).IsBoundaryOf (HalfPlane.edge (-1)) HalfPlane.edgeFrame τ := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [HalfPlane.finrank_line, finrank_plane]
  refine ⟨(HalfPlane.contMDiff_edge (-1)).of_le (by simp),
    HalfPlane.isEmbedding_edge (by norm_num), HalfPlane.range_edge_eq_boundary (by norm_num),
    ⟨h, fun p => ⟨rfl, ?_, fun i => ?_⟩, fun x _ _ _ =>
      OrientedFrameBundle.exists_proj_eq _ (by rw [HalfPlane.finrank_line]; norm_num) x⟩,
    fun g => rfl⟩
  · refine (isOutwardPointing_halfSpace_iff _
      (modelVec (HalfPlane.edgeFrame p) (Fin.cast h 0))).2
      ⟨HalfPlane.edgeLinear_apply_zero _ _, ?_⟩
    rw [HalfPlane.modelVec_edgeFrame_zero p (by simp)]
    simp
  · refine HalfPlane.edgeFrame_one p ?_ i
    have := lt_of_lt_of_eq i.isLt HalfPlane.finrank_line
    simp
    omega

/-- Example. The line is a spin boundary of the closed half-plane: there are a base frame of the
line, a spin structure of the half-plane and a spin structure of the line that is its spin
boundary by the embedding `x ↦ (0, -x)`. -/
theorem exists_isBoundaryOf_line_halfPlane :
    ∃ (p₀ : OrientedFrameBundle (Orientation.euclidean 1))
      (τ : SpinStructureB HalfPlane.orientation (HalfPlane.edgeFrame p₀))
      (σ : SpinStructureB (Orientation.euclidean 1) p₀),
      σ.IsBoundaryOf (HalfPlane.edge (-1)) HalfPlane.edgeFrame τ := by
  obtain ⟨p₀⟩ := nonempty_orientedFrameBundle_euclidean 1
  exact ⟨p₀, planeSpin _ _, _, isBoundaryOf_line_halfPlane p₀ _⟩

/-- Non-example. With the standard orientations of the line and of the half-plane, the embedding
`x ↦ (0, s x)` of the line onto the edge with `s > 0` never makes the line a spin boundary of the
half-plane, whatever the map of frame bundles and the spin structures: an outward vector followed
by the image `(0, s v)` of a positive vector `v` is a negatively oriented frame of the plane.
The boundary orientation follows the rule outward normal first. -/
theorem not_isBoundaryOf_line_halfPlane_of_pos {s : ℝ} (hs : 0 < s)
    {p₀ : OrientedFrameBundle (Orientation.euclidean 1)}
    (σ : SpinStructureB (Orientation.euclidean 1) p₀)
    (F : C(OrientedFrameBundle (Orientation.euclidean 1),
      OrientedFrameBundle HalfPlane.orientation))
    (τ : SpinStructureB HalfPlane.orientation (F p₀)) :
    ¬ σ.IsBoundaryOf (HalfPlane.edge s) F τ := by
  rintro ⟨-, -, -, ⟨h, hF, -⟩, -⟩
  obtain ⟨-, hout, hvec⟩ := hF p₀
  obtain ⟨b, hb, hbv⟩ := exists_basis_modelVec (F p₀)
  have hdet := (orientation_eq_euclidean_iff b 0).1 hb
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply] at hdet
  have h0 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0 = Fin.cast h 0 :=
    Fin.ext rfl
  have h1 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1 =
      Fin.cast h (Fin.cast HalfPlane.finrank_line.symm 0 : Fin _).succ := Fin.ext rfl
  rw [h0, h1, ← hbv, ← hbv] at hdet
  have hν := ((isOutwardPointing_halfSpace_iff _ (modelVec (F p₀) (Fin.cast h 0))).1 hout).2
  have hw : modelVec (F p₀) (Fin.cast h (Fin.cast HalfPlane.finrank_line.symm 0 : Fin _).succ) =
      HalfPlane.edgeLinear s (modelVec p₀ (Fin.cast HalfPlane.finrank_line.symm 0)) := by
    have h2 := congrArg (fun v : TangentBundle (𝓡∂ 2) (EuclideanHalfSpace 2) =>
      (tangentBundleModelSpaceHomeomorph (𝓡∂ 2) v).2)
      (hvec (Fin.cast HalfPlane.finrank_line.symm 0))
    exact h2.trans (HalfPlane.mfderiv_edge s _ _)
  rw [hw, HalfPlane.edgeLinear_apply_zero, HalfPlane.edgeLinear_apply_one] at hdet
  have hc := HalfPlane.modelVec_line_pos p₀
  nlinarith [mul_pos hs hc]

/-- Non-example. The line collapsed to the origin of the edge, by `x ↦ (0, 0)`, is not a spin
boundary of the half-plane, whatever the map of frame bundles and the spin structures: the map
is not injective, and its image is not the whole edge. -/
theorem not_isBoundaryOf_line_halfPlane_zero
    {p₀ : OrientedFrameBundle (Orientation.euclidean 1)}
    (σ : SpinStructureB (Orientation.euclidean 1) p₀)
    (F : C(OrientedFrameBundle (Orientation.euclidean 1),
      OrientedFrameBundle HalfPlane.orientation))
    (τ : SpinStructureB HalfPlane.orientation (F p₀)) :
    ¬ σ.IsBoundaryOf (HalfPlane.edge 0) F τ := by
  rintro ⟨-, hj, -, -, -⟩
  have h1 : HalfPlane.edge 0 0 = HalfPlane.edge 0 (EuclideanSpace.single 0 1) :=
    Subtype.ext (by rw [coe_edge_eq, coe_edge_eq, zero_mul, zero_mul])
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (hj.injective h1)
  simp at h2

end HalfPlane

section Ball

attribute [local instance] connectedSpace_sphere

/-- Example. For `n ≥ 1` and every spin structure `τ` of the closed unit ball of `ℝⁿ⁺¹`, the
unit sphere `Sⁿ`, which is connected, with its standard orientation and the spin structure
induced by `τ` is the spin boundary of the ball, by the inclusion and the map of frame bundles
that sends a frame `(e_1, …, e_n)` at `x` to the frame `(x, e_1, …, e_n)`: the position vector
is an outward normal. -/
theorem isBoundaryOf_sphere_closedBall (n : ℕ) [NeZero n]
    {p₀ : OrientedFrameBundle (sphereOrientation n)}
    (τ : SpinStructureB (ClosedBall.orientation (n + 1)) (ClosedBall.boundaryFrame n p₀)) :
    (ClosedBall.boundarySpin τ).IsBoundaryOf (ClosedBall.sphereInclusion n)
      (ClosedBall.boundaryFrame n) τ :=
  ClosedBall.isBoundaryOf_boundarySpin τ

/-- Example. The circle is a spin boundary of the closed unit disc: at every base frame of the
circle there are a spin structure of the disc, the parity of the winding number of the first
vector of a frame read in the plane, and a spin structure of the circle that is its spin
boundary by the inclusion. -/
theorem exists_isBoundaryOf_circle_disc (p₀ : OrientedFrameBundle (sphereOrientation 1)) :
    ∃ (τ : SpinStructureB (ClosedBall.orientation 2) (ClosedBall.boundaryFrame 1 p₀))
      (σ : SpinStructureB (sphereOrientation 1) p₀),
      σ.IsBoundaryOf (ClosedBall.sphereInclusion 1) (ClosedBall.boundaryFrame 1) τ :=
  ⟨immersionSpin (ClosedBall.orientation 2) ClosedBall.val
    (ClosedBall.contMDiff_val.of_le (by simp))
    (fun x => (ClosedBall.bijective_mvfderiv_val x).1) _, _,
    ClosedBall.isBoundaryOf_boundarySpin _⟩

end Ball

section Circle

attribute [local instance] connectedSpace_sphere

/-- Value. A spin structure of the circle that is a spin boundary of the closed unit disc, by
the inclusion and any map of frame bundles, takes the value `-1` on the class of the loop of
positive unit tangent vectors of the circle: along the circle the frame of the disc made of the
outward normal and the tangent vector turns once around. -/
theorem IsBoundaryOf.apply_circleClass_circleTangentLoop
    {σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)}
    {F : C(OrientedFrameBundle (sphereOrientation 1),
      OrientedFrameBundle (ClosedBall.orientation 2))}
    {τ : SpinStructureB (ClosedBall.orientation 2) (F (circleTangentLoop 1))}
    (h : σ.IsBoundaryOf (ClosedBall.sphereInclusion 1) F τ) :
    σ.1 (FundamentalGroup.circleClass circleTangentLoop) = -1 :=
  h.apply_circleTangentLoop (FundamentalGroup.representsLoop_circleClass circleTangentLoop)

/-- Non-example. A spin structure of the circle that is trivial on the class of the tangent loop
is not a spin boundary of the closed unit disc, whatever the map of frame bundles and the spin
structure of the disc. -/
theorem not_isBoundaryOf_circle_disc_of_apply_eq_one
    {σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1)}
    (hσ : σ.1 (FundamentalGroup.circleClass circleTangentLoop) = 1)
    (F : C(OrientedFrameBundle (sphereOrientation 1),
      OrientedFrameBundle (ClosedBall.orientation 2)))
    (τ : SpinStructureB (ClosedBall.orientation 2) (F (circleTangentLoop 1))) :
    ¬ σ.IsBoundaryOf (ClosedBall.sphereInclusion 1) F τ := fun h => by
  have h1 := h.apply_circleClass_circleTangentLoop
  rw [hσ] at h1
  exact absurd h1 (by decide)

/-- Non-example. The trivial homomorphism is a spin structure of the circle, there being no
rotation loop in dimension one, and it is not a spin boundary of the closed unit disc, whatever
the map of frame bundles and the spin structure of the disc.  So of the spin structures of the
circle one bounds the disc, by `exists_isBoundaryOf_circle_disc`, and another does not. -/
theorem exists_spinStructure_circle_not_isBoundaryOf :
    ∃ σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1), σ.1 = 1 ∧
      ∀ (F : C(OrientedFrameBundle (sphereOrientation 1),
          OrientedFrameBundle (ClosedBall.orientation 2)))
        (τ : SpinStructureB (ClosedBall.orientation 2) (F (circleTangentLoop 1))),
        ¬ σ.IsBoundaryOf (ClosedBall.sphereInclusion 1) F τ := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  refine ⟨⟨1, fun q i j h => absurd (Fin.ext (by omega)) h⟩, rfl, fun F τ =>
    not_isBoundaryOf_circle_disc_of_apply_eq_one rfl F τ⟩

/-- Value. Exactly one spin structure of the circle is a spin boundary of the closed unit disc,
by the inclusion, some map of frame bundles and some spin structure of the disc: the circle has
two spin structures, and the one that bounds is `-1` on the loop of unit tangent vectors. -/
theorem existsUnique_isBoundaryOf_circle_disc :
    ∃! σ : SpinStructureB (sphereOrientation 1) (circleTangentLoop 1),
      ∃ (F : C(OrientedFrameBundle (sphereOrientation 1),
          OrientedFrameBundle (ClosedBall.orientation 2)))
        (τ : SpinStructureB (ClosedBall.orientation 2) (F (circleTangentLoop 1))),
        σ.IsBoundaryOf (ClosedBall.sphereInclusion 1) F τ := by
  obtain ⟨τ, σ, h⟩ := exists_isBoundaryOf_circle_disc (circleTangentLoop 1)
  refine ⟨σ, ⟨_, τ, h⟩, fun σ' ⟨F', τ', h'⟩ => ?_⟩
  exact eq_of_apply_circleClass_eq
    (h'.apply_circleClass_circleTangentLoop.trans h.apply_circleClass_circleTangentLoop.symm)

end Circle

end SpinStructureB

end Manifold
