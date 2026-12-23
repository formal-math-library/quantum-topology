/-
Tests for the trace of a surgery.
-/
import Canon.Manifold.SurgeryTrace
import Canon.Manifold.Surgery.Sanity
import Canon.Manifold.OrientedCobordism.Sanity
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Manifold.Models.ClosedBallTrace
import Canon.Lemmas.Manifold.Surgery.CapTrace
import Canon.Lemmas.Manifold.Surgery.ThreeArcs
import Mathlib.Analysis.Convex.PathConnected

/-!
# Tests for `Manifold.FramedSphere.Embedding.IsTrace`

General properties.  The boundary of the trace is the disjoint union of `M`, reversed, and of
the outgoing end, and the outgoing end is the result of the surgery.  A compact trace is an
oriented cobordism; the trace is compact exactly when `M` is.  The dimensions of the sphere and
of the disc add up to that of `M`.  Any two points of the framed sphere are joined by a path in
the trace, through the handle, and every point of the trace is joined to the incoming end, so
that the trace of a surgery on a path-connected manifold is path-connected.  The orientation of
the trace is determined, and its opposite does not make a trace.  The result of a surgery is
determined up to orientation-preserving diffeomorphism, and the map `j` places the outgoing end
in the trace: two maps that agree on the incoming end differ by a homeomorphism of the outgoing
ends, and `j` may be composed with any orientation-preserving diffeomorphism onto the outgoing
end.  If the framed sphere fills `M`, the outgoing end is empty.  A disjoint union in which two
points of the framed sphere lie in different pieces is not a trace.

Examples.  The framed `0`-sphere `(u, v) ↦ -u` fills the zero-sphere `S⁰`; the unit interval,
with its standard orientation, is the trace of the surgery along it, from `S⁰` to the empty
manifold: the arcs `[0, 1/3]` and `[2/3, 1]` are the cylinder and the arc `[1/3, 2/3]` is the
handle `D¹ × D⁰`.  The instance of the source: the trace of the surgery along the same framed
sphere in the first summand of `S⁰ ⊔ S⁰` is made of three arcs, that arc and the cylinders over
the two points of the second summand, and its outgoing end is a zero-sphere.  In positive
dimension: for a reflection `A` of the plane the framed circle `(u, v) ↦ A u` fills the circle,
and the closed unit disc with the reversed orientation is the trace of the surgery along it,
from the circle to the empty manifold, the annulus `1/2 ≤ ‖y‖ ≤ 1` being the cylinder and the
disc `‖y‖ ≤ 1/2` the handle `D² × D⁰`; in the same way the closed unit ball of `ℝ⁴` with the
reversed orientation is the trace of the surgery on the 3-sphere along the framed 3-sphere
`(u, v) ↦ A u`, a 4-handle.

Non-examples.  The unit interval with the reversed orientation is not the trace of that surgery,
nor is the cylinder over `S⁰`, two arcs from `S⁰` to `S⁰`.  The disc with its standard
orientation is not the trace of the surgery along a framed circle filling the circle, and the
disc is not a trace of that surgery from the circle to the circle.
-/

namespace Manifold

open scoped Manifold ContDiff
open Module Metric Set

namespace FramedSphere.Embedding

section General

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W]
  [IsManifold (𝓡∂ (n + 1)) ∞ W] [T2Space W]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) W₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ W₁] [T2Space W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) W₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ W₂] [T2Space W₂]
  {o : Orientation (𝓡 n) M} {k m : ℕ} {S : FramedSphere.Embedding o k m}
  {oN : Orientation (𝓡 n) N} {oW oW' : Orientation (𝓡∂ (n + 1)) W} {j : M ⊕ N → W}

/-- Link with oriented boundaries. The boundary of the trace is the disjoint union of `M` with
the reversed orientation and of the outgoing end. -/
theorem IsTrace.isBoundary (h : S.IsTrace oN oW j) : ((-o).sum oN).IsBoundary j oW := by
  obtain ⟨c, g, -, -, -, -, -, -, -, -, -, -, hbd, -⟩ := h
  exact hbd

/-- Link with surgery. The outgoing end of the trace is the result of the surgery. -/
theorem IsTrace.isSurgery (h : S.IsTrace oN oW j) :
    ∃ hkm : k + m = finrank ℝ (EuclideanSpace ℝ (Fin n)),
      (FramedSphere.sphere k m hkm S).IsSurgery oN := by
  obtain ⟨c, g, -, -, -, -, -, -, -, -, -, -, -, hkm, i, B, hB, hi, hinj, hpres, himg, -⟩ := h
  have hopen : IsOpen Bᶜ := hB.isClosed.isOpen_compl
  exact ⟨hkm, i, B, hB, fun y => (hpres y.1 y.2).isLocalDiffeomorphAt
    (BoundarylessManifold.isInteriorPoint' y.1)
    ((hopen.eventually_mem y.2).mono fun z hz => hi.contMDiffAt (hopen.mem_nhds hz)),
    hinj, hpres, himg⟩

/-- A belt sphere is carried along by a diffeomorphism of the surgered manifold. -/
theorem IsBeltSphere.image_diffeomorph {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) ∞ N']
    {i : N → M} {B : Set N} (hB : S.IsBeltSphere i B) (ψ : N ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N') :
    S.IsBeltSphere (i ∘ ψ.symm) (ψ '' B) := by
  cases m with
  | zero =>
    obtain rfl : B = ∅ := hB
    exact image_empty _
  | succ m' =>
    obtain ⟨g, hginj, hg, hgbij, rfl, hglue⟩ := hB
    refine ⟨ψ ∘ g, ψ.injective.comp_injOn hginj, ψ.contMDiff.comp_contMDiffOn hg,
      fun q hq => ?_, (image_comp ψ g _).symm, fun u v w θ hθ hw => ?_⟩
    · have hgd : MDifferentiableAt ((𝓡 (k + 1)).prod (𝓡 m')) (𝓡 n) g q :=
        (hg.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds hq)).mdifferentiableAt
          (by simp)
      rw [mfderiv_comp q (ψ.mdifferentiable (by simp) _) hgd]
      exact (ψ.mfderivToContinuousLinearEquiv (by simp) (g q)).bijective.comp (hgbij q hq)
    · change i (ψ.symm (ψ (g (θ • (u : EuclideanSpace ℝ (Fin (k + 1))), v)))) = _
      rw [ψ.symm_apply_apply]
      exact hglue u v w θ hθ hw

/-- Property. The sphere and the disc of the framed sphere have complementary dimensions. -/
theorem IsTrace.add_eq (h : S.IsTrace oN oW j) : k + m = n := by
  obtain ⟨hkm, -⟩ := h.isSurgery
  simpa using hkm

/-- Link with oriented cobordisms. A compact trace is an oriented cobordism from `M` to the
outgoing end. -/
theorem IsTrace.isOrientedCobordism [CompactSpace W] (h : S.IsTrace oN oW j) :
    IsOrientedCobordism o oN oW j := by
  obtain ⟨c, g, -, -, -, -, -, -, -, -, -, hj, hbd, -⟩ := h
  exact ⟨hj, hbd⟩

/-- Property. The trace of a surgery on a compact manifold is compact. -/
theorem IsTrace.compactSpace [CompactSpace M] (h : S.IsTrace oN oW j) : CompactSpace W := by
  obtain ⟨c, g, hc, hg, -, hcover, -⟩ := h
  refine isCompact_univ_iff.1 ?_
  rw [← hcover]
  exact (isCompact_range hc.continuous).union
    (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image_of_continuousOn hg)

/-- Property. If the trace of a surgery on `M` is compact, then `M` is compact. -/
theorem IsTrace.compactSpace_left [CompactSpace W] (h : S.IsTrace oN oW j) : CompactSpace M :=
  h.isOrientedCobordism.compactSpace_left

/-- Property. In the trace, any two points of the framed sphere, seen in the incoming end, are
joined by a path: up the cylinder, through the handle, and down the cylinder. -/
theorem IsTrace.joined_inl (h : S.IsTrace oN oW j)
    (p p' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Joined (j (Sum.inl (S.toFun p))) (j (Sum.inl (S.toFun p'))) := by
  obtain ⟨c, g, hc, hg, -, -, hglue, -, -, -, hin, -⟩ := h
  have hup : ∀ x : M, Joined (c (x, 0)) (c (x, 1)) := fun x =>
    ⟨⟨⟨fun t => c (x, t), hc.continuous.comp (by fun_prop)⟩, rfl, rfl⟩⟩
  have hD : IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ((convex_closedBall _ _).prod (convex_closedBall _ _)).isPathConnected
      ⟨(0, 0), by simp⟩
  have hmem : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1,
      ((q.1 : EuclideanSpace ℝ (Fin (k + 1))), (q.2 : EuclideanSpace ℝ (Fin m))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := fun q =>
    ⟨sphere_subset_closedBall q.1.2, q.2.2⟩
  have hmid : Joined (g (p.1, p.2)) (g (p'.1, p'.2)) :=
    ((hD.image' hg).joinedIn _ (mem_image_of_mem g (hmem p)) _
      (mem_image_of_mem g (hmem p'))).joined
  rw [hin, hin]
  rw [hglue, hglue] at hmid
  exact ((hup _).trans hmid).trans (hup _).symm

/-- Property. Every point of the trace is joined by a path to a point of the incoming end: the
trace has no component apart from those of the cylinder. -/
theorem IsTrace.exists_joined_inl (h : S.IsTrace oN oW j) (w : W) :
    ∃ x : M, Joined (j (Sum.inl x)) w := by
  obtain ⟨c, g, hc, hg, -, hcover, hglue, -, -, -, hin, -⟩ := h
  have hcyl : ∀ (x : M) (t : unitInterval), Joined (c (x, 0)) (c (x, t)) := fun x t =>
    ⟨⟨⟨fun s => c (x, s * t), hc.continuous.comp (by fun_prop)⟩, by simp, by simp⟩⟩
  have hw : w ∈ range c ∪ g '' (closedBall 0 1 ×ˢ closedBall 0 1) := hcover ▸ mem_univ w
  rcases hw with ⟨⟨x, t⟩, rfl⟩ | ⟨q, hq, rfl⟩
  · exact ⟨x, by rw [hin]; exact hcyl x t⟩
  · have hD : IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
      ((convex_closedBall _ _).prod (convex_closedBall _ _)).isPathConnected
        ⟨(0, 0), by simp⟩
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := (u, ⟨0, by simp⟩)
    have hp : ((p.1 : EuclideanSpace ℝ (Fin (k + 1))), (p.2 : EuclideanSpace ℝ (Fin m))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      ⟨sphere_subset_closedBall p.1.2, p.2.2⟩
    have hmid : Joined (g (p.1, p.2)) (g q) :=
      ((hD.image' hg).joinedIn _ (mem_image_of_mem g hp) _ (mem_image_of_mem g hq)).joined
    rw [hglue] at hmid
    exact ⟨S.toFun p, by rw [hin]; exact (hcyl _ 1).trans hmid⟩

/-- Property. The trace of a surgery on a path-connected manifold is path-connected. -/
theorem IsTrace.pathConnectedSpace [PathConnectedSpace M] (h : S.IsTrace oN oW j) :
    PathConnectedSpace W := by
  have hj : Continuous fun x : M => j (Sum.inl x) :=
    h.isBoundary.1.continuous.comp continuous_inl
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  refine ⟨⟨j (Sum.inl x₀)⟩, fun w w' => ?_⟩
  obtain ⟨x, hx⟩ := h.exists_joined_inl w
  obtain ⟨x', hx'⟩ := h.exists_joined_inl w'
  exact (hx.symm.trans ((PathConnectedSpace.joined x x').map hj)).trans hx'

/-- Property. The outgoing end is tied to the construction: outside the belt sphere, a point of
the outgoing end is joined in the trace, through the cylinder and the handle, to the point of the
incoming end that the surgery identifies it with. -/
theorem IsTrace.joined_inr (h : S.IsTrace oN oW j) :
    ∃ (i : N → M) (B : Set N), i '' Bᶜ = S.coreᶜ ∧
      ∀ y ∈ Bᶜ, Joined (j (Sum.inl (i y))) (j (Sum.inr y)) := by
  obtain ⟨c, g, hc, hg, -, -, hglue, -, -, -, hin, -, -, -, i, B, -, -, -, -, himg, htop,
    htube⟩ := h
  refine ⟨i, B, himg, fun y hy => ?_⟩
  have hup : Joined (c (i y, 0)) (c (i y, 1)) :=
    ⟨⟨⟨fun t => c (i y, t), hc.continuous.comp (by fun_prop)⟩, rfl, rfl⟩⟩
  rw [hin]
  by_cases hp : i y ∈ range S.toFun
  · obtain ⟨p, hp⟩ := hp
    have hD : IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
      ((convex_closedBall _ _).prod (convex_closedBall _ _)).isPathConnected ⟨(0, 0), by simp⟩
    have hle : ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    have h1 : ((p.1 : EuclideanSpace ℝ (Fin (k + 1))), (p.2 : EuclideanSpace ℝ (Fin m))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      ⟨sphere_subset_closedBall p.1.2, p.2.2⟩
    have h2 : (‖(p.2 : EuclideanSpace ℝ (Fin m))‖ • (p.1 : EuclideanSpace ℝ (Fin (k + 1))),
        ‖(p.2 : EuclideanSpace ℝ (Fin m))‖⁻¹ • (p.2 : EuclideanSpace ℝ (Fin m))) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      refine ⟨mem_closedBall_zero_iff.2 ?_, mem_closedBall_zero_iff.2 ?_⟩
      · rw [norm_smul, norm_norm, mem_sphere_zero_iff_norm.1 p.1.2, mul_one]
        exact hle
      · rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
    have hmid := ((hD.image' hg).joinedIn _ (mem_image_of_mem g h1) _
      (mem_image_of_mem g h2)).joined
    rw [hglue, hp, ← htube y hy p hp] at hmid
    exact hup.trans hmid
  · rw [htop y hy hp]
    exact hup

/-- Non-example. With the opposite orientation, the trace of a surgery is not the trace of that
surgery: its incoming end would be `M` with the orientation `o`, not the opposite one. -/
theorem IsTrace.not_neg (h : S.IsTrace oN oW j) : ¬ S.IsTrace oN (-oW) j := fun h' => by
  have : Nonempty (M ⊕ N) :=
    ⟨Sum.inl (S.toFun (⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩))⟩
  refine h.isBoundary.not_neg (Orientation.isBoundary_neg_iff.1 ?_)
  rw [Orientation.neg_neg]
  exact h'.isBoundary

/-- Property. The orientation of the trace is determined by the orientations of `M` and of the
outgoing end: every point of the trace is joined to the incoming end, where the orientation is
read off from the boundary. -/
theorem IsTrace.orientation_unique (h : S.IsTrace oN oW j) (h' : S.IsTrace oN oW' j) :
    oW = oW' := by
  refine Orientation.ext fun w => ?_
  obtain ⟨x, ⟨γ⟩⟩ := h.exists_joined_inl w
  have hx : oW.toFun (j (Sum.inl x)) = oW'.toFun (j (Sum.inl x)) := by
    obtain ⟨hj, -, hrange, hinj, hdim, hor⟩ := h.isBoundary
    obtain ⟨-, -, -, -, hdim', hor'⟩ := h'.isBoundary
    have hbd : (𝓡∂ (n + 1)).IsBoundaryPoint (j (Sum.inl x)) := by
      have hx : j (Sum.inl x) ∈ (𝓡∂ (n + 1)).boundary W := hrange ▸ mem_range_self _
      exact hx
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
        (TangentSpace (𝓡 n) (Sum.inl x : M ⊕ N)) := Module.finBasis ℝ (EuclideanSpace ℝ (Fin n))
    obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing
      ((hj (Sum.inl x)).mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hbd
      (hinj (Sum.inl x)) hdim b
    have h1 := hor (Sum.inl x) b c hc0 hci
    have h2 := hor' (Sum.inl x) b c hc0 hci
    by_cases hb : b.orientation = ((-o).sum oN).toFun (Sum.inl x)
    · rw [← h1.1 hb, ← h2.1 hb]
    · have hc : c.orientation ≠ oW.toFun (j (Sum.inl x)) := fun hc => hb (h1.2 hc)
      have hc' : c.orientation ≠ oW'.toFun (j (Sum.inl x)) := fun hc' => hb (h2.2 hc')
      rw [(c.orientation_ne_iff_eq_neg _).1 (Ne.symm hc),
        (c.orientation_ne_iff_eq_neg _).1 (Ne.symm hc')]
  have hclopen : IsClopen {w | oW.toFun w = oW'.toFun w} := by
    refine ⟨⟨?_⟩, Orientation.isOpen_setOf_eq oW oW'⟩
    have hcompl : {w | oW.toFun w = oW'.toFun w}ᶜ = {w | oW.toFun w = -oW'.toFun w} := by
      ext w
      simp only [mem_compl_iff, mem_ofPred_eq]
      refine ⟨fun hw => (Orientation.toFun_eq_or_eq_neg oW oW' w).resolve_left hw, fun h1 h2 => ?_⟩
      rw [h2] at h1
      exact Module.Ray.ne_neg_self _ h1
    rw [hcompl]
    exact Orientation.isOpen_setOf_eq_neg oW oW'
  have h0 : γ 0 ∈ {w | oW.toFun w = oW'.toFun w} := by
    rw [γ.source]
    exact hx
  have h1 : γ 1 ∈ {w | oW.toFun w = oW'.toFun w} := by
    rcases isClopen_iff.1 (hclopen.preimage γ.continuous) with he | hu
    · exact absurd (he ▸ h0 : (0 : unitInterval) ∈ (∅ : Set unitInterval)) (notMem_empty _)
    · exact (hu ▸ mem_univ _ : (1 : unitInterval) ∈ γ ⁻¹' {w | oW.toFun w = oW'.toFun w})
  rw [γ.target] at h1
  exact h1

/-- Property. The place of the outgoing end in the trace is determined: if two maps `j` and `j'`
make `W` the trace, with outgoing ends `N` and `N'`, and agree on the incoming end, they differ
by a homeomorphism of `N'` onto `N`. -/
theorem IsTrace.exists_homeomorph_of_inl_eq {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) ∞ N'] [T2Space N']
    {oN' : Orientation (𝓡 n) N'} {j' : M ⊕ N' → W} (h : S.IsTrace oN oW j)
    (h' : S.IsTrace oN' oW j') (hjj' : ∀ x, j' (Sum.inl x) = j (Sum.inl x)) :
    ∃ d : N' ≃ₜ N, ∀ y, j' (Sum.inr y) = j (Sum.inr (d y)) := by
  obtain ⟨-, hemb, hr, -⟩ := h.isBoundary
  obtain ⟨-, hemb', hr', -⟩ := h'.isBoundary
  have key : ∀ y : N', ∃ z : N, j (Sum.inr z) = j' (Sum.inr y) := fun y => by
    have hy : j' (Sum.inr y) ∈ range j := by
      rw [hr, ← hr']
      exact mem_range_self _
    obtain ⟨z | z, hz⟩ := hy
    · exact absurd (hemb'.injective ((hjj' z).trans hz)) Sum.inl_ne_inr
    · exact ⟨z, hz⟩
  have key' : ∀ z : N, ∃ y : N', j' (Sum.inr y) = j (Sum.inr z) := fun z => by
    have hz : j (Sum.inr z) ∈ range j' := by
      rw [hr', ← hr]
      exact mem_range_self _
    obtain ⟨y | y, hy⟩ := hz
    · exact absurd (hemb.injective ((hjj' y).symm.trans hy)) Sum.inl_ne_inr
    · exact ⟨y, hy⟩
  choose d hd using key
  choose e he using key'
  have hinr : Topology.IsEmbedding fun z : N => j (Sum.inr z) :=
    hemb.comp Topology.IsEmbedding.inr
  have hinr' : Topology.IsEmbedding fun y : N' => j' (Sum.inr y) :=
    hemb'.comp Topology.IsEmbedding.inr
  refine ⟨⟨⟨d, e, fun y => ?_, fun z => ?_⟩, ?_, ?_⟩, fun y => (hd y).symm⟩
  · exact hinr'.injective ((he (d y)).trans (hd y))
  · exact hinr.injective ((hd (e z)).trans (he z))
  · refine hinr.isInducing.continuous_iff.2 ?_
    have : (fun z : N => j (Sum.inr z)) ∘ d = fun y : N' => j' (Sum.inr y) := funext hd
    rw [this]
    exact hinr'.continuous
  · refine hinr'.isInducing.continuous_iff.2 ?_
    have : (fun y : N' => j' (Sum.inr y)) ∘ e = fun z : N => j (Sum.inr z) := funext he
    rw [this]
    exact hinr.continuous

/-- Property. The outgoing end is named up to orientation-preserving diffeomorphism, as the
result of a surgery is: if `W` is the trace by `j`, with outgoing end `N`, and `ψ` is an
orientation-preserving diffeomorphism of `N'` onto `N`, then `W` is the trace by `j ∘ (id ⊕ ψ)`,
with outgoing end `N'`. -/
theorem IsTrace.comp_sumMap_diffeomorph {N' : Type*} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'] [IsManifold (𝓡 n) ∞ N'] [T2Space N']
    {oN' : Orientation (𝓡 n) N'} (h : S.IsTrace oN oW j) (ψ : N' ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N)
    (hψ : oN'.Preserves oN ψ) : S.IsTrace oN' oW (j ∘ Sum.map id ψ) := by
  obtain ⟨c, g, hc, hg, hginj, hcover, hglue, hmeet, hcs, hgs, hj0, hj, hbd, hkm, i, B, hB, hi,
    hinj, hpres, himg, htop, htube⟩ := h
  have hmap : ContMDiff (𝓡 n) (𝓡 n) ∞ (Sum.map (id : M → M) ψ) :=
    ContMDiff.sumMap contMDiff_id ψ.contMDiff
  refine ⟨c, g, hc, hg, hginj, hcover, hglue, hmeet, hcs, hgs, fun x => hj0 x, hj.comp hmap,
    ?_, hkm, i ∘ ψ, ψ.symm '' B, hB.image_diffeomorph ψ.symm,
    hi.comp ψ.contMDiff.contMDiffOn ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hbd.comp_of_preserves (hmap.of_le (by simp))
      ((Homeomorph.refl M).sumCongr ψ.toHomeomorph).isEmbedding
      ((Homeomorph.refl M).sumCongr ψ.toHomeomorph).surjective
      (Orientation.Preserves.sumMap (fun x => (-o).preservesAt_id x) hψ)
  all_goals
    have hmem : ∀ y ∈ (ψ.symm '' B)ᶜ, ψ y ∈ Bᶜ := fun y hy hy' =>
      hy ⟨ψ y, hy', ψ.symm_apply_apply y⟩
  · exact hmem
  · exact fun y hy y' hy' hyy' => ψ.injective (hinj (hmem y hy) (hmem y' hy') hyy')
  · intro y hy
    have hopen : IsOpen Bᶜ := (IsBeltSphere.isClosed hB).isOpen_compl
    exact (hpres _ (hmem y hy)).comp (hψ y)
      ((hi.contMDiffAt (hopen.mem_nhds (hmem y hy))).mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) _)
  · rw [← himg, image_comp]
    refine congrArg (i '' ·) (Set.ext fun z => ⟨?_, fun hz => ?_⟩)
    · rintro ⟨y, hy, rfl⟩
      exact hmem y hy
    · exact ⟨ψ.symm z, fun ⟨w, hw, hwz⟩ => hz (ψ.symm.injective hwz ▸ hw),
        ψ.apply_symm_apply z⟩
  · exact fun y hy => htop _ (hmem y hy)
  · exact fun y hy => htube _ (hmem y hy)

/-- Property. If the framed sphere fills `M`, which needs `m = 0`, the surgery removes all of
`M` and the outgoing end of the trace is empty. -/
theorem IsTrace.isEmpty_of_surjective {S : FramedSphere.Embedding o k 0}
    (hS : Function.Surjective S.toFun) (h : S.IsTrace oN oW j) : IsEmpty N := by
  obtain ⟨hkm, i, B, hB, -, -, -, himg⟩ := h.isSurgery
  have hB' : B = ∅ := hB
  rw [S.core_eq_range, hS.range_eq, compl_univ, hB', compl_empty, image_univ] at himg
  exact ⟨fun y => (himg ▸ mem_range_self y : i y ∈ (∅ : Set M))⟩

/-- Non-example. A disjoint union `W₁ ⊔ W₂` in which two points of the framed sphere, seen in the
incoming end, lie in different pieces is not the trace of the surgery: the handle joins them.  So
the cylinder over `M` is not the trace of a surgery along a framed `0`-sphere whose two points
lie in different components of `M`. -/
theorem not_isTrace_sum (S : FramedSphere.Embedding o k m) (oN : Orientation (𝓡 n) N)
    (oW : Orientation (𝓡∂ (n + 1)) (W₁ ⊕ W₂)) (j : M ⊕ N → W₁ ⊕ W₂)
    {p p' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1} {w₁ : W₁} {w₂ : W₂}
    (h₁ : j (Sum.inl (S.toFun p)) = Sum.inl w₁) (h₂ : j (Sum.inl (S.toFun p')) = Sum.inr w₂) :
    ¬ S.IsTrace oN oW j := fun h => by
  obtain ⟨γ⟩ := h.joined_inl p p'
  have hclopen : IsClopen (γ ⁻¹' range (Sum.inl : W₁ → W₁ ⊕ W₂)) :=
    isClopen_range_inl.preimage γ.continuous
  rcases isClopen_iff.1 hclopen with h0 | h1
  · have : (0 : unitInterval) ∈ γ ⁻¹' range (Sum.inl : W₁ → W₁ ⊕ W₂) := by
      simp [h₁]
    rw [h0] at this
    exact absurd this (notMem_empty _)
  · have : (1 : unitInterval) ∈ γ ⁻¹' range (Sum.inl : W₁ → W₁ ⊕ W₂) := h1 ▸ mem_univ _
    simp [h₂] at this

end General

section Arc

/-- The unit interval, a manifold with boundary of dimension `1`, as one of dimension `0 + 1`:
instance search does not identify the two numerals. -/
noncomputable local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] [T2Space N]

/-- Example (an arc). Let `S` be the framed `0`-sphere `(u, v) ↦ -u` in the zero-sphere
`S⁰ = {1, -1}`, which fills it, so that the surgery along `S` leaves the empty manifold.  The
unit interval with its standard orientation is the trace of this surgery: the incoming end is
`S⁰`, the point `1` at the end point `0` and the point `-1` at the end point `1`, and the
outgoing end is empty.  Here the cylinder `S⁰ × [0, 1]` is made of the arcs `[0, 1/3]` and
`[2/3, 1]` and the handle `D¹ × D⁰` is the arc `[1/3, 2/3]` between them. -/
theorem isTrace_unitInterval [IsEmpty N] (oN : Orientation (𝓡 0) N) (f : N → unitInterval)
    (S : FramedSphere.Embedding (sphereOrientation 0) 0 0) (hS : ∀ p, S.toFun p = -p.1) :
    S.IsTrace oN (Orientation.icc 0 1)
      (Sum.elim (fun x => if 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 0 else 1) f) := by
  rw [CapTrace.ite_eq_cyl_zero]
  have hsurj : Function.Surjective S.toFun := fun x =>
    ⟨(-x, ⟨0, by simp⟩), by rw [hS]; exact neg_neg x⟩
  have hf : ContMDiff (𝓡 0) (𝓡∂ (0 + 1)) ∞ f := fun y => isEmptyElim y
  refine ⟨CapTrace.cyl, CapTrace.handle, CapTrace.isClosedEmbedding_cyl,
    CapTrace.continuous_handle.continuousOn, CapTrace.injOn_handle,
    CapTrace.range_cyl_union_image_handle, fun p => ?_,
    fun z q hq h => CapTrace.norm_eq_one_of_cyl_eq_handle z hq h,
    fun z _ => ⟨CapTrace.contMDiff_cyl z, CapTrace.injective_mfderiv_cyl z⟩,
    fun q hq _ => ⟨CapTrace.contMDiffOn_handle q hq, CapTrace.injective_mfderivWithin_handle hq⟩,
    fun x => rfl,
    ContMDiff.sumElim (CapTrace.contMDiff_cyl.comp (contMDiff_id.prodMk contMDiff_const)) hf,
    (Orientation.isBoundary_sumElim_iff_of_isEmpty_right _ _ _ _ _).2
      CapTrace.isBoundary_cyl_zero,
    by simp, ?_⟩
  · rw [hS]
    exact CapTrace.handle_eq_cyl p
  · obtain ⟨i, B, hB, hi, hinj, hpres, himg⟩ :=
      isSurgery_of_isEmpty_of_surjective S hsurj (by simp) oN
    exact ⟨i, B, hB, IsLocalDiffeomorphOn.contMDiffOn hi, hinj, hpres, himg, fun y => isEmptyElim y,
      fun y => isEmptyElim y⟩

/-- Example (an arc). There is a framed `0`-sphere in the zero-sphere, the map `(u, v) ↦ -u`,
such that the unit interval with its standard orientation is the trace of the surgery along it,
from the zero-sphere to the empty manifold. -/
theorem exists_isTrace_unitInterval [IsEmpty N] (oN : Orientation (𝓡 0) N)
    (f : N → unitInterval) :
    ∃ S : FramedSphere.Embedding (sphereOrientation 0) 0 0, (∀ p, S.toFun p = -p.1) ∧
      S.IsTrace oN (Orientation.icc 0 1)
        (Sum.elim (fun x => if 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 0 else 1) f) := by
  obtain ⟨S, hS⟩ := CapTrace.exists_embedding_neg
  exact ⟨S, hS, isTrace_unitInterval oN f S hS⟩

/-- Non-example. The unit interval with the reverse of its standard orientation is not the trace
of the surgery on the zero-sphere along `(u, v) ↦ -u`, by the same map: the point `1` of the
zero-sphere, which must be negative in the boundary, sits at the end point `0`, which is positive
for the reversed orientation. -/
theorem not_isTrace_unitInterval_neg [IsEmpty N] (oN : Orientation (𝓡 0) N)
    (f : N → unitInterval) (S : FramedSphere.Embedding (sphereOrientation 0) 0 0)
    (hS : ∀ p, S.toFun p = -p.1) :
    ¬ S.IsTrace oN (-Orientation.icc 0 1)
      (Sum.elim (fun x => if 0 < (x : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 0 else 1) f) :=
  (isTrace_unitInterval oN f S hS).not_neg

/-- Non-example. The cylinder over the zero-sphere, two arcs from the zero-sphere to itself, is
not the trace of the surgery on the zero-sphere along `(u, v) ↦ -u`, whatever its orientation
and the identification of its boundary: the surgery removes both points, so that the outgoing end
of the trace is empty, and the outgoing end of the cylinder is not. -/
theorem not_isTrace_cylinder (S : FramedSphere.Embedding (sphereOrientation 0) 0 0)
    (hS : ∀ p, S.toFun p = -p.1)
    (oW : Orientation (𝓡∂ (0 + 1)) (unitInterval ⊕ unitInterval))
    (j : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 → unitInterval ⊕ unitInterval) :
    ¬ S.IsTrace (sphereOrientation 0) oW j := fun h =>
  (h.isEmpty_of_surjective fun x => ⟨(-x, ⟨0, by simp⟩), by rw [hS]; exact neg_neg x⟩).false
    ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Example (the instance of the source: three arcs). In the disjoint union `S⁰ ⊔ S⁰` of two
zero-spheres let `S` be the framed `0`-sphere `(u, v) ↦ -u` filling the first one, so that the
surgery along `S` leaves the second zero-sphere.  The trace of this surgery is made of three
arcs, three copies of the unit interval: the first joins the two points of the first
zero-sphere, `1` at its end point `0` and `-1` at its end point `1`, and is the cylinder over
them with the handle `D¹ × D⁰` in the middle; the second and the third are the cylinders over
the points `1` and `-1` of the second zero-sphere, which sit at their end points `0`, and end at
the points `1` and `-1` of the outgoing end, a zero-sphere.  The first two arcs carry the
standard orientation and the third the reversed one. -/
theorem isTrace_threeArcs
    (S : FramedSphere.Embedding ((sphereOrientation 0).sum (sphereOrientation 0)) 0 0)
    (hS : ∀ p, S.toFun p = Sum.inl (-p.1)) :
    S.IsTrace (sphereOrientation 0)
      ((Orientation.icc 0 1).sum ((Orientation.icc 0 1).sum (-Orientation.icc 0 1)))
      (Sum.elim
        (Sum.elim
          (fun v => Sum.inl (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 0 else 1))
          (fun v => Sum.inr
            (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then Sum.inl 0 else Sum.inr 0)))
        (fun v => Sum.inr
          (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then Sum.inl 1 else Sum.inr 1))) := by
  have hj : (Sum.elim
      (Sum.elim
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
          (Sum.inl (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 0 else 1) :
            unitInterval ⊕ (unitInterval ⊕ unitInterval)))
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => Sum.inr
          (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then Sum.inl 0 else Sum.inr 0)))
      (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => Sum.inr
        (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then Sum.inl 1 else Sum.inr 1))) =
      ThreeArcs.j := by
    funext x
    rcases x with (v | v) | v <;> rfl
  have hr : range S.toFun = range Sum.inl := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨-p.1, (hS p).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(-x, ⟨0, by simp⟩), by rw [hS, neg_neg]⟩
  have hkm : 0 + 0 = finrank ℝ (EuclideanSpace ℝ (Fin 0)) := by
    rw [finrank_euclideanSpace_fin]
  rw [hj]
  refine ⟨ThreeArcs.cyl, ThreeArcs.handle, ThreeArcs.isClosedEmbedding_cyl,
    ThreeArcs.continuousOn_handle, ThreeArcs.injOn_handle,
    ThreeArcs.range_cyl_union_image_handle, fun p => ?_,
    ThreeArcs.norm_eq_one_of_cyl_eq_handle,
    fun z _ => ⟨ThreeArcs.contMDiffAt_cyl z, ThreeArcs.injective_mfderiv_cyl z⟩,
    fun q hq _ => ⟨ThreeArcs.contMDiffWithinAt_handle hq,
      ThreeArcs.injective_mfderivWithin_handle hq⟩,
    ThreeArcs.j_inl, ThreeArcs.contMDiff_j, ThreeArcs.isBoundary_j, hkm, Sum.inr, ∅, rfl,
    ContMDiff.inr.contMDiffOn, Sum.inr_injective.injOn,
    fun y _ => Orientation.preserves_inr _ _ y,
    by rw [compl_empty, image_univ, S.core_eq_range, hr, compl_range_inl],
    fun v _ _ => ?_, fun y _ q hq => absurd (hr ▸ mem_range_self q) (by simp [hq])⟩
  · rw [hS]
    exact ThreeArcs.handle_eq_cyl p
  · by_cases hv : 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0
    · rw [ThreeArcs.cyl_inr_of_pos hv]
      exact congrArg Sum.inr (if_pos hv)
    · rw [ThreeArcs.cyl_inr_of_not_pos hv]
      exact congrArg Sum.inr (if_neg hv)

/-- Example (three arcs). There is a framed `0`-sphere in `S⁰ ⊔ S⁰`, the map `(u, v) ↦ -u`
into the first zero-sphere, whose trace is made of three arcs, with outgoing end a
zero-sphere. -/
theorem exists_isTrace_threeArcs :
    ∃ S : FramedSphere.Embedding ((sphereOrientation 0).sum (sphereOrientation 0)) 0 0,
      (∀ p, S.toFun p = Sum.inl (-p.1)) ∧
      S.IsTrace (sphereOrientation 0)
        ((Orientation.icc 0 1).sum ((Orientation.icc 0 1).sum (-Orientation.icc 0 1)))
        (Sum.elim
          (Sum.elim
            (fun v => Sum.inl (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then 0 else 1))
            (fun v => Sum.inr
              (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then Sum.inl 0 else Sum.inr 0)))
          (fun v => Sum.inr
            (if 0 < (v : EuclideanSpace ℝ (Fin (0 + 1))) 0 then Sum.inl 1 else Sum.inr 1))) := by
  obtain ⟨S, hS, -⟩ := FramedSphere.exists_embedding_inl_neg (sphereOrientation 0)
  exact ⟨S, hS, isTrace_threeArcs S hS⟩

end Arc

section Disc

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N]
  [IsManifold (𝓡 1) ∞ N] [T2Space N]

/-- Example (the disc, a trace of positive dimension). Let `A` be a linear isometry of the
plane and `S` the framed circle `(u, v) ↦ A u` in the circle `S¹` with its standard orientation,
which fills it, so that the surgery along `S` leaves the empty manifold.  The closed unit disc
with the reverse of its standard orientation is the trace of this surgery: the incoming end is
the circle, by the inclusion, and the outgoing end is empty.  Here the cylinder `S¹ × [0, 1]`
is the annulus `1/2 ≤ ‖y‖ ≤ 1`, the point `(x, t)` being `(1 - t/2) x`, and the handle
`D² × D⁰` is the disc `‖y‖ ≤ 1/2`, the point `(u, 0)` being `A u / √(3 + ‖u‖²)`. -/
theorem isTrace_disc [IsEmpty N] (oN : Orientation (𝓡 1) N) (f : N → ClosedBall 2)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : FramedSphere.Embedding (sphereOrientation 1) 1 0)
    (hS : ∀ p, S.toFun p = sphereEquiv A p.1) :
    S.IsTrace oN (-ClosedBall.orientation 2) (Sum.elim (ClosedBall.sphereInclusion 1) f) :=
  BallTrace.isTrace_closedBall (k := 1) A oN _ (fun y => isEmptyElim y) hS
    ((Orientation.isBoundary_sumElim_iff_of_isEmpty_right _ _ _ _ _).2
      (Orientation.isBoundary_neg_iff.2 Orientation.isBoundary_circle_disc))
    ⟨by simp, isSurgery_of_isEmpty_of_surjective S
      (BallTrace.surjective_of_eq_sphereEquiv A hS) _ oN⟩

/-- Example (the disc). There are a linear isometry `A` of the plane and a framed circle
`(u, v) ↦ A u` in the circle with its standard orientation such that the closed unit disc with
the reverse of its standard orientation is the trace of the surgery along it, from the circle
to the empty manifold; the proof takes for `A` a reflection. -/
theorem exists_isTrace_disc [IsEmpty N] (oN : Orientation (𝓡 1) N) (f : N → ClosedBall 2) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (S : FramedSphere.Embedding (sphereOrientation 1) 1 0),
      (∀ p, S.toFun p = sphereEquiv A p.1) ∧
        S.IsTrace oN (-ClosedBall.orientation 2) (Sum.elim (ClosedBall.sphereInclusion 1) f) := by
  obtain ⟨S, hS⟩ := BallTrace.exists_embedding_sphereEquiv (k := 1)
    (Submodule.span ℝ {EuclideanSpace.single 0 1})ᗮ.reflection (by
      rw [det_reflection_orthogonal_span_singleton _ (by simp)]
      norm_num)
  exact ⟨_, S, hS, isTrace_disc oN f _ S hS⟩

/-- Non-example. The closed unit disc with its standard orientation is not the trace of the
surgery on the circle along a framed circle `(u, v) ↦ A u`, by the inclusion: the incoming end
appears in the boundary of the trace with its orientation reversed. -/
theorem not_isTrace_disc [IsEmpty N] (oN : Orientation (𝓡 1) N) (f : N → ClosedBall 2)
    (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : FramedSphere.Embedding (sphereOrientation 1) 1 0)
    (hS : ∀ p, S.toFun p = sphereEquiv A p.1) :
    ¬ S.IsTrace oN (ClosedBall.orientation 2) (Sum.elim (ClosedBall.sphereInclusion 1) f) :=
  fun h => (isTrace_disc oN f A S hS).not_neg (by rwa [Orientation.neg_neg])

/-- Non-example. The closed unit disc is not the trace of a surgery from the circle to the
circle along a framed circle `(u, v) ↦ A u`, whatever its orientation and the identification of
its boundary: the framed circle fills the circle, so that the outgoing end of the trace is
empty. -/
theorem not_isTrace_disc_circle (A : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (S : FramedSphere.Embedding (sphereOrientation 1) 1 0)
    (hS : ∀ p, S.toFun p = sphereEquiv A p.1) (oW : Orientation (𝓡∂ 2) (ClosedBall 2))
    (j : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊕
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ClosedBall 2) :
    ¬ S.IsTrace (sphereOrientation 1) oW j := fun h =>
  (h.isEmpty_of_surjective (BallTrace.surjective_of_eq_sphereEquiv A hS)).false
    ⟨EuclideanSpace.single 0 1, by simp⟩

end Disc

section FourBall

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- Example (the 4-ball, a 4-handle). Let `A` be a linear isometry of `ℝ⁴` and `S` the framed
3-sphere `(u, v) ↦ A u` in the 3-sphere with its standard orientation, which fills it.  The
closed unit ball of `ℝ⁴` with the reverse of its standard orientation is the trace of the
surgery along `S`, from the 3-sphere, by the inclusion, to the empty manifold: the shell
`1/2 ≤ ‖y‖ ≤ 1` is the cylinder `S³ × [0, 1]` and the ball `‖y‖ ≤ 1/2` is the handle
`D⁴ × D⁰`. -/
theorem isTrace_closedBall_four [IsEmpty N] (oN : Orientation (𝓡 3) N) (f : N → ClosedBall 4)
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (S : FramedSphere.Embedding (sphereOrientation 3) 3 0)
    (hS : ∀ p, S.toFun p = sphereEquiv A p.1) :
    S.IsTrace oN (-ClosedBall.orientation 4) (Sum.elim (ClosedBall.sphereInclusion 3) f) :=
  BallTrace.isTrace_closedBall (k := 3) A oN _ (fun y => isEmptyElim y) hS
    ((Orientation.isBoundary_sumElim_iff_of_isEmpty_right _ _ _ _ _).2
      (Orientation.isBoundary_neg_iff.2 Orientation.isBoundary_sphere_closedBall_four))
    ⟨by simp, isSurgery_of_isEmpty_of_surjective S
      (BallTrace.surjective_of_eq_sphereEquiv A hS) _ oN⟩

/-- Example (the 4-ball). There are a linear isometry `A` of `ℝ⁴` and a framed 3-sphere
`(u, v) ↦ A u` in the 3-sphere with its standard orientation such that the closed unit ball of
`ℝ⁴` with the reverse of its standard orientation is the trace of the surgery along it, from
the 3-sphere to the empty manifold; the proof takes for `A` a reflection. -/
theorem exists_isTrace_closedBall_four [IsEmpty N] (oN : Orientation (𝓡 3) N)
    (f : N → ClosedBall 4) :
    ∃ (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
      (S : FramedSphere.Embedding (sphereOrientation 3) 3 0),
      (∀ p, S.toFun p = sphereEquiv A p.1) ∧
        S.IsTrace oN (-ClosedBall.orientation 4) (Sum.elim (ClosedBall.sphereInclusion 3) f) := by
  obtain ⟨S, hS⟩ := BallTrace.exists_embedding_sphereEquiv (k := 3)
    (Submodule.span ℝ {EuclideanSpace.single 0 1})ᗮ.reflection (by
      rw [det_reflection_orthogonal_span_singleton _ (by simp)]
      norm_num)
  exact ⟨_, S, hS, isTrace_closedBall_four oN f _ S hS⟩

end FourBall

end FramedSphere.Embedding

end Manifold
