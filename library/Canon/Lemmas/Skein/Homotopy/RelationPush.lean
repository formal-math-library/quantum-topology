/-
Pushing paths and loops of a manifold off a coordinate ball, through interior points.
-/
import Canon.Lemmas.Topology.PathAvoidBall
import Canon.Lemmas.Manifold.InteriorPath
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pushing paths and loops off a coordinate ball, through interior points

Let `M` be a connected manifold, possibly with boundary, and let `φ : ℝ³ → M` be an open
embedding into the interior of `M`.  A path of `M` between two interior points outside the image
of the closed ball of radius `r` is homotopic, with fixed end points, to a path through interior
points which misses this image; and every element of the fundamental group of `M` is represented
by a closed curve through interior points which misses it.

For the first statement the path is first pushed into the interior of `M`; the interior is a
path-connected Hausdorff space into which `φ` is an open embedding, so there the path can be
pushed off the ball.

## Main results

* `Manifold.exists_path_homotopic_forall_isInteriorPoint`: a path between interior points is
  homotopic to a path through interior points.
* `Skein.Homotopy.exists_path_homotopic_isInteriorPoint_notMem`: pushing a path off a coordinate
  ball, through interior points.
* `Skein.Homotopy.exists_representsLoop_isInteriorPoint_notMem`: representing an element of the
  fundamental group by a closed curve through interior points off a coordinate ball.
-/

open Set Topology
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A path between two interior points of a finite-dimensional Hausdorff manifold, possibly with
boundary, is homotopic to a path through interior points. -/
theorem Manifold.exists_path_homotopic_forall_isInteriorPoint {a b : M}
    (ha : I.IsInteriorPoint a) (hb : I.IsInteriorPoint b) (γ : Path a b) :
    ∃ γ' : Path a b, γ.Homotopic γ' ∧ ∀ t, I.IsInteriorPoint (γ' t) := by
  -- close the path to a loop by a path through interior points, and push the loop
  obtain ⟨β, hβ⟩ := Manifold.exists_path_isInteriorPoint hb ha γ.symm
  obtain ⟨q, hq, hqi⟩ := Manifold.exists_path_homotopic_isInteriorPoint ha (γ.trans β)
  refine ⟨q.trans β.symm, ?_, fun t => ?_⟩
  · rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq.2 hq, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  · have h : (q.trans β.symm) t ∈ range (q.trans β.symm) := mem_range_self t
    rw [Path.trans_range, Path.symm_range] at h
    rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact hu ▸ hqi u
    · exact hu ▸ hβ u

namespace Skein.Homotopy

open FundamentalGroup

/-- **Pushing a path off a coordinate ball, through interior points.**  Let `φ : ℝ³ → M` be an
open embedding into the interior of a connected manifold `M`.  Every path between two interior
points outside the image of the closed ball of radius `r` is homotopic, with fixed end points, to
a path through interior points which misses this image. -/
theorem exists_path_homotopic_isInteriorPoint_notMem [ConnectedSpace M]
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOpenEmbedding φ)
    (hφi : ∀ q, I.IsInteriorPoint (φ q)) {r : ℝ} (hr : 0 ≤ r) {a b : M}
    (ha : I.IsInteriorPoint a) (hb : I.IsInteriorPoint b)
    (ha' : a ∉ φ '' Metric.closedBall 0 r) (hb' : b ∉ φ '' Metric.closedBall 0 r)
    (γ : Path a b) :
    ∃ q : Path a b, γ.Homotopic q ∧ (∀ t, I.IsInteriorPoint (q t)) ∧
      ∀ t, q t ∉ φ '' Metric.closedBall 0 r := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨γ₁, hγ₁, hγ₁i⟩ := Manifold.exists_path_homotopic_forall_isInteriorPoint ha hb γ
  -- the interior of `M` is a path-connected space
  have hXo : IsOpen (I.interior M) := I.isOpen_interior one_ne_zero
  have : PathConnectedSpace (I.interior M) := by
    refine ⟨⟨⟨a, ha⟩⟩, fun x y => ?_⟩
    obtain ⟨p, hp⟩ := Manifold.exists_path_isInteriorPoint x.2 y.2
      (PathConnectedSpace.somePath x.1 y.1)
    exact ⟨{ toFun := fun t => ⟨p t, hp t⟩
             continuous_toFun := p.continuous.subtype_mk _
             source' := Subtype.ext p.source
             target' := Subtype.ext p.target }⟩
  -- the chart and the path, in the interior
  set φ' : EuclideanSpace ℝ (Fin 3) → I.interior M := fun q => ⟨φ q, hφi q⟩ with hφ'def
  have hφ' : IsOpenEmbedding φ' := IsOpenEmbedding.of_comp φ' hXo.isOpenEmbedding_subtypeVal hφ
  let Γ₁ : Path (⟨a, ha⟩ : I.interior M) ⟨b, hb⟩ :=
    { toFun := fun t => ⟨γ₁ t, hγ₁i t⟩
      continuous_toFun := γ₁.continuous.subtype_mk _
      source' := Subtype.ext γ₁.source
      target' := Subtype.ext γ₁.target }
  have hF : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hmem : ∀ x : I.interior M, (x : M) ∉ φ '' Metric.closedBall 0 r →
      x ∉ φ' '' Metric.closedBall 0 r := by
    rintro x hx ⟨v, hv, rfl⟩
    exact hx ⟨v, hv, rfl⟩
  obtain ⟨Q, hQ, hQh⟩ := Path.exists_homotopic_forall_notMem_image_closedBall hF hφ' hr
    (hmem ⟨a, ha⟩ ha') (hmem ⟨b, hb⟩ hb') Γ₁
  refine ⟨Q.map continuous_subtype_val, ?_, fun t => (Q t).2, fun t ht => ?_⟩
  · have h1 : Γ₁.map continuous_subtype_val = γ₁ := by
      ext t
      rfl
    have h2 := hQh.map ⟨Subtype.val, continuous_subtype_val⟩
    exact hγ₁.trans (h1 ▸ h2)
  · obtain ⟨v, hv, hvq⟩ := ht
    exact hQ t ⟨v, hv, Subtype.ext hvq⟩

/-- **Representing an element of the fundamental group off a coordinate ball.**  Let
`φ : ℝ³ → M` be an open embedding into the interior of a connected manifold `M`.  Every element
of the fundamental group of `M` is represented by a closed curve through interior points which
misses the image of the closed ball of radius `r`. -/
theorem exists_representsLoop_isInteriorPoint_notMem [ConnectedSpace M]
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsOpenEmbedding φ)
    (hφi : ∀ q, I.IsInteriorPoint (φ q)) {r : ℝ} (hr : 0 ≤ r) {x : M}
    (g : FundamentalGroup M x) :
    ∃ d : C(Circle, M), RepresentsLoop g d ∧ (∀ z, I.IsInteriorPoint (d z)) ∧
      ∀ z, d z ∉ φ '' Metric.closedBall 0 r := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  -- a base point in the chart, outside the ball
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (r + 1) with hv
  have hvn : ‖v‖ = r + 1 := by
    rw [hv, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
  have hy : φ v ∉ φ '' Metric.closedBall 0 r := by
    rintro ⟨w, hw, hwv⟩
    rw [hφ.injective hwv, mem_closedBall_zero_iff, hvn] at hw
    linarith
  let p : Path x (φ v) := PathConnectedSpace.somePath x (φ v)
  -- a loop at the new base point in the class of `g`, pushed off the ball
  obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective
    (toPath (fundamentalGroupMulEquivOfPath p g))
  obtain ⟨q, hq, hqi, hqB⟩ := exists_path_homotopic_isInteriorPoint_notMem hφ hφi hr (hφi v)
    (hφi v) hy hy ℓ
  obtain ⟨d, hd⟩ := exists_circleMap q
  refine ⟨d, ?_, fun z => ?_, fun z => ?_⟩
  · have h1 : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk q)) d :=
      representsLoop_fromPath q d hd
    have h2 : fromPath (Path.Homotopic.Quotient.mk q) = fundamentalGroupMulEquivOfPath p g := by
      rw [← Path.Homotopic.Quotient.eq.2 hq, hℓ]
    rw [h2] at h1
    exact (representsLoop_mulEquivOfPath_iff p).1 h1
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hd]
    exact hqi t
  · obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
    rw [hd]
    exact hqB t

end Skein.Homotopy
