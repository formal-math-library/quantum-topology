/-
The framing vectors of embedded copies of `ℝ^m`.
-/
import Canon.Lemmas.Published5.CoordinateChange
import Canon.Lemmas.Published5.FramedFunction
import Canon.Lemmas.Published5.GraphFamily

/-!
# Framed functions and their graphs

A framed function on `ℝ^m` gives framing vectors at the points of every embedded copy of `ℝ^m`, for
example at the points of its graph.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {r m : ℕ}

/-- The framing vectors of a framed function lie in the kernel of its differential. -/
theorem fderiv_framingVector (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) (i : ℕ) : fderiv ℝ G.toFun y (G.framingVector y i) = 0 := by
  by_cases h : IsRegularPoint (𝓡 m) 𝓘(ℝ) G.toFun y
  · rw [G.framingVector_eq_zero fun h' => (h' h).elim]
    exact map_zero _
  · rw [G.fderiv_eq_zero_of_not_isRegularPoint h]
    rfl

/-- The differential of the graph is the inclusion of `ℝ^m` on the kernel of the differential of the
function. -/
theorem fderiv_graphMap_of_eq_zero {f : EuclideanSpace ℝ (Fin m) → ℝ} (hf : ContDiff ℝ ∞ f)
    {y u : EuclideanSpace ℝ (Fin m)} (hu : fderiv ℝ f y u = 0) :
    fderiv ℝ (graphMap r f) y u = graphBase r m u := by
  rw [fderiv_graphMap (hf.differentiable (by simp) _), hu, zero_smul, add_zero]

/-- The framing vectors of a framed function at the points of its graph. -/
theorem fderiv_graphMap_framingVector (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    fderiv ℝ (graphMap r G.toFun) y (G.framingVector y i) = graphBase r m (G.framingVector y i) :=
  fderiv_graphMap_of_eq_zero G.toFun.contMDiff.contDiff (fderiv_framingVector G y i)

/-- An embedding `γ` of `ℝ^m` gives coordinates at its points `γ y`, which take the framing vectors
of a framed function at `y`, as vectors at the origin, to their images under the differential of
`γ`. -/
theorem add_coordinates {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {γ : EuclideanSpace ℝ (Fin m) → V} (hγ : IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ γ)
    (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m))) (y : EuclideanSpace ℝ (Fin m)) :
    IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, V) ∞ (fun x => γ (y + x)) ∧ γ (y + 0) = γ y ∧
      (∀ᶠ u in 𝓝 (γ y), u ∈ range γ ↔ u ∈ range fun x => γ (y + x)) ∧
      ∀ i, fderiv ℝ γ y (G.framingVector y i) =
        fderiv ℝ (fun x => γ (y + x)) 0 ((G.translate y).framingVector 0 i) := by
  refine ⟨isSmoothEmbedding_comp_add hγ y, congrArg _ (add_zero y),
    Eventually.of_forall fun u => ⟨?_, ?_⟩, fun i => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x - y, congrArg γ (add_sub_cancel _ _)⟩
  · rintro ⟨x, rfl⟩
    exact mem_range_self _
  · rw [fderiv_comp_add_left, add_zero]
    exact congrArg (fderiv ℝ γ y) ((G.framingVector_translate y 0 i).trans (by rw [add_zero])).symm

/-- The coordinates on the graph of a framed function, with the height and the framing vectors in
them. -/
theorem graph_coordinates (G : FramedFunction (𝓡 m) (EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) :
    IsSmoothEmbedding (𝓡 m) 𝓘(ℝ, EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1))) ∞
        (fun x => graphMap r G.toFun (y + x)) ∧ graphMap r G.toFun (y + 0) = graphMap r G.toFun y ∧
      (∀ᶠ u in 𝓝 (graphMap r G.toFun y), u ∈ range (graphMap r G.toFun) ↔
        u ∈ range fun x => graphMap r G.toFun (y + x)) ∧
      (∀ x, graphMap r G.toFun (y + x) (Sum.inr (Fin.last m)) = (G.translate y).toFun x) ∧
      ∀ i, graphBase r m (G.framingVector (graphProj r m (graphMap r G.toFun y)) i) =
        fderiv ℝ (fun x => graphMap r G.toFun (y + x)) 0 ((G.translate y).framingVector 0 i) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    add_coordinates (isSmoothEmbedding_graphMap (r := r) G.toFun.contMDiff.contDiff) G y
  refine ⟨h1, h2, h3, fun x => graphMap_last, fun i => Eq.trans ?_ (h4 i)⟩
  exact (congrArg (fun x => graphBase r m (G.framingVector x i)) graphProj_graphMap).trans
    (fderiv_graphMap_framingVector G y i).symm

end Published5
