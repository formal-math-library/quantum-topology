/-
Lemmas only: boundary loops under a reparametrisation of curves.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# Boundary loops under reparametrisations

* `SkeinsOnBranes.NodalMap.mfderiv_triangular`: the differential of an orientation preserving map
  at a point taken to the boundary.
* `SkeinsOnBranes.boundarySpeed_comp_pos`: an orientation preserving map taking boundary to
  boundary keeps the direction of the boundary.
* `SkeinsOnBranes.IsBoundaryLoops.comp`: such a map, injective near the boundary and onto the
  boundary, carries boundary loops to boundary loops.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

namespace NodalMap

variable {u v : NodalMap E X} {ψ : u.carrier → v.carrier} {q : u.carrier}

/-- An orientation preserving map of surfaces has, at a point which it takes to the boundary, a
triangular differential with positive diagonal in the model half-planes. -/
theorem mfderiv_triangular (hψ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ q)
    (hp : u.orientation.PreservesAt v.orientation ψ q)
    (hψq : ψ q ∈ (𝓡∂ 2).boundary v.carrier)
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hD : D = mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ q) :
    D (EuclideanSpace.single 1 1) 0 = 0 ∧ 0 < D (EuclideanSpace.single 0 1) 0 ∧
      0 < D (EuclideanSpace.single 1 1) 1 := by
  obtain ⟨A, hA, hor⟩ := hp
  let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hTD : ∀ x, T x = D x := fun x => (hA x).trans (DFunLike.congr_fun hD x).symm
  -- vectors that do not point outward go to such vectors
  have hin (x : EuclideanSpace ℝ (Fin 2)) (hx : 0 ≤ x 0) : 0 ≤ D x 0 := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) v.carrier :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) v.carrier)
    rw [hD]
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := v.carrier) hψ hψq ?_
    have hr := extChartAt_target_subset_range q (mem_extChartAt_target (I := 𝓡∂ 2) q)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hx
  have h0 : D (EuclideanSpace.single 1 1) 0 = 0 := by
    refine le_antisymm ?_ (hin _ (by simp))
    have h := hin (-EuclideanSpace.single 1 1) (by simp)
    rw [map_neg] at h
    simpa using h
  have h1 := hin (EuclideanSpace.single 0 1) (by simp)
  have hdet : 0 < D.det := by
    rw [u.orientation_eq, v.orientation_eq] at hor
    have e : Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) T
        halfPlaneFrame.orientation = halfPlaneFrame.orientation :=
      (Manifold.Orientation.reindex_finCongr_self T.finrank_eq _).symm.trans hor
    have h := (Orientation.map_eq_iff_det_pos _ T (by simp)).1 e
    rwa [show D.det = LinearMap.det (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      from congrArg LinearMap.det (LinearMap.ext fun x => (hTD x).symm)]
  rw [Manifold.det_plane_eq_mul_of_apply_single_one_zero D h0] at hdet
  exact ⟨h0, lt_of_le_of_ne h1 fun h => by simp [← h] at hdet, pos_of_mul_pos_right hdet h1⟩

/-- Such a map takes vectors that point inward to such vectors. -/
theorem mfderiv_apply_zero_pos (hψ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ q)
    (hp : u.orientation.PreservesAt v.orientation ψ q)
    (hψq : ψ q ∈ (𝓡∂ 2).boundary v.carrier) {w : EuclideanSpace ℝ (Fin 2)} (hw : 0 < w 0) :
    0 < (show EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ q w) 0 := by
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ q
  obtain ⟨h0, h1, -⟩ := mfderiv_triangular hψ hp hψq (D := D) rfl
  have h2 : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have h3 : D w 0 = w 0 * D (EuclideanSpace.single 0 1) 0 := by
    nth_rewrite 1 [h2]
    rw [map_add, map_smul, map_smul]
    simp [h0]
  exact (mul_pos hw h1).trans_eq h3.symm

end NodalMap

/-- An orientation preserving map of surfaces carrying the boundary into the boundary keeps the
direction of the boundary. -/
theorem boundarySpeed_comp_pos {u v : NodalMap E X} {ψ : u.carrier → v.carrier}
    {γ : ℝ → u.carrier} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hγb : ∀ t, γ t ∈ (𝓡∂ 2).boundary u.carrier)
    {V : Set u.carrier} (hV : IsOpen V) (hγV : ∀ t, γ t ∈ V)
    (hψ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V)
    (hψb : ∀ t, ψ (γ t) ∈ (𝓡∂ 2).boundary v.carrier) {t : ℝ}
    (hpos : 0 < BorderedRiemannSurface.boundarySpeed γ univ t)
    (hp : u.orientation.PreservesAt v.orientation ψ (γ t)) :
    0 < BorderedRiemannSurface.boundarySpeed (ψ ∘ γ) univ t := by
  have hψd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ψ (γ t) :=
    ((hψ _ (hγV t)).contMDiffAt (hV.mem_nhds (hγV t))).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (γ t)
  set c := BorderedRiemannSurface.boundarySpeed γ univ t
  set c' := BorderedRiemannSurface.boundarySpeed (ψ ∘ γ) univ t
  -- the edge goes to the edge
  have he : c • D (EuclideanSpace.single 1 1) = c' • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    have h1 := mfderiv_boundary_curve (hψ.comp_contMDiff hγ hγV) hψb t
    rw [mfderiv_comp t hψd (hγ.mdifferentiableAt (by simp))] at h1
    exact ((map_smul D _ _).symm.trans (congrArg D (mfderiv_boundary_curve hγ hγb t)).symm).trans h1
  have h1 : D (EuclideanSpace.single 1 1) 1 * c = c' := by
    simpa [mul_comm] using congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) he
  rw [← h1]
  exact mul_pos (NodalMap.mfderiv_triangular hψd hp (hψb t) rfl).2.2 hpos

/-- Boundary loops carried by a reparametrisation over an open set around the boundary are
boundary loops. -/
theorem IsBoundaryLoops.comp {u v : NodalMap E X} {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) {V : Set u.carrier} (hV : IsOpen V)
    (hbV : (𝓡∂ 2).boundary u.carrier ⊆ V) {ψ : u.carrier → v.carrier}
    (hψ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ψ V) (hinj : InjOn ψ V)
    (hp : ∀ p ∈ V, u.orientation.PreservesAt v.orientation ψ p ∧
      (p ∈ (𝓡∂ 2).boundary u.carrier ↔ ψ p ∈ (𝓡∂ 2).boundary v.carrier))
    (honto : ∀ y ∈ (𝓡∂ 2).boundary v.carrier, ∃ q ∈ V, ψ q = y) :
    IsBoundaryLoops fun k => ψ ∘ γ k := by
  have hmem : ∀ k θ, γ k θ ∈ V := fun k θ => hbV ((hγ.1 k).2 θ).2.1
  refine ⟨fun k => ⟨hψ.comp_contMDiff (hγ.1 k).1 (hmem k), fun θ => ⟨?_, ?_, ?_⟩⟩, fun y hy => ?_⟩
  · exact congrArg ψ ((hγ.1 k).2 θ).1
  · exact (hp _ (hmem k θ)).2.1 ((hγ.1 k).2 θ).2.1
  · exact boundarySpeed_comp_pos (hγ.1 k).1 (fun t => ((hγ.1 k).2 t).2.1) hV (hmem k) hψ
      (fun t => (hp _ (hmem k t)).2.1 ((hγ.1 k).2 t).2.1) ((hγ.1 k).2 θ).2.2 (hp _ (hmem k θ)).1
  · obtain ⟨q, hq, rfl⟩ := honto y hy
    obtain ⟨kθ, ⟨hI, hkθ⟩, huniq⟩ := hγ.2 q ((hp q hq).2.2 hy)
    exact ⟨kθ, ⟨hI, congrArg ψ hkθ⟩, fun kθ' ⟨hI', hq'⟩ =>
      huniq kθ' ⟨hI', hinj (hmem _ _) hq hq'⟩⟩

end SkeinsOnBranes

end
