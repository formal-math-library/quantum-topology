/-
Changes of parameter of the boundary loops of a surface.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.OrientedSides
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# Two systems of boundary loops

Loops that run once through each boundary circle of a surface, with the surface on the left, are
determined up to their order and increasing changes of their parameters.

## Main results

* `SkeinsOnBranes.IsBoundaryLoops.exists_reparam`: the changes of parameter.
-/

open Set Function Skein Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}

/-- Boundary loops are embedded curves in the boundary. -/
theorem IsBoundaryLoops.isCoreSystem (hγ : IsBoundaryLoops γ) :
    letI := Manifold.BoundaryChart.boundaryChartedSpace 2 S
    haveI := Manifold.BoundaryChart.isManifold_boundary 2 S
    IsCoreSystem (𝓡 1) fun k θ => (⟨γ k θ, ((hγ.1 k).2 θ).2.1⟩ : (𝓡∂ 2).boundary S) := by
  let cs := Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have := Manifold.BoundaryChart.isManifold_boundary 2 S
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 2 S
  have hv : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ (Subtype.val : (𝓡∂ 2).boundary S → S) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal cs hcs
  have hs (k) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
      fun θ => (⟨γ k θ, ((hγ.1 k).2 θ).2.1⟩ : (𝓡∂ 2).boundary S) :=
    Manifold.contMDiff_of_comp_immersion hv (fun y v w h => by
      have h1 (v : EuclideanSpace ℝ (Fin 1)) := Manifold.BoundaryChart.mfderiv_subtypeVal cs hcs y v
      have h2 := (h1 v).symm.trans (Eq.trans h (h1 w))
      have h3 := Manifold.BoundaryChartChange.dropZero_insertZero (n := 2)
      exact (h3 v).symm.trans ((congrArg _ h2).trans (h3 w)))
      ((hγ.1 k).1.continuous.subtype_mk _) (hγ.1 k).1
  refine ⟨hs, fun k θ => Subtype.ext ((hγ.1 k).2 θ).1, fun k θ => ?_, fun i j s s' h => ?_,
    fun k θ => BoundarylessManifold.isInteriorPoint⟩
  · refine (injective_iff_map_eq_zero _).2 fun (v : ℝ) hv0 => ?_
    have h1 := mfderiv_comp θ (hv.mdifferentiableAt (by simp)) ((hs k).mdifferentiableAt (by simp))
    have h2 := mfderiv_boundary_curve (hγ.1 k).1 (fun u => ((hγ.1 k).2 u).2.1) θ
    let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 1) (𝓡∂ 2) (Subtype.val : (𝓡∂ 2).boundary S → S) ⟨γ k θ, ((hγ.1 k).2 θ).2.1⟩
    have h3 : (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ k) θ) v = 0 :=
      (DFunLike.congr_fun h1 v).trans ((congrArg D hv0).trans D.map_zero)
    rw [← mul_one v, ← smul_eq_mul, map_smul] at h3
    refine (smul_eq_zero.1 h3).resolve_right fun h4 => ?_
    have h5 := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) (h2.symm.trans h4)
    simp at h5
    exact ((hγ.1 k).2 θ).2.2.ne' h5
  · obtain ⟨hij, m, hm⟩ := hγ.eq_iff (congrArg Subtype.val h)
    exact ⟨hij, -m, by push_cast; linarith⟩

/-- **Two systems of boundary loops** of one surface differ by a bijection and increasing changes of
parameter. -/
theorem IsBoundaryLoops.exists_reparam (hγ : IsBoundaryLoops γ) (hγ' : IsBoundaryLoops γ') :
    ∃ (τ : Fin n' ≃ Fin n) (θ : Fin n' → ℝ → ℝ), (∀ j, ContDiff ℝ ∞ (θ j)) ∧
      (∀ j s, θ j (s + 1) = θ j s + 1) ∧ ∀ j s, 0 < deriv (θ j) s ∧ γ' j s = γ (τ j) (θ j s) := by
  let cs := Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have := Manifold.BoundaryChart.isManifold_boundary 2 S
  have hc := hγ.isCoreSystem
  have hc' := hγ'.isCoreSystem
  obtain ⟨τ, θ, hθ, hθ', hcomp, -⟩ := hc.exists_reparam hc' (by
    refine Eq.trans (b := univ) (eq_univ_of_forall fun p => ?_) (eq_univ_of_forall fun p => ?_).symm
    · obtain ⟨⟨k, t⟩, ⟨-, h⟩, -⟩ := hγ.2 p p.2
      exact mem_iUnion.2 ⟨k, t, Subtype.ext h⟩
    · obtain ⟨⟨k, t⟩, ⟨-, h⟩, -⟩ := hγ'.2 p p.2
      exact mem_iUnion.2 ⟨k, t, Subtype.ext h⟩)
  have he (j : Fin n') (s : ℝ) : γ' j s = γ (τ j) (θ j s) := congrArg Subtype.val (hcomp j s)
  have hpos (j : Fin n') (s : ℝ) : 0 < deriv (θ j) s := by
    have h1 := (hasDerivAt_boundarySpeed (hγ.1 (τ j)).1 (θ j s)).comp s
      ((hθ j).differentiable (by simp) s).hasDerivAt
    have h2 := ((hγ'.1 j).2 s).2.2
    rw [show γ' j = γ (τ j) ∘ θ j from funext (he j), BorderedRiemannSurface.boundarySpeed,
      derivWithin_univ] at h2
    exact pos_of_mul_pos_right (h1.deriv ▸ h2) ((hγ.1 (τ j)).2 (θ j s)).2.2.le
  refine ⟨τ, θ, hθ, fun j => ?_, fun j s => ⟨hpos j s, he j s⟩⟩
  refine add_one_of_strictMono (hθ j).continuous (strictMono_of_deriv_pos (hpos j)) (fun s => ?_)
    fun s s' ⟨k, hk⟩ => ?_
  · obtain ⟨-, m, hm⟩ := hγ.eq_iff ((he j (s + 1)).symm.trans (((hγ'.1 j).2 s).1.trans (he j s)))
    exact ⟨m, hm⟩
  · have hp : Function.Periodic (γ (τ j)) 1 := fun t => ((hγ.1 (τ j)).2 t).1
    obtain ⟨-, m, hm⟩ := hγ'.eq_iff (i := j) (j := j) (s := s') (t := s) (by
      rw [he, he, hk]
      simpa using hp.int_mul k (θ j s))
    exact ⟨m, hm⟩

end SkeinsOnBranes
