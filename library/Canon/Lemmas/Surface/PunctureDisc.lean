/-
Coordinates about a point that preserve an orientation.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Surface.TypeCircle
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# An oriented disc about a point

Every point of an oriented surface is the centre of coordinates that preserve the orientation
there, and the unit circle of such coordinates lies in the punctured surface.

## Main results

* `Surface.PunctureMarking.exists_preservesAt_disc`.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface.PunctureMarking

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Every point of an oriented surface is the centre of coordinates that preserve the orientation
there, with a boundary circle in the punctured surface. -/
theorem exists_preservesAt_disc [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) (p : S) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → S) (c : C(Circle, ({p}ᶜ : Set S))),
      IsOpenEmbedding D ∧ D 0 = p ∧ (Manifold.Orientation.euclidean 2).PreservesAt o D 0 ∧
        ∀ z, (c z : S) = D (circlePlane z) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) p
  set a := e p
  have hpe : p ∈ e.source := mem_chart_source _ p
  obtain ⟨R, hR, hRe⟩ := Metric.isOpen_iff.1 e.open_target a (e.map_source hpe)
  set u := OpenPartialHomeomorph.univBall a R
  let T := u.trans e.symm
  have hu0 : u 0 = a := by simp [u]
  have humem : ∀ v, u v ∈ e.target := fun v => hRe (by
    have h := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target a hR] at h)
  have hTs : T.source = univ := eq_univ_of_forall fun v => ⟨by simp [u], humem v⟩
  have hT0 : T 0 = p := by simp [T, hu0, a, e.left_inv hpe]
  have hud : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
  have hTd : MDifferentiableAt (𝓡 2) (𝓡 2) T 0 := by
    have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (u 0) :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ p) (humem 0)
    exact h1.comp 0 ((hud.differentiable (by simp)) 0).mdifferentiableAt
  have hinj : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) T 0) := by
    have hcomp : (u.symm ∘ e) ∘ T =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin 2))] id :=
      Eventually.of_forall fun v => by
        simp only [Function.comp_apply, T, OpenPartialHomeomorph.coe_trans]
        rw [e.right_inv (humem v), u.left_inv (by simp [u])]
        rfl
    have hus : MDifferentiableAt (𝓡 2) (𝓡 2) u.symm (e (T 0)) := by
      rw [hT0]
      refine DifferentiableAt.mdifferentiableAt ?_
      refine ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).differentiableOn
        (by simp)).differentiableAt (isOpen_ball.mem_nhds ?_)
      exact mem_ball_self hR
    have hed : MDifferentiableAt (𝓡 2) (𝓡 2) e (T 0) :=
      mdifferentiableAt_atlas (chart_mem_atlas _ p) (by rw [hT0]; exact hpe)
    have h : Function.LeftInverse (mfderiv (𝓡 2) (𝓡 2) (u.symm ∘ e) (T 0))
        (mfderiv (𝓡 2) (𝓡 2) T 0) := fun v => by
      have h1 := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 2)) (hus.comp _ hed) hTd
      rw [hcomp.mfderiv_eq, mfderiv_id] at h1
      exact (congrArg (fun L => L v) h1).symm
    let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) T 0
    have hi : Function.Injective M := h.injective
    exact ⟨h.injective, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hi⟩
  have mkCircle : ∀ D : EuclideanSpace ℝ (Fin 2) → S, IsOpenEmbedding D → D 0 = p →
      ∃ c : C(Circle, ({p}ᶜ : Set S)), ∀ z, (c z : S) = D (circlePlane z) := fun D hD h0 =>
    ⟨⟨fun z => ⟨D (circlePlane z), fun h => by
      rw [mem_singleton_iff, ← h0] at h
      have := norm_circlePlane z
      rw [hD.injective h, norm_zero] at this
      exact zero_ne_one this⟩,
      (hD.continuous.comp continuous_circlePlane).subtype_mk _⟩, fun _ => rfl⟩
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2) o hinj with
    h | h
  · obtain ⟨c, hc⟩ := mkCircle T (T.isOpenEmbedding hTs) hT0
    exact ⟨T, c, T.isOpenEmbedding hTs, hT0, h, hc⟩
  · let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)
    let L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      L.toContinuousLinearEquiv
    have hdet : LinearMap.det (L' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) < 0 := by
      rw [← LinearMap.det_toMatrix (PiLp.basisFun 2 ℝ (Fin 2)), Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, L', L, PiLp.basisFun_repr, PiLp.basisFun_apply]
    have hL := Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg
      (o := Manifold.Orientation.euclidean 2) (o₂ := Manifold.Orientation.euclidean 2)
      (f := L) (x := 0) rfl rfl
      (D := L') (by rw [mfderiv_eq_fderiv]; exact L'.hasFDerivAt.fderiv) hdet
    have hemb : IsOpenEmbedding (T ∘ L) :=
      (T.isOpenEmbedding hTs).comp L.toHomeomorph.isOpenEmbedding
    have h0 : (T ∘ L) 0 = p := by simp [hT0]
    obtain ⟨c, hc⟩ := mkCircle _ hemb h0
    refine ⟨T ∘ L, c, hemb, h0, ?_, hc⟩
    exact Manifold.Orientation.PreservesAt.comp (g := T) (f := L)
      (by rw [map_zero]; exact h.of_neg_right) hL (by rw [map_zero]; exact hTd)
      (L'.differentiableAt.mdifferentiableAt)

end Surface.PunctureMarking

end
