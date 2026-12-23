/-
Any two parametrisations of neighbourhoods of points at infinity are related by a diffeomorphism.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Germ
import Canon.Manifold.Propagator

/-!
# Change of the point at infinity and of its parametrisation

By homogeneity and the disc theorem, two parametrisations of neighbourhoods of points at infinity
of a connected oriented three-manifold agree near the origin up to a diffeomorphism that preserves
orientation.

## Main result

* `Manifold.exists_diffeomorph_eventuallyEq_endParametrisation`.
-/

open Set Function Filter Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- A germ of space that preserves an orientation of the model has positive Jacobian. -/
theorem Orientation.det_fderiv_pos_of_preservesAt_ofModel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {f : E → E} {x : E}
    (h : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt (Orientation.ofModel 𝓘(ℝ, E) oE) f x) :
    0 < (fderiv ℝ f x).det := by
  obtain ⟨B₀, hB, hBo⟩ := h
  let B : E ≃ₗ[ℝ] E := B₀
  have hB' : (B : E →ₗ[ℝ] E) = (fderiv ℝ f x).toLinearMap := by
    ext v : 1
    exact (hB v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := f) (x := x)) v :)
  show 0 < LinearMap.det (fderiv ℝ f x).toLinearMap
  rw [← hB']
  exact (_root_.Orientation.map_eq_iff_det_pos oE B (Fintype.card_fin _)).1
    ((Orientation.reindex_finCongr_self _ _).symm.trans hBo)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M}

/-- **Change of the point at infinity and of its parametrisation.** On a connected oriented
three-manifold, for two end parametrisations `e` and `e'` there is an orientation-preserving
diffeomorphism `f` with `f (e w) = e' w` for all `w` near `0`. -/
theorem exists_diffeomorph_eventuallyEq_endParametrisation [PreconnectedSpace M]
    {e e' : EuclideanSpace ℝ (Fin 3) → M} (he : IsEndParametrisation o e)
    (he' : IsEndParametrisation o e') :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o f ∧ ∀ᶠ w in 𝓝 0, f (e w) = e' w := by
  obtain ⟨hl, -, hor⟩ := he
  obtain ⟨hl', hinj', hor'⟩ := he'
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_ball_self one_pos
  obtain ⟨φ, hφ, -, hφo, -⟩ := exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 3)
    (M := M) isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ (e 0)) (mem_univ (e' 0))
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e 0 := hl ⟨0, h0⟩
  let hloc := hl' ⟨0, h0⟩
  set G := hloc.localInverse ∘ φ ∘ e with hGdef
  have hG0 : G 0 = 0 := by
    show hloc.localInverse (φ (e 0)) = 0
    rw [hφ]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  -- the domain of the germ
  have hs : IsOpen (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      (φ ∘ e) ⁻¹' hloc.localInverse.source) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ isOpen_ball hloc.localInverse.open_source
    intro w hw
    exact (φ.continuous.continuousAt.comp (hl ⟨w, hw⟩).contMDiffAt.continuousAt).continuousWithinAt
  have h0U : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      (φ ∘ e) ⁻¹' hloc.localInverse.source := by
    refine ⟨h0, ?_⟩
    show φ (e 0) ∈ hloc.localInverse.source
    rw [hφ]
    exact hloc.localInverse_mem_source
  have hG : ContDiffOn ℝ ∞ G (ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩
      (φ ∘ e) ⁻¹' hloc.localInverse.source) := by
    refine contMDiffOn_iff_contDiffOn.1 (hloc.contmdiffOn_localInverse.comp ?_ fun w hw => hw.2)
    intro w hw
    exact ((φ.contMDiff.contMDiffAt.comp w (hl ⟨w, hw.1⟩).contMDiffAt)).contMDiffWithinAt
  have hev : e' ∘ G =ᶠ[𝓝 0] φ ∘ e := by
    filter_upwards [hs.mem_nhds h0U] with w hw
    exact hloc.localInverse_right_inv hw.2
  -- its Jacobian is positive, both parametrisations reversing the orientation
  have hφo' : (-o).PreservesAt (-o) φ (e 0) := Orientation.preserves_neg_neg_iff.2 (hφo o) (e 0)
  have hcomp : (Orientation.euclidean 3).PreservesAt (-o) (e' ∘ G) 0 := by
    refine (Orientation.PreservesAt.comp hφo' (hor 0 h0)
      (φ.contMDiff.mdifferentiable (by simp) _)
      (hd.contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq hev.symm
  have hG1 : (Orientation.euclidean 3).PreservesAt (Orientation.euclidean 3) G 0 := by
    refine Orientation.PreservesAt.of_comp_left (hor' (G 0) (by rw [hG0]; exact h0)) hcomp
      ?_ ((hG.contDiffAt (hs.mem_nhds h0U)).differentiableAt (by simp)).mdifferentiableAt
    rw [hG0]
    exact hloc.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨Θ, hΘ, -, hΘG⟩ := exists_supportedFamily_germ hs h0U hG hG0
    (Orientation.det_fderiv_pos_of_preservesAt_ofModel hG1) (R := 1) one_pos
  obtain ⟨Ψ, hΨ, hΨe⟩ := hΘ.exists_isPush (I := 𝓡 3) (o := -o)
    (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)
    (q := e') (W := ball 0 1) isOpen_ball
    (fun w hw => (hl' ⟨w, hw⟩).contMDiffAt.contMDiffWithinAt) hor' hinj'
  refine ⟨φ.trans Ψ.symm, ?_, ?_⟩
  · have hΨ' : o.Preserves o Ψ := Orientation.preserves_neg_neg_iff.1 hΨ.preserves
    exact (hΨ'.of_inverse Ψ.apply_symm_apply (Ψ.contMDiff.mdifferentiable (by simp))
      (Ψ.symm.contMDiff.mdifferentiable (by simp))).comp (hφo o)
        (Ψ.symm.contMDiff.mdifferentiable (by simp)) (φ.contMDiff.mdifferentiable (by simp))
  · filter_upwards [hev, hΘG, isOpen_ball.mem_nhds h0] with w hw hwΘ hwb
    show Ψ.symm (φ (e w)) = e' w
    have h1 : e' (G w) = φ (e w) := hw
    rw [← h1, ← hwΘ, ← hΨe w hwb, Ψ.symm_apply_apply]

end Manifold
