import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Chains of stages in the three-sphere

An open set of the three-sphere that misses a point is read in space by the stereographic
projection from that point, so chains of stages in it are finite.

## Main results

* `Canon.Chartwise.not_forall_isStageChain_of_notMem`
-/

noncomputable section

open Set Metric Function Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

/-- In an open set of the three-sphere that misses a point and whose spheres bound balls no
sequence of sides gives chains of every length. -/
theorem not_forall_isStageChain_of_notMem {O : Set SphereThree} {p : SphereThree} (hO : IsOpen O)
    (hp : p ∉ O) (hB : SpheresBoundBalls O) (s : ℕ → SphereThree → ℝ)
    (g : ℕ → SphereThree → Circle) : ¬ ∀ n, IsStageChain O s g n := fun hall => by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  set e := stereographic' 3 p
  have het : e.target = univ := stereographic'_target p
  have hv : ∀ v, v ∈ e.target := fun v => het.symm ▸ mem_univ v
  have hatlas : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ SphereThree := by
    refine IsManifold.subset_maximalAtlas ?_
    rw [show e = chartAt (EuclideanSpace ℝ (Fin 3)) (-p) from
      (show stereographic' 3 p = stereographic' 3 (- -p) by rw [neg_neg]).trans rfl]
    exact chart_mem_atlas _ _
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ e.symm univ :=
    het ▸ contMDiffOn_symm_of_mem_maximalAtlas hatlas
  have hOe : O ⊆ e.source := fun x hx =>
    (stereographic'_source p).symm.subset fun hxp : x = p => hp (hxp ▸ hx)
  have hCO := (hall 0).zero_subset
  obtain ⟨K, hK, hzK, hKO, hKB⟩ := exists_complex_around
    (((hall 0).isCompactSide 0 le_rfl).isCompact.image_of_continuousOn
      (e.continuousOn.mono (hCO.trans hOe)))
    (e.isOpen_image_of_subset_source hO hOe) (image_mono hCO)
  have hKO' : e.symm '' K.space ⊆ O := (image_mono hKO).trans
    (e.toPartialEquiv.symm_image_image_of_subset_source hOe).subset
  refine not_forall_isStageChain_of_isMesh (K := K) (φ := e.symm) hO hB ?_ hKO' ?_ s g ?_ hall
  · exact
      { finite := hK
        injOn := fun x _ y _ hxy => (e.right_inv (hv x)).symm.trans
          ((congrArg e hxy).trans (e.right_inv (hv y)))
        contMDiffOn := ⟨univ, isOpen_univ, subset_univ _, hsm⟩
        injective_mfderiv := fun _ _ x _ w _ hw => by
          have h1 := (contMDiffAt_of_mem_maximalAtlas hatlas
            (e.map_target (hv x))).mdifferentiableAt (show (∞ : ℕ∞ω) ≠ 0 by simp)
          have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) e.symm x :=
            (hsm.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
          have h3 := mfderiv_comp x h1 h2
          rw [show e ∘ e.symm = id from funext fun y => e.right_inv (hv y), mfderiv_id] at h3
          have h4 := DFunLike.congr_fun h3 w
          exact h4.trans ((congrArg _ hw).trans (mfderiv _ _ _ _).map_zero) }
  · intro B hBc hBO hfr x hx
    have hBe : B ⊆ e.source := hBO.trans hOe
    have hBi := hBc.image_of_continuousOn (e.continuousOn.mono hBe)
    refine ⟨e x, hKB (e '' B) hBi (image_mono hBO) ?_ (mem_image_of_mem e hx),
      e.left_inv (hBe hx)⟩
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hBi.isClosed.frontier_subset hy
    have hzfr : z ∈ frontier B := ⟨subset_closure hz, fun hint => hy.2 <| mem_interior.2
      ⟨e '' interior B, image_mono interior_subset,
        e.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hBe),
        mem_image_of_mem e hint⟩⟩
    obtain ⟨v, hvK, hvz⟩ := hfr hzfr
    rw [← hvz, e.right_inv (hv v)]
    exact hvK
  · intro x hx
    refine mem_interior.2 ⟨e.symm '' interior K.space, image_mono interior_subset, ?_, e x,
      hzK (mem_image_of_mem e hx), e.left_inv (hOe (hCO hx))⟩
    exact e.symm.isOpen_image_of_subset_source isOpen_interior fun v _ => hv v

end Canon.Chartwise

end
