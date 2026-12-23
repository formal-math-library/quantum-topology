import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The torus is no sphere, disc or projective plane

No compact simply connected space is a local homeomorphic cover of the torus, so a torus is no
sphere, disc or projective plane.
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A compact simply connected space has no local homeomorphism to the torus. -/
theorem not_isLocalHomeomorph_torus {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] (f : X → Torus) :
    ¬ IsLocalHomeomorph f := fun hf => by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨s, hs⟩ := Circle.exp_surjective (f x₀).1
  obtain ⟨t, ht⟩ := Circle.exp_surjective (f x₀).2
  obtain ⟨g₁, ⟨-, hg₁⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts Circle.isCoveringMap_exp
    (⟨fun x => (f x).1, continuous_fst.comp hf.continuous⟩ : C(X, Circle)) x₀ s hs
  obtain ⟨g₂, ⟨-, hg₂⟩, -⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts Circle.isCoveringMap_exp
    (⟨fun x => (f x).2, continuous_snd.comp hf.continuous⟩ : C(X, Circle)) x₀ t ht
  let g : X → ℝ × ℝ := fun x => (g₁ x, g₂ x)
  have hg : Continuous g := by fun_prop
  have hexp : IsLocalHomeomorph (Prod.map Circle.exp Circle.exp) := fun q => by
    obtain ⟨e₁, h₁, he₁⟩ := isLocalHomeomorph_circleExp q.1
    obtain ⟨e₂, h₂, he₂⟩ := isLocalHomeomorph_circleExp q.2
    exact ⟨e₁.prod e₂, ⟨h₁, h₂⟩, funext fun x => Prod.ext (congr_fun he₁ x.1) (congr_fun he₂ x.2)⟩
  have hcomp : Prod.map Circle.exp Circle.exp ∘ g = f :=
    funext fun x => Prod.ext (congr_fun hg₁ x) (congr_fun hg₂ x)
  have hloc : IsLocalHomeomorph g :=
    IsLocalHomeomorph.of_comp (g := Prod.map Circle.exp Circle.exp) (hcomp.symm ▸ hf) hexp hg
  have hclopen : IsClopen (range g) := ⟨(isCompact_range hg).isClosed, hloc.isOpenMap.isOpen_range⟩
  refine noncompact_univ (ℝ × ℝ) ?_
  rw [← hclopen.eq_univ (range_nonempty g)]
  exact isCompact_range hg

theorem isEmpty_sphere_homeomorph_torus :
    IsEmpty (Torus ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun φ => by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact not_isLocalHomeomorph_torus _ φ.symm.isLocalHomeomorph⟩

theorem isEmpty_disc_homeomorph_torus :
    IsEmpty (Torus ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := ⟨fun φ => by
  have hc := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hc.contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hc.locallyPathConnectedSpace
  exact not_isLocalHomeomorph_torus _ φ.symm.isLocalHomeomorph⟩

theorem isEmpty_projectivePlane_homeomorph_torus : IsEmpty (Torus ≃ₜ RealProjectivePlane) :=
  ⟨fun φ => by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  exact not_isLocalHomeomorph_torus _
    (φ.symm.isLocalHomeomorph.comp RealProjectivePlane.isLocalHomeomorph_mk)⟩

end Canon
