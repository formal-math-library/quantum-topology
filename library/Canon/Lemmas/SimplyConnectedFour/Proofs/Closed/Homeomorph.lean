/-
Homeomorphisms of closed four-manifolds with isometric forms.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Assembly
import Canon.Lemmas.SimplyConnectedFour.Proofs.Closed.DualSetting
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.DualSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemGood
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CrossesOnce

/-!
# Closed four-manifolds with isometric forms

## Main results

* `SimplyConnectedFour.exists_homeomorph_closed_of_isometry`: the homeomorphism.
-/

open Set Function Metric Topology SingularHomology AlgebraicTopology Manifold
open HandleCalculus.Wall
open TopManifold.SphereSurgery (exists_homeomorph_of_dual_systems)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- **Closed manifolds with isometric forms.** They are homeomorphic by a map which is somewhere
smooth and orientation preserving: they have surgeries to one manifold with dual spheres, which
are made to cross once off a point and then exchanged. -/
theorem exists_homeomorph_closed_of_isometry (X Y : ClosedFour) [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier]
    {P : LinearMap.BilinForm ℤ (H₂ X.carrier)} (hP : IsHomologyIntersectionForm X.orientation P)
    {Q : LinearMap.BilinForm ℤ (H₂ Y.carrier)} (hQ : IsHomologyIntersectionForm Y.orientation Q)
    (g : H₂ X.carrier ≃ₗ[ℤ] H₂ Y.carrier) (hg : ∀ x y, Q (g x) (g y) = P x y) :
    ∃ (f : X.carrier ≃ₜ Y.carrier) (x : X.carrier), MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) f x ∧
      X.orientation.PreservesAt Y.orientation f x := by
  obtain ⟨n, M, U, G, K, U', G', K', h, h', hdual⟩ := exists_dualSystems hP hQ g hg
  have := h.simplyConnectedSpace
  obtain ⟨R, hR, -⟩ := HandleCalculus.Wall.existsUnique_form M.orientation
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨x, hGO, hG'O, hA, hB⟩ := exists_point_off_systems h h'
  obtain ⟨ψ, C, hC, hCO, hψ, hc, hc', hoff⟩ := exists_crossesOnce (O := ({x}ᶜ : Set M.carrier))
    isOpen_compl_singleton
    (hasTameEnd_compl_singleton (J := 𝓡∂ 4) BoundarylessManifold.isInteriorPoint)
    h.isSphereTube h'.isSphereTube
    (fun j k hjk => (h.disjoint_spheres hjk).mono (image_subset_range ..) (image_subset_range ..))
    (fun j k hjk => (h'.disjoint_spheres hjk).mono (image_subset_range ..) (image_subset_range ..))
    hGO hG'O hA hB h.subsingleton_integralH1_compl_core h'.subsingleton_integralH1_compl_core
    hR hγ (hdual R hR γ hγ)
  obtain ⟨f, -, -, p, hp, hp'⟩ := exists_homeomorph_of_dual_systems h h' ψ hC.isClosed hψ
    (fun a => a.elim) (fun b => b.elim) (fun hu => hCO (hu ▸ mem_univ x) rfl)
    hc hc' hoff
  exact ⟨f, p, hp, hp'⟩

end SimplyConnectedFour
