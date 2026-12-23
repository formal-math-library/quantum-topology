/-
Homeomorphisms of fillings with isometric forms.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.DoubleSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.RelativeDualSystems
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.SystemGood
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.CrossesOnce

/-!
# Fillings of a homology sphere with isometric forms

## Main results

* `SimplyConnectedFour.exists_homeomorph_outEnd_of_isometry`: a homeomorphism fixing the ends.
-/

open Set Function Metric Topology SingularHomology AlgebraicTopology Manifold
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

variable {B : BordismB.ClosedOrientedManifold 3}

/-- **Fillings with isometric forms.** Two simply connected fillings of an integral homology
sphere with isometric forms are homeomorphic by a map fixing the ends: they have surgeries to one
filling with dual spheres, which in the double are made to cross once and then exchanged. -/
theorem exists_homeomorph_outEnd_of_isometry
    {W W' : BordismB (BordismB.ClosedOrientedManifold.empty 3) B}
    [SimplyConnectedSpace W.carrier] [SimplyConnectedSpace W'.carrier]
    (hB : Manifold3.IsIntegralHomologySphere (𝓡 3) B.carrier)
    {P : LinearMap.BilinForm ℤ (H₂ W.carrier)} (hP : IsHomologyIntersectionForm W.orientation P)
    {Q : LinearMap.BilinForm ℤ (H₂ W'.carrier)} (hQ : IsHomologyIntersectionForm W'.orientation Q)
    (g : H₂ W.carrier ≃ₗ[ℤ] H₂ W'.carrier) (hg : ∀ x y, Q (g x) (g y) = P x y) :
    ∃ f : W.carrier ≃ₜ W'.carrier, ∀ b, f (W.outEnd b) = W'.outEnd b := by
  have : ConnectedSpace B.carrier := hB.2.2.2.2.1
  obtain ⟨n, M, U, G, K, U', G', K', h, h', hdual⟩ := exists_relativeDualSystems hB hP hQ g hg
  have := h.simplyConnectedSpace
  have := simplyConnectedSpace_double M
  obtain ⟨R, hR, -⟩ := HandleCalculus.Wall.existsUnique_form (BordismB.glue M M.reverse).orientation
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  have hd : ∀ {V : BordismB (BordismB.ClosedOrientedManifold.empty 3) B}
      {T : Fin n → CircleModel → V.carrier} {E : Fin n → SphereModel → M.carrier}
      {L : V.carrier → M.carrier}, IsSurgerySystem V M T E L →
      Pairwise (Disjoint on fun i => sphereCore (W := BordismB.glue M M.reverse)
        (BordismB.glueInl M M.reverse ∘ E i)) := fun hE i j hij => by
    show Disjoint (sphereCore (W := BordismB.glue M M.reverse) _)
      (sphereCore (W := BordismB.glue M M.reverse) _)
    rw [sphereCore_glueInl, sphereCore_glueInl]
    exact (disjoint_image_iff (BordismB.injective_glueInl M M.reverse)).2
      ((hE.disjoint_spheres hij).mono (range_subset_iff.2 fun s => mem_range_self _)
        (range_subset_iff.2 fun s => mem_range_self _))
  obtain ⟨ψ, C, hC, hCO, hψ, hc, hc', hoff⟩ := exists_crossesOnce (O := doubleInterior M)
    isOpen_doubleInterior
    (hasTameEnd_image_interior (𝓡∂ 4) (BordismB.continuous_glueInl M M.reverse)
      (BordismB.injective_glueInl M M.reverse))
    (fun i => (h.sphereTube i).isSphereTube_glueInl M.reverse)
    (fun j => (h'.sphereTube j).isSphereTube_glueInl M.reverse)
    (hd h) (hd h')
    (fun i => (h.sphereTube i).sphereCore_subset_doubleInterior)
    (fun j => (h'.sphereTube j).sphereCore_subset_doubleInterior)
    h.isSimplyConnected_interior_diff_double h'.isSimplyConnected_interior_diff_double
    (fun i => subsingleton_integralH1_compl_sphereCore_double M (h.sphereTube i)
      (h.isSimplyConnected_compl_core i))
    (fun j => subsingleton_integralH1_compl_sphereCore_double M (h'.sphereTube j)
      (h'.isSimplyConnected_compl_core j))
    hR hγ (fun i j => by
      rw [push₂_coreMap_glueInl, push₂_coreMap_glueInl]
      exact hdual R hR γ hγ i j)
  exact exists_homeomorph_of_double h h' ψ hC hCO hψ hc hc' hoff

end SimplyConnectedFour
