/-
Isometries of forms read on bordisms with one outgoing end.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Bordism.OutEndEmbedding
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.SimplyConnectedFour.Proofs.Boundary.Reduction
import Canon.Lemmas.SimplyConnectedFour.Proofs.Forms.Unimodular

/-!
# Isometries of forms read on bordisms

Two simply connected four-manifolds bounded by homology spheres, a homeomorphism of their
boundaries preserving orientation and an isometry of their forms give two bordisms from the empty
manifold to one smooth homology sphere with isometric unimodular forms, such that a homeomorphism
of the bordisms fixing the end gives one of the manifolds extending the homeomorphism of the
boundaries.

## Main results

* `SimplyConnectedFour.exists_unimodular_form_bordism`: the form of such a bordism.
* `SimplyConnectedFour.exists_bordisms_of_isometry`: the two bordisms.
-/

open Set Function Topology AlgebraicTopology Manifold
open HandleCalculus.Wall (H₂)
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

/-- A simply connected bordism from the empty manifold to a homology sphere has exactly one
intersection form, and it is unimodular. -/
theorem exists_unimodular_form_bordism {B : BordismB.ClosedOrientedManifold 3}
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) B) [SimplyConnectedSpace W.carrier]
    (hB : Manifold3.IsIntegralHomologySphere (𝓡 3) B.carrier) :
    ∃ P : LinearMap.BilinForm ℤ (H₂ W.carrier),
      Manifold.IsHomologyIntersectionForm W.orientation P ∧
      (∀ P', Manifold.IsHomologyIntersectionForm W.orientation P' → P' = P) ∧
      Function.Bijective P := by
  have := hB.2.2.2.2.1
  have : PathConnectedSpace B.carrier :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) B.carrier
  have h1 : Subsingleton ((singularChainsOver ℤ B.carrier).homology 1) := hB.2.2.2.2.2
  have h2 := Forms.subsingleton_H₂_of_homologySphere hB B.orientation
  have hH : Subsingleton ((singularChainsOver ℤ W.carrier).homology 1) :=
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
  have hemb := BordismB.isEmbedding_outEnd W
  have hr : range W.outEnd = (𝓡∂ 4).boundary W.carrier :=
    (BordismB.boundary_eq_range_outEnd W).symm
  obtain ⟨P, hP, huniq⟩ := Forms.existsUnique_form hemb hr h1 h2 W.orientation
  exact ⟨P, hP, huniq, Forms.form_bijective hemb hr h1 h2 hH hP⟩

variable {X Y M N : Type}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SimplyConnectedSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SimplyConnectedSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) Y] [IsManifold (𝓡∂ 4) ∞ Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oX : Manifold.Orientation (𝓡∂ 4) X} {oY : Manifold.Orientation (𝓡∂ 4) Y}
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {i : M → X} {j : N → Y} {h : M ≃ₜ N}

/-- **The two bordisms.**  Manifolds with isometric forms and a homeomorphism of their boundaries
give bordisms from the empty manifold to one homology sphere with isometric forms; a homeomorphism
of these fixing the end gives one extending the given homeomorphism. -/
theorem exists_bordisms_of_isometry (hi : oM.IsBoundary i oX) (hj : oN.IsBoundary j oY)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (hh : oM.HomeomorphPreserves oN h)
    {P : LinearMap.BilinForm ℤ (H₂ X)} {Q : LinearMap.BilinForm ℤ (H₂ Y)}
    (hP : Manifold.IsHomologyIntersectionForm oX P)
    (hQ : Manifold.IsHomologyIntersectionForm oY Q)
    {φ : H₂ X ≃ₗ[ℤ] H₂ Y} (hφ : ∀ x y, Q (φ x) (φ y) = P x y) :
    ∃ (B : BordismB.ClosedOrientedManifold 3)
      (W W' : BordismB (BordismB.ClosedOrientedManifold.empty 3) B)
      (PW : LinearMap.BilinForm ℤ (H₂ W.carrier)) (QW : LinearMap.BilinForm ℤ (H₂ W'.carrier))
      (g : H₂ W.carrier ≃ₗ[ℤ] H₂ W'.carrier),
      SimplyConnectedSpace W.carrier ∧ SimplyConnectedSpace W'.carrier ∧
      Manifold3.IsIntegralHomologySphere (𝓡 3) B.carrier ∧
      Manifold.IsHomologyIntersectionForm W.orientation PW ∧ Bijective PW ∧
      Manifold.IsHomologyIntersectionForm W'.orientation QW ∧ Bijective QW ∧
      (∀ x y, QW (g x) (g y) = PW x y) ∧
      ∀ F : W.carrier ≃ₜ W'.carrier, (∀ b, F (W.outEnd b) = W'.outEnd b) →
        ∃ f : X ≃ₜ Y, ∀ m, f (i m) = j (h m) := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : CompactSpace N := h.compactSpace
  obtain ⟨B, W, W', ψ, ψ', ⟨e⟩, hψ, hψ', hext⟩ := exists_bordisms_of_isBoundary hi hj hh
  have hB : Manifold3.IsIntegralHomologySphere (𝓡 3) B.carrier :=
    hM.of_homeomorph_model (by simp) e
  have hW : SimplyConnectedSpace W.carrier :=
    ψ.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  have hW' : SimplyConnectedSpace W'.carrier :=
    ψ'.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨PW, hPW, -, hPWb⟩ := exists_unimodular_form_bordism W hB
  obtain ⟨QW, hQW, -, hQWb⟩ := exists_unimodular_form_bordism W' hB
  let a : H₂ W.carrier ≃ₗ[ℤ] H₂ X :=
    singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 ψ.toHomeomorph
  let b : H₂ W'.carrier ≃ₗ[ℤ] H₂ Y :=
    singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 ψ'.toHomeomorph
  have hPa : ∀ x y, P (a x) (a y) = PW x y := hPW.apply_map_diffeomorph hP ψ hψ
  have hQb : ∀ x y, Q (b x) (b y) = QW x y := hQW.apply_map_diffeomorph hQ ψ' hψ'
  refine ⟨B, W, W', PW, QW, (a.trans φ).trans b.symm, hW, hW', hB, hPW, hPWb, hQW, hQWb,
    fun x y => ?_, hext⟩
  refine (hQb _ _).symm.trans ((?_ : _ = P (a x) (a y)).trans (hPa x y))
  exact (congrArg₂ (fun u v => Q u v) (b.apply_symm_apply (φ (a x)))
    (b.apply_symm_apply (φ (a y)))).trans (hφ (a x) (a y))

end SimplyConnectedFour

end
