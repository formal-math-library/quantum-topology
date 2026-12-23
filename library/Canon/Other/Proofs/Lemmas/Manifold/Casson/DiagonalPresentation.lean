import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Surgeries
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Matrix
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Smoothing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyEasyDirection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Assembly
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery

/-!
# Homology spheres are surgeries on algebraically split links

Every homology sphere is, up to orientation-preserving diffeomorphism, surgery on a framed link in
the sphere. Its linking matrix is unimodular, so blow-ups and handle slides lead to one whose
linking numbers vanish and whose framings are `±1`.
Kirby moves keep the surgery manifold, as slides are Fenn–Rourke equivalences.

## Main results

* `Canon.OrientedHomologySphere.exists_diagonal_integralSurgery`
* `Canon.OrientedHomologySphere.exists_splitLink_integralSurgery`
* `Canon.OrientedHomologySphere.exists_splitLink_framedSurgery`
-/

noncomputable section

open Matrix
open scoped Manifold ContDiff

namespace Canon

namespace OrientedHomologySphere

/-- Every homology sphere is exactly the surgery on a framed link whose linking matrix is diagonal
with entries `±1`. -/
theorem exists_diagonal_integralSurgery (M : OrientedHomologySphere) :
    ∃ (F : SpatialFramedLink) (g : Fin F.numComponents → ℤ), (∀ i, IsUnit (g i)) ∧
      F.linkingMatrix = diagonal g ∧
      F.toLink.IsIntegralSurgery F.framingNumber M.orientation := by
  have : ConnectedSpace M.carrier := M.isIntegralHomologySphere.connectedSpace
  obtain ⟨N, hN, hoff⟩ := exists_isSurgeryEquivalent_orientedSphereThree M.toClosedOrientedManifold
  obtain ⟨L₀, hL₀⟩ := hN.exists_isSurgeryPresentation
  obtain ⟨φ, hφ⟩ := hoff.symm.exists_diffeomorph
  have hL : L₀.IsSurgeryPresentation M.orientation := hL₀.map_diffeomorph φ hφ
  have hp : M.toClosedOrientedManifold.IsPresentedBy L₀ :=
    ⟨M.toClosedOrientedManifold, hL, AreOrientedHomeomorphic.refl _⟩
  obtain ⟨L₁, g, hK, hg, hdiag⟩ :=
    L₀.exists_isKirbyEquivalent_diagonal (hp.isUnit_det M.isIntegralHomologySphere)
  obtain ⟨Y, hY⟩ := L₁.exists_isSurgeryPresentation
  obtain ⟨f, hf⟩ := SpatialFramedLink.IsKirbyEquivalent.exists_diffeomorph (.symm _ _ hK) hY hL
  obtain ⟨F, hiso, hF⟩ := hY.map_diffeomorph f hf
  obtain ⟨e, s, hs⟩ := hiso.exists_linkingMatrix_eq
  refine ⟨F, g ∘ e.symm, fun i => hg _, ?_, hF⟩
  ext a b
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨k, rfl⟩ := e.surjective b
  rw [hs, hdiag]
  rcases eq_or_ne i k with rfl | hik
  · rw [diagonal_apply_eq, diagonal_apply_eq, Int.units_mul_self, Units.val_one, one_mul]
    simp
  · rw [diagonal_apply_ne _ hik, diagonal_apply_ne _ (e.injective.ne hik), mul_zero]

/-- Every homology sphere is exactly the integral surgery, with framings `±1`, on a link whose
linking numbers all vanish. -/
theorem exists_splitLink_integralSurgery (M : OrientedHomologySphere) :
    ∃ (L : Link) (f : Fin L.numComponents → ℤ),
      (∀ i j, ∀ h : i ≠ j, L.linkingNumber h = 0) ∧ (∀ i, IsUnit (f i)) ∧
        L.IsIntegralSurgery f M.orientation := by
  obtain ⟨F, g, hg, hdiag, hF⟩ := exists_diagonal_integralSurgery M
  refine ⟨F.toLink, F.framingNumber, fun i j hij => ?_, fun i => ?_, hF⟩
  · have h := congrFun (congrFun hdiag i) j
    rwa [SpatialFramedLink.linkingMatrix, dif_neg hij, diagonal_apply_ne _ hij] at h
  · have h := congrFun (congrFun hdiag i) i
    rw [SpatialFramedLink.linkingMatrix, dif_pos rfl, diagonal_apply_eq] at h
    exact h ▸ hg i

/-- Every homology sphere is surgery on an algebraically split unit-framed link in the sphere. -/
theorem exists_splitLink_framedSurgery (M : OrientedHomologySphere) :
    ∃ (d : ℕ) (τ : Fin d → Circle × ℂ → sphere.carrier),
      IsUnitFramedSplitLink sphere.orientation τ ∧
        IsFramedSurgery sphere.orientation M.orientation τ := by
  obtain ⟨F, g, hg, hdiag, hF⟩ := exists_diagonal_integralSurgery M
  obtain ⟨τ, hl, hsplit, hseifert, hs⟩ := SpatialFramedLink.exists_splitTubes hF hdiag
  refine ⟨F.numComponents, τ, ⟨hl, fun i => ⟨(hg i).unit, ?_⟩, hsplit⟩, hs⟩
  simp only [IsUnit.unit_spec]
  exact hseifert i

end OrientedHomologySphere

end Canon

end
