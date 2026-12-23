import Canon.Other.Proofs.Lemmas.LinearAlgebra.EvenUnimodular
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Reduction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HomologySphereDet
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentedExistence
import Canon.Other.Proofs.Manifold.Rokhlin

/-!
# The Rokhlin invariant of a homology sphere exists

Isotopies, surgeries on unknots and band slides lead from a presentation of a manifold to another
one and make every framing even. So an integral homology sphere has a presentation with even
unimodular linking matrix, and with it a Rokhlin invariant, as homeomorphisms give
diffeomorphisms.

## Main results

* `Canon.ClosedOrientedManifold.IsPresentedBy.exists_even_framings`
* `Canon.ClosedOrientedManifold.exists_isRokhlinInvariant`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {A B : SpatialFramedLink}

/-- Isotopic framed links present the same manifolds. -/
theorem IsPresentedBy.of_isIsotopicUnoriented (h : M.IsPresentedBy A)
    (hAB : A.IsIsotopicUnoriented B) : M.IsPresentedBy B :=
  let ⟨N, hN, hNM⟩ := h
  ⟨N, hN.of_isIsotopicUnoriented hAB.symm, hNM⟩

/-- A move that keeps the manifold of every pair of presentations keeps what is presented. -/
theorem IsPresentedBy.of_forall_areOrientedHomeomorphic (h : M.IsPresentedBy A)
    (hmove : ∀ X Y : ClosedOrientedManifold 3, A.IsSurgeryPresentation X.orientation →
      B.IsSurgeryPresentation Y.orientation →
      AreOrientedHomeomorphic X.orientation Y.orientation) : M.IsPresentedBy B :=
  let ⟨N, hN, hNM⟩ := h
  let ⟨P, hP⟩ := B.exists_isSurgeryPresentation
  ⟨P, hP, (hmove N P hN hP).symm.trans hNM⟩

/-- Surgery on an unknot framed `±1`, and its inverse, keep what is presented. -/
theorem IsPresentedBy.of_isFennRourkeMove (h : M.IsPresentedBy A)
    (hAB : A.IsFennRourkeMove B) : M.IsPresentedBy B :=
  h.of_forall_areOrientedHomeomorphic fun _ _ hX hY => hAB.areOrientedHomeomorphic hX hY

/-- A band slide keeps what is presented, as it keeps the surgery manifold. -/
theorem IsPresentedBy.of_isBandSlide (h : M.IsPresentedBy A) (hAB : A.IsBandSlide B) :
    M.IsPresentedBy B :=
  h.of_forall_areOrientedHomeomorphic fun _ _ hX hY =>
    SpatialFramedLink.IsKirbyEquivalent.areOrientedHomeomorphic
      (Relation.EqvGen.rel _ _ (.inr (.inr (.inr ⟨A, B,
        SpatialFramedLink.isIsotopicUnoriented_refl A, hAB,
        SpatialFramedLink.isIsotopicUnoriented_refl B⟩)))) hX hY

/-- A framed link leads to one with even framings that presents whatever it presents. -/
theorem IsPresentedBy.exists_even_framings (L : SpatialFramedLink) : ∃ L' : SpatialFramedLink,
      (M.IsPresentedBy L → M.IsPresentedBy L') ∧ ∀ k, Even (L'.linkingMatrix k k) :=
  SpatialFramedLink.exists_related_even_framings
    (R := fun A B => M.IsPresentedBy A → M.IsPresentedBy B)
    (fun h h' hA => h' (h hA))
    (fun h hA => hA.of_isIsotopicUnoriented h)
    (fun h => ⟨fun hA => hA.of_isFennRourkeMove (Or.inl h),
      fun hA => hA.of_isFennRourkeMove (Or.inr h)⟩)
    (fun h hA => hA.of_isBandSlide h)

/-- An integral homology sphere has a Rokhlin invariant. -/
theorem exists_isRokhlinInvariant (hM : IsIntegralHomologySphere M.carrier) :
    ∃ μ : ZMod 2, IsRokhlinInvariant M.orientation μ := by
  have := hM.connectedSpace
  obtain ⟨L₀, h₀⟩ := M.exists_isPresentedBy
  obtain ⟨L, hL, heven⟩ := IsPresentedBy.exists_even_framings (M := M) L₀
  obtain ⟨N, ⟨F, hLF, hF⟩, hNM⟩ := hL h₀
  have hFM : M.IsPresentedBy F :=
    ⟨N, ⟨F, SpatialFramedLink.isIsotopicUnoriented_refl F, hF⟩, hNM⟩
  have he : IntegralForm.IsEven F.linkingMatrix := by
    refine ⟨F.isSymm_linkingMatrix, fun i => ?_⟩
    obtain ⟨e, s, hs⟩ := hLF.exists_linkingMatrix_eq
    obtain ⟨k, rfl⟩ := e.surjective i
    rw [hs k k, Int.units_mul_self, Units.val_one, one_mul]
    exact heven k
  obtain ⟨μ, hμ⟩ := IntegralForm.exists_hasRokhlinValue he (hFM.isUnit_det hM)
  obtain ⟨φ, hφ⟩ := hNM.exists_diffeomorph
  obtain ⟨τ, ψ, σ, hτ, g⟩ := hF
  exact ⟨μ, F, ⟨τ, _, _, hτ, g.comp_diffeomorph φ hφ⟩, hμ⟩

end Canon.ClosedOrientedManifold

end
