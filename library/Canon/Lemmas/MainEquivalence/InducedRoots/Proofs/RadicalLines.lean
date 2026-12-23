import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.DetLine
import Canon.Lemmas.SatakeTheory.Tori.BundleCoordinates
import Canon.MainEquivalence.RadicalLine

/-!
# Determinant lines and the line of the unipotent radical

Let `M` be a Levi subgroup of a reductive group `G`.  On the stack of `M`-bundles on a curve the
determinant line of `G` is that of `M` times the square of the determinant line of the unipotent
radical, twisted by a square root of the canonical bundle.

## Main results

* `MainEquivalence.exists_adjoint_iso_radicalRep`: the Lie algebra of `G` as a representation.
* `MainEquivalence.nonempty_tensor_radicalLine_iso`: the determinant lines on the stack of
  `M`-bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open PositiveGradedBialgebra SatakeTheory.Parabolic LanglandsTheory.BunPicard MainEquivalence.LeviTwist
open SatakeTheory.Tori (bunHopfMap)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H H' Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [ConnectedSpace (PrimeSpectrum H')]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  (hH : IsReductive k H) (P : BorelTorus k H Λ) {θ : C.left.Modules}
  (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))

include hH in
/-- The Lie algebra of a reductive group as a representation of a Levi subgroup. -/
theorem exists_adjoint_iso_radicalRep {l : Λ →+ ℤ} {π : H →ₐc[k] H'}
    (hπ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0)
    (hinj : Function.Injective (PointDerivation.map π))
    (hrange : ∀ ξ, ξ ∈ idealLie k (fixedIdeal (innerAction P.torus) l) ↔
      ∃ η, PointDerivation.map π η = ξ) :
    ∃ N' : FDComod.{u, u} k H', Nonempty (N' ≅ FDComod.dual (radicalRep _ hπ fun _ h => h)) ∧
      Nonempty ((adjointComodule k H).restrict π.toCoalgHom ≅ FDComod.prod (adjointComodule k H')
        (FDComod.prod (radicalRep (innerAction P.torus) hπ fun _ h => h) N')) := by
  obtain ⟨B, hB0, -, hB⟩ := exists_lieInvariantForm hH
  obtain ⟨ι, _, R, F, -, -⟩ := P.exists_rootDecomposition hH
  exact ⟨_, nonempty_opposite_iso hB F hB0 hπ,
    ⟨(FDComod.isoOfBijective _ (bijective_sumMap _ hπ hinj hrange)).symm⟩⟩

include hH hθω in
/-- **The determinant lines of a group and of a Levi subgroup** on the bundles of the Levi
subgroup. -/
theorem nonempty_tensor_radicalLine_iso {l : Λ →+ ℤ} {π : H →ₐc[k] H'}
    (hπ : ∀ a ∈ fixedIdeal (innerAction P.torus) l, π a = 0)
    (hinj : Function.Injective (PointDerivation.map π))
    (hrange : ∀ ξ, ξ ∈ idealLie k (fixedIdeal (innerAction P.torus) l) ↔
      ∃ η, PointDerivation.map π η = ξ) {L : StackLine (bunStack C (hopfGroup k H))}
    {L' : StackLine (bunStack C (hopfGroup k H'))} (hL : IsDetLine L) (hL' : IsDetLine L') :
    Nonempty (StackLine.Iso (L'.tensor ((radicalLine _ hπ hθ).tensor (radicalLine _ hπ hθ)))
      (L.pullback (bunHopfMap C π))) := by
  obtain ⟨N', ⟨e'⟩, ⟨e⟩⟩ := exists_adjoint_iso_radicalRep hH P hπ hinj hrange
  have hO : (Scheme.Modules.structureModule C.left).IsVectorBundle :=
    Scheme.Modules.isVectorBundle_of_frames fun _ =>
      ⟨⊤, trivial, 1, _, Scheme.Modules.isFrame_structureModule (X := C.left) ⊤⟩
  have h₁ := Bun.isLineBundle_detAdjoint H C
  have h₂ := Bun.isLineBundle_detAdjoint H' C
  have hM := Bun.isLineBundle_normalisedDet (C := C)
    (radicalRep (innerAction P.torus) hπ fun _ h => h) hθ.isVectorBundle
  have h := (inducedPullback_class_normalisedDet (C := C) hO π _).trans
    (class_normalisedDet_eq_mul e e' hO hθ hθω)
  have hT := h₂.tensor (hM.tensor hM)
  have hc : hT.class = h₂.class * (hM.class * hM.class) :=
    (hT.class_eq_mul h₂ (hM.tensor hM) (Iso.refl _)).trans
      (congrArg (h₂.class * ·) ((hM.tensor hM).class_eq_mul hM hM (Iso.refl _)))
  obtain ⟨j⟩ := (StackModule.IsLineBundle.class_eq_iff _ hT).1
    ((inducedPullback_class π h₁).symm.trans (h.trans hc.symm))
  obtain ⟨i₁⟩ := nonempty_iso_sectionsLine hL h₁
  obtain ⟨i₂⟩ := nonempty_iso_sectionsLine hL' h₂
  exact ⟨(i₂.tensor (sectionsTensorIso hM hM)).trans ((sectionsTensorIso h₂ (hM.tensor hM)).trans
    ((sectionsIso _ _ j.symm).trans ((sectionsPullbackIso π h₁).symm.trans (i₁.symm.pullback _))))⟩

end MainEquivalence
