import Canon.Lemmas.MainEquivalence.DeepBundles.LeviParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviParts

/-!
# Half-twisted crystals extend from deep parts of a Levi subgroup

The bundles for the Levi subgroup of a torus that have a deep type, for any torus that is the one of
the root datum: half-twisted crystals on them extend to crystals for the group that vanish below the
stratum.

## Main result

* `HopfAlgebra.CellDatum.DeepTypes.eventually_exists_extension`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands CurveField Filter LanglandsStatement
open MainEquivalence SatakeTheory.MainEquivalence SatakeTheory.Parabolic SatakeTheory.Tori TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open SatakeTheory (StableHomotopy)

namespace HopfAlgebra.CellDatum.DeepTypes

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  {V : ∀ i : b.support, D.FundamentalRep b i (n i)} {q μ : Λ →+ ℤ} {j₀ : b.support}
  (θ : DeepTypes V q μ j₀) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  (h₀ : μ (D.P.root j₀) < 0) (h : ∀ j ∈ b.support, j ≠ j₀ → μ (D.P.root j) = 0)
  (hH : IsReductive k H) {τ : H →ₐc[k] AddMonoidAlgebra k Λ} (hτ : D.torus = τ)
  (hτ' : Minimal (IsOppositeBorelPair.IsTorus k) (RingHom.ker (τ : H →ₐ[k] AddMonoidAlgebra k Λ)))
  (R : RootDecomposition τ D.P)

include hψ hδ hH hτ' R in
/-- **Half-twisted crystals extend** from the bundles for the Levi subgroup that have the type `m`
to crystals that vanish below the stratum. -/
theorem eventually_exists_extension {ϑ : X.left.Modules}
    (hϑ : Scheme.Modules.IsLocallyFreeOfRank 1 ϑ)
    (hϑω : Nonempty (Scheme.Modules.tensorObj ϑ ϑ ≅ Scheme.canonicalBundle X.hom))
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    {N S : StackLine (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction τ) μ)))}
    (ε : (N.tensor (S.tensor S)).Iso (L.pullback (bunHopfMap X
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction τ) μ))))) :
    ∀ᶠ m in atTop, ∀ (s : ℤ) K,
      let R := (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
        (LeviTwist.halfTwistedAlong _ ε) ⋙ shiftFunctor _ s) ⋙ pullHalfTwisted (restrictPointsι _ _
          (θ.isOpenPart_leviPart C δ (genus k F) m hτ h₀ h).of_hom) (.refl _)
      ∃ A, vanishingHalfTwisted L (θ.below C δ (genus k F) m) A ∧ Nonempty (R.obj A ≅ K) ∧
        ∀ A', vanishingHalfTwisted L (θ.below C δ (genus k F) m) A' →
          ∀ f : R.obj A' ⟶ R.obj A, ∃ g, R.map g = f := by
  subst hτ
  refine (θ.eventually_exists_halfTwistedAlong_iso hψ hδ h₀
    (fun j hj ↦ h j j.2 fun h ↦ hj (Subtype.ext h)) (κ := Fin.elim0) (χ := Fin.elim0)
    (fun a ↦ a.elim0) (fun a ↦ a.elim0) hH R (P := R.toBorelTorus hτ' b) rfl hϑ hϑω hL ε).mono
      fun m hm s K ↦ ?_
  obtain ⟨A, hA, hK, h⟩ := hm s (θ.isOpenPart_leviPart C δ (genus k F) m rfl h₀ h).of_hom K
  exact ⟨A, hA, hK, fun A' hA' ↦ (h A' hA').2⟩

end HopfAlgebra.CellDatum.DeepTypes

end
