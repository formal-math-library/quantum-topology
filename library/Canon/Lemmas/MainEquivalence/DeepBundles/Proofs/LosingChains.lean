import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.LiftedChains
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LosingLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ReachedLabels

/-!
# Chains over deep bundles that do not lose a given degree

Let `M` be a maximal Levi subgroup of `G`. A colour acts on a chain of bundles for `G` on a curve
whose last bundle comes from a deep bundle for `M`. The poles of the chain are bounded by numbers at
the labels of the colour. If the chain does not come from a chain for `M` that loses the degree
given by the numbers for the root of `M`, then the first bundle has small degrees.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_lineDegreeLE_of_mem_pointsOff`: the statement.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands
open ClassicalLanglands.BunG HopfAlgebra.BorelTorus LanglandsTheory LanglandsTheory.BunPicard
open LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement LanglandsStatement.ModuleOperation
open MainEquivalence PositiveGradedBialgebra SatakeTheory SatakeTheory.HeckeKernel
open SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre SatakeTheory.Parabolic SatakeTheory.Tori
open TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor (invTransformation)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} [D.P.IsReduced] {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))
  {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hψ hδ hκ hκχ hH hD hb

/-- **Chains over deep bundles that do not come from the Levi subgroup** with a given loss of degree
have a first bundle of small degrees. -/
theorem exists_forall_lineDegreeLE_of_mem_pointsOff {l : Λ →+ ℤ} {j₀ : b.support}
    (hl : l (D.P.root j₀) < 0) (hl' : ∀ j : b.support, j ≠ j₀ → l (D.P.root j) = 0)
    {L R : StackLine (bunStack X (leviGroup (innerAction D.torus) l))}
    {L₂ : StackLine (bunStack X (hopfGroup k H))}
    (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l)))))
    {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction D.torus) l)} (hW : Module.finrank k W = 1)
    (hW' : ∀ v : W, W.coact v = v ⊗ₜ[k] Ideal.Quotient.mk _ ((V j₀).c 0 0)) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {m s : ℕ} {e : Fin (m + 1) → Fin s} {ν : b.support → Fin (m + 1) → ℤ}
        {p : b.support → Fin s → ℤ}, (∀ j t, p j t = ∑ a with e a = t, ν j a) →
        ∀ z ∈ pointsOff ((losesDegreeι L e W (∑ t, ν j₀ t)).comp (twistedLifts i _)),
        IsField ((curveLifts i (toLastPart _)).p.obj z) →
        -- the last bundle is deep of type `θ`
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l), E = lastLift z →
          HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        (∀ j, ChainPolesLE (p j) (V j).c z) →
        ∀ θ' : b.support → ℤ, θ' j₀ + 1 = θ j₀ + ∑ t, ν j₀ t →
          (∀ j ≠ j₀, θ j + ∑ t, ν j t ≤ θ' j) →
          ∀ j, (restriction C (firstBundle z)).family.LineDegreeLE (V j).c δ (genus k F)
            (θ' j) := by
  obtain ⟨N, hN⟩ := exists_forall_lineDegreeLE_or_liftsWithDegree (C := C) V hψ hδ hκ hκχ hH hD hb i
    hl hl'
  refine ⟨N, fun θ d hθ m s e ν p hν z hz hf hdeep hp θ' hθ₀ hθ' ↦ ?_⟩
  let ρ := mapOperation (colourAction.{u + 1} m e)
  have hν (j) : ∑ᶠ t ∈ (reachedNode ρ).punctured, p j t = ∑ a, ν j a :=
    finsum_reachedNode_colourAction (hν j)
  refine (hN θ d hθ (ρ := ρ) (fun a _ b _ ↦ Subsingleton.elim (α := Fin 1) a b) z hf hdeep p hp θ'
    (by rwa [hν]) fun j hj ↦ by rw [hν]; exact hθ' j hj).resolve_right fun ⟨y, hy, ⟨f⟩, hdeg⟩ ↦ ?_
  have : IsDomain (lastLift z).algebra := by
    change IsDomain ((rootedCurveFibre (L.tensor (R.tensor R)) (lastPart ρ)).p.obj z.snd)
    rw [z.base_eq]
    exact hf.isDomain
  obtain ⟨q, hq⟩ := exists_hasFibreDegree_of_isDomain (StatementNotions.isInvertible_of_rank_one
    (hW ▸ (lastLift z).torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle W))
  let g : (liftedLast i ρ).obj z ⟶ (cutTuple (L.tensor (R.tensor R)) (finish ρ)).obj y :=
    (liftedLast i ρ).map f ≫ (invTransformation
      (eqToHom (congrArg (cutTuple _) (start_lift_toLastPart ρ).symm) ≫
        cutTupleTransport (L.tensor (R.tensor R)) (toLastPart ρ) (GlobalCut.start _))).app y
  have h := hdeg hW hW' hq
  rw [hν] at h
  exact not_mem_pointsOff_losesDegree i hW _ f hy (hasFibreDegree_of_mapOver g.fst.point.torsor hq)
    h hz

end HopfAlgebra.CellDatum
