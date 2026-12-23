import Canon.Lemmas.MainEquivalence.ChainPoles.Proofs.ColourBounds
import Canon.Lemmas.MainEquivalence.DeepBundles.Proofs.LosingChains

/-!
# Actions of colours on sheaves that vanish on bundles of small degree

Let `M` be a maximal Levi subgroup of `G`. A colour acts on a sheaf on the stack of bundles for `G`
on a curve that vanishes at the bundles of small degree. At the chains whose last bundle comes from
a deep bundle for `M`, the kernel of the colour or the sheaf vanishes, unless the chain comes from
one for `M` that loses the degree of the colour.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_vanishesAt_of_mem_pointsOff`: the statement.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField DerivedGeometry
open ClassicalLanglands.BunG HopfAlgebra.BorelTorus InfinityCat LanglandsTheory LanglandsTheory.Hecke
open LanglandsSpectral LanglandsStatement LanglandsStatement.HeckeActionOperad
open LanglandsStatement.ModuleOperation MainEquivalence PositiveGradedBialgebra
open SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.LocalHecke SatakeTheory.MainEquivalence
open SatakeTheory.ModuleFibre SatakeTheory.Parabolic SatakeTheory.Tori SSet TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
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

/-- **The action of a colour vanishes off the chains of the Levi subgroup** that lose its degree,
over the deep bundles, on sheaves that vanish at the bundles of small degree. -/
theorem exists_forall_vanishesAt_of_mem_pointsOff {l : Λ →+ ℤ} {j₀ : b.support}
    (hl : l (D.P.root j₀) < 0) (hl' : ∀ j : b.support, j ≠ j₀ → l (D.P.root j) = 0)
    {L R : StackLine (bunStack X (leviGroup (innerAction D.torus) l))}
    {L₂ : StackLine (bunStack X (hopfGroup k H))}
    (i : StackLine.Iso (L.tensor (R.tensor R)) (L₂.pullback (bunHopfMap X
      (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l)))))
    {W : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction D.torus) l)} (hW : Module.finrank k W = 1)
    (hW' : ∀ v : W, W.coact v = v ⊗ₜ[k] Ideal.Quotient.mk _ ((V j₀).c 0 0))
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {χ : RatioFamily.{u, u + 1} L₂} {hχ : IsDetRatio χ}
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {m s : ℕ} {e : Fin (m + 1) → Fin s} {v₀ : partPoints
          (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X) (colourChain.{u} m) ⟶ moduleFamily k}
        {hv₀ : IsCorrespondenceSection
          (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)
          (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
          (moduleFamilyProj k) (colourChain.{u} m) v₀} {ν : b.support → Fin (m + 1) → ℤ},
        -- the poles of the colour
        (∀ (j) {K : Type u} [Field K] [IsAlgClosed K] {a : (labelsDisc hL m).obj}
          (_ : (labelsDisc hL m).p.obj a ≃+* K),
            ¬ VanishesAt (Prestack.sheafClass (labelsDiscSheaf hL hv₀)) a →
              ∀ p q, HasMovesLE hL (ν j) ((V j).c p q) a) →
        ∀ θ' : b.support → ℤ, θ' j₀ + 1 = θ j₀ + ∑ t, ν j₀ t →
          (∀ j ≠ j₀, θ j + ∑ t, ν j t ≤ θ' j) →
        ∀ {t : Prestack.SheafClasses (rootedTuples L₂ s).deRham},
          (∀ E : (rootedTuples L₂ s).obj, IsField ((rootedTuples L₂ s).p.obj E) →
            (∀ j, (restriction C E.fst.point).family.LineDegreeLE (V j).c δ (genus k F) (θ' j)) →
              VanishesAt t E) →
        ∀ z ∈ pointsOff ((losesDegreeι L e W (∑ t, ν j₀ t)).comp (twistedLifts i _)),
        IsField ((curveLifts i (toLastPart _)).p.obj z) →
        -- the last bundle is deep of type `θ`
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l), E = lastLift z →
          HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        VanishesAt (Prestack.sheafClass (labelsChainSheaf hG e hv₀)) z.fst ∨
          VanishesAt t ((labelsFirst L₂ e).obj z.fst) := by
  obtain ⟨N, hN⟩ := exists_forall_lineDegreeLE_of_mem_pointsOff (C := C) V hψ hδ hκ hκχ hH hD hb
    hl hl' i hW hW'
  refine ⟨N, fun θ d hθ m s e v₀ hv₀ ν hS θ' hθ₀ hθ' t ht z hz hf hdeep ↦
    or_iff_not_imp_left.2 fun hv ↦ ht _ (((labelsFirst L₂ e).w_obj z.fst).symm ▸ hf) ?_⟩
  refine hN θ d hθ (fun _ _ ↦ rfl) z hz hf hdeep (fun j ↦ ?_) θ' hθ₀ hθ'
  unfold ChainPolesLE liftedModification
  exact hasPolesLE_of_not_vanishesAt hL hG (fun _ ↦ rfl) (V j).isComatrix (hS j) hf hv
    (y := outerSlice z) rfl

end HopfAlgebra.CellDatum
