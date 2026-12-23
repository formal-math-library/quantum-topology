import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.MainEquivalence.DeepBundles.SourceBounds
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SlicePoles
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.StepLabelSums
import Canon.Lemmas.MainEquivalence.Isogeny.LastParts
import Canon.Lemmas.MainEquivalence.Truncation.GenericPoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleSections

/-!
# Degrees of the first bundle of a chain

The first bundle of a chain over a part is a modification of the last one. If the last bundle is
deep and its highest weights have bounded degrees, then so have those of the first bundle: the
bounds grow by the orders of the poles.

A chain over a field comes from a family of chains over a domain of finite type, where the poles are
the same. Bounds are open conditions, so it is enough to look at a rational point of the domain.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_lineDegreeLE_push`: rational points of families.
* `HopfAlgebra.CellDatum.exists_forall_lineDegreeLE_stepChain`: chains over fields.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory TensorProduct
open ClassicalLanglands CurveField DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
  LanglandsSpectral LanglandsStatement MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] [Module.Finite ℤ Λ] [Module.Free ℤ Λ]
  {D : CellDatum k H ι Λ Y} {b : D.P.Base} [Field F] [Algebra k F] [IsCurveField k F]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  (hH : IsReductive k H) {P : BorelTorus k H Λ} (hD : D.torus = P.torus)
  (hb : P.positiveRoots = D.P.root '' {i | b.IsPos i}) [D.P.IsReduced] {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

include hψ hH hD hb hδ

/-- **Bounds for the degrees of a modification** of a family of deep bundles, at its rational
points. -/
theorem exists_forall_lineDegreeLE_push :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] {R A : Type u} [CommRing R] [Algebra k R] [CommRing A]
        [Algebra k A] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
        {Q : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
        (m : Modification A x Q) {E : BunPoint X (hopfGroup k H)}
        (v : (⟨.of k R, Q⟩ : BunPoint X (hopfGroup k H)) ⟶ E) (r : E.algebra →ₐ[k] A),
        r.comp v.map.hom = m.map →
        (∀ i, (restriction C E).family.LineDegreeLE (V i).c δ (genus k F) (θ i)) →
        ∀ (e : A →ₐ[k] k) (i) {a : I → ℤ}, HasPolesLE a (V i).c m.off →
          ∀ t : ℤ, θ i + ∑ j, a j ≤ t →
            (restriction C ⟨.of k k, (m.push e).source⟩).family.LineDegreeLE (V i).c δ
              (genus k F) t := by
  obtain ⟨N, hN⟩ := exists_forall_lineDegreeLE_source hψ hH hD hb V hδ (r := 0)
    (κ := Fin.elim0) (χ := Fin.elim0) (fun a ↦ a.elim0) (fun a ↦ a.elim0)
  refine ⟨N, fun θ hθ I _ R A _ _ _ _ x Q m E v r hr hE e i a ha t ht ↦ ?_⟩
  let E' : BunPoint X (hopfGroup k H) :=
    ⟨.of k k, E.torsor.pullback (X ◁ testHom (CommAlgCat.ofHom (e.comp r)))⟩
  let q : E ⟶ E' := ⟨CommAlgCat.ofHom (e.comp r), .ofPullback E.torsor _⟩
  have h (i) : (restriction C E').family.LineDegreeLE (V i).c δ (genus k F) (θ i) :=
    (isOpenPart_cohomologyLE (V i).isComatrix _ _ C).of_hom q (hE i)
  exact hN θ Fin.elim0 hθ (m.push e) (v := v ≫ q) (e := AlgHom.id k k) Function.bijective_id
    (congrArg e.comp hr) ⟨h, fun a ↦ a.elim0, fun a ↦ a.elim0⟩ i
    (ha.of_isPush (V i).isComatrix (Modification.isPush_push m e)) (θ i) t (by omega) (h i) ht

/-- **Bounds for the degrees of the first bundle of a chain** whose last bundle is deep. -/
theorem exists_forall_lineDegreeLE_stepChain :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {ρ : ModuleOperation.{u + 1}} (_ : ρ.actingInputs.Subsingleton)
        {v : (curveFibre X (hopfGroup k H) (lastPart ρ)).obj} (_ : _root_.IsReduced v.1.algebra)
        (y : (sliceTotal (curveTransport X (hopfGroup k H) (toLastPart ρ)) v).obj),
        IsField (stepChain y).1.algebra →
        (∀ i, (restriction C (stepBundle v)).family.LineDegreeLE (V i).c δ (genus k F) (θ i)) →
        ∀ p : b.support → Fin (lastPart ρ).tgt.size → ℤ,
          (∀ j, HasPolesLE (fun s ↦ p j (stepLabel (reachedNode ρ) v s)) (V j).c
            (stepModification rfl (isLeastOverStart_reachedNode ρ).start_le y).off) →
        ∀ θ' : b.support → ℤ, (∀ j, θ j + ∑ᶠ t ∈ (reachedNode ρ).punctured, p j t ≤ θ' j) →
          ∀ j, (restriction C
            ((cutFunctor (GlobalCut.start ρ)).obj (stepChain y))).family.LineDegreeLE (V j).c δ
              (genus k F) (θ' j) := by
  obtain ⟨N, hN⟩ := exists_forall_lineDegreeLE_push hψ hH hD hb V hδ
  refine ⟨N, fun θ hθ ρ hρ v hv y hy hvθ p hp θ' hθ' j ↦ ?_⟩
  let T := curveTransport X (hopfGroup k H) (toLastPart ρ)
  have ho := isNodeExtension_toLastPart ρ hρ
  have hR := isLeastOverStart_reachedNode ρ
  have := hy.isDomain
  obtain ⟨d, ⟨m⟩, hd, hd'⟩ := exists_descended_curveFibre_of_no_acting hH
    (SatakeTheory.ModuleFibre.isIdle_identityOperation ρ.tgt) v hv
  obtain ⟨w, ⟨φ⟩, hw, -⟩ := (isUniversallyLeftAdjointable_stepSliceMap_and_descended hH
    hR.inputs_eq_empty hR.start_le
    (fun _ y y' e _ h ↦ existsUnique_hom_of_isPush_stepModification ho _ _ y y' e h)
    (fun v A hA M ↦ exists_stepModification_of_chains (v := v) hR.inputs_eq_empty hR.start_le
      (fun b _ S s ↦ exists_chain_over_node ho hR b S s) A hA M) d hd hd').2
        ⟨y.1, m ≫ y.2⟩ (inferInstanceAs (_root_.IsReduced (stepChain y).1.algebra))
  let last : (sliceTotal T d).toBasedCategory ⥤ᵇ (bunStack X (hopfGroup k H)).toBasedCategory :=
    ((ClassicalPrestack.elementsProj _ _).comp T).comp (cutFunctor (GlobalCut.start (lastPart ρ)))
  have hB (t : ℤ) (i) : (bunStack X (hopfGroup k H)).IsOpenPart
      fun E : BunPoint X (hopfGroup k H) ↦ (restriction C E).family.LineDegreeLE (V i).c δ
        (genus k F) t := isOpenPart_cohomologyLE (V i).isComatrix _ _ C
  have hU := ClassicalPrestack.isOpenPart_iInf fun i ↦ hB (θ i) i
  obtain ⟨c, -, n, hc, hc', hn, hUc⟩ := (hU.inverseImage last).exists_injective φ hw hy
    (hU.of_hom ((cutFunctor (GlobalCut.start _)).map y.2) hvθ)
  have : Nontrivial (stepChain c).1.algebra := hc'.toNontrivial
  have : Algebra.FiniteType k (stepChain c).1.algebra := hc
  obtain ⟨e⟩ := exists_algHom_of_finiteType (k := k) (B := (stepChain c).1.algebra)
  let M := stepModification (N := reachedNode ρ) rfl hR.start_le c
  have hM : HasPolesLE (fun s ↦ p j (stepLabel (reachedNode ρ) d s)) (V j).c M.off :=
    (hasPolesLE_stepModification rfl hR.start_le m y (V j).isComatrix (hp j)).of_injective
      (isPush_stepModification rfl hR.start_le n) hn
  have h := hN θ hθ M (v := (cutFunctor (GlobalCut.start _)).map c.2) (inv (stepSource c).map).hom
    rfl hUc e j hM (θ' j) (sum_stepLabel _ d (p j) ▸ hθ' j)
  obtain ⟨-, t, -⟩ := M.isPush_push e
  let E := (cutFunctor (GlobalCut.start ρ)).obj (stepChain c)
  let q : E ⟶ (cutFunctor (GlobalCut.start ρ)).obj (stepChain y) := (cutFunctor _).map n.1
  let r : E ⟶ (⟨.of k k, (M.push e).source⟩ : BunPoint X (hopfGroup k H)) :=
    ⟨CommAlgCat.ofHom e, t⟩
  have : Nontrivial k := inferInstance
  exact (hB (θ' j) j).of_injective q r hc hy hn this h

end HopfAlgebra.CellDatum

end
