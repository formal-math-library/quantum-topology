import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedDegrees
import Canon.Lemmas.MainEquivalence.DeepBundles.LeviTypeOpen
import Canon.Lemmas.MainEquivalence.DeepBundles.MaximalLevi
import Canon.Lemmas.MainEquivalence.DeepBundles.SourceBounds
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveFields
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedPoles
import Canon.Lemmas.MainEquivalence.Regular.CellVectors
import Canon.Lemmas.MainEquivalence.Truncation.GenericPoints
import Canon.Lemmas.MainEquivalence.UniversalPoints.SliceBases
import Canon.Lemmas.SatakeTheory.Parabolic.Connected

/-!
# Chains over deep bundles

Let `M` be a maximal Levi subgroup of `G`. A chain of bundles for `G` on a curve, by which one
colour acts, has a last bundle that comes from a deep bundle for `M`. The poles of the chain bound
the degrees of its first bundle. If the bound at the root of `M` is reached, then the whole chain
comes from `M`.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_liftsWithDegree`: families of chains that come from `M`.
* `HopfAlgebra.CellDatum.exists_forall_exists_lineDegreeLE`: bounds for the degrees.
* `HopfAlgebra.CellDatum.exists_forall_lineDegreeLE_or_liftsWithDegree`: both together, for chains
  over fields.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor ClassicalLanglands CurveField
open DerivedGeometry HopfAlgebra.BorelTorus LanglandsTheory LanglandsTheory.BunPicard
open LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement LanglandsStatement.ModuleOperation
open MainEquivalence PositiveGradedBialgebra SatakeTheory.Parabolic SatakeTheory.Tori TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (fiberProductSnd)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver isMonHom_algHomEquivSpec

/-- The bundle that a bundle under a Levi subgroup induces maps to each bundle with a reduction. -/
theorem MainEquivalence.nonempty_leviBundle_hom_of_torsorMapAlong {k H Λ : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Λ]
    {X : Over (Spec (CommRingCat.of k))} {T : CharacterAction k H Λ} {l : Λ →+ ℤ}
    (Q : BunPoint X (leviGroup T l))
    {F : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme Q.algebra)}
    (u : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal T l)) Q.torsor F) :
    Nonempty (leviBundle Q ⟶ (⟨Q.algebra, F⟩ :
      BunPoint X ((Spec (.of H)).asOver (Spec (.of k))))) := by
  have h {π π' : leviGroup T l ⟶ (Spec (.of H)).asOver (Spec (.of k))} [IsMonHom π] [IsMonHom π']
      (e : π = π') : Nonempty ((inducedFunctor X π).obj Q ⟶ (inducedFunctor X π').obj Q) := by
    subst e
    exact ⟨𝟙 _⟩
  obtain ⟨ν⟩ := nonempty_bunStackMap_comp (X := X) (leviToParabolic T l) (parabolicInclusion T l)
  obtain ⟨ν'⟩ := h (leviToParabolic_parabolicInclusion T l)
  exact ⟨(ν.toNatTrans.app Q ≫ ν') ≫ fromBunImage u⟩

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

/-- `exists_forall_isPush_of_root` for points of the stack of bundles. -/
private theorem exists_forall_isPush_bunPoint {j₀ : b.support} {l : Λ →+ ℤ}
    (hl : l (D.P.root j₀) < 0) (hl' : ∀ j : b.support, j ≠ j₀ → l (D.P.root j) = 0) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {I : Type u} [Fintype I] (Q : BunPoint X (leviGroup (innerAction D.torus) l)),
        Algebra.FiniteType k Q.algebra → IsDomain Q.algebra →
        ∀ {x : I → (testScheme Q.algebra ⟶ X)} (f : Q.algebra →ₐ[k] Q.algebra)
          (S : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme Q.algebra))
          (off : MapOver (graphsComplementι (paramTuple x f)) ((inducedAlong (leviInclusion
            (innerAction D.torus) l) Q.torsor).pullback (offToBase x f)) S),
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l), Nonempty (Q ⟶ E) →
          HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        ∀ a : I → ℤ, HasPolesLE a (V j₀).c off →
        (∀ E : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))),
          Function.Bijective (algebraMap k E.algebra) → Nonempty ((⟨Q.algebra, S⟩ :
            BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ E) →
            ¬ (restriction C E).family.LineDegreeLE (V j₀).c δ (genus k F)
              (θ j₀ + ∑ i, a i - 1)) →
        ∃ (A : CommAlgCat.{u} k) (_ : IsDomain A) (g : Q.algebra →ₐ[k] A) (_ : Function.Injective g)
          (m : Modification A x Q.torsor), Modification.IsPush g ⟨f, S, off⟩
            (inducedModification (leviInclusion (innerAction D.torus) l) m) ∧
          ∀ {U : FDComod.{u, u} k (H ⧸ fixedIdeal (innerAction D.torus) l)}
            (_ : Module.finrank k U = 1)
            (_ : ∀ v : U, U.coact v = v ⊗ₜ[k] Ideal.Quotient.mk _ ((V j₀).c 0 0)) {q : ℤ},
            HasFibreDegree (Q.torsor.associatedBundle U) q →
              HasFibreDegree (m.source.associatedBundle U) (q + ∑ i, a i) := by
  obtain ⟨N, hN⟩ := exists_forall_isPush_of_root (C := C) V hψ hδ hκ hκχ hH hD hb hl hl'
  refine ⟨N, fun θ d hθ I _ Q hQ hQ' x f S off hdeep a ha hlarge ↦ ?_⟩
  obtain ⟨A, Q⟩ := Q
  obtain ⟨A', _, _, _, _, g, hg, m, hm, hdeg⟩ := hN θ d hθ (A := A) ⟨f, S, off⟩
    (fun E _ hE ↦ hdeep E hE) a ha hlarge
  exact ⟨.of k A', ‹_›, g, hg, m, hm, hdeg⟩

variable {l : Λ →+ ℤ} {L₂ : StackLine (bunStack X (hopfGroup k H))}
  {L₁ : StackLine (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction D.torus) l)))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X
    (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction D.torus) l)))))

/-- **Families of chains whose first bundles have a large degree at one root** come from the Levi
subgroup. -/
theorem exists_forall_liftsWithDegree {j₀ : b.support} (hl : l (D.P.root j₀) < 0)
    (hl' : ∀ j : b.support, j ≠ j₀ → l (D.P.root j) = 0) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {ρ : ModuleOperation.{u + 1}}, (actingInputs ρ).Subsingleton →
        ∀ {a z : (curveLifts i (toLastPart ρ)).obj} (m : a ⟶ z),
        Algebra.FiniteType k ((curveLifts i (toLastPart ρ)).p.obj a) →
        IsDomain ((curveLifts i (toLastPart ρ)).p.obj a) →
        IsField ((curveLifts i (toLastPart ρ)).p.obj z) →
        Function.Injective ((curveLifts i (toLastPart ρ)).p.map m).hom →
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l), Nonempty (lastLift a ⟶ E) →
          HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        ∀ p : Fin (lastPart ρ).tgt.size → ℤ, ChainPolesLE p (V j₀).c a →
        (∀ E : BunPoint X (hopfGroup k H), Function.Bijective (algebraMap k E.algebra) →
          Nonempty (firstBundle a ⟶ E) → ¬ (restriction C E).family.LineDegreeLE (V j₀).c δ
            (genus k F) (θ j₀ + (∑ᶠ t ∈ (reachedNode ρ).punctured, p t) - 1)) →
        LiftsWithDegree (Ideal.Quotient.mk _ ((V j₀).c 0 0))
          (∑ᶠ t ∈ (reachedNode ρ).punctured, p t) z := by
  obtain ⟨N, hN⟩ := exists_forall_isPush_bunPoint (C := C) V hψ hδ hκ hκχ hH hD hb hl hl'
  refine ⟨N, fun θ d hθ ρ hρ a z m ha ha' hz hm hdeep p hp hlarge ↦ ?_⟩
  have hA : Algebra.FiniteType k (lastLift a).algebra := by
    change Algebra.FiniteType k ((rootedCurveFibre L₁ (lastPart ρ)).p.obj a.snd)
    rw [a.base_eq]
    exact ha
  have hA' : IsDomain (lastLift a).algebra := by
    change IsDomain ((rootedCurveFibre L₁ (lastPart ρ)).p.obj a.snd)
    rw [a.base_eq]
    exact ha'
  -- the first bundle as a modification with the parameters of the last one
  have := isIso_stepParam_outerSlice a
  let ε := (inv (stepParam (outerSlice a))).hom
  let M₀ := (liftedModification a).push ε
  have hM₀ := (liftedModification a).isPush_push ε
  obtain ⟨off, hoff, hred⟩ := exists_mapOver_reducesTo (lastAlong a) M₀
  have hp₀ := hoff (V j₀).isComatrix (HasPolesLE.of_isPush (V j₀).isComatrix hp hM₀)
  have hlow (E : BunPoint X (hopfGroup k H)) (hE : Function.Bijective (algebraMap k E.algebra))
      (hE' : Nonempty ((⟨(lastLift a).algebra, M₀.source⟩ : BunPoint X (hopfGroup k H)) ⟶ E)) :
      ¬ (restriction C E).family.LineDegreeLE (V j₀).c δ (genus k F) (θ j₀ + ∑ s, p
        (stepLabel (reachedNode ρ) ((forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj a.snd)) s)
          - 1) := by
    rw [sum_stepLabel]
    obtain ⟨t⟩ := nonempty_hom_of_isPush hM₀
    exact hlarge E hE (hE'.map fun t' ↦ t ≫ t')
  obtain ⟨A', _, f, hf, m', hm', hdeg⟩ :=
    hN θ d hθ (lastLift a) hA hA' M₀.map M₀.source off hdeep _ hp₀ hlow
  -- the lift over a common extension
  let S := curveLifts i (toLastPart ρ)
  let E := CommAlgCat.algEquivOfIso (asIso (stepParam (outerSlice a)))
  have hε : Function.Injective ε := E.symm.injective
  let φ : S.p.obj a ⟶ A' := CommAlgCat.ofHom (f.comp ε)
  obtain ⟨B, f₁, g₁, hB, h⟩ := exists_comp_eq_of_injective (S.p.map m) φ hz.isDomain ‹_› hm
    (hf.comp hε)
  obtain ⟨z', q, hq⟩ := S.exists_lift z f₁
  let e : B ≅ S.p.obj z' := eqToIso (IsHomLift.codomain_eq S.p f₁ q).symm
  have h₁ : S.p.map q = f₁ ≫ e.hom := (IsHomLift.fac' S.p f₁ q).trans (Category.id_comp _)
  let g : A' →ₐ[k] S.p.obj z' := (g₁ ≫ e.hom).hom
  have h₂ : (g.comp f).comp ε = (S.p.map (m ≫ q)).hom := by
    rw [S.p.map_comp, h₁, ← Category.assoc, h]
    rfl
  have hB' : Nontrivial (S.p.obj z') := (CommAlgCat.algEquivOfIso e).symm.toEquiv.nontrivial
  have h₃ := hred (hm'.comp (isPush_inducedModification _ (m'.isPush_push g)))
  have h₄ := (congrArg ((liftedModification a).IsPush · (M₀.push (g.comp f))) h₂).mp
    (hM₀.comp (M₀.isPush_push (g.comp f)))
  obtain ⟨y, hy, ⟨t⟩, ⟨t'⟩⟩ := exists_hom_toCurveLifts_of_reducesTo hρ (m ≫ q) hB' h₄ h₃
  -- this lift over a field
  let R := rootedCurveFibre L₁ ρ
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (R.p.obj y)
  let p₀ : R.p.obj y ⟶ .of k (R.p.obj y ⧸ J) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
  obtain ⟨y', s, hs⟩ := R.exists_lift y p₀
  have hy' : IsField (R.p.obj y') := by
    rw [IsHomLift.codomain_eq R.p p₀ s]
    exact Ideal.Quotient.maximal_ideal_iff_isField_quotient J |>.1 hJ
  refine ⟨y', hy', ⟨q ≫ t ≫ (toCurveLifts i (toLastPart ρ)).map s⟩, fun {U} hU₁ hU {d'} hd' ↦ ?_⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, HasFibreDegree ((lastLift a).torsor.associatedBundle U) d₀ :=
    exists_hasFibreDegree_of_isDomain (StatementNotions.isInvertible_of_rank_one
      (hU₁ ▸ (lastLift a).torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle U))
  have hz' : Nontrivial (lastLift z).algebra := by
    change Nontrivial ((rootedCurveFibre L₁ (lastPart ρ)).p.obj z.snd)
    rw [z.base_eq]
    exact hz.nontrivial
  let v : lastLift a ⟶ lastLift z := (cutFunctor _).map ((forgetCurveRoots L₁ _).map m.snd)
  obtain rfl : d' = d₀ := eq_of_hasFibreDegree_of_hom v hU₁ hd₀ hd'
  have h₅ := hdeg hU₁ hU hd₀
  rw [sum_stepLabel] at h₅
  let v' := (cutFunctor (GlobalCut.start ρ)).map ((forgetCurveRoots L₁ ρ).map s)
  exact hasFibreDegree_of_mapOver v'.torsor (hasFibreDegree_of_mapOver t'.torsor
    (hasFibreDegree_of_mapOver (.ofPullback m'.source _) h₅))

/-- **Families of chains over deep bundles** have members whose first bundles have a small
degree. -/
theorem exists_forall_exists_lineDegreeLE :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {ρ : ModuleOperation.{u + 1}} (a : (curveLifts i (toLastPart ρ)).obj),
        Algebra.FiniteType k ((curveLifts i (toLastPart ρ)).p.obj a) →
        Nontrivial ((curveLifts i (toLastPart ρ)).p.obj a) →
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l), Nonempty (lastLift a ⟶ E) →
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        ∀ (j : b.support) (p : Fin (lastPart ρ).tgt.size → ℤ), ChainPolesLE p (V j).c a →
        ∀ t : ℤ, θ j + ∑ᶠ s ∈ (reachedNode ρ).punctured, p s ≤ t →
        ∃ E : BunPoint X (hopfGroup k H), Nontrivial E.algebra ∧ Nonempty (firstBundle a ⟶ E) ∧
          (restriction C E).family.LineDegreeLE (V j).c δ (genus k F) t := by
  obtain ⟨N, hN⟩ := exists_forall_lineDegreeLE_source (C := C) hψ hH hD hb V hδ hκ hκχ
  refine ⟨N, fun θ d hθ ρ a ha ha' hdeep j p hp t ht ↦ ?_⟩
  obtain ⟨e⟩ := exists_algHom_of_finiteType (k := k) (B := (curveLifts i (toLastPart ρ)).p.obj a)
  let M := (liftedModification a).push e
  have hM := (liftedModification a).isPush_push e
  obtain ⟨v⟩ := nonempty_leviBundle_hom_of_torsorMapAlong (T := innerAction D.torus) (l := l)
    (lastLift a) (lastAlong a)
  let S := stepBundle ((forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj a.snd))
  let E : BunPoint X (hopfGroup k H) :=
    ⟨.of k k, S.torsor.pullback (X ◁ algHomEquivSpec M.map)⟩
  let v' : S ⟶ E := { map := CommAlgCat.ofHom M.map, torsor := .ofPullback _ _ }
  have h₁ := (isOpenPart_hasDegreesLE V hκ (genus k F) θ d).of_hom (v ≫ v')
    (hdeep (lastLift a) ⟨𝟙 _⟩)
  have h₂ := hN θ d hθ M (v := v') (e := AlgHom.id k k) Function.bijective_id rfl h₁ j
    (HasPolesLE.of_isPush (V j).isComatrix hp hM) (θ j) t (by omega) (h₁.weight_le j)
    (by rwa [sum_stepLabel])
  exact ⟨⟨.of k k, M.source⟩, inferInstanceAs (Nontrivial k), nonempty_hom_of_isPush hM, h₂⟩

/-- **Chains over deep bundles** have a first bundle of small degree, or they come from the Levi
subgroup. -/
theorem exists_forall_lineDegreeLE_or_liftsWithDegree {j₀ : b.support}
    (hl : l (D.P.root j₀) < 0) (hl' : ∀ j : b.support, j ≠ j₀ → l (D.P.root j) = 0) :
    ∃ N : ℚ, ∀ (θ : b.support → ℤ) (d : Fin r → ℤ), (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {ρ : ModuleOperation.{u + 1}}, (actingInputs ρ).Subsingleton →
        ∀ z : (curveLifts i (toLastPart ρ)).obj, IsField ((curveLifts i (toLastPart ρ)).p.obj z) →
        -- the last bundle is deep of type `θ`
        (∀ E : BunPoint X (leviGroup (innerAction D.torus) l), E = lastLift z →
          HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family) →
        -- the poles
        ∀ p : b.support → Fin (lastPart ρ).tgt.size → ℤ,
          (∀ j, ChainPolesLE (p j) (V j).c z) →
        ∀ θ' : b.support → ℤ, θ' j₀ + 1 = θ j₀ + ∑ᶠ t ∈ (reachedNode ρ).punctured, p j₀ t →
          (∀ j ≠ j₀, θ j + ∑ᶠ t ∈ (reachedNode ρ).punctured, p j t ≤ θ' j) →
          (∀ j, (restriction C (firstBundle z)).family.LineDegreeLE (V j).c δ (genus k F)
            (θ' j)) ∨ LiftsWithDegree (Ideal.Quotient.mk _ ((V j₀).c 0 0))
              (∑ᶠ t ∈ (reachedNode ρ).punctured, p j₀ t) z := by
  have hD' : Function.Surjective D.torus := by
    rw [hD]
    exact P.torus_surjective
  obtain ⟨R⟩ := D.nonempty_rootDecomposition hD'
  obtain ⟨N₁, hN₁⟩ := exists_forall_liftsWithDegree (C := C) V hψ hδ hκ hκχ hH hD hb i hl hl'
  obtain ⟨N₂, hN₂⟩ := exists_forall_exists_lineDegreeLE (C := C) V hψ hδ hκ hκχ hH hD hb i
  refine ⟨max N₁ N₂, fun θ d hθ ρ hρ z hz hdeep p hp θ' hθ₀ hθ' ↦ or_iff_not_imp_left.2 fun h ↦ ?_⟩
  obtain ⟨j, hj⟩ := not_forall.1 h
  let S := curveLifts i (toLastPart ρ)
  have : Algebra.FiniteType k (H ⧸ fixedIdeal (innerAction D.torus) l) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := hz.isDomain
  obtain ⟨a₀, ⟨n₀⟩, ha₀⟩ := exists_descended_curveLifts i (isReductive_fixed R l) hH z
    inferInstance
  -- a family over a domain of finite type with a deep last bundle
  let f : S.toBasedCategory ⥤ᵇ
      (bunStack X (leviGroup (innerAction D.torus) l)).toBasedCategory :=
    (fiberProductSnd _ _).comp ((forgetCurveRoots L₁ _).comp (cutFunctor (GlobalCut.start _)))
  have hJ : ∀ j ∈ ({j₀} : Set b.support), l (D.P.root j) < 0 := fun j hj ↦
    Set.mem_singleton_iff.1 hj ▸ hl
  have hU₁ := (isOpenPart_hasLeviType (δ := δ) (g := genus k F) (θ := θ) V hJ
    (fun j hj ↦ hl' j hj) C).inverseImage f
  have hU₂ := (isOpenPart_hasDegreesLE (C := C) (δ := δ) V hκ (genus k F) θ d).inverseImage
    (f.comp ((bunStackMap X (leviToParabolic (innerAction D.torus) l)).comp
      (bunStackMap X (parabolicInclusion (innerAction D.torus) l))))
  obtain ⟨h₁, h₂⟩ := hdeep (lastLift z) rfl
  obtain ⟨a₁, m₁, n₁, ha₁, -, -, hU⟩ := hU₁.exists_injective n₀ ha₀ hz h₁
  obtain ⟨a, m₂, m, ha, ha', hm, hU'⟩ := hU₂.exists_injective n₁ ha₁ hz h₂
  have hdeep' (E : BunPoint X (leviGroup (innerAction D.torus) l))
      (hE : Nonempty (lastLift a ⟶ E)) :
      HasLeviType V {j₀} δ (genus k F) θ (restriction C E).family ∧
        D.HasDegreesLE V κ δ (genus k F) θ d (restriction C (leviBundle E)).family :=
    hE.elim fun t ↦ ⟨(isOpenPart_hasLeviType V hJ (fun j hj ↦ hl' j hj) C).of_hom t
      (hU₁.of_hom m₂ hU), ((isOpenPart_hasDegreesLE V hκ (genus k F) θ d).inverseImage
        ((bunStackMap X (leviToParabolic (innerAction D.torus) l)).comp
          (bunStackMap X (parabolicInclusion (innerAction D.torus) l)))).of_hom t hU'⟩
  have hp' (j) : ChainPolesLE (p j) (V j).c a := (hp j).of_injective m hm (V j).isComatrix
  -- its members bound the degrees of the first bundle
  have key {E : BunPoint X (hopfGroup k H)} (hE : Nontrivial E.algebra) (t : firstBundle a ⟶ E)
      (h : (restriction C E).family.LineDegreeLE (V j).c δ (genus k F) (θ' j)) : False :=
    hj ((isOpenPart_cohomologyLE (V j).isComatrix _ _ C).of_injective
      ((cutFunctor (GlobalCut.start ρ)).map ((forgetCurveRoots L₂ ρ).map m.fst)) t ha hz hm hE h)
  by_cases hj₀ : j = j₀
  · subst hj₀
    exact hN₁ θ d (fun i ↦ (le_max_left _ _).trans (hθ i)) hρ m ha ha' hz hm hdeep' (p j) (hp' j)
      fun E hE ⟨t⟩ hE' ↦ key hE.injective.nontrivial t (by rwa [eq_sub_of_add_eq hθ₀])
  · obtain ⟨E, hE, ⟨t⟩, hE'⟩ := hN₂ θ d (fun i ↦ (le_max_right _ _).trans (hθ i)) a ha inferInstance
      (fun E hE ↦ (hdeep' E hE).2) j (p j) (hp' j) _ (hθ' j hj₀)
    exact (key hE t hE').elim

end HopfAlgebra.CellDatum
