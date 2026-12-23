import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TranslationClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.SectionBounds

/-!
# Classes of products of any section at translation sections

For a section over two steps with bounded leaves and a universal arrow out of its product, the
classes at field points under the translation chains of cocharacters with sum `ν` inject, jointly,
in degree `-⟨2ρ, ν⟩`, into the classes at the common point under the translation point of `ν`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 5.3.6; Mirković and Vilonen (2007), Lemma 4.4.

## Main result

* `SatakeTheory.injective_classes_of_translations`: the joint injectivity.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat LanglandsSpectral
  LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.UnitAssociative
open DerivedGeometry.Prestack (dgPoints dgPointsMap underlyingPullback qcohFamily sheafPullback
  qcohHo)
open DerivedGeometry.ClassicalPrestack (deRhamMap elementsProj)
open LanglandsTheory.Translations (stepsOperation stepSlice stepSliceParams translationPoint
  translationChain translationHom isHecke_outputPart)
open LanglandsTheory.Hecke (outputPart toOutputPart RootedFibre forgetObj forgetMap sliceForget
  chainBase_exists_lift chainBase_existsUnique_factor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)
  {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X}
  {ϖ : discRing ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple}
  {v : (PuncturedDiscData.functionsFunctor.obj
    ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x) : Type u)ˣ}
  {s : partPoints (spaceOperations k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
    pairSteps.{u + 1} s)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hW : SSet.leftFibrations
    (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))

set_option maxHeartbeats 2000000 in
/-- **The classes at translation sections inject jointly in degree `-⟨2ρ, ν⟩`.** -/
theorem injective_classes_of_translations (hH : HopfAlgebra.IsReductive k H)
    (hbound : HasLeafBound T hs)
    (hhalf : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 ⟨pairSteps.{u + 1}, s, hs⟩))
    [IsDomain R] [Algebra.FiniteType k R] (hdim : ringKrullDim R ≤ 1)
    (hgen : ∀ i,
      pointDiscIdeal ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple i =
      Ideal.span {ϖ})
    (hv : v.val = (toPuncturedAt
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).tuple
      ((Translations.offNode (isHecke_outputPart 1)).disc fun _ => x).puncturedLabels).hom ϖ)
    {ν : Λ →+ ℤ} (hν : T.IsDominant ν)
    {ι : Type} [Fintype ι] (l : ι → Fin 2 → (Λ →+ ℤ)) (hl : ∀ i, ∑ a, l i a = ν)
    (hinj : Function.Injective l)
    (w : RootedFibre k H X (outputPart (stepsOperation.{u} 1)))
    (hw : forgetObj w = translationPoint T v ν)
    {m : (Prestack.QCoh (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (stepsOperation.{u} 1))) : SSet.{u + 1}) _⦋0⦌}
    {n : (Prestack.QCoh (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (outputPart (stepsOperation.{u} 1)))) : SSet.{u + 1}) _⦋0⦌}
    (d : SSet.Edge m ((underlyingPullback (deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))))).app _ n))
    (hd : (sheafPullback (deRhamMap (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))))).IsUniversalArrowTo
        (N := SSet.Truncated.HomotopyCategory.mk n)
        (SSet.Truncated.HomotopyCategory.homMk d.toTruncated))
    (θ : SSet.Edge (startTuple hR hR' (isPullback_localChains k H X) hW hs (0 : Fin 1)) m.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁
      ((SubOperation.toFinPtd pairSteps.{u + 1}).map
        (pushHom (π := FactorisationOperad.toFinPtd) (σ := pairSteps.{u + 1}) (0 : Fin 1))))
    {B : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hB : IsFieldAlgebra B)
    {yb : (dgPoints (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (outputPart (stepsOperation.{u} 1)))) : SSet.{u + 1}) _⦋0⦌}
    (hyb : (dgPoints.algebra _).app _ yb = algebraVertex B)
    (gy : w ⟶ ClassicalPrestack.classicalPointAt yb)
    {z : ι → (dgPoints (ClassicalPrestack.deRham (operationFibre (RootedChainPoint.toBase k H X)
      hR hR' (stepsOperation.{u} 1))) : SSet.{u + 1}) _⦋0⦌}
    (hz : ∀ i, (dgPoints.algebra _).app _ (z i) = algebraVertex B)
    (e : ∀ i, SSet.Edge ((dgPointsMap (deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))))).app _ (z i))
        yb)
    (he : ∀ i, (dgPoints.algebra _).app _ (e i).edge = (DGAlgebra k).σ 0 (algebraVertex B))
    (θe : ∀ i, (operationTransport (RootedChainPoint.toBase k H X) hR hR'
      (toOutputPart (stepsOperation.{u} 1))).obj (ClassicalPrestack.classicalPointAt (z i)) ⟶
        ClassicalPrestack.classicalPointAt yb)
    (hθe : ∀ i, (ClassicalPrestack.classicalPoints _).app _ (e i).edge =
      ComposableArrows.mk₁ (θe i))
    (ψ : ∀ i, translationChain T v (l i) ⟶ forgetObj (ClassicalPrestack.classicalPointAt (z i)))
    (hψ : ∀ i, translationHom T v (l i) (hl i) ≫ eqToHom (congrArg Subtype.val hw).symm ≫
        (forgetMap gy).1 =
      (ψ i).1 ≫ Hecke.rootedTransportChain hR (toOutputPart (stepsOperation.{u} 1))
          (ClassicalPrestack.classicalPointAt (z i)) ≫ (forgetMap (θe i)).1)
    (Tr : ∀ i, SSet.Edge (valueVertexAt (hz i) ((underlyingPullback (deRhamMap (operationTransport
      (RootedChainPoint.toBase k H X) hR hR' (toOutputPart (stepsOperation.{u} 1))))).app _ n))
        (valueVertexAt hyb n))
    (hTr : ∀ i, (Tr i).edge = (qcohFamily (ClassicalPrestack.deRham (operationFibre
      (RootedChainPoint.toBase k H X) hR hR' (outputPart (stepsOperation.{u} 1))))).app _
        ((e i).edge, (Prestack.QCoh (ClassicalPrestack.deRham (operationFibre
          (RootedChainPoint.toBase k H X) hR hR' (outputPart (stepsOperation.{u} 1)))) :
            SSet.{u + 1}).σ 0 n))
    {p : ∀ i, Fin (vertexTuple (valueVertexAt (hz i) m)).index.card}
    {p₁ : ∀ i, Fin (vertexTuple (valueVertexAt (hz i) ((underlyingPullback (deRhamMap
      (operationTransport (RootedChainPoint.toBase k H X) hR hR'
        (toOutputPart (stepsOperation.{u} 1))))).app _ n))).index.card}
    {o : Fin (vertexTuple (valueVertexAt hyb n)).index.card}
    (hp : ∀ i, Koszul.fibre (levelEdgeMap (valueEdgeAt (hz i) d)).indexHom (p₁ i) = {p i})
    (ho : ∀ i, Koszul.fibre (levelEdgeMap (Tr i)).indexHom o = {p₁ i}) :
    let Φ := fun (i : ι)
        (u : ((vertexTuple (valueVertexAt (hz i) m)).obj (p i)).homology (-(ν T.twoRho))) =>
      unaryClass (levelEdgeMap (Tr i)) o (ho i) (-(ν T.twoRho))
        (unaryClass (levelEdgeMap (valueEdgeAt (hz i) d)) (p₁ i) (hp i) (-(ν T.twoRho)) u)
    (∀ i, Function.Injective (Φ i)) ∧ ∀ i j, i ≠ j → ∀ u u', Φ i u = Φ j u' → u = 0 := by
  intro Φ
  classical
  have hinv := fun P D => invertible_runDet_chainPoint (X := X) hH P D
  have hpush := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E) => exists_runPushMap hH f h
  have hmul := fun (P : ChainPoint.{u, u + 1} X (hopfGroup k H)) {D₁ D₂ D₃ : RootSet P.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) => RunMul.exists_bijective_runCompositeMap hH P h
  have hcomp := fun {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
    (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
    (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {x₁ x₂ x₃ y₁ y₂ y₃} =>
      @isRunComposite_of_isRunPushed k H _ _ _ _ _ _ _ X _ hH _ _ f _ _ _ _ _ _ h₁ h₂ h₃ h h'
        x₁ x₂ x₃ y₁ y₂ y₃
  have hc := isPullback_localChains k H X
  have hA : w.1.chain.algebra = R := congrArg (fun z => z.1.algebra) hw
  have hdom : IsDomain w.1.chain.algebra := hA ▸ ‹IsDomain R›
  have hft : Algebra.FiniteType k w.1.chain.algebra := hA ▸ ‹Algebra.FiniteType k R›
  have hdim' : ringKrullDim w.1.chain.algebra ≤ 1 := hA ▸ hdim
  -- the arrow descended to the slice of chains
  let W := stepSlice 1 (forgetObj w)
  let Tr' := operationTransport (RootedChainPoint.toBase k H X) hR @hR'
    (toOutputPart (stepsOperation.{u} 1))
  choose N' i₀ M₀ j₀ η₀ hη₀ hE using exists_descended_stepSlice hH hinv hpush hR @hR' hmul hcomp w
    hft (by infer_instance) hd (hoCentre_stepCentre_app_eq_id hR @hR' chainBase_exists_lift
      chainBase_existsUnique_factor hinv hpush hmul hcomp hc hW w hs hhalf θ hθ hθp)
  let sm := deRhamMap (sliceMap Tr' w)
  let tt := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR @hR'
    (stepsOperation.{u} 1)) (Tr'.toFunctor ⋙ coyoneda.obj (op w)))
  let ss := deRhamMap (elementsProj (operationFibre (RootedChainPoint.toBase k H X) hR @hR'
    (outputPart (stepsOperation.{u} 1))) (coyoneda.obj (op w)))
  let S₀ := sliceToPoints (V := operationFibre (RootedChainPoint.toBase k H X) hR @hR'
    (outputPart (stepsOperation.{u} 1))) w
  let π := deRhamMap S₀ ≫
    (functorDeRham k).map (coyonedaIsoSchemePoints w.1.chain.algebra).hom
  let Sf := sliceForget hR @hR' chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation.{u} 1)) w
  let P := stepSliceParams 1 (forgetObj w)
  let π₀ := classifiedProjection P
  have := Prestack.quasicategory_qcoh W.deRham
  choose d₀ hd₀ using InfinityCat.TwoCells.exists_homMk_eq η₀
  have := Prestack.quasicategory_qcoh (sliceTotal Tr' w).deRham
  have := Prestack.quasicategory_qcoh (sliceBase (V := operationFibre
    (RootedChainPoint.toBase k H X) hR @hR' (outputPart (stepsOperation.{u} 1))) w).deRham
  choose ei je g₁ g₂ hje hg₁ hg₂ heq using exists_edges_of_map_eq (underlyingPullback tt)
    (underlyingPullback sm) (underlyingPullback (deRhamMap Sf)) d i₀ j₀ d₀ _ _
    (hd₀.symm ▸ hE)
  -- the sections and the classification of the slice
  choose G hG hne hedge using exists_sections_of_translationPoint T hgen hv l hl hinj
    (forgetObj w) hw
  choose Fc πc cc D κ qq hcc hP hiso hsurj hκ hqq hqκ using
    Translations.exists_stepSlice_classification hH 1 (forgetObj w)
  -- the point of the slice base
  choose bq hbq hgb using exists_dgPoint_lift (elementsProj (operationFibre
    (RootedChainPoint.toBase k H X) hR @hR' (outputPart (stepsOperation.{u} 1)))
      (coyoneda.obj (op w))) yb
    (w := (⟨ClassicalPrestack.classicalPointAt yb, gy⟩ : (coyoneda.obj (op w)).Elements)) rfl
  have hb : (dgPoints.algebra _).app _ bq = algebraVertex B :=
    (algebra_dgPointsMap _ bq).symm.trans ((congrArg _ hbq).trans hyb)
  let y₀ := (dgPointsMap π).app _ bq
  have hy₀ : (dgPoints.algebra _).app _ y₀ = algebraVertex B :=
    (algebra_dgPointsMap π bq).trans hb
  choose q g' hq hqc hg' hqa cq hcqa hcq using fun i => exists_slicePoint_edge Tr' hbq hgb (e i)
    ((he i).trans (congrArg _ (hz i).symm)) (hθe i)
  have hqB : ∀ i, (dgPoints.algebra _).app _ (q i) = algebraVertex B :=
    fun i => (hqa i).trans (hz i)
  let z' := fun i => (dgPointsMap (deRhamMap Sf)).app _ (q i)
  have hz' : ∀ i, (dgPoints.algebra W.deRham).app _ (z' i) = algebraVertex B :=
    fun i => (algebra_dgPointsMap _ (q i)).trans (hqB i)
  have hcB : ∀ i, (dgPoints.algebra _).app _ (cq i).edge = (DGAlgebra k).σ 0 (algebraVertex B) :=
    fun i => (hcqa i).trans (congrArg _ (hz i))
  -- the points of the slice lie at one parameter
  have hSq : ∀ i, (dgPointsMap (deRhamMap S₀)).app _ bq =
      (dgPointsMap (deRhamMap S₀)).app _ ((dgPointsMap sm).app _ (q i)) := fun i => by
    refine (eq_of_vertical_edge ((cq i).map (dgPointsMap (deRhamMap S₀))) ?_).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra (deRhamMap S₀)) (op ⦋1⦌)) (cq i).edge).trans
        ((hcB i).trans (congrArg _ ?_))
    exact ((algebra_dgPointsMap _ _).trans ((algebra_dgPointsMap _ _).trans (hqB i))).symm
  have hsq : ∀ i, (dgPointsMap π).app _ ((dgPointsMap sm).app _ (q i)) =
      (dgPointsMap π₀).app _ (z' i) := fun i => by
    have h := congrArg (fun f => (dgPointsMap f).app (op ⦋0⦌) (q i))
      (deRhamMap_sliceMap_comp_pointsDeRham hR @hR' chainBase_exists_lift
        chainBase_existsUnique_factor (toOutputPart (stepsOperation.{u} 1)) w)
    simp only [DerivedGeometry.Prestack.dgPointsMap_comp] at h
    exact h
  have hy₀' : ∀ i, y₀ = (dgPointsMap π₀).app _ (z' i) := fun i => by
    refine Eq.trans ?_ (hsq i)
    refine (congrArg (fun f => f.app (op ⦋0⦌) bq) (Prestack.dgPointsMap_comp _ _)).trans
      (Eq.trans ?_ (congrArg (fun f => f.app (op ⦋0⦌) ((dgPointsMap sm).app _ (q i)))
        (Prestack.dgPointsMap_comp _ _)).symm)
    exact congrArg (fun x => (dgPointsMap ((functorDeRham k).map
      (coyonedaIsoSchemePoints w.1.chain.algebra).hom)).app (op ⦋0⦌) x) (hSq i)
  -- they are joined to the sections
  have hsec : ∀ i, ∃ c' : SSet.Edge (z' i) ((dgPointsMap (classifiedSection (G i))).app _ y₀),
      (dgPoints.algebra W.deRham).app _ c'.edge = (DGAlgebra k).σ 0 (algebraVertex B) := fun i => by
    have hzc : ClassicalPrestack.classicalPointAt (z' i) = Sf.obj
        (⟨ClassicalPrestack.classicalPointAt (z i), g' i⟩ :
          (Tr'.toFunctor ⋙ coyoneda.obj (op w)).Elements) :=
      (classicalPointAt_dgPointsMap Sf (q i)).trans (congrArg Sf.obj (hqc i))
    obtain ⟨h, hθ'⟩ := map_eq_eqToHom_of_classical (e i) ((he i).trans
      (congrArg _ ((algebra_dgPointsMap _ (z i)).trans (hz i)).symm)) (hθe i)
    obtain ⟨inv, hi, hi'⟩ := (isIso_of_map_eq_eqToHom (θe i) h hθ').out
    have : IsIso (forgetMap (θe i)).1 := ⟨(RootedChainPoint.toChain k H X).map inv.1,
      ((RootedChainPoint.toChain k H X).map_comp (θe i).1 inv.1).symm.trans
        ((congrArg (fun f => (RootedChainPoint.toChain k H X).map f.1) hi).trans
          ((RootedChainPoint.toChain k H X).map_id _)),
      ((RootedChainPoint.toChain k H X).map_comp inv.1 (θe i).1).symm.trans
        ((congrArg (fun f => (RootedChainPoint.toChain k H X).map f.1) hi').trans
          ((RootedChainPoint.toChain k H X).map_id _))⟩
    have hgy : (forgetMap gy).1 = (forgetMap (g' i)).1 ≫ (forgetMap (θe i)).1 :=
      (congrArg (fun f => (forgetMap f).1) (hg' i).symm).trans
        ((RootedChainPoint.toChain k H X).map_comp (g' i).1 (θe i).1)
    have hcan : translationHom T v (l i) (hl i) ≫ eqToHom (congrArg Subtype.val hw).symm ≫
        (forgetMap (g' i)).1 = (ψ i).1 ≫ Hecke.rootedTransportChain hR
          (toOutputPart (stepsOperation.{u} 1)) (ClassicalPrestack.classicalPointAt (z i)) := by
      refine (cancel_mono (forgetMap (θe i)).1).1 ?_
      exact ((Category.assoc _ _ _).trans (congrArg (translationHom T v (l i) (hl i) ≫ ·)
        (Category.assoc _ _ _))).trans (((congrArg (fun f => translationHom T v (l i) (hl i) ≫
          eqToHom (congrArg Subtype.val hw).symm ≫ f) hgy).symm.trans (hψ i)).trans
            (Category.assoc _ _ _).symm)
    obtain ⟨c, hc'⟩ := hedge i (z' i) hzc (ψ i) (by
      let ι' := (Hecke.forgetTransportIso hR chainBase_exists_lift chainBase_existsUnique_factor
        (toOutputPart (stepsOperation.{u} 1)) (ClassicalPrestack.classicalPointAt (z i))).hom.1
      refine Eq.trans ?_ (congrArg ((ψ i).1 ≫ ·) (Hecke.transportHom_comp_forgetTransportIso hR
        chainBase_exists_lift chainBase_existsUnique_factor _
          (ClassicalPrestack.classicalPointAt (z i))))
      refine Eq.trans ?_ ((congrArg (· ≫ ι') hcan).trans (Category.assoc _ _ _))
      exact ((Category.assoc _ _ _).trans (congrArg (translationHom T v (l i) (hl i) ≫ ·)
        (Category.assoc _ _ _))).symm)
    have hy : (dgPointsMap (classifiedSection (G i))).app _ y₀ =
        (dgPointsMap (deRhamMap (G i))).app _ ((dgPointsMap (deRhamMap P)).app _ (z' i)) := by
      have hcancel : π₀ ≫ classifiedSection (G i) = deRhamMap P ≫ deRhamMap (G i) :=
        (Category.assoc _ _ _).trans (congrArg (deRhamMap P ≫ ·)
          (((functorDeRham k).mapIso (coyonedaIsoSchemePoints _)).hom_inv_id_assoc _))
      rw [hy₀' i]
      refine (congrArg (fun f => f.app (op ⦋0⦌) (z' i)) (Prestack.dgPointsMap_comp π₀
        (classifiedSection (G i)))).symm.trans ?_
      rw [hcancel, Prestack.dgPointsMap_comp]
      rfl
    exact Eq.ndrec (motive := fun y => ∃ c' : SSet.Edge (z' i) y,
      (dgPoints.algebra W.deRham).app _ c'.edge = (DGAlgebra k).σ 0 (algebraVertex B))
        ⟨c, hc'.trans (congrArg _ (hz' i))⟩ hy.symm
  choose c' hc' using hsec
  let f := fun i => SSet.Edge.mk (X := (dgPoints
      ((DerivedGeometry.Prestack.schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj
        (op w.1.chain.algebra))) : SSet.{u + 1}))
    ((dgPointsMap π).app _ (cq i).edge) (((cq i).map (dgPointsMap π)).src_eq.trans (hsq i))
    ((cq i).map (dgPointsMap π)).tgt_eq
  have hf : ∀ i, (dgPoints.algebra _).app _ (f i).edge = (DGAlgebra k).σ 0 (algebraVertex B) :=
    fun i => (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra π) (op ⦋1⦌)) (cq i).edge).trans (hcB i)
  choose L hL _ _ using fun i => exists_imageTransport (hz' i) π₀ hy₀ (f i) (hf i)
  -- strata
  have hfam := exists_strata_of_translation hH T hR @hR' hinv hpush hmul hcomp hgen hv hν w hw
    (M := M₀) (fun z => ∀ i (w' : (ClassicalPrestack.ofFunctor
      (coyoneda.obj (op (forgetObj w).1.algebra))).obj), IsField w'.1 →
        IsEmpty ((G i).obj w' ⟶ z))
    (fun l' hl' z₁ _ K _ _ _ z₂ j' e' hs' _ R' y hy hRf hyz n' hn =>
      SatakeTheory.forall_homologyVanishes_of_sliceSteps hbound hR @hR' hc hW θ hθp hθ w j₀ hl' j'
        ((CommAlgCat.algEquivOfIso e').toMulEquiv.isField (Field.toIsField K))
        (fun i => (hs' i).imp fun G' h => ⟨h.1, h.2.1⟩) hRf hy hyz hn)
  -- the classes
  let o₁ := fun i => Classical.choice (nonempty_position (hz' i) M₀.as.as)
  let o₂ := fun i => Classical.choice
    (nonempty_position (hz' i) ((underlyingPullback π₀).app _ N'.as.as))
  let o₀ := Classical.choice (nonempty_position hy₀ N'.as.as)
  have hfd := fun i => fibre_valueEdgeAt (hz' i) d₀ (o₁ i) (o₂ i)
  have hfL := fun i => fibre_levelEdgeMap_qcohFamily (L i N'.as.as) (hL i _) (o₂ i) o₀
  have hsum := injective_sum_classes_of_classified P hcc hP hiso hsurj hft hκ qq hqq hqκ G hG
    (v := M₀.as.as) (n := N'.as.as)
    (fun i j hij r => hne i j hij _ (inferInstanceAs (Nontrivial k))) hdim' d₀ (hd₀.symm ▸ hη₀)
    hfam hy₀ hB hz' c' hc' f hf (fun i => L i N'.as.as) (fun i => hL i _) hfd hfL
  exact injective_and_disjoint_of_descended (R := B) (F := deRhamMap Tr') (t := tt) (sm := sm)
    (s := ss) (π := π) (φ := deRhamMap Sf) (π₀ := π₀) d (N' := N') (M₀ := M₀) d₀ ei je j₀ hje g₁
    hg₁ g₂ hg₂ heq hb hyb hy₀ hbq rfl hz hz' hqB cq hcB hq (fun i => rfl) Tr
    (fun i => (hTr i).trans (congrArg (fun x => (qcohFamily _).app _ (x, _)) (hcq i).symm))
    (fun i => L i N'.as.as) (fun i => hL i _) hp ho hfd hfL hsum

end SatakeTheory

end
