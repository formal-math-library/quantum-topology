import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Existence.Proofs.DetectedOnStrata
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StableFibres

/-!
# The half twist is detected on strata

For a connected reductive group a crystal on the chains over a colour is negated by the change of
the sign of the root as soon as its pullbacks to the chains over restrictions of the colour to
strata are.  So a sheaf on the local Hecke spaces over a tuple is half-twisted when its transports
along all restrictions of the tuple to strata are.  Half-twisted sheaves are closed under transports
and retracts.

## Main results

* `SatakeTheory.LocalHecke.forall_isNegatedBy_of_strata`: crystals at a colour.
* `SatakeTheory.isHalfTwisted_of_isStronglyCocartesian`: transports.
* `SatakeTheory.isHalfTwisted_of_retract`: retracts.
* `SatakeTheory.isHalfTwisted_of_strata`: detection on strata.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- A natural endomorphism of the identity that is minus the identity at an object is so at its
retracts. -/
theorem app_eq_neg_of_retract {A : Type*} [Category* A] [Preadditive A] (c : CatCenter A) {M N : A}
    (i : N ⟶ M) (p : M ⟶ N) (h : i ≫ p = 𝟙 N) (hM : c.app M = -𝟙 M) : c.app N = -𝟙 N := by
  rw [← Category.comp_id (c.app N), ← h, ← Category.assoc, ← CatCenter.naturality, hM]
  simp [h]

/-- Objects over a tuple are objects of the fibre. -/
theorem mem_fibre_of_obj_eq {D : Type w} [Category.{0} D] {A : SSet.{w}} {p : A ⟶ nerve D}
    {a : A _⦋0⦌} {d : D} (h : (indexFunctor p).obj (HomotopyCategory.mk a) = d) :
    a ∈ (fibre p (nerveEquiv.symm d)).obj _ :=
  (vertex_mem_fibre_iff p _ _).2
    (nerveEquiv.injective (h.trans (Equiv.apply_symm_apply _ _).symm))

/-- Families carried along a map are joined by strongly cocartesian arrows. -/
theorem Carries.exists_isStronglyCocartesian {D : Type w} [Category.{0} D] {A K : SSet.{w}}
    [Quasicategory A] {p : A ⟶ nerve D} {x y : D} {f : x ⟶ y}
    {a : K ⟶ (fibre p (nerveEquiv.symm x) : SSet)} {b : K ⟶ (fibre p (nerveEquiv.symm y) : SSet)}
    (h : Carries p f a b) (l : K _⦋0⦌) :
    ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj A) (a.app _ l).1 ⟶
      HomotopyCategory.mk (b.app _ l).1, (indexFunctor p).IsStronglyCocartesian f φ := by
  obtain ⟨F, ⟨hp, hc⟩, h₀, h₁⟩ := h
  have hf : p.app _ (MapEdge.component F h₀ h₁ l).edge = ComposableArrows.mk₁ f := by
    have h₁ := congrArg (fun g => SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ g)) hp
    have h₂ : SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ snd _ _ ≫
        SSet.yonedaEquiv.symm (nerve.edgeMk f).edge) = (nerve.edgeMk f).edge := by
      rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    exact ((SSet.yonedaEquiv_comp _ _).symm.trans h₁).trans h₂
  exact ⟨_, IsCoCartesianEdge.isStronglyCocartesian_homMk (e := MapEdge.component F h₀ h₁ l) (hc l)
    f hf⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

namespace LocalHecke

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hH in
/-- **Crystals on the chains over a colour are negated by the change of the sign** of the root when
their pullbacks to the chains over strata are. -/
theorem forall_isNegatedBy_of_strata {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    (hr : (Y.colour r).isHecke = true)
    (N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ {W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} (_ : IsStratumMap f)
      {s : Fin W.index.card}
      (hs : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s),
        ∀ e ∈ automorphismLoops (inputCentre hL (ρ := ⟨Y, W, f, s⟩) hr).1.app,
          Prestack.IsNegatedBy _ ((dmodPullback (localTransport hL (toInputIdentity hs))).app _ N)
            e) :
    ∀ e ∈ automorphismLoops (colourCentre hL hr).1.app, Prestack.IsNegatedBy _ N e := by
  let Z := localFibre hL (colourIdentity Y r)
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  let _ := fun Z : ClassicalPrestack k => hoPreadditive (Prestack.isStableCategory_qcoh Z.deRham)
  refine (ClassicalPrestack.hoCentre_app_eq_neg_iff Z (colourCentre hL hr)
    (colourCentre_mul_self hL hr) N).1 ?_
  let ι := {i : Σ (W : FactorisationOperad.{u + 1}) (_ : Y ⟶ W), Fin W.index.card //
    IsStratumMap i.2.1 ∧ InfinityCat.positionMap FactorisationOperad.toFinPtd i.2.1 r = some i.2.2}
  let F := fun i : ι => (hoFunctor.map
    (dmodPullback (localTransport hL (toInputIdentity i.2.2)))).toFunctor
  have (i : ι) : (F i).Additive := additive_hoFunctor_map.{u} (Prestack.isStableCategory_qcoh _)
    (Prestack.isStableCategory_qcoh _) (Prestack.isCocomplete_qcoh _)
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  refine eq_neg_id_of_detects_isIso F (fun f hf => ?_) _ ?_ (fun i => ?_) fun i =>
    Prestack.isIso_id_add_id _ _
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    refine (isInvertibleEdge_iff_isIso_class e).1 (isInvertibleEdge_of_strata hH hL e
      fun {W g} hg s hs => (isInvertibleEdge_iff_isIso_class _).2 (hf ⟨⟨W, g, s⟩, hg, hs⟩))
  · have e : Z.hoCentre (colourCentre hL hr) * Z.hoCentre (colourCentre hL hr) = 1 := by
      rw [← map_mul, colourCentre_mul_self, map_one]
    exact (CatCenter.mul_app _ _ _).symm.trans (congrArg (fun z : CatCenter _ => z.app _) e)
  · have key := hoFunctor_map_edgeHoClass _ _ _ (underlyingPullback_actEdge
      (localTransport hL (toInputIdentity i.2.2))
      (inputCentre hL (ρ := ⟨Y, _, i.1.2.1, i.1.2.2⟩) hr) (colourCentre hL hr)
      (localTransport_map_inputCentre hL hr _ hr rfl) N)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at key
    exact key.trans ((ClassicalPrestack.hoCentre_app_eq_neg_iff _ _ (inputCentre_mul_self hL hr)
      _).2 (h i.2.1 i.2.2))

variable {hL} in
omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Retracts of crystals negated by the change of the sign are negated. -/
theorem IsTwistedColour.of_retract
    {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}
    {M N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌}
    (i : SSet.hoObj N ⟶ SSet.hoObj M) (p : SSet.hoObj M ⟶ SSet.hoObj N) (h : i ≫ p = 𝟙 _)
    (hM : IsTwistedColour hL Y r M) : IsTwistedColour hL Y r N := fun hr => by
  let Z := localFibre hL (colourIdentity Y r)
  have := (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  let A : Preadditive (hoFunctor.obj (Prestack.QCoh Z.deRham : SSet.{u + 1})) :=
    hoPreadditive (Prestack.isStableCategory_qcoh Z.deRham)
  exact (ClassicalPrestack.hoCentre_app_eq_neg_iff Z _ (colourCentre_mul_self hL hr) N).1
    (@app_eq_neg_of_retract _ (hoFunctor.obj (Prestack.QCoh Z.deRham : SSet.{u + 1})).str A
      (Z.hoCentre (colourCentre hL hr)) _ _ i p h
        ((ClassicalPrestack.hoCentre_app_eq_neg_iff Z _ (colourCentre_mul_self hL hr) M).2 (hM hr)))

end LocalHecke

include hH

/-- **Transports of half-twisted sheaves** are half-twisted. -/
theorem isHalfTwisted_of_isStronglyCocartesian {x y : (localHeckeSheaves k H X) _⦋0⦌}
    (hx : IsHalfTwisted x) {R S : FactorisationOperad.{u + 1}} {f : R ⟶ S}
    (φ : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) x ⟶
      HomotopyCategory.mk y)
    [hφ : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian f φ] : IsHalfTwisted y := by
  have := quasicategory_localHeckeSheaves (X := X) hH
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  have he := SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian
    (isCoCartesianFibration_localHeckeSheaves hH) e f
  exact e.tgt_eq ▸ isHalfTwisted_end_of_isUniversalLocalEdge (leftFibrations_chains (X := X) hH).1
    e.edge (isUniversalLocalEdge_of_isCoCartesianEdge hH he) (e.src_eq.symm ▸ hx)

/-- Equivalent sheaves are half-twisted together. -/
theorem isHalfTwisted_iff_of_iso {x y : (localHeckeSheaves k H X) _⦋0⦌}
    (φ : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) x ≅
      HomotopyCategory.mk y) : IsHalfTwisted x ↔ IsHalfTwisted y :=
  ⟨fun hx => isHalfTwisted_of_isStronglyCocartesian hH hx φ.hom
      (hφ := .of_isIso _ ((indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).map φ.hom) φ.hom),
    fun hy => isHalfTwisted_of_isStronglyCocartesian hH hy φ.inv
      (hφ := .of_isIso _ ((indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).map φ.inv) φ.inv)⟩

/-- Sheaves over a tuple are given by families of crystals on the chains over its colours. -/
theorem exists_crystals {Y : FactorisationOperad.{u + 1}}
    {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
    {G : LocalHecke.TupleCrystals hL Y ⟶ vertexSections (LanglandsSpectral.localOperations k H X)
      (LocalHecke.localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)}
    (hG : IsEquivalence G) :
    ∃ E : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
          LocalHecke.TupleCrystals hL Y,
      ∀ x, ∃ φ : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) x.1 ≅
          HomotopyCategory.mk ((toFamily _ _ _ _).app _ (G.app _ (E.app _ x))),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 Y) φ.hom := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hL' := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hL'.1
  have hQ := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := quasicategory_moduleBase k
  have : Quasicategory (tupleFibre (LanglandsSpectral.localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) := hQ
  obtain ⟨-, -, E, -, hE⟩ := hG.comp (LevelFibre.isEquivalence_toFibre
    (LanglandsSpectral.localOperations k H X) (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y) hp)
  have := quasicategory_localHeckeSheaves (X := X) hH
  refine ⟨E, fun x => ?_⟩
  obtain ⟨e, he⟩ := hE.symm.exists_edge x
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let e' : Edge (X := (fibre q (nerveEquiv.symm Y) : SSet.{u + 1})) x
    ((LanglandsSpectral.toFibre _ _ _ _).app _ (G.app _ (E.app _ x))) := e
  let φ : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat q Y).obj) x ⟶
    HomotopyCategory.mk _ := HomotopyCategory.homMk e'.toTruncated
  have : IsIso φ := (isInvertibleEdge_iff_isIso_class e').1 he
  exact ⟨(fibreHo q Y).mapIso (asIso φ), isHomLift_fibreHo_map (p := q) φ⟩

/-- The crystals on the chains over the colours of a tuple, as functors on its fibre: a sheaf is
half-twisted when they are. -/
theorem exists_colourCrystals (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (Y : FactorisationOperad.{u + 1}) :
    ∃ S : ∀ r : Fin Y.index.card, (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
          (Prestack.QCoh (LocalHecke.localFibre hL (LocalHecke.colourIdentity Y r)).deRham :
            SSet.{u + 1}),
      ∀ x, IsHalfTwisted x.1 ↔ ∀ r, LocalHecke.IsTwistedColour hL Y r ((S r).app _ x) := by
  obtain ⟨G, hG, hGv⟩ := LocalHecke.exists_tupleCrystals hL Y
  obtain ⟨E, hE⟩ := exists_crystals hH hG
  refine ⟨fun r => E ≫ Pi.π _ r, fun x => ?_⟩
  obtain ⟨e, -⟩ := hE x
  refine (isHalfTwisted_iff_of_iso hH e).trans
    ((LocalHecke.isHalfTwisted_toFamily_iff _).trans (forall_congr' fun r => ?_))
  exact LocalHecke.isHalfTwistedAt_iff_isTwistedColour
    (ConcreteCategory.congr_hom (NatTrans.congr_app (hGv r) _) (E.app _ x))

/-- **Transport to a stratum**: when the result is half-twisted, the crystal at the colour that
stays is negated after pullback to the chains over the restriction. -/
theorem exists_stratumTransport {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W}
    (hf : IsStratumMap f) {r : Fin Y.index.card} (hr : (Y.colour r).isHecke = true)
    {s : Fin W.index.card}
    (hs : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {v : (vertexSections (LanglandsSpectral.localOperations k H X)
      (LocalHecke.localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) _⦋0⦌}
    {N : (Prestack.QCoh (LocalHecke.localFibre hL (LocalHecke.colourIdentity Y r)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hv : (valueAt _ _ _ _ r).app _ v = (LocalHecke.crystalSections hL Y r).app _ N) :
    ∃ (y : (localHeckeSheaves k H X) _⦋0⦌)
      (φ : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X))
        ((toFamily _ _ _ _).app _ v) ⟶ HomotopyCategory.mk y),
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian f φ ∧ (IsHalfTwisted y →
          ∀ e ∈ automorphismLoops (LocalHecke.inputCentre hL (ρ := ⟨Y, W, f, s⟩) hr).1.app,
            Prestack.IsNegatedBy _ ((dmodPullback (LocalHecke.localTransport hL
              (LocalHecke.toInputIdentity hs))).app _ N) e) := by
  have hL' := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA := isCoCartesianFibration_allObjects hL'
  obtain ⟨c, hc, -⟩ := hf.isSeparateAt
  have hO := fun (R : CommAlgCat.{u} k) (_ : IsReduced R) =>
    Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
      (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
      (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      (isBijectivePart_pushHom (σ := ComposableArrows.mk₁ f) fun _ _ hp hq =>
        (hf.existsUnique s).unique hp hq) R
  let G : (Δ[0] : SSet.{u + 1}) ⟶ vertexSections (LanglandsSpectral.localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y) := SSet.const v
  let a : (Δ[0] : SSet.{u + 1}) ⟶ (fibre ((InfinityCat.fullSubcomplex _ Set.univ).ι ≫
      sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    Subcomplex.lift G (range_le_fullSubcomplex G fun _ => Set.mem_univ _) ≫
      toFullFibre Set.univ (ComposableArrows.mk₀ Y)
  have h₁ : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι = G ≫ toFamily _ _ _ _ :=
    rfl
  have h₂ : G ≫ valueAt _ _ _ _ r = SSet.const N ≫ LocalHecke.crystalSections hL Y r :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const hv).trans (SSet.const_comp _ _).symm)
  obtain ⟨M, b, hb, hab, hN⟩ := LocalHecke.exists_carries_colour hL hA
    (fun _ _ _ => Set.mem_univ _) (r := r)
    (fun i => (hc s).trans (hc i).symm) (fun i => ⟨fun hi =>
      (hf.existsUnique s).unique hi hs, fun hi => hi ▸ hs⟩) hO h₁ h₂
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  let l : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hl' : (SSet.const N : Δ[0] ⟶ _).app _ l = N := InfinityCat.const_app_vertex _ _
  obtain ⟨φ, hφ⟩ := (hab.map (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (S := (InfinityCat.fullSubcomplex _ Set.univ).ι) rfl
    fun e he => isCoCartesianEdge_of_fullSubfamily hL' (fun _ _ _ => Set.mem_univ _)
      he).exists_isStronglyCocartesian l
  rw [← (InfinityCat.const_app_vertex v l : G.app _ l = v)]
  refine ⟨_, φ, hφ, fun hy => ?_⟩
  have hs' := (hf.isHecke_eq r s hs).trans hr
  have h₃ := (LocalHecke.isHalfTwistedAt_iff_isTwistedColour
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb _) l)).1
      ((LocalHecke.isHalfTwisted_toFamily_iff (b.app _ l).1).1 hy s) hs'
  have h₄ := (LocalHecke.forall_isNegatedBy_dmodPullback_iff hL (ρ := ⟨Y, W, f, s⟩) hr hO hs' hs
    (M.app _ l)).2 h₃
  have h₅ := LocalHecke.forall_isNegatedBy_of_isInvertibleEdge
    (LocalHecke.inputCentre_mul_self hL _) (hN.symm.exists_edge l) h₄
  rw [NatTrans.comp_app_apply, hl'] at h₅
  exact h₅

/-- **The half twist is detected on strata**: a sheaf over a tuple is half-twisted as soon as its
transports along all restrictions of the tuple to strata are. -/
theorem isHalfTwisted_of_strata {x : (localHeckeSheaves k H X) _⦋0⦌}
    {Y : FactorisationOperad.{u + 1}}
    (hx : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).obj (HomotopyCategory.mk x) = Y)
    (h : ∀ {W : FactorisationOperad.{u + 1}} {f : Y ⟶ W}, IsStratumMap f →
      ∃ (y : (localHeckeSheaves k H X) _⦋0⦌)
        (φ : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) x ⟶
          HomotopyCategory.mk y),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian f φ ∧ IsHalfTwisted y) :
    IsHalfTwisted x := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have := quasicategory_localHeckeSheaves (X := X) hH
  let q := indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
  obtain ⟨G, hG, hGv⟩ := LocalHecke.exists_tupleCrystals hL Y
  obtain ⟨E, hE⟩ := exists_crystals hH hG
  obtain ⟨e, he⟩ := hE ⟨x, mem_fibre_of_obj_eq hx⟩
  have hv := fun r => ConcreteCategory.congr_hom (NatTrans.congr_app (hGv r) _)
    (E.app _ ⟨x, mem_fibre_of_obj_eq hx⟩)
  refine (isHalfTwisted_iff_of_iso hH e).2
    ((LocalHecke.isHalfTwisted_toFamily_iff _).2 fun r =>
      (LocalHecke.isHalfTwistedAt_iff_isTwistedColour (hv r)).2 fun hr =>
        LocalHecke.forall_isNegatedBy_of_strata hH hL hr _ fun {W f} hf s hs => ?_)
  obtain ⟨y, φ, hφ, hy⟩ := exists_stratumTransport hH hf hr hs hL (hv r)
  obtain ⟨z, ψ, hψ, hz⟩ := h hf
  have := Functor.IsStronglyCocartesian.of_isIso q (𝟙 Y) e.hom
  have h₁ : q.IsStronglyCocartesian f (e.hom ≫ φ) := by
    simpa using (inferInstance : q.IsStronglyCocartesian (𝟙 Y ≫ f) (e.hom ≫ φ))
  exact hy ((isHalfTwisted_iff_of_iso hH
    (Functor.IsCocartesian.codomainUniqueUpToIso q f ψ (e.hom ≫ φ))).1 hz)

/-- Sheaves over base colours are half-twisted. -/
theorem isHalfTwisted_of_isHecke_eq_false {x : (localHeckeSheaves k H X) _⦋0⦌}
    {Y : FactorisationOperad.{u + 1}}
    (hx : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).obj (HomotopyCategory.mk x) = Y)
    (h : ∀ r, (Y.colour r).isHecke = false) : IsHalfTwisted x := by
  obtain ⟨S, hS⟩ := exists_colourCrystals hH (leftFibrations_chains (X := X) hH).1 Y
  exact (hS ⟨x, mem_fibre_of_obj_eq hx⟩).2 fun r hr =>
    absurd (hr.symm.trans (h r)) (by decide)

/-- **Retracts of half-twisted sheaves** over a tuple are half-twisted. -/
theorem isHalfTwisted_of_retract {Y : FactorisationOperad.{u + 1}}
    {x y : (localHeckeSheaves k H X) _⦋0⦌}
    (i : HomotopyCategory.mk (V := (truncation 2).obj (localHeckeSheaves k H X)) x ⟶
      HomotopyCategory.mk y) (r : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x) (h : i ≫ r = 𝟙 _)
    [hi : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 Y) i]
    [hr : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 Y) r]
    (hy : IsHalfTwisted y) : IsHalfTwisted x := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  obtain ⟨S, hS⟩ := exists_colourCrystals hH hL Y
  let x' : (fibreQCat q Y).obj _⦋0⦌ := ⟨x, mem_fibre_of_obj_eq (IsHomLift.domain_eq _ (𝟙 Y) i)⟩
  let y' : (fibreQCat q Y).obj _⦋0⦌ := ⟨y, mem_fibre_of_obj_eq (IsHomLift.domain_eq _ (𝟙 Y) r)⟩
  obtain ⟨i', hi'⟩ := exists_fibreHo_map_eq (p := q) (x := x') (y := y') i
  obtain ⟨r', hr'⟩ := exists_fibreHo_map_eq (p := q) (x := y') (y := x') r
  have h' : i' ≫ r' = 𝟙 _ := fibreHo_map_injective (p := q)
    (((fibreHo q Y).map_comp i' r').trans ((congrArg₂ (· ≫ ·) hi' hr').trans
      (h.trans ((fibreHo q Y).map_id (HomotopyCategory.mk x')).symm)))
  refine (hS x').2 fun c => ((hS y').1 hy c).of_retract ((hoFunctor.map (S c)).toFunctor.map i')
    ((hoFunctor.map (S c)).toFunctor.map r')
      (((hoFunctor.map (S c)).toFunctor.map_comp i' r').symm.trans
        ((congrArg (hoFunctor.map (S c)).toFunctor.map h').trans
          ((hoFunctor.map (S c)).toFunctor.map_id _)))

end SatakeTheory
