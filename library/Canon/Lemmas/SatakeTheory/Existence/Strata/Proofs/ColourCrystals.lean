import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist

/-!
# Sheaves over a tuple as crystals on the chains over its colours

Sheaves on the local Hecke spaces over a tuple of colours are families of crystals on the chains
over its colours.  Transport along an operator that restricts one colour is pullback of the crystal
there.

## Main definitions and results

* `SatakeTheory.LocalHecke.colourCrystal`: the crystal at a colour.
* `SatakeTheory.LocalHecke.areNaturallyEquivalent_colourCrystal`: transport.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (Y : FactorisationOperad.{u + 1})

/-- Families of crystals on the chains over the colours of a tuple, as sheaves over it. -/
def ofCrystals : TupleCrystals hL Y ⟶ (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) :=
  (exists_tupleCrystals hL Y).choose ≫ LanglandsSpectral.toFibre _ _ _ _

include hH in
/-- These are all sheaves. -/
theorem isEquivalence_ofCrystals : IsEquivalence (ofCrystals hL Y) := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hL' := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hL'.1
  have hQ := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := quasicategory_moduleBase k
  have : Quasicategory (tupleFibre (LanglandsSpectral.localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) := hQ
  exact (exists_tupleCrystals hL Y).choose_spec.1.comp (LevelFibre.isEquivalence_toFibre
    (LanglandsSpectral.localOperations k H X) (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y) hp)

/-- Sheaves over a tuple, as families of crystals on the chains over its colours. -/
def toCrystals : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      TupleCrystals hL Y :=
  (isEquivalence_ofCrystals hL hH Y).2.2.choose

/-- The crystals of the sheaf of a family are the family. -/
theorem ofCrystals_toCrystals :
    AreNaturallyEquivalent (𝟙 _) (ofCrystals hL Y ≫ toCrystals hL hH Y) :=
  (isEquivalence_ofCrystals hL hH Y).2.2.choose_spec.1

/-- The sheaf of the crystals of a sheaf is the sheaf. -/
theorem toCrystals_ofCrystals :
    AreNaturallyEquivalent (toCrystals hL hH Y ≫ ofCrystals hL Y) (𝟙 _) :=
  (isEquivalence_ofCrystals hL hH Y).2.2.choose_spec.2

/-- This is an equivalence. -/
theorem isEquivalence_toCrystals : IsEquivalence (toCrystals hL hH Y) := by
  obtain ⟨h₁, h₂, -⟩ := isEquivalence_ofCrystals hL hH Y
  exact ⟨h₂, h₁, _, (toCrystals_ofCrystals hL hH Y).symm, (ofCrystals_toCrystals hL hH Y).symm⟩

/-- **The crystal at a colour** of a sheaf over a tuple. -/
def colourCrystal (r : Fin Y.index.card) : (fibre (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) :=
  toCrystals hL hH Y ≫ Pi.π _ r

/-- A sheaf is half-twisted when its crystals at the colours are. -/
theorem isHalfTwisted_iff_colourCrystal (x : (fibre (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) :
    IsHalfTwisted x.1 ↔ ∀ r, IsTwistedColour hL Y r ((colourCrystal hL hH Y r).app _ x) := by
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  have := (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have := quasicategory_fibre q (nerveEquiv.symm Y)
  obtain ⟨e, he⟩ := (toCrystals_ofCrystals hL hH Y).symm.exists_edge x
  let φ : HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat q Y).obj) x ⟶
    HomotopyCategory.mk ((toCrystals hL hH Y ≫ ofCrystals hL Y).app _ x) :=
      HomotopyCategory.homMk e.toTruncated
  have : IsIso φ := (isInvertibleEdge_iff_isIso_class e).1 he
  refine (isHalfTwisted_iff_of_iso hH ((fibreHo q Y).mapIso (asIso φ))).trans
    ((isHalfTwisted_toFamily_iff _).trans (forall_congr' fun r => ?_))
  exact isHalfTwistedAt_iff_isTwistedColour (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((exists_tupleCrystals hL Y).choose_spec.2 r) _) _)

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The crystal at one colour of a family preserves small colimits. -/
theorem preservesSmallColimits_crystalAt (r : Fin Y.index.card) :
    SSet.PreservesSmallColimits.{u} (Pi.π (fun r : Fin Y.index.card =>
      (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})) r) := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hS := isStableCategory_vertexSections (LanglandsSpectral.localOperations k H X)
    (localAlgebras k H X) (ComposableArrows.mk₀ Y)
  obtain ⟨hG, hGv⟩ := (exists_tupleCrystals hL Y).choose_spec
  have := hG.1
  have := hS.quasicategory
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham).quasicategory
  have := quasicategory_moduleBase k
  have := quasicategory_sectionsOver hp.1
    (LanglandsTheory.Sections.positionBase (LanglandsSpectral.localOperations k H X)
      (localAlgebras k H X) (ComposableArrows.mk₀ Y) r)
  exact FurtherTheory.ModuleAlong.preservesSmallColimits_of_comp
    (isEquivalence_crystalSections hL Y r) ((congrArg _ (hGv r)).mp
      (PresentableObj.preservesSmallColimits_comp hG.preservesSmallColimits
        (preservesSmallColimits_restriction_vertexBase _ _ _ _ _)))

/-- The crystal at a colour preserves small colimits. -/
theorem preservesSmallColimits_colourCrystal (r : Fin Y.index.card) :
    SSet.PreservesSmallColimits.{u} (colourCrystal hL hH Y r) := by
  have h := isEquivalence_toCrystals hL hH Y
  have := h.1
  have := h.2.1
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham).quasicategory
  exact PresentableObj.preservesSmallColimits_comp h.preservesSmallColimits
    (preservesSmallColimits_crystalAt hL Y r)

variable {Y} in
/-- Sheaves over one colour are the crystals there. -/
theorem isEquivalence_colourCrystal {r : Fin Y.index.card} (hr : ∀ r', r' = r) :
    IsEquivalence (colourCrystal hL hH Y r) := by
  have : IsIso (Pi.π (fun r : Fin Y.index.card =>
      (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})) r) := by
    let _ : Unique (Fin Y.index.card) := ⟨⟨r⟩, hr⟩
    let f := fun r : Fin Y.index.card =>
      (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})
    have e : (productUniqueIso f).hom = Pi.π f r :=
      (Category.comp_id _).symm.trans (IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _)
        (limitConeOfUnique f).isLimit ⟨r⟩)
    exact e ▸ inferInstance
  have h := isEquivalence_toCrystals hL hH Y
  have := h.2.1
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham).quasicategory
  exact h.comp (isEquivalence_of_isIso _)

/-- The crystal at a colour of the sheaves given by sections. -/
theorem areNaturallyEquivalent_toFibre_colourCrystal {r : Fin Y.index.card} {K : SSet.{u + 1}}
    {c : K ⟶ vertexSections (LanglandsSpectral.localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)}
    {M : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})}
    (h : c ≫ valueAt _ _ _ _ r = M ≫ crystalSections hL Y r) :
    AreNaturallyEquivalent
      ((c ≫ LanglandsSpectral.toFibre _ _ _ (ComposableArrows.mk₀ Y)) ≫ colourCrystal hL hH Y r)
      M := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have hT := isEquivalence_toCrystals hL hH Y
  have := hT.1
  have := hT.2.1
  have := (Prestack.isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham).quasicategory
  have := quasicategory_sectionsOver hp.1
    (LanglandsTheory.Sections.positionBase (LanglandsSpectral.localOperations k H X)
      (localAlgebras k H X) (ComposableArrows.mk₀ Y) r)
  obtain ⟨⟨-, hV, G', h₁, h₂⟩, hGv⟩ := (exists_tupleCrystals hL Y).choose_spec
  let G := (exists_tupleCrystals hL Y).choose
  obtain ⟨-, -, R, h₃, -⟩ := isEquivalence_crystalSections hL Y r
  -- the family of crystals of the sections
  have e₁ : AreNaturallyEquivalent c ((c ≫ G') ≫ G) := by
    simpa using (h₂.comp_left c).symm
  have e₂ : AreNaturallyEquivalent ((c ≫ LanglandsSpectral.toFibre _ _ _ (ComposableArrows.mk₀ Y)) ≫
      toCrystals hL hH Y) (c ≫ G') := by
    have := (e₁.comp_right (LanglandsSpectral.toFibre _ _ _ (ComposableArrows.mk₀ Y))).comp_right
      (toCrystals hL hH Y)
    exact this.trans ((ofCrystals_toCrystals hL hH Y).symm.comp_left (c ≫ G'))
  have e₃ : AreNaturallyEquivalent (((c ≫ G') ≫ Pi.π _ r) ≫ crystalSections hL Y r)
      (M ≫ crystalSections hL Y r) := by
    have := e₁.symm.comp_right (valueAt _ _ _ _ r)
    rw [Category.assoc, hGv r, h] at this
    exact this
  have e₄ : AreNaturallyEquivalent ((c ≫ G') ≫ Pi.π _ r) M := by
    have := (h₃.comp_left ((c ≫ G') ≫ Pi.π _ r)).trans ((e₃.comp_right R).trans
      (h₃.comp_left M).symm)
    exact this
  exact (e₂.comp_right (Pi.π _ r)).trans e₄

variable {Y} {W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}
  {s : Fin W.index.card}

include hH in
/-- Chains over an operation with one input are, by transport, the chains over its output. -/
theorem isEquivalence_fiber_toOutputIdentity
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some s ↔ i = r)
    (R : CommAlgCat.{u} k) (_ : IsReduced R) : (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL (toOutputIdentity s f)) R)).IsEquivalence :=
  Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
    (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
    (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    (isBijectivePart_pushHom (σ := ComposableArrows.mk₁ f) fun _ _ hp hq =>
      ((hf _).1 hp).trans ((hf _).1 hq).symm) R

/-- **Transport along a restriction of one colour** is pullback of the crystal at it. -/
theorem areNaturallyEquivalent_colourCrystal (hs : ∀ s', s = s')
    (hf : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some s ↔ i = r)
    {F : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm W)}
    (hF : Carries (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) f (𝟙 _) F) :
    AreNaturallyEquivalent
      (F ≫ colourCrystal hL hH W s ≫ dmodPullback (localTransport hL (toOutputIdentity s f)))
      (colourCrystal hL hH Y r ≫
        dmodPullback (localTransport hL (toInputIdentity ((hf r).2 rfl)))) := by
  have hL' := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hA := isCoCartesianFibration_allObjects hL'
  let G := (exists_tupleCrystals hL Y).choose
  obtain ⟨hG, hGv⟩ := (exists_tupleCrystals hL Y).choose_spec
  let a : TupleCrystals hL Y ⟶ (fibre ((InfinityCat.fullSubcomplex _ Set.univ).ι ≫
      sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    Subcomplex.lift G (range_le_fullSubcomplex G fun _ => Set.mem_univ _) ≫
      toFullFibre Set.univ (ComposableArrows.mk₀ Y)
  have h₁ : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι = G ≫ toFamily _ _ _ _ :=
    rfl
  obtain ⟨M, b, hb, hab, hN⟩ := LocalHecke.exists_carries_colour hL hA
    (fun _ _ _ => Set.mem_univ _) (r := r) hs hf
      (isEquivalence_fiber_toOutputIdentity hL hH hf) h₁ (hGv r)
  have hc : Carries (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) f (ofCrystals hL Y)
        ((b ≫ (sectionsInto _ _).ι) ≫ LanglandsSpectral.toFibre _ _ _ (ComposableArrows.mk₀ W)) :=
    hab.map (q := sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (S := (InfinityCat.fullSubcomplex _ Set.univ).ι) rfl
        fun e he => isCoCartesianEdge_of_fullSubfamily hL' (fun _ _ _ => Set.mem_univ _) he
  have := hL'.1
  have hQ := fun Y => quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y)
  have := fun Z : ClassicalPrestack k => (Prestack.isStableCategory_qcoh Z.deRham).quasicategory
  let p := dmodPullback (localTransport hL (toOutputIdentity s f))
  have e₁ := (((hF.precomp (ofCrystals hL Y)).unique hL' hc).comp_right
    (colourCrystal hL hH W s)).trans (areNaturallyEquivalent_toFibre_colourCrystal hL hH W hb)
  have e₂ := ((e₁.comp_right p).trans hN.symm).comp_left (toCrystals hL hH Y)
  have e₃ := ((toCrystals_ofCrystals hL hH Y).symm.comp_right F).comp_right
    (colourCrystal hL hH W s ≫ p)
  exact e₃.trans e₂

end SatakeTheory.LocalHecke
