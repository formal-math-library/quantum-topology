import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafSigns
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.StepSigns
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts

/-!
# Products of the values of half-twisted sheaves at the inputs

The value of a section of sheaves at the start of an output is the tuple of the pullbacks of its
values at the inputs.  When the source is half-twisted, the tensor product of this tuple is negated
at all inputs.

## Main results

* `SatakeTheory.exists_leafEdge`: the projections of the tuple.
* `SatakeTheory.LocalHecke.negatedAtInputs_of_startTuple`: the tensor product is negated at all
  inputs.
* `SatakeTheory.LocalHecke.negatedAtInputs_transport`: so are pullbacks of half-twisted crystals at
  the output.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityCat.Operators DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback hoCentre_app_eq_neg_iff)

namespace SatakeTheory

/-- A map with its target changed to an equal one and back. -/
theorem eq_eqToHom_comp {C : Type*} [Category* C] {x y z : C} (g : x ⟶ y) (h : y = z) :
    g = eqToHom rfl ≫ (g ≫ eqToHom h) ≫ eqToHom h.symm := by
  subst h
  simp

section General

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  (r : Fin (π.obj (σ.obj 1)).card) (i : Fin (startPart (π := π) r).leaves.card)

/-- The value of a section at an input, as a crystal. -/
def leafCrystal :
    (Prestack.QCoh (partFibre hlift hfac (leafPart r i)).deRham : SSet.{u + 1}) _⦋0⦌ :=
  pulledSheaf hs (leafPart r i) (card_leaves_eq_one (leafPart r i) rfl) _
    (fibreSpaceIso_hom_base hlift hfac hc hW (partOperation (leafPart r i)))

/-- **The value at the start has the pullbacks of the values at the inputs as its members.** -/
theorem exists_leafEdge :
    ∃ e : Edge (LanglandsTheory.startTuple hlift hfac hc hW hs r) ((dmodPullback (operationTransport p
        hlift hfac ((SubOperation.toOperation σ).map (leafHom r i)))).app _
          (leafCrystal hlift hfac hc hW hs r i)).1,
      IsCoCartesianEdge (Prestack.qcohProj _) e.edge ∧
        (Prestack.qcohProj _).app _ e.edge = (NFin.rho.{u + 1} _ i).edge := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨T, hT⟩ := exists_partTransport_transport hlift hfac hc hW (σ := σ) (leafHom r i)
  let I := fibreSpaceIso hlift hfac hc hW (partOperation (startPart (π := π) r))
  have hI := fibreSpaceIso_hom_base hlift hfac hc hW (partOperation (startPart (π := π) r))
  let P := sectionsPullback (moduleFamilyProj k) I.hom hI
  let x := SSet.yonedaEquiv (partValue (leafPart r i) hs)
  have hA : P.app _ ((T.restrict (moduleFamilyProj k)).app _ x) =
      ((dmodPullback (operationTransport p hlift hfac
        ((SubOperation.toOperation σ).map (leafHom r i)))).app _
          (leafCrystal hlift hfac hc hW hs r i)).1 := by
    let D := deRhamMap (operationTransport p hlift hfac
      ((SubOperation.toOperation σ).map (leafHom r i)))
    let I' := fibreSpaceIso hlift hfac hc hW (partOperation (leafPart r i))
    have hI' := fibreSpaceIso_hom_base hlift hfac hc hW (partOperation (leafPart r i))
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_comp
      (moduleFamilyProj k) T.target T.target_base I.hom hI) (op ⦋0⦌)) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_comp
      (moduleFamilyProj k) I'.hom hI' (Prestack.dgPointsMap D) (Prestack.dgPointsMap_algebra D))
        (op ⦋0⦌)) x
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (LanglandsTheory.sectionsPullback_dgPointsMap D) (op ⦋0⦌))
        (leafCrystal hlift hfac hc hW hs r i).1
    have key : ∀ {g g' : (Prestack.dgPoints (partFibre hlift hfac (startPart (π := π) r)).deRham :
        SSet.{u + 1}) ⟶ _} (_ : g = g') (hg : g ≫ _ = Prestack.dgPoints.algebra _) (hg'),
          (sectionsPullback (moduleFamilyProj k) g hg).app (op ⦋0⦌) x =
            (sectionsPullback (moduleFamilyProj k) g' hg').app (op ⦋0⦌) x := by
      rintro _ _ rfl _ _
      rfl
    exact h₁.trans ((key hT _ _).trans (h₂.symm.trans h₃))
  let t := (T.valueEdge hs).map P
  refine ⟨SSet.Edge.mk t.edge t.src_eq (t.tgt_eq.trans hA),
    (isSymMonFunctor_sectionsPullback hm I.hom hI).2 _ (isCoCartesianEdge_of_isUniversalArrow
      (C := sectionsCategory hm _) (T.valueEdge hs)
        (T.isUniversalArrow_valueHom_of_level_eq hm hs rfl)), ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (sectionsPullback_proj (moduleFamilyProj k)
    I.hom hI) (op ⦋1⦌)) (T.valueEdge hs).edge).trans ?_
  refine (proj_valueEdge hs T).trans ((yonedaEquiv_partsPositions _).trans ?_)
  refine ComposableArrows.ext₁ rfl
    (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (leafPart r i) rfl)) ?_
  change (SubOperation.toFinPtd σ).map (leafHom r i) = eqToHom rfl ≫ FinPtd.rho _ i ≫
    eqToHom (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (leafPart r i) rfl)).symm
  rw [← leafHom_rho r i]
  exact eq_eqToHom_comp _ _

omit [Field k] [CharZero k] in
/-- The positions at the start of an output go to one position. -/
theorem mk₁_map_pushHom : ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map
    (LanglandsTheory.pushHom (π := π) r)) =
      (NFin.fold.{u + 1} (startPart (π := π) r).leaves.card).edge := by
  refine ComposableArrows.ext₁ rfl
    (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (endPart (π := π) r) rfl)) ?_
  change (SubOperation.toFinPtd σ).map (LanglandsTheory.pushHom r) =
    eqToHom rfl ≫ FinPtd.fold (startPart (π := π) r).leaves.card ≫
      eqToHom (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (endPart (π := π) r) rfl)).symm
  rw [← show (SubOperation.toFinPtd σ).map (LanglandsTheory.pushHom r) ≫ eqToHom
    (congrArg FinPtd.of.{u + 1} (card_leaves_eq_one (endPart (π := π) r) rfl)) =
      FinPtd.fold.{u + 1} (startPart (π := π) r).leaves.card from
        funext fun i => map_pushHom_apply r i]
  exact eq_eqToHom_comp _ _

end General

namespace LocalHecke

attribute [local instance] preadditiveCrystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {s : partPoints (localOperations k H X) (ComposableArrows.mk₁ f) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
    (ComposableArrows.mk₁ f) s)
  (hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 ⟨ComposableArrows.mk₁ f, s, hs⟩))
  (r : Fin Z.index.card)

/-- The crystals at the inputs of a section. -/
abbrev inputLeafCrystal (i) :=
  leafCrystal (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
    (isPullback_localChains k H X) (leftFibrations_localPoints hL) hs
      (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) r i

include hx in
/-- The crystal at an input of a section with half-twisted source is half-twisted. -/
theorem isNegatedBy_inputLeafCrystal {i} (ha : (Y.colour ((startPart
      (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin rfl
        i)).isHecke = true)
    {e} (he : e ∈ automorphismLoops (colourCentre hL ha).1.app) :
    Prestack.IsNegatedBy _ (inputLeafCrystal hL hs r i) e := by
  obtain ⟨-, hR, A, g, hg, hA⟩ := (mem_automorphismLoops_colourCentre_iff hL ha e).1 he
  have key := isNegationEdge_leaf_of_isHalfTwisted ⟨ComposableArrows.mk₁ f, s, hs⟩ r hx i
    ((localSpaceIso hL _).hom.app _ e) _ hR A g hg hA
  let I := localSpaceIso hL (partOperation (leafPart (π := FactorisationOperad.toFinPtd)
    (ρ := ComposableArrows.mk₁ f) r i))
  have hI := fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) (partOperation (leafPart (π := FactorisationOperad.toFinPtd)
        (ρ := ComposableArrows.mk₁ f) r i))
  rw [← SSet.δ_naturality_apply I.hom 1 e] at key
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hI (op ⦋0⦌))
    ((Prestack.dgPoints _ : SSet.{u + 1}).δ 1 e)
  have h₂ : Prestack.sectionMap _ (inputLeafCrystal hL hs r i) = I.hom ≫ partPoint _ ≫ s :=
    sectionMap_pulledSheaf hs _ _ _ hI
  change Prestack.IsNegationEdge _ ((Prestack.sectionMap _ (inputLeafCrystal hL hs r i)).app _ _)
    ((Prestack.sectionMap _ (inputLeafCrystal hL hs r i)).app _ e)
  rw [h₂]
  exact h₁ ▸ key

include hx in
/-- **The tensor product of the values of a half-twisted sheaf** is negated at all inputs. -/
theorem negatedAtInputs_of_startTuple
    {m : (Prestack.QCoh (localFibre hL ⟨Y, Z, f, r⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    (θ : Edge (LanglandsTheory.startTuple (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
        (leftFibrations_localPoints hL) hs r) m.1)
    (hθ : IsCoCartesianEdge (Prestack.qcohProj _) θ.edge)
    (hθp : (Prestack.qcohProj _).app _ θ.edge = ComposableArrows.mk₁ ((SubOperation.toFinPtd
      (ComposableArrows.mk₁ f)).map (LanglandsTheory.pushHom (π := FactorisationOperad.toFinPtd)
        (σ := ComposableArrows.mk₁ f) r))) :
    negatedAtInputs hL ⟨Y, Z, f, r⟩ (hoObj m) := by
  rintro ⟨a, ha, hac⟩
  obtain ⟨j, rfl⟩ : a ∈ Set.range ((startPart (π := FactorisationOperad.toFinPtd)
      (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact SubOperation.mem_leaves.2 hac
  choose π hπ using exists_leafEdge (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) hs r
  refine (hoCentre_app_eq_neg_iff _ _ (inputCentre_mul_self hL _) m).2 (isNegatedBy_tensor _ _
    (inputCentre_mul_self hL _) π hπ θ ⟨hθ, hθp.trans (mk₁_map_pushHom
      (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) r)⟩ j (fun e he => ?_)
        fun l hl => ?_)
  · let o : (⟨Y, Z, f, r⟩ : FactorisationOperation.{u + 1}) ⟶ colourIdentity Y _ :=
      toInputIdentity hac
    have hm (P) : (localTransport hL o).map ((inputCentre hL ha).1.app P) =
        (colourCentre hL ha).1.app ((localTransport hL o).obj P) :=
      localTransport_map_inputCentre hL ha o ha rfl P
    have h' := automorphismLoops_image (localTransport hL o) hm he
    have hN := isNegatedBy_inputLeafCrystal hL hs hx r ha h'
    exact hN
  · have hlr := SubOperation.mem_leaves.1 ((startPart (π := FactorisationOperad.toFinPtd)
      (σ := ComposableArrows.mk₁ f) r).leaves.orderEmbOfFin_mem rfl l)
    refine ⟨_, localTransport hL (toInputIdentity hlr), inputLeafCrystal hL hs r l, fun P => ?_,
      rfl⟩
    exact localTransport_map_inputCentre_eq_id hL ha hlr
      ((Finset.orderEmbOfFin _ rfl).injective.ne hl.symm) P

/-- **Half-twisted crystals at an output**, pulled back to the chains over the operation, are
negated at all inputs. -/
theorem negatedAtInputs_transport {N : HoCrystals (localFibre hL (colourIdentity Z r))}
    (hN : negatedAtInputs hL (colourIdentity Z r) N) : negatedAtInputs hL ⟨Y, Z, f, r⟩
      ((hoPullback (localTransport hL (toOutputIdentity r f))).obj N) := fun a =>
  have hr : (Z.colour r).isHecke = true := f.hecke_of_meets a.2.2 a.2.1
  have := fun P : Prestack k => Prestack.quasicategory_qcoh P
  negatedCrystals_hoPullback (localTransport hL (toOutputIdentity r f))
    (localTransport_map_inputCentre (ρ := ⟨Y, Z, f, r⟩) hL a.2.1 (toOutputIdentity r f) hr a.2.2)
      (hN ⟨r, hr, rfl⟩)

end LocalHecke

end SatakeTheory

end
