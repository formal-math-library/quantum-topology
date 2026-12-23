import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.SatakeTheory.Existence.FullFactors
import Canon.Lemmas.SatakeTheory.Existence.OperatorTuples
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Existence.SplitFibre

/-!
# Tuples of half-twisted sheaves

The crystals on the chains over a colour of a tuple are those on the chains over this colour alone.
So the half-twisted sheaves over a tuple are, by transport, the families of half-twisted sheaves
over its colours.

## Main results

* `SatakeTheory.splitsFibre_automorphicFamily`, `SatakeTheory.hasTuples_automorphicFamily`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)
open FactorisationOperad (single)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The map to a colour of a tuple alone keeps the position of this colour only. -/
theorem positionMap_eq_some_iff (Y : FactorisationOperad.{u + 1}) (r i : Fin Y.index.card) :
    InfinityCat.positionMap FactorisationOperad.toFinPtd (SatakeTheory.positionMap Y r) i =
      some (0 : Fin 1) ↔ i = r :=
  ⟨eq_of_positionIndex, fun h => h ▸ positionIndex_self _ _⟩

/-- Sections over a tuple with one colour come from crystals as soon as their values there do. -/
theorem eq_aloneSections {W : FactorisationOperad.{u + 1}} {s : Fin W.index.card}
    (hs : ∀ i, s = i) {K : SSet.{u + 1}}
    {b : K ⟶ (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ W) : SSet.{u + 1})}
    {M : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity W s)).deRham : SSet.{u + 1})}
    (h : b ≫ valueAt _ _ _ _ s = M ≫ crystalSections hL W s) :
    b = M ≫ aloneSections hL hs (BasedFunctor.id _) := by
  refine vertexSections_hom_ext fun i => ?_
  obtain rfl := hs i
  rw [h, Category.assoc]
  exact congrArg (M ≫ ·) (aloneSections_colourValue hL hs (BasedFunctor.id _)).symm

/-- Two equivalences with one target differ by an equivalence of their sources. -/
theorem exists_isEquivalence_comp {A B C : SSet.{u}} {p : A ⟶ C} {q : B ⟶ C} (hp : IsEquivalence p)
    (hq : IsEquivalence q) : ∃ E : A ⟶ B, IsEquivalence E ∧ AreNaturallyEquivalent p (E ≫ q) ∧
      ∀ {K : SSet.{u}} {N : K ⟶ A} {M : K ⟶ B}, AreNaturallyEquivalent (N ≫ p) (M ≫ q) →
        AreNaturallyEquivalent M (N ≫ E) := by
  obtain ⟨h₁, h₂, G, h, h'⟩ := id hq
  exact ⟨p ≫ G, hp.comp ⟨h₂, h₁, _, h'.symm, h.symm⟩, (h'.comp_left p).symm,
    fun {_ _ M} e => (h.comp_left M).trans (e.symm.comp_right G)⟩

/-- **Crystals over a colour of a tuple** are those over the colour alone. -/
theorem exists_isEquivalence_crystals {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W}
    {r : Fin Y.index.card} {s : Fin W.index.card}
    (hf : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s)
    (hI : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL (toInputIdentity hf)) R)).IsEquivalence)
    (hO : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL (toOutputIdentity s f)) R)).IsEquivalence) :
    ∃ E : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) ⟶
        Prestack.QCoh (localFibre hL (colourIdentity W s)).deRham, IsEquivalence E ∧
      AreNaturallyEquivalent (dmodPullback (localTransport hL (toInputIdentity hf)))
        (E ≫ dmodPullback (localTransport hL (toOutputIdentity s f))) ∧
      ∀ {K : SSet.{u + 1}} {N : K ⟶ Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham}
        {M : K ⟶ Prestack.QCoh (localFibre hL (colourIdentity W s)).deRham},
        AreNaturallyEquivalent (N ≫ dmodPullback (localTransport hL (toInputIdentity hf)))
          (M ≫ dmodPullback (localTransport hL (toOutputIdentity s f))) →
        AreNaturallyEquivalent M (N ≫ E) := by
  have hp := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact exists_isEquivalence_comp (ClassicalPrestack.isEquivalence_pullback_deRhamMap _ hI)
    (ClassicalPrestack.isEquivalence_pullback_deRhamMap _ hO)

/-- **Half-twisted sheaves over a tuple** are by transport the families of half-twisted sheaves over
its colours, when chains over a colour of the tuple are those over the colour alone. -/
theorem splitsFibre_positionMap [InnerFibration (automorphicFamily.proj k H X)]
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
    (Y : FactorisationOperad.{u + 1})
    (hI : ∀ (r : Fin Y.index.card) (R : CommAlgCat.{u} k), IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (localTransport hL
        (toInputIdentity ((positionMap_eq_some_iff Y r r).2 rfl))) R)).IsEquivalence)
    (hO : ∀ (r : Fin Y.index.card) (R : CommAlgCat.{u} k), IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (localTransport hL
        (toOutputIdentity (0 : Fin 1) (SatakeTheory.positionMap Y r))) R)).IsEquivalence) :
    SplitsFibre (automorphicFamily.proj k H X) (SatakeTheory.positionMap Y) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  let P := halfTwistedObjects k H X
  have hP : IsClosedUnderEquivalences P := isClosedUnderEquivalences_isHalfTwisted
  choose E hE hE' hE'' using fun r => exists_isEquivalence_crystals hL
    ((positionMap_eq_some_iff Y r r).2 rfl) (hI r) (hO r)
  let Q : Fin Y.index.card → SSet.{u + 1} := fun r =>
    (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})
  have : ∀ r, Quasicategory (Q r) := fun r => (hE r).1
  obtain ⟨G₀, hG₀⟩ := exists_hom_vertexSections (ω := localOperations k H X)
    (β := localAlgebras k H X) (p := moduleFamilyProj k) (σ₀ := ComposableArrows.mk₀ Y)
    (L := ∏ᶜ Q) fun r => Pi.π Q r ≫ crystalSections hL Y r
  have hG₀e : IsEquivalence G₀ := isEquivalence_of_valueAt hp.1 (S := Q) (pr := Pi.π Q)
    (isEquivalence_piLift_π Q) (fun r => isEquivalence_crystalSections hL Y r) hG₀
  have hs : ∀ (r : Fin Y.index.card) (i : Fin (single (Y.colour r)).index.card), (0 : Fin 1) = i :=
    fun r i => Subsingleton.elim (α := Fin 1) _ _
  let S : Fin Y.index.card → SSet.{u + 1} := fun r => vertexSections (localOperations k H X)
    (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ (single (Y.colour r)))
  let A : ∀ r, (Prestack.QCoh (localFibre hL
      (colourIdentity (single (Y.colour r)) (0 : Fin 1))).deRham : SSet.{u + 1}) ⟶ S r := fun r =>
    aloneSections hL (hs r) (BasedFunctor.id _)
  let F : ∀ r, ∏ᶜ Q ⟶ S r := fun r => Pi.π Q r ≫ E r ≫ A r
  have hFv : ∀ r, F r ≫ valueAt _ _ _ _ (0 : Fin 1) =
      (Pi.π Q r ≫ E r) ≫ crystalSections hL (single (Y.colour r)) (0 : Fin 1) := fun r =>
    (Category.assoc _ _ _).trans ((congrArg (Pi.π Q r ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (E r ≫ ·) (aloneSections_colourValue hL (hs r) (BasedFunctor.id _))))).trans
        (Category.assoc _ _ _).symm)
  have hF : IsEquivalence (Pi.lift F) := isEquivalence_piMap (fun r => E r ≫ A r) fun r =>
    (hE r).comp (isEquivalence_aloneSections hL (hs r) fun R _ => isEquivalence_fiber_id hL _ R)
  have hPF : ∀ v, (toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)).app _ (G₀.app _ v) ∈ P ↔
        ∀ r, (toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
          (ComposableArrows.mk₀ (single (Y.colour r)))).app _ ((F r).app _ v) ∈ P := fun v => by
    refine (isHalfTwisted_toFamily_iff _).trans (forall_congr' fun r => ?_)
    refine Iff.trans ?_ ((isHalfTwisted_toFamily_iff
      (σ₀ := ComposableArrows.mk₀ (single (Y.colour r))) _).trans
        ⟨fun h => h (0 : Fin 1), fun h i => hs r i ▸ h⟩).symm
    exact isHalfTwistedAt_iff_of_pullbacks hL ((positionMap_eq_some_iff Y r r).2 rfl) rfl (hI r)
      (hO r) (N := Pi.π Q r) (M := Pi.π Q r ≫ E r)
      (Category.assoc (Pi.π Q r) (E r) _ ▸ (hE' r).comp_left (Pi.π Q r)) v
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hG₀ r) _) v)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hFv r) _) v)
  let V : Set ((∏ᶜ Q) _⦋0⦌) := {v | (toFamily (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k) (ComposableArrows.mk₀ Y)).app _ (G₀.app _ v) ∈ P}
  let a : (InfinityCat.fullSubcomplex _ V : SSet.{u + 1}) ⟶
      sectionsInto P (ComposableArrows.mk₀ Y) := InfinityCat.fullMap G₀ fun _ h => h
  refine SplitsFibre.of_model hA (j := a ≫ toFullFibre P (ComposableArrows.mk₀ Y)) ?_
    (V' := fun r => sectionsInto P (ComposableArrows.mk₀ (single (Y.colour r))))
    (j' := fun r => toFullFibre P (ComposableArrows.mk₀ (single (Y.colour r))))
    (fun r => isEquivalence_toFullFibre hP _ hp)
    (G := fun r => InfinityCat.fullMap (F r) fun v hv => (hPF v).1 hv r) ?_ fun r _ ht => ?_
  · exact (hG₀e.fullMap rfl (hP.mem_of_sectionEdge hp.1 (ComposableArrows.mk₀ Y))).comp
      (isEquivalence_toFullFibre hP _ hp)
  · have : ∀ r, Quasicategory (sectionsInto P (ComposableArrows.mk₀ (single (Y.colour r))) :
        SSet.{u + 1}) := fun r => (isEquivalence_toFullFibre hP _ hp).1
    exact isEquivalence_piLift_fullMap hF
      (fun r => hP.mem_of_sectionEdge hp.1 (ComposableArrows.mk₀ (single (Y.colour r)))) hPF
  · let ι := (InfinityCat.fullSubcomplex (∏ᶜ Q) V).ι
    have ha : (a ≫ toFullFibre P (ComposableArrows.mk₀ Y)) ≫ (fibre _ _).ι ≫
        (automorphicFamily k H X).ι = (ι ≫ G₀) ≫ toFamily (localOperations k H X)
          (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ Y) := rfl
    obtain ⟨M, b, hb, hab, hM⟩ := exists_carries_colour (P := P) hL hA
      (fun e he hx => isHalfTwisted_end_of_isUniversalLocalEdge hL e he hx) (hs r)
      (positionMap_eq_some_iff Y r) (hO r) ha (N := ι ≫ Pi.π Q r) ((Category.assoc ι G₀ _).trans
        ((congrArg (ι ≫ ·) (hG₀ r)).trans (Category.assoc ι _ _).symm))
    have : Quasicategory (fibre (automorphicFamily.proj k H X)
        (nerveEquiv.symm (single (Y.colour r))) : SSet.{u + 1}) := quasicategory_fibre _ _
    refine ((carries_comp ht _).unique hA hab).trans (AreNaturallyEquivalent.comp_right ?_ _)
    have hbM : b ≫ (sectionsInto P (ComposableArrows.mk₀ (single (Y.colour r)))).ι = M ≫ A r :=
      eq_aloneSections hL (hs r) ((Category.assoc b _ _).trans hb)
    refine areNaturallyEquivalent_of_comp_ι ?_
    rw [hbM, InfinityCat.fullMap_ι]
    exact (hE'' r hM).comp_right (A r)

/-- The map to a colour of a tuple alone has the labels, nodes and runs of this colour. -/
theorem isBijectivePart_toInputIdentity (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card)
    (h : InfinityCat.positionMap FactorisationOperad.toFinPtd (SatakeTheory.positionMap Y r) r =
      some (0 : Fin 1)) : IsBijectivePart (toInputIdentity h) :=
  Hecke.isBijectivePart_of_inputs
    (fun ha hb _ _ => (eq_of_positionIndex ha.2).trans (eq_of_positionIndex hb.2).symm)
    (fun _ _ h => h) Function.bijective_id id
    (Set.Subset.antisymm FactorisationOperation.inputsBelow_subset fun a ha =>
      ⟨ha.1, a, trivial, rfl, congrArg some (eq_of_positionIndex ha.2)⟩)

end SatakeTheory.LocalHecke

namespace SatakeTheory

open LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [InnerFibration (automorphicFamily.proj k H X)]

/-- **Half-twisted sheaves over a tuple are families of half-twisted sheaves over its colours**, for
a connected reductive group. -/
theorem splitsFibre_automorphicFamily (hH : HopfAlgebra.IsReductive k H)
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) (Y : FactorisationOperad.{u + 1}) :
    SplitsFibre (automorphicFamily.proj k H X) (SatakeTheory.positionMap Y) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have key : ∀ {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}, IsBijectivePart o →
      ∀ R : CommAlgCat.{u} k, (Functor.Fiber.inducedFunctor
        (fiberInclusion_comp_eq (localTransport hL o) R)).IsEquivalence := fun ho R =>
    Hecke.isEquivalence_fiber_rootedTransport_of_isBijectivePart
      (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
      (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
      (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
        isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) ho R
  refine splitsFibre_positionMap hL hA Y
    (fun r R _ => key (isBijectivePart_toInputIdentity Y r _) R) fun r R _ =>
      key (isBijectivePart_pushHom (σ := ComposableArrows.mk₁ (SatakeTheory.positionMap Y r))
        fun p q hp hq => ?_) R
  exact ((positionMap_eq_some_iff Y r p).1 hp).trans ((positionMap_eq_some_iff Y r q).1 hq).symm

/-- **The homotopy category of half-twisted sheaves has tuples**, for a connected reductive
group. -/
theorem hasTuples_automorphicFamily (hH : HopfAlgebra.IsReductive k H)
    (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) :
    HasTuples (indexFunctor (automorphicFamily.proj k H X)) :=
  hasTuples_indexFunctor hA fun Y => (splitsFibre_automorphicFamily hH hA Y).hasProductFibre

end SatakeTheory

end
