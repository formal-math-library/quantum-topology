import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EquivalenceTransport
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValue
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackTransport
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Transport of crystals along an operator with one input

Let an operator have one output with one input, and let chains over its operation be those over the
identity of the output.  Transport of sheaves along it is then pullback of crystals to the chains
over the operation, for the sheaves of any class that is kept by transport.

## Main results

* `SatakeTheory.LocalHecke.exists_carries_colour`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)

namespace SatakeTheory.LocalHecke

/-- The pullback of D-modules, read on families of modules. -/
private theorem comp_dmodPullback_ι {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) {K : SSet.{u + 1}}
    (N : K ⟶ (Prestack.QCoh B.deRham : SSet.{u + 1})) :
    (N ≫ dmodPullback F) ≫ (Prestack.QCoh A.deRham).ι =
      (N ≫ (Prestack.QCoh B.deRham).ι) ≫ sectionsPullback (moduleFamilyProj k)
        (Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F))
        (Prestack.dgPointsMap_algebra _) := by
  refine (Category.assoc _ _ _).trans ((congrArg (N ≫ ·) (underlyingMap_ι _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg ((N ≫ (Prestack.QCoh B.deRham).ι) ≫ ·)
    (LanglandsTheory.sectionsPullback_dgPointsMap _).symm)

/-- A map is its composite with a functor and an inverse of it. -/
private theorem areNaturallyEquivalent_comp_comp {K A B : SSet.{u}} [Quasicategory A] {G : A ⟶ B}
    {F : B ⟶ A} (h : AreNaturallyEquivalent (G ≫ F) (𝟙 A)) (V : K ⟶ A) :
    AreNaturallyEquivalent V ((V ≫ G) ≫ F) := by
  have := (h.comp_left V).symm
  rwa [Category.comp_id, ← Category.assoc] at this

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

variable {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} {r : Fin Y.index.card}
  {s : Fin W.index.card}

omit [CharZero k] in
/-- The identity of the chains over an operation is an equivalence on the chains over an algebra. -/
theorem isEquivalence_fiber_id (ρ : FactorisationOperation.{u + 1}) (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq
      (BasedFunctor.id (localFibre hL ρ).toBasedCategory) R)).IsEquivalence :=
  inferInstanceAs (𝟭 _).IsEquivalence

/-- Crystals on the chains over a colour, as sections at it. -/
abbrev crystalSections (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :=
  colourSections hL (BasedFunctor.id (localFibre hL (colourIdentity Y r)).toBasedCategory)

/-- Sections at a colour are crystals on the chains over it. -/
theorem isEquivalence_crystalSections (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card) :
    IsEquivalence (crystalSections hL Y r) :=
  isEquivalence_colourSections hL fun R _ => isEquivalence_fiber_id hL _ R

/-- **Transport along an operator with one input** is pullback of crystals to the chains over its
operation, when these are the chains over the output, among the objects of any class that is kept by
transport. -/
theorem exists_carries_colour {P : Set ((localHeckeSheaves k H X) _⦋0⦌)}
    (hA : IsCoCartesianFibration ((InfinityCat.fullSubcomplex _ P).ι ≫
      sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    (hP : ∀ e, IsUniversalLocalEdge k H X e → (localHeckeSheaves k H X).δ 1 e ∈ P →
      (localHeckeSheaves k H X).δ 0 e ∈ P)
    (hs : ∀ i, s = i) (hf : ∀ i, positionMap FactorisationOperad.toFinPtd f i = some s ↔ i = r)
    (hO : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (localTransport hL (toOutputIdentity s f)) R)).IsEquivalence)
    {K : SSet.{u + 1}}
    {a : K ⟶ (fibre ((InfinityCat.fullSubcomplex _ P).ι ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm Y) : SSet.{u + 1})}
    {a' : K ⟶ (vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y) : SSet.{u + 1})}
    (ha : a ≫ (fibre _ _).ι ≫ (InfinityCat.fullSubcomplex _ P).ι = a' ≫ toFamily _ _ _ _)
    {N : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})}
    (hN : a' ≫ valueAt _ _ _ _ r = N ≫ crystalSections hL Y r) :
    ∃ (M : K ⟶ (Prestack.QCoh (localFibre hL (colourIdentity W s)).deRham : SSet.{u + 1}))
      (b : K ⟶ (sectionsInto P (ComposableArrows.mk₀ W) : SSet.{u + 1})),
      b ≫ (sectionsInto _ _).ι ≫ valueAt _ _ _ _ s = M ≫ crystalSections hL W s ∧
      Carries ((InfinityCat.fullSubcomplex _ P).ι ≫ sheafFamily.proj
        (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) f a
          (b ≫ toFullFibre _ _) ∧
      AreNaturallyEquivalent (N ≫ dmodPullback (localTransport hL (toInputIdentity ((hf r).2 rfl))))
        (M ≫ dmodPullback (localTransport hL (toOutputIdentity s f))) := by
  have hp := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have := quasicategory_moduleBase k
  have hin := isTransportedMap_fibreMap (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (σ := ComposableArrows.mk₁ f)
    (Ψ := (BasedFunctor.id _).comp (localTransport hL (toInputIdentity ((hf r).2 rfl))))
    (Φ := BasedFunctor.id _)
    (toInput (π := FactorisationOperad.toFinPtd) (f := f) ((hf r).2 rfl)) (𝟙 _)
  have hout := isTransportedMap_fibreMap (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) (σ := ComposableArrows.mk₁ f)
    (Ψ := (BasedFunctor.id _).comp (localTransport hL (toOutputIdentity s f)))
    (Φ := BasedFunctor.id _)
    (pushHom (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) s) (𝟙 _)
  obtain ⟨_, _, G, -, hG⟩ := ClassicalPrestack.isEquivalence_pullback_deRhamMap
    (localTransport hL (toOutputIdentity s f)) hO
  let V := N ≫ dmodPullback (localTransport hL (toInputIdentity ((hf r).2 rfl)))
  have hV := areNaturallyEquivalent_comp_comp hG V
  have hE := isEquivalence_sectionsFunctor_dgPointsMap
    (ClassicalPrestack.deRhamMap (localTransport hL (toOutputIdentity s f)))
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _ hO)
  let A := localFibre hL (colourIdentity Y r)
  let B := localFibre hL (colourIdentity W s)
  let v : PositionValue (ω := localOperations k H X) (β := localAlgebras k H X)
      (p := moduleFamilyProj k) a' r :=
    { space := Prestack.dgPoints A.deRham
      base := Prestack.dgPoints.algebra A.deRham
      map := localMap hL (BasedFunctor.id _)
      map_base := fibreMap_algebra _ _ (BasedFunctor.id _)
      sections := N
      valueAt_eq := hN }
  have hM := congrArg ((V ≫ G) ≫ ·)
    (aloneSections_colourValue hL hs (BasedFunctor.id B.toBasedCategory))
  let n : PositionValue (ω := localOperations k H X) (β := localAlgebras k H X)
      (p := moduleFamilyProj k) ((V ≫ G) ≫ aloneSections hL hs (BasedFunctor.id _)) s :=
    { space := Prestack.dgPoints B.deRham
      base := Prestack.dgPoints.algebra B.deRham
      map := localMap hL (BasedFunctor.id _)
      map_base := fibreMap_algebra _ _ (BasedFunctor.id _)
      sections := V ≫ G
      valueAt_eq := (Category.assoc _ _ _).trans hM }
  obtain ⟨b, hb, hab⟩ := exists_carries_of_isEquivalence (ω := localOperations k H X)
    (β := localAlgebras k H X) (leftFibrations_localOperations hL) (c := s)
    (fun i => (hs i).symm) hf v n
    (descends_fibreMap _ _ _ hp fun R _ => isEquivalence_fiber_id hL _ R)
    (J := localMap hL (BasedFunctor.id _)) (fibreMap_algebra _ _ _)
    (descends_fibreMap _ _ _ hp fun R _ => isEquivalence_fiber_id hL _ R)
    (g := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (localTransport hL (toInputIdentity ((hf r).2 rfl)))))
    (Prestack.dgPointsMap_algebra _) hin
    (g' := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (localTransport hL (toOutputIdentity s f))))
    (Prestack.dgPointsMap_algebra _) hout hE (V := V)
    (comp_dmodPullback_ι _ N) (comp_dmodPullback_ι _ (V ≫ G)) hV (P := P) hA hP ha
  exact ⟨V ≫ G, b, by rw [reassoc_of% hb]; exact (Category.assoc _ _ _).symm.trans hM, hab, hV⟩

end SatakeTheory.LocalHecke

end
