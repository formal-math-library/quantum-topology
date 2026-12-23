import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.RestrictionClass
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.WholeClasses
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CrystalClasses

/-!
# The class of the restriction to the Grassmannian

A half-twisted sheaf over one colour of Hecke kind has a crystal at this colour.  Its restriction to
the Beilinson–Drinfeld Grassmannian has the class of this crystal, pulled back along the map that
forgets the trivialisation of the first bundle.

## Main results

* `SatakeTheory.objectClass_section`: the class at a position of an object given by a section.
* `SatakeTheory.LocalHecke.sheafClass_grassmannianRestriction`: restriction to the Grassmannian.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.Sections (positionOperation positionPart)
open LanglandsTheory.Hecke (sectionMap_pulledSheaf IsBijectivePart)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {a : W ⟶ animatedAlgebras k} (hW : SSet.leftFibrations (lift ω a))
  {P : Set ((operationSheaves ω a) _⦋0⦌)} (hP : IsClosedUnderEquivalences P)
  [InnerFibration (fullPartProj P)] {Z : O}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Z) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Z) s)

/-- The class at a position of an object given by a section over the tuple. -/
theorem objectClass_section {M : (InfinityCat.fullSubcomplex _ P : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1 = ⟨_, s, hs⟩)
    (hx : (indexFunctor (fullPartProj P)).obj (HomotopyCategory.mk M) = Z)
    (c : Fin (π.obj Z).card) :
    objectClass hW hP hx c = sheafClass ((positionSheaf hW (ComposableArrows.mk₀ Z) c).app _
      (valueVertex (σ₀ := ComposableArrows.mk₀ Z) hs (mkTriple 0 0 0))) := by
  let σ₀ := ComposableArrows.mk₀ Z
  let v : (vertexSections _ _ _ σ₀) _⦋0⦌ := valueVertex (σ₀ := σ₀) hs (mkTriple 0 0 0)
  have hv := toFibre_valueVertex (σ₀ := σ₀) hs
  have hv' : (toFamily _ _ _ σ₀).app _ v = M.1 := (congrArg Subtype.val hv).trans hM.symm
  let w : (sectionsInto P σ₀ : SSet.{u + 1}) _⦋0⦌ :=
    ⟨v, (vertex_mem_fullSubcomplex_iff v).2 (by
      have := (vertex_mem_fullSubcomplex_iff _).1 M.2
      rwa [← hv'] at this)⟩
  let t := (toFullFibre P σ₀).app _ w
  have key : ∀ {M' : (InfinityCat.fullSubcomplex _ P : SSet.{u + 1}) _⦋0⦌} (e : M' = M),
      objectClass hW hP hx c = objectClass hW hP
        (show (indexFunctor (fullPartProj P)).obj (HomotopyCategory.mk M') = Z from e ▸ hx) c := by
    rintro M' rfl
    rfl
  refine (key (Subtype.ext hv' : t.1 = M)).trans ((objectClass_mk hW hP (v := t) _ c).trans ?_)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_proj_of_leftFibration _ _ (leftFibrations_dgLift hW) hp
    (hasPartitionExtensions_moduleFamilyProj k)
  have : Quasicategory (sectionsInto P (ComposableArrows.mk₀ Z) : SSet.{u + 1}) :=
    (isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Z) hp).1
  exact (sheafClass_app_eq (isPositionSheaf_fibreSheaf hW hP c) w)

end

section

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {Z : O}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) (ComposableArrows.mk₀ Z) ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Z) s)

/-- The value at a position of a section, on the objects over its operation. -/
theorem sheafClass_fibreSheaf_positionPart (r : Fin (π.obj Z).card)
    (hr : (positionPart (ComposableArrows.mk₀ Z) r).leaves.card = 1) :
    sheafClass (HeckeAction.fibreSheaf (hlift := hlift) (hfac := hfac) hc hW hs
        (positionPart (ComposableArrows.mk₀ Z) r) hr) =
      pullbackClass (operationFibreIso hlift hfac hc hW
          (positionOperation (ComposableArrows.mk₀ Z) r)).hom
        (sheafClass ((positionSheaf hW (ComposableArrows.mk₀ Z) r).app _
          (valueVertex (σ₀ := ComposableArrows.mk₀ Z) hs (mkTriple 0 0 0)))) := by
  refine Eq.trans ?_ (pullbackClass_sheafClass _ _).symm
  refine congrArg _ (HeckeAction.sheaf_ext ?_)
  refine (sectionMap_pulledSheaf _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (HeckeAction.sectionMap_underlyingPullback _ _).symm
  refine Eq.trans ?_
    (congrArg _ (sectionMap_positionSheaf (σ₀ := ComposableArrows.mk₀ Z) hW hs r)).symm
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg _ (congrArg _ (congrArg (· ≫ s) ?_))
  refine pullback.hom_ext ?_ ?_
  · exact (pullback.lift_fst _ _ _).trans ((SSet.comp_const _ _).symm.trans
      (pullback.lift_fst _ _ _).symm)
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

end

namespace LocalHecke

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The points of the Grassmannian as chains over the identity of the colour. -/
@[reducible] def grassmannianChains (n : ℕ) : (grassmannianGerbe k H X n).toBasedCategory ⥤ᵇ
    (localFibre hL (FactorisationOperation.identity (heckeColour.{u} n))).toBasedCategory :=
  rootsOverColour (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) n

variable [InnerFibration (automorphicFamily.proj k H X)]

/-- **The restriction to the Grassmannian has the class at the colour.** -/
theorem sheafClass_grassmannianRestriction {n : ℕ}
    (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)))
    (hx : (twistedIndex k H X).obj (HomotopyCategory.mk M) =
      FactorisationOperad.single (heckeColour n)) :
    sheafClass (grassmannianRestriction M.1 hM) =
      pullbackClass (ClassicalPrestack.deRhamMap (grassmannianChains hL n) ≫ (chainsIso hL _).hom)
        (crystalClass hL hx (alone (heckeColour.{u} n))) := by
  obtain ⟨⟨σ, s, hs⟩, hP⟩ := M
  change σ = _ at hM
  subst hM
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have e := objectClass_section (P := halfTwistedObjects k H X)
    (leftFibrations_localPoints hL) isClosedUnderEquivalences_isHalfTwisted hs (M := ⟨_, hP⟩) rfl hx
    (alone (heckeColour.{u} n))
  refine (LanglandsTheory.sheafClass_grassmannianRestriction
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) n
    (leftFibrations_localPoints hL) hs rfl).trans ?_
  have e' := sheafClass_fibreSheaf_positionPart (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hs (alone (heckeColour.{u} n)) (leaves_singlePart _)
  refine Eq.trans ?_ (pullbackClass_pullbackClass _ _ _)
  refine Eq.trans ?_ (congrArg (fun s => pullbackClass _ (pullbackClass _ s)) e.symm)
  exact congrArg (pullbackClass (ClassicalPrestack.deRhamMap (grassmannianChains hL n))) e'

end

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hH hA in
/-- The class at the end of a universal arrow with one input. -/
theorem pullbackClass_crystalClass_alone {c c' : FactorisationColour.{u + 1}}
    {g : FactorisationOperad.single c ⟶ FactorisationOperad.single c'}
    (hg : InfinityCat.positionMap FactorisationOperad.toFinPtd g (alone c) = some (alone c'))
    {x y : TwistedHo k H X} {θ : x ⟶ y} (hθ : (twistedIndex k H X).IsStronglyCocartesian g θ)
    (hx : (twistedIndex k H X).obj x = FactorisationOperad.single c)
    (hy : (twistedIndex k H X).obj y = FactorisationOperad.single c') :
    pullbackClass (pointTransport hL (toOutputPosition g (alone c')))
        (crystalClass hL hy (alone c')) =
      pullbackClass (pointTransport hL (toInputPosition hg)) (crystalClass hL hx (alone c)) := by
  have ho : IsBijectivePart (toOutputPosition g (alone c')) :=
    isBijectivePart_pushHom (σ := ComposableArrows.mk₁ g)
      fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _
  refine (pullbackClass_crystalClass hL hH hA (c := alone c')
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) (n := 1) (input := fun _ => alone c)
    (Subsingleton.strictMono _) (fun a => ?_) ho hθ hx hy).trans (Fin.prod_univ_one _)
  obtain rfl : alone c = a := Subsingleton.elim (α := Fin 1) _ _
  exact iff_of_true hg ⟨0, rfl⟩

end

end LocalHecke

end SatakeTheory

end
