import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CrystalSquares
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.RunLineTransport
import Canon.Lemmas.MainEquivalence.Lines.Proofs.OperatorArrows

/-!
# Maps of pairs of half-twisted sheaves on the chains over a join

A map between two pairs of half-twisted sheaves has a crystal at each of the two colours.  Where it
comes from a map of sheaves over one colour that is multiplication with the class of the relative
determinant of one step, it is multiplication with the class of the determinant of this step on the
chains over every join of the two colours, and where it comes from an identity, it is an isomorphism
there.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_chainPullback`: chains over a colour of a tuple.
* `SatakeTheory.MainEquivalence.nonempty_joinMember_iso`: multiplication with the class of a line.
* `SatakeTheory.MainEquivalence.isIso_joinMember_map`: identities.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement FactorisationOperation SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory.LocalHecke
open LanglandsTheory.RanTuples (wholeObj)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

section Runs

variable {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {r : Fin Y.index.card}
  {s : Fin Z.index.card} (h : r ∈ heckeInputs (⟨Y, Z, f, s⟩ : FactorisationOperation.{u + 1}))

/-- The run of an input is the run of its colour. -/
theorem isComap_inputRun_toInputIdentity
    (hr : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s) :
    RootSet.IsComap (toInputIdentity hr) (inputRun h) (inputRun (x := r) ⟨h.1, rfl⟩) :=
  Set.ext fun a => ⟨fun ha => ⟨ha ▸ h.1, a, ha, rfl, congrArg some ha⟩, fun ⟨_, _, hb, hab, _⟩ =>
    (Option.some_injective _ hab).trans hb⟩

/-- The run of a single input is the run of the output. -/
theorem isComap_inputRun_toOutputIdentity (hf : ∀ a, f.index a = some s → a = r) :
    RootSet.IsComap (toOutputIdentity s f) (inputRun h)
      (inputRun (x := s) ⟨f.hecke_of_meets h.2 h.1, rfl⟩) :=
  Set.ext fun a => ⟨fun ha => ⟨ha ▸ h.1, s, rfl, ha ▸ h.2, rfl⟩, fun ⟨_, _, hb, hab, _⟩ =>
    hf a (hab.trans (congrArg some hb))⟩

end Runs

section Position

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- Inverse images of crystals along transport to a colour of a tuple alone are an equivalence. -/
theorem isEquivalence_chainPullback (Y : FactorisationOperad.{u + 1}) (a : Fin Y.index.card)
    (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd (positionMap Y a) a =
      some (0 : Fin 1)) :
    (chainPullback hL (toInputIdentity (f := positionMap Y a) (r := a) (s := (0 : Fin 1))
      ha)).IsEquivalence := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  exact Operators.isEquivalence_colourMap (isSymmetricMonoidalFunctor_pullback _)
    (ClassicalPrestack.isEquivalence_pullback_deRhamMap _ fun R _ =>
      isEquivalence_fiber_rootedTransport_of_isBijectivePart
        (invertible_runDet_chainPoint hH) (fun {_ _} f {_ _} e => exists_runPushMap hH f e)
        (fun P _ _ _ e => RunMul.exists_runCompositeMap hH P e)
        (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ e e' {_ _ _ _ _ _} =>
          isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ e e')
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
        (isBijectivePart_toInputIdentity Y a ha) R)

variable [InnerFibration (automorphicFamily.proj k H X)]
  {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  (c : unitSheaf (linePrestack k).deRham ⟶
    (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj L)

variable {hL} (o : Equiv.Perm (Fin 2))

/-- **The crystal at the first colour of a map of pairs** is multiplication with the class of the
relative determinant of the first step, if the map over this colour is. -/
theorem nonempty_joinMember_iso {x x' : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)}
    {J J' : (twistedIndex k H X).Fiber (wholeObj.{u} 0)} {m : x.1 ⟶ J.1} {m' : x'.1 ⟶ J'.1}
    (hm : (twistedIndex k H X).IsStronglyCocartesian (positionMap (pairColours 0 0) (0 : Fin 2)) m)
    (hm' : (twistedIndex k H X).IsStronglyCocartesian
      (positionMap (pairColours 0 0) (0 : Fin 2)) m')
    {u : x ⟶ x'} {g : J ⟶ J'} (e : u.1 ≫ m' = m ≫ g.1)
    (hg : Nonempty (Arrow.mk ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).map g) ≅
      Arrow.mk (((stepLine hL hH).lineOperator c).app
        ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).obj J)))) :
    Nonempty (Arrow.mk ((joinMember hL hH o 0).map u) ≅
      Arrow.mk (((firstLine hL hH o).lineOperator c).app ((joinMember hL hH o 0).obj x))) := by
  obtain ⟨i⟩ := nonempty_arrow_iso_of_positionMap hL hH (Y := pairColours 0 0) (0 : Fin 2) hm hm' e
    rfl
  have hG := isEquivalence_chainPullback hL hH (pairColours 0 0) (0 : Fin 2) rfl
  have h : (0 : Fin 2) ∈ heckeInputs (⟨pairColours 0 0, wholeObj.{u} 0,
      positionMap (pairColours 0 0) (0 : Fin 2), (0 : Fin 1)⟩ : FactorisationOperation.{u + 1}) :=
    ⟨rfl, rfl⟩
  have h₁ := lineClass_rootedRunLine hL hH c
    (isComap_inputRun_toOutputIdentity h fun a ha => eq_of_positionIndex ha)
  have h₂ := lineClass_rootedRunLine hL hH c (isComap_inputRun_toInputIdentity h rfl)
  have h₃ := lineClass_rootedRunLine hL hH c (isComap_inputRun_toInputIdentity (s := (0 : Fin 1))
    (f := joinPair areJointlySurjective_pair o) (r := (0 : Fin 2)) ⟨rfl, rfl⟩ rfl)
  obtain ⟨j⟩ := nonempty_map_iso_app (fun A => nonempty_map_lineOperator_iso h₁ A) hg
  exact nonempty_map_iso_app (fun A => nonempty_map_lineOperator_iso h₃ A)
    (nonempty_iso_app_of_map (fun A => nonempty_map_lineOperator_iso h₂ A) (hG := hG) ⟨i ≪≫ j⟩)

/-- **The crystal at the second colour of a map of pairs** is an isomorphism if the map is the
identity over this colour. -/
theorem isIso_joinMember_map {x x' : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)}
    {J : (twistedIndex k H X).Fiber (wholeObj.{u} 0)} {m : x.1 ⟶ J.1} {m' : x'.1 ⟶ J.1}
    (hm : (twistedIndex k H X).IsStronglyCocartesian (positionMap (pairColours 0 0) (1 : Fin 2)) m)
    (hm' : (twistedIndex k H X).IsStronglyCocartesian
      (positionMap (pairColours 0 0) (1 : Fin 2)) m')
    {u : x ⟶ x'} (e : u.1 ≫ m' = m) : IsIso ((joinMember hL hH o 1).map u) := by
  have e₁ : u.1 ≫ m' = m ≫ (𝟙 J : J ⟶ J).1 := e.trans (Category.comp_id m).symm
  obtain ⟨i⟩ := nonempty_arrow_iso_of_positionMap hL hH (Y := pairColours 0 0) (1 : Fin 2) hm hm' e₁
    rfl
  have := isEquivalence_chainPullback hL hH (pairColours 0 0) (1 : Fin 2) rfl
  have h := ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff i).2
    (Functor.map_isIso _ (𝟙 J))
  have h' : IsIso ((colourCrystals hL hH (pairColours 0 0) (1 : Fin 2)).map u) :=
    @isIso_of_reflects_iso _ _ _ _ _ _ _ (chainPullback hL (toInputIdentity _)) h _
  exact Functor.map_isIso (chainPullback hL (joinInput o 1)) _

end Position

end SatakeTheory.MainEquivalence
