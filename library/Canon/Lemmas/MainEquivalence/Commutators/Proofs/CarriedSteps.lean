import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.LabelledSteps
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.MemberPoles
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.PlacedChains

/-!
# Joins of two half-twisted sheaves at two standard steps

Two half-twisted sheaves for one label each are joined at different labels.  If they vanish at the
chains over fields with large poles, then their join is the product of their crystals at two steps
that a cocharacter glues, also where the labels meet.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toSkeleton_colourCrystals`: the class of the crystal at a colour.
* `SatakeTheory.MainEquivalence.HasSmallPolesOn`: sheaves that vanish at chains with large poles.
* `SatakeTheory.MainEquivalence.carriesJoin_of_iso`: the join is the product at two standard steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory.LocalHecke Simplicial
  FactorisationOperad LanglandsTheory.Hecke
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory (leftFibrations_localPoints isClosedUnderEquivalences_isHalfTwisted)
open LanglandsTheory.RanTuples (wholeObj)
open SatakeTheory.Tori (toSkeleton_colourPullback)
open SSet.Truncated (HomotopyCategory)
open _root_.MainEquivalence (VanishesAt HasSmallPoles)

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]

/-- **The class of the crystal** of a half-twisted sheaf at a colour. -/
theorem toSkeleton_colourCrystals {Y : FactorisationOperad.{u + 1}} (a : Fin Y.index.card)
    (x : (twistedIndex k H X).Fiber Y) : toSkeleton ((colourCrystals hL hH Y a).obj x) =
      pullbackClass (chainsIso hL (colourIdentity Y a)).hom (crystalClass hL x.2 a) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have : InnerFibration (fullPartProj (ω := automorphicPoints.toOperation k H X)
      (a := automorphicPoints.toAlgebras k H X) (halfTwistedObjects k H X)) :=
    ‹InnerFibration (automorphicFamily.proj k H X)›
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have := isEquivalence_fibreToFiber (automorphicFamily.proj k H X) (nerveEquiv.symm Y)
  let F := fibreToFiber (automorphicFamily.proj k H X) (nerveEquiv.symm Y)
  let I := fibreMap (p := automorphicFamily.proj k H X) (q := sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (automorphicFamily k H X).ι rfl (nerveEquiv.symm Y)
  obtain ⟨v, hv⟩ := HomotopyCategory.mk_surjective (F.inv.obj x)
  let i : F.obj (HomotopyCategory.mk v) ≅ x :=
    F.mapIso (eqToIso hv) ≪≫ F.asEquivalence.counitIso.app x
  have e : toSkeleton ((colourCrystals hL hH Y a).obj x) =
      sheafClass ((colourCrystal hL hH Y a).app _ (I.app _ v)) :=
    congrArg (fun z => toSkeleton ((toSheafColours _).obj
      ((mapHo (I ≫ colourCrystal hL hH Y a)).obj z))) hv.symm
  exact e.trans ((sheafClass_colourCrystal_eq hL hH (M := v.1) (x := I.app _ v) rfl
    (F.obj (HomotopyCategory.mk v)).2 a).trans (congrArg _ (objectClass_eq_of_iso
      (P := halfTwistedObjects k H X) (leftFibrations_localPoints hL)
        isClosedUnderEquivalences_isHalfTwisted (F.obj (HomotopyCategory.mk v)).2 x.2
          (Functor.Fiber.fiberInclusion.mapIso i) i.hom.2 a)))

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- The crystal of a half-twisted sheaf for one label *vanishes at large poles*: the chains over an
algebraically closed field at which it does not vanish have small ones. -/
def HasSmallPolesOn (T : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)
    (J : (twistedIndex k H X).Fiber (wholeObj.{u} 0)) : Prop :=
  ∀ ⦃K : Type u⦄ [Field K] [Algebra k K] [IsAlgClosed K]
    ⦃z : (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1))).obj⦄,
    (z.1.chain.algebra ≅ CommAlgCat.of k K) →
      ¬ VanishesAt (toSkeleton ((colourCrystals hL hH (wholeObj.{u} 0) (0 : Fin 1)).obj J)) z →
        HasSmallPoles T l z.1.chain

variable {T : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}
  {x : (twistedIndex k H X).Fiber (pairColours.{u + 1} 0 0)} {o : Equiv.Perm (Fin 2)}

/-- The poles of one of two steps that are joined. -/
theorem hasSmallPoles_joinInput {a : Fin 2} {J : (twistedIndex k H X).Fiber (wholeObj.{u} 0)}
    {m : x.1 ⟶ J.1}
    (hm : (twistedIndex k H X).IsStronglyCocartesian (positionMap (pairColours 0 0) a) m)
    (hJ : HasSmallPolesOn hL hH T l J) {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {z : (localFibre hL (labelledJoin.{u + 1} o)).obj} (e : z.1.chain.algebra ≅ CommAlgCat.of k K)
    (hz : ¬ VanishesAt (toSkeleton ((joinMember hL hH o a).obj x)) z) :
    HasSmallPoles T l ((localTransport hL (joinInput o a)).obj z).1.chain := by
  have hA := isCoCartesianFibration_automorphicFamily X hH
  let F := localTransport hL (joinInput.{u} o a)
  have e' : (F.obj z).1.chain.algebra ≅ CommAlgCat.of k K := eqToIso (F.w_obj z) ≪≫ e
  have hz' : ¬ VanishesAt (pullbackClass (chainsIso hL (colourIdentity (pairColours 0 0) a)).hom
      (crystalClass hL x.2 a)) (F.obj z) := fun h => hz <| by
    rw [← toSkeleton_colourCrystals hL hH,
      ← _root_.MainEquivalence.vanishesAt_pullbackClass_iff] at h
    exact (congrArg (VanishesAt · z) (toSkeleton_colourPullback _ _)).mpr h
  have hJ' {z : (localFibre hL (colourIdentity (wholeObj.{u} 0) (0 : Fin 1))).obj}
      (e : z.1.chain.algebra ≅ CommAlgCat.of k K) (hz : ¬ VanishesAt
        (pullbackClass (chainsIso hL _).hom (crystalClass hL J.2 (0 : Fin 1))) z) :=
    hJ e ((toSkeleton_colourCrystals hL hH (0 : Fin 1) J).symm ▸ hz)
  obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
  · exact _root_.MainEquivalence.hasSmallPoles_of_member hL hH hA (S := pairColours 0 0)
      (r := (0 : Fin 2)) rfl hm x.2 J.2 (K := CommAlgCat.of k K) hJ' e' hz'
  · exact _root_.MainEquivalence.hasSmallPoles_of_member hL hH hA (S := pairColours 0 0)
      (r := (1 : Fin 2)) rfl hm x.2 J.2 (K := CommAlgCat.of k K) hJ' e' hz'

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **The join is the product at two standard steps**, for sheaves that vanish at large poles. -/
theorem carriesJoin_of_iso {J₀ J₁ : (twistedIndex k H X).Fiber (wholeObj.{u} 0)} {m₀ : x.1 ⟶ J₀.1}
    {m₁ : x.1 ⟶ J₁.1}
    (hm₀ : (twistedIndex k H X).IsStronglyCocartesian
      (positionMap (pairColours 0 0) (0 : Fin 2)) m₀)
    (hm₁ : (twistedIndex k H X).IsStronglyCocartesian
      (positionMap (pairColours 0 0) (1 : Fin 2)) m₁)
    (h₀ : HasSmallPolesOn hL hH T l J₀) (h₁ : HasSmallPolesOn hL hH T l J₁)
    {K R : CommAlgCat.{u} k} {p : ChartedPoint K X} {τ : Fin 2 → (K ⟶ R)}
    (hτ : SpacedSteps.IsPair p.value τ) {w : (localFibre hL (labelledJoin.{u + 1} o)).obj}
    (i : forgetObj w ≅ ⟨(labelledJoinAt hτ o).chain p T l, rfl⟩) : CarriesJoin hL hH o x w := by
  classical
  intro K' _ _ _ z e hz t
  let A := labelledJoinAt.{u, u + 1} hτ o
  refine _root_.MainEquivalence.mem_range_chainImage_of_units hH hL (ρ := labelledJoin o) rfl
    (j := id) ?_ (A.functions p) (fun i n hn hn' =>
      _root_.MainEquivalence.graphsFunctionsIdeal_coordinateFunctions _ _ _ _ _ hn hn')
    A.multiplicity A.reaches ?_ i.inv.1 (chainFibre_hom_operation i.inv) e ?_ t
  · intro (a : Fin 2) _ (i : Fin 2) ⟨_, _, hi⟩
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    exacts [hi.symm, hi.symm]
  · intro (a : Fin 2) _ (i : Fin 2)
    by_cases h : a = i
    exacts [(if_pos h).trans (if_pos h.symm).symm, (if_neg h).trans (if_neg (Ne.symm h)).symm]
  · rintro ⟨a, -⟩
    obtain rfl | rfl : a = (0 : Fin 2) ∨ a = (1 : Fin 2) :=
      (show ∀ a : Fin 2, a = 0 ∨ a = 1 by decide) a
    exacts [hasSmallPoles_joinInput hL hH hm₀ h₀ e (hz 0),
      hasSmallPoles_joinInput hL hH hm₁ h₁ e (hz 1)]

end SatakeTheory.MainEquivalence

end
