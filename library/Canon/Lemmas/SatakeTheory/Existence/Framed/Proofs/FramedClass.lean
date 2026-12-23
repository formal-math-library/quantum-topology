import Canon.Lemmas.SatakeTheory.Existence.Exchange.OrderedOperations
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.DatumSheaves
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ElementTwists
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.ForgottenElements
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedEquivalences
import Canon.Lemmas.SatakeTheory.Existence.FullTuples

/-!
# Half-twisted sheaves on framed chains

Half-twisted sheaves on the framed chains of a connected reductive group contain the universal
images and the tuples of their objects.  Half-twisted sheaves on the local Hecke spaces pull back to
such sheaves.

## Main definitions and results

* `SatakeTheory.framedTwisted`: half-twisted sheaves on framed chains, as a class of objects, with
  `SatakeTheory.framedTwisted_fibreHo_iff` and `SatakeTheory.framedTwisted_single_iff`.
* `SatakeTheory.isTupleClass_framedTwisted`: universal images and tuples.
* `SatakeTheory.framedTwisted_of_halfTwisted`: pullbacks of half-twisted sheaves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory.LocalHecke Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback hoCentre_app_eq_neg_iff)
open DerivedGeometry.Prestack (isStableCategory_qcoh sheafClass sheafClass_eq_iff)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

attribute [local instance] preadditiveCrystals

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (datumSheaves.proj (framedSpace k H X).hom)]

/-- **Half-twisted sheaves on framed chains**: the changes of the signs of the roots negate the
crystals at the colours of Hecke kind. -/
def framedTwisted : ObjectProperty (HomotopyCategory ((truncation 2).obj
    (datumSheaves (framedSpace k H X).hom))) := fun x =>
  ∀ (Y : FactorisationOperad.{u + 1}) (A : StableHomotopy (isStableCategory_fibreQCat
      (elementOperation (startFrames k H X)) (elementAlgebras (startFrames k H X)) Y)),
    x = (fibreHo (datumSheaves.proj (framedSpace k H X).hom) Y).obj A →
      elementTwisted hL startFrames_map_markNeg Y A

variable {hL}

/-- Half-twisted sheaves over a tuple of colours. -/
theorem framedTwisted_fibreHo_iff {Y : FactorisationOperad.{u + 1}}
    {A : StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H X))
      (elementAlgebras (startFrames k H X)) Y)} :
    framedTwisted hL ((fibreHo (datumSheaves.proj (framedSpace k H X).hom) Y).obj A) ↔
      elementTwisted hL startFrames_map_markNeg Y A := by
  refine ⟨fun h => h Y A rfl, fun h Y' A' e => ?_⟩
  have e₁ : A.as.as.1 = A'.as.as.1 := congrArg (fun x => x.as.as) e
  obtain rfl : Y = Y' := nerveEquiv.symm.injective (((vertex_mem_fibre_iff _ _ _).1
    A.as.as.2).symm.trans ((congrArg _ e₁).trans ((vertex_mem_fibre_iff _ _ _).1 A'.as.as.2)))
  obtain rfl : A = A' := congrArg (fun x => hoObj x) (Subtype.ext e₁)
  exact h

/-- **Half-twisted sheaves over one colour** of Hecke kind. -/
theorem framedTwisted_single_iff {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true)
    {A : StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H X))
      (elementAlgebras (startFrames k H X)) (FactorisationOperad.single c))} :
    framedTwisted hL ((fibreHo (datumSheaves.proj (framedSpace k H X).hom)
        (FactorisationOperad.single c)).obj A) ↔
      negatedCrystals ((framedFibre hL (colourIdentity (FactorisationOperad.single c)
          (0 : Fin 1))).hoCentre (framedCentre hL (a := (0 : Fin 1)) hc))
        ((elementCrystalHo hL (startFrames k H X) (FactorisationOperad.single c)
          (0 : Fin 1)).obj A) :=
  framedTwisted_fibreHo_iff.trans ⟨fun h => h (0 : Fin 1) hc, fun h r _ => by
    obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h⟩

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  (hH : HopfAlgebra.IsReductive k H)

include hH

variable (hL) in
/-- Pullback of crystals along transport of framed chains is an equivalence for maps that keep the
colours. -/
theorem isEquivalence_hoPullback_framedTransport {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}
    (h : KeepsColours o.pre) (h' : KeepsColours o.post) :
    (hoPullback (elementTransport hL (startFrames k H X) o)).IsEquivalence := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact isEquivalence_hoFunctor_map (ClassicalPrestack.isEquivalence_pullback_deRhamMap _
    fun R _ => isEquivalence_fiber_framedTransport hL hH h h' R)

variable [InnerFibration (datumSheaves.proj (framedSpace k H X).hom)]

/-- Sheaves on framed chains are half-twisted when their images at all colours are. -/
theorem elementTwisted_of_positionMap
    (hq : IsCoCartesianFibration (datumSheaves.proj (framedSpace k H X).hom))
    {Y : FactorisationOperad.{u + 1}} {A : StableHomotopy (isStableCategory_fibreQCat
      (elementOperation (startFrames k H X)) (elementAlgebras (startFrames k H X)) Y)}
    (hA : ∀ b, elementTwisted hL startFrames_map_markNeg _
      ((sheafTransport hq (positionMap Y b)).obj A)) :
    elementTwisted hL startFrames_map_markNeg Y A := fun b hb => by
  let f := positionMap Y b
  let F := startFrames k H X
  obtain ⟨n, i, h, x, pr, t, s, hi, ht, L, adj, ⟨φ⟩⟩ := exists_elementTransport hL hq f
    (fun r => isUniversallyLeftAdjointable_framedTransport hL hH f r) (0 : Fin 1)
  obtain ⟨j, hj⟩ := (h b).1 (index_positionMap.2 rfl)
  have hij (l : Fin n) : l = j :=
    hi.injective ((index_positionMap.1 ((h (i l)).2 ⟨l, rfl⟩)).trans hj.symm)
  subst hj
  let o : (⟨Y, _, f, (0 : Fin 1)⟩ : FactorisationOperation.{u + 1}) ⟶ colourIdentity Y (i j) :=
    toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)
  let o' := toOutputIdentity (0 : Fin 1) f
  let K := t.app _ A.as.as
  have hp : sheafClass K = sheafClass ((dmodPullback (elementTransport hL F o)).app _
      ((elementCrystal hL F Y (i j)).app _ A.as.as)) :=
    (sheafClass_eq_prod ht A.as.as).trans ((Fintype.prod_eq_single j fun l hl => (hl (hij l)).elim))
  obtain ⟨e⟩ := sheafClass_eq_iff.1 hp
  have h₁ : (elementPullbackHo hL F o').IsEquivalence := isEquivalence_hoPullback_framedTransport hL
    hH (keepsColours_positionMap Y (i j)) (keepsColours_id _)
  have h₂ := isEquivalence_hoPullback_framedTransport hL hH (o := o)
    (keepsColours_id _) (keepsColours_positionMap Y (i j))
  have hQ (ρ) := (isStableCategory_qcoh (elementFibre hL F ρ).deRham).quasicategory
  let c := elementCentre hL F (ρ := ⟨Y, _, f, (0 : Fin 1)⟩) hb startFrames_map_markNeg
  have h₃ : IsIso (adj.unit.app (hoObj K)) :=
    adj.isIso_unit_app_of_iso ((elementPullbackHo hL F o').objObjPreimageIso (hoObj K)).symm
  have hT := negatedCrystals_of_iso (φ.app A) (hA (i j) (0 : Fin 1) hb)
  have hK : negatedCrystals (ClassicalPrestack.hoCentre _ c) (hoObj K) :=
    negatedCrystals_of_iso (asIso (adj.unit.app (hoObj K))).symm (negatedCrystals_hoPullback
      (elementTransport hL F o') (β := c) (fun P => elementTransport_map_elementCentre hL F o' hb
        startFrames_map_markNeg (b := (0 : Fin 1)) hb (index_positionMap.2 rfl) P) hT)
  exact negatedCrystals_of_hoPullback (elementTransport hL F o) (β := c) (fun P =>
    elementTransport_map_elementCentre hL F o hb startFrames_map_markNeg hb rfl P)
      (hoPullback (elementTransport hL F o)).map_injective (negatedCrystals_of_iso e hK)

/-- **Half-twisted sheaves on framed chains** contain the universal images and the tuples of their
objects. -/
theorem isTupleClass_framedTwisted : IsTupleClass (indexFunctor (datumSheaves.proj
    (framedSpace k H X).hom)) (framedTwisted hL) := by
  have hq : IsCoCartesianFibration (datumSheaves.proj (framedSpace k H X).hom) :=
    (isChainDatum_framedSpace k H X).isCoCartesianFibration hH
  let P := indexFunctor (datumSheaves.proj (framedSpace k H X).hom)
  have hm (Y) := isFibreModel_fibreHo (p := datumSheaves.proj (framedSpace k H X).hom) Y
  have himage {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {x y} {φ : x ⟶ y}
      (hφ : P.IsStronglyCocartesian f φ) (hx : framedTwisted hL x) : framedTwisted hL y := by
    obtain ⟨A, rfl⟩ := (hm Y).exists_obj_eq x (IsHomLift.domain_eq P f φ)
    obtain ⟨B, rfl⟩ := (hm Z).exists_obj_eq y (IsHomLift.codomain_eq P f φ)
    have : P.IsStronglyCocartesian f ((chosenTransport hq f).arrowAt A) :=
      (chosenTransport hq f).isStronglyCocartesian_arrowAt A
    obtain ⟨i, hi, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := P) (f := f)
      ((chosenTransport hq f).arrowAt A) φ
    obtain ⟨e⟩ := (hm Z).nonempty_iso i hi
    have hA := elementTwisted_sheafTransport hL startFrames_map_markNeg hq
      (fun r => isUniversallyLeftAdjointable_framedTransport hL hH f r)
        (framedTwisted_fibreHo_iff.1 hx)
    exact framedTwisted_fibreHo_iff.2 fun r hr => negatedCrystals_of_iso
      ((elementCrystalHo hL (startFrames k H X) Z r).mapIso e) (hA r hr)
  refine ⟨himage, fun {Y y z π} hy hπ hz => ?_⟩
  obtain ⟨A, rfl⟩ := (hm Y).exists_obj_eq y hy
  refine framedTwisted_fibreHo_iff.2 (elementTwisted_of_positionMap hH hq fun b => ?_)
  let a := (chosenTransport hq (positionMap Y b)).arrowAt A
  have ha : P.IsStronglyCocartesian (positionMap Y b) a :=
    (chosenTransport hq (positionMap Y b)).isStronglyCocartesian_arrowAt A
  have := hπ b
  obtain ⟨i, hi, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := P) (f := positionMap Y b)
    (π b) a
  have := i.isIso_hom
  have hi' : P.IsStronglyCocartesian (𝟙 (FactorisationOperad.single (Y.colour b))) i.hom :=
    .of_isIso P (𝟙 (FactorisationOperad.single (Y.colour b))) i.hom
  exact framedTwisted_fibreHo_iff.1 (himage hi' (hz b))

/-- **Pullbacks of half-twisted sheaves** to the framed chains are half-twisted. -/
theorem framedTwisted_of_halfTwisted {x : HomotopyCategory ((truncation 2).obj
      (localHeckeSheaves k H X))} (hx : halfTwisted k H X x) :
    framedTwisted hL ((mapHomotopyCategory ((truncation 2).map
      (datumSheaves.fromChains (framedSpace k H X).hom))).obj x) := by
  have hq₀ := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq₀.1
  let q := sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)
  let Y := (indexFunctor q).obj x
  obtain ⟨A, hA⟩ := (isFibreModel_fibreHo (p := q) Y).exists_obj_eq x rfl
  let g := (framedSpace k H X).hom
  let B : StableHomotopy (isStableCategory_fibreQCat (elementOperation (startFrames k H X))
      (elementAlgebras (startFrames k H X)) Y) := hoObj ((fibreMap (sheafFamily.pullback g rfl rfl)
        (sheafFamily.pullback_proj _ _ _) (nerveEquiv.symm Y)).app _ A.as.as)
  have hB : (mapHomotopyCategory ((truncation 2).map (datumSheaves.fromChains g))).obj x =
      (fibreHo (datumSheaves.proj g) Y).obj B :=
    congrArg (mapHomotopyCategory ((truncation 2).map (datumSheaves.fromChains g))).obj hA
  have hx' : halfTwisted k H X ((fibreHo q Y).obj A) := hA ▸ hx
  refine hB ▸ framedTwisted_fibreHo_iff.2 fun r hr => ?_
  have hN : negatedCrystals ((localFibre hL (colourIdentity Y r)).hoCentre (colourCentre hL hr))
      (hoObj ((colourCrystal hL hH Y r).app _ A.as.as)) :=
    (hoCentre_app_eq_neg_iff _ _ (colourCentre_mul_self hL hr) _).2
      ((isHalfTwisted_iff_colourCrystal hL hH Y A.as.as).1 hx' r hr)
  have := quasicategory_fibre q (nerveEquiv.symm Y)
  have := (isStableCategory_qcoh (localFibre hL (colourIdentity Y r)).deRham).quasicategory
  have := (isStableCategory_qcoh (framedFibre hL (colourIdentity Y r)).deRham).quasicategory
  obtain ⟨i⟩ := (areNaturallyEquivalent_fibreMap_elementCrystal hL hH (startFrames k H X) Y
    r).nonempty_iso_hoFunctor
  have hP := negatedCrystals_hoPullback (elementForget hL (startFrames k H X) (colourIdentity Y r))
    (β := framedCentre hL hr) (fun _ => rfl) hN
  have e : (hoPullback (elementForget hL (startFrames k H X) (colourIdentity Y r))).obj
      (hoObj ((colourCrystal hL hH Y r).app _ A.as.as)) ≅
        (elementCrystalHo hL (startFrames k H X) Y r).obj B := (i.app (hoObj A.as.as)).symm
  exact negatedCrystals_of_iso e hP

end SatakeTheory

end
