import Canon.Lemmas.SatakeTheory.Existence.Disjoint.Proofs.SeparateTransport
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.TransportClasses
import Canon.Lemmas.SatakeTheory.Existence.SeparateTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TwistedProducts

/-!
# Transport of sheaves over disjoint labels is an external product

Let an operation join colours of Hecke kind whose steps lie in different clusters.  The transport of
half-twisted sheaves along it, pulled back to the chains over the operation, is then the tensor
product of the pullbacks of the sheaves.

## Main results

* `SatakeTheory.joinsApart_joinLabels`: the labels of a tuple in which all clusters are different.
* `SatakeTheory.LocalHecke.negatedAtInputs_of_isTensorOf`: the tensor product is negated at all steps.
* `SatakeTheory.LocalHecke.exists_isTensorOf_transport`: the external product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback hoCentre_app_eq_neg_iff)

namespace SatakeTheory

/-- The labels of a tuple in which no two share a cluster are joined apart. -/
theorem joinsApart_joinLabels {X : FactorisationOperad.{u + 1}} (hX : IsSeparate X)
    (c : Fin X.index.card) : JoinsApart (LocalHecke.toOutputIdentity c (joinLabels X)) :=
  joinsApart_toOutputPart (ρ := ⟨_, X, joinLabels X, c⟩) fun {j _ _} ha hb =>
    have hc := (joinLabels X).hecke_of_meets ha.2.choose ha.1
    ((meets_joinLabels hX hc j).1 ha).trans ((meets_joinLabels hX hc j).1 hb).symm

namespace LocalHecke

attribute [local instance] preadditiveCrystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card} {n : ℕ}
  {i : Fin n → Fin Y.index.card}
  (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔ a ∈ Set.range i)

/-- The pullbacks of the crystals at the inputs to the chains over an operation. -/
@[reducible] def inputCrystal (x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌) (j : Fin n) :
    (Prestack.QCoh (localFibre hL ⟨Y, Z, f, c⟩).deRham : SSet.{u + 1}) _⦋0⦌ :=
  (dmodPullback (localTransport hL (toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)))).app _
    ((colourCrystal hL hH Y (i j)).app _ x)

/-- **The tensor product of half-twisted crystals** is negated at all steps. -/
theorem negatedAtInputs_of_isTensorOf (hi : Function.Injective i)
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsHalfTwisted x.1)
    {K : (Prestack.QCoh (localFibre hL ⟨Y, Z, f, c⟩).deRham : SSet.{u + 1}) _⦋0⦌}
    (hK : IsTensorOf (Prestack.qcohProj _) (fun j => (inputCrystal hL hH h x j).1) K.1) :
    negatedAtInputs hL ⟨Y, Z, f, c⟩ (hoObj K) := by
  rintro ⟨a, ha, hac⟩
  obtain ⟨j, rfl⟩ := (h a).1 hac
  obtain ⟨s, hs, θ, hθ⟩ := hK
  choose π hπ using hs
  refine (hoCentre_app_eq_neg_iff _ _ (inputCentre_mul_self hL _) K).2
    (isNegatedBy_tensor _ _ (inputCentre_mul_self hL _) π hπ θ hθ j ?_ fun l hl => ?_)
  · intro e he
    let o : (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1}) ⟶ colourIdentity Y (i j) :=
      toInputIdentity ((h (i j)).2 ⟨j, rfl⟩)
    have hm (P) : (localTransport hL o).map ((inputCentre hL ha).1.app P) =
        (colourCentre hL ha).1.app ((localTransport hL o).obj P) :=
      localTransport_map_inputCentre hL ha o ha rfl P
    have h' := automorphismLoops_image (localTransport hL o) hm he
    have hN := (isHalfTwisted_iff_colourCrystal hL hH Y x).1 hx (i j) ha _ h'
    exact hN
  · refine ⟨_, localTransport hL (toInputIdentity ((h (i l)).2 ⟨l, rfl⟩)), _, fun P => ?_, rfl⟩
    exact localTransport_map_inputCentre_eq_id hL _ ((h (i l)).2 ⟨l, rfl⟩) (hi.ne hl.symm) P

/-- The crystals of a half-twisted sheaf are negated at their step. -/
theorem negatedAtInputs_colourCrystal {x : (fibre (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌} (hx : IsHalfTwisted x.1) (r : Fin Y.index.card) :
    negatedAtInputs hL (colourIdentity Y r) (hoObj ((colourCrystal hL hH Y r).app _ x)) := by
  have h (a) (e : r = a) (ha : (Y.colour a).isHecke = true) : negatedCrystals
      ((localFibre hL (colourIdentity Y r)).hoCentre (inputCentre hL ha))
      (hoObj ((colourCrystal hL hH Y r).app _ x)) := by
    subst e
    exact (hoCentre_app_eq_neg_iff _ _ (colourCentre_mul_self hL ha) _).2
      ((isHalfTwisted_iff_colourCrystal hL hH Y x).1 hx r ha)
  exact fun a => h a.1 (Option.some_injective _ a.2.2.symm) a.2.1

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

variable (f c) in
/-- **Transport of half-twisted sheaves over disjoint labels is their external product**: pulled
back to the chains over the operation it is the tensor product of their pullbacks. -/
theorem exists_isTensorOf_transport (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    (ho : JoinsApart (toOutputIdentity c f)) :
    ∃ (n : ℕ) (i : Fin n → Fin Y.index.card)
      (h : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c ↔
        a ∈ Set.range i), StrictMono i ∧
      ∀ x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌,
      IsHalfTwisted x.1 → ∃ K : (Prestack.QCoh (localFibre hL ⟨Y, Z, f, c⟩).deRham :
          SSet.{u + 1}) _⦋0⦌,
        IsTensorOf (Prestack.qcohProj _) (fun j => (inputCrystal hL hH h x j).1) K.1 ∧
        ∃ η : hoObj K ≅ (transportPullbackHo hL (toOutputIdentity c f)).obj
            ((colourCrystalHo hL hH Z c).obj ((sheafTransport hq f).obj (hoObj x))),
          (transportPullbackHo hL (toOutputIdentity c f)).IsUniversalArrowTo η.hom := by
  obtain ⟨n, i, h, x₀, pr, b, t, hi, hb, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f c
  refine ⟨n, i, h, hi, fun x hx => ⟨b.app _ x, isTensorOf_app hb x, ?_⟩⟩
  have hM := negatedAtInputs_of_isTensorOf hL hH h hi.injective hx (isTensorOf_app hb x)
  let e := (φ.app (hoObj x)).symm
  have hu := (Functor.IsUniversalArrowTo.postcomp_iff e.hom _).2
    (adj.isUniversalArrowTo_unit (hoObj (b.app _ x)))
  have hN := negatedAtInputs_colourCrystal hL hH (x := ((sheafTransport hq f).obj (hoObj x)).as.as)
    ((isStrataClass_halfTwisted hH hq).transport f (hoObj x) hx) c
  exact ⟨@asIso _ _ _ _ _ (ho.isIso_of_isUniversalArrowTo hL hH
    (isUniversallyLeftAdjointable_toOutputIdentity hL hH f c) hM hN hu), hu⟩

end LocalHecke

end SatakeTheory

end
