import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EquivalenceTransport
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleEdges
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.PositionSheaves
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PullbackTransport
import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelledSpace
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourTransport

/-!
# Transport of sheaves along restrictions of one colour

Let the points over an operation with one input be, by transport, those over its output.  Transport
of sheaves along the operator is then pullback from the points over its input to those over the
operation, followed by the inverse of the pullback from the points over its output.

## Main definitions and results

* `SatakeTheory.colourPrestack`: the points over a colour of a tuple.
* `SatakeTheory.carries_of_isPointTransport`: the transport.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsStatement LanglandsSpectral
  LanglandsTheory
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k} (hV : leftFibrations (lift ω a))

/-- Dg points over an operation lie over their algebras. -/
@[reassoc]
theorem operationDGPointsIso_inv_algebra (ρ : FactorisationOperation.{u + 1}) :
    (operationDGPointsIso hV ρ).inv ≫ Prestack.dgPoints.algebra _ = operationPoints.base
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) ρ := by
  rw [Iso.inv_comp_eq, operationDGPointsIso_hom_base]

/-- Transport of points gives transport of dg points. -/
theorem IsPointTransport.isTransportedMap {n : ℕ}
    {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    {x y : SubOperation FactorisationOperad.toFinPtd σ} {f : x ⟶ y}
    {h : operationPrestack ω a hV ((SubOperation.toOperation σ).obj x) ⟶
      operationPrestack ω a hV ((SubOperation.toOperation σ).obj y)}
    (hh : IsPointTransport hV ((SubOperation.toOperation σ).map f) h) :
    IsTransportedMap (ω := pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f
      (Prestack.dgPoints.algebra _)
      ((operationDGPointsIso hV ((SubOperation.toOperation σ).obj x)).inv ≫ Prestack.dgPointsMap h)
      (operationDGPointsIso hV _).inv := by
  obtain ⟨L, hω, ha, h₀, h₁⟩ := hh
  obtain ⟨T, hT⟩ := exists_partTransport_operationPrestack hV f h L
    (hω.trans (congrArg (snd _ _ ≫ ·) (Hecke.partEdge_toOperation _).symm)) ha h₀ h₁
  refine ⟨T, fst _ _ ≫ _, ?_, ι₀_fst_assoc _ _, ?_⟩
  · rw [Category.assoc, Category.assoc, Prestack.dgPointsMap_algebra]
    exact congrArg (fst _ _ ≫ ·) (operationDGPointsIso_inv_algebra hV _)
  · rw [ι₁_fst_assoc, Iso.eq_comp_inv, Category.assoc, ← hT, Iso.inv_hom_id_assoc]

variable (Y : FactorisationOperad.{u + 1}) (i : Fin Y.index.card)

/-- The points over a colour. -/
abbrev colourPrestack : Prestack k :=
  positionPrestack hV (.mk₀ Y) i

variable [CharZero k] {Y i} {Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}

/-- **Transport along a restriction of one colour.** -/
theorem carries_of_isPointTransport (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    (hc : ∀ c', c' = c)
    (hi : ∀ i', positionMap FactorisationOperad.toFinPtd f i' = some c ↔ i' = i)
    {hin : operationPrestack ω a hV (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1}) ⟶
      colourPrestack hV Y i}
    (hin' : IsPointTransport hV (toInputIdentity ((hi i).2 rfl)) hin)
    {hout : operationPrestack ω a hV (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1}) ⟶
      colourPrestack hV Z c}
    (hout' : IsPointTransport hV (toOutputIdentity c f) hout)
    (hE : Prestack.IsPointwiseEquivalence hout) {K : SSet.{u + 1}}
    {s : K ⟶ sheavesOver ω a (.mk₀ Y)} {s' : K ⟶ sheavesOver ω a (.mk₀ Z)}
    (h : AreNaturallyEquivalent
      ((s ≫ positionSheaf hV (.mk₀ Y) i) ≫ Prestack.underlyingPullback hin)
      ((s' ≫ positionSheaf hV (.mk₀ Z) c) ≫ Prestack.underlyingPullback hout)) :
    Carries (sheafFamily.proj ω a) f (s ≫ toFibre _ _ _ _) (s' ≫ toFibre _ _ _ _) := by
  have hp := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hd := leftFibrations_dgLift hV
  let J : partSpace (pullback.fst a (toAnimated k) ≫ ω)
      (startPart (π := FactorisationOperad.toFinPtd) (σ := ComposableArrows.mk₁ f) c) ≅
        (Prestack.dgPoints (operationPrestack ω a hV
          (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1})) : SSet.{u + 1}) :=
    (operationDGPointsIso hV (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1})).symm
  obtain ⟨F, hF, hF₀, hF₁, hFu⟩ := exists_family_of_isEquivalence hd hc hi (positionValue hV s i)
    (positionValue hV s' c) (descends_of_isIso hp (toPositionPrestack (σ₀ := .mk₀ Z) hV c))
    (J := J.hom) (operationDGPointsIso_inv_algebra hV _) (descends_of_isIso hp J.hom)
    (g := Prestack.dgPointsMap hin) (Prestack.dgPointsMap_algebra _) hin'.isTransportedMap
    (g' := Prestack.dgPointsMap hout) (Prestack.dgPointsMap_algebra _) hout'.isTransportedMap
    (Hecke.isEquivalence_sectionsFunctor_dgPointsMap hout hE)
    (V := (s ≫ positionSheaf hV (.mk₀ Y) i) ≫ Prestack.underlyingPullback hin)
    (congrArg (((s ≫ positionSheaf hV (.mk₀ Y) i) ≫ (Prestack.QCoh _).ι) ≫ ·)
      (LanglandsTheory.sectionsPullback_dgPointsMap hin).symm)
    (congrArg (((s' ≫ positionSheaf hV (.mk₀ Z) c) ≫ (Prestack.QCoh _).ι) ≫ ·)
      (LanglandsTheory.sectionsPullback_dgPointsMap hout).symm) h
  refine ⟨F, ⟨hF, fun l => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge
      (fillsHornsOverEdge_of_isUniversalEdge hd (hFu l)))⟩, hF₀, hF₁⟩

end SatakeTheory

end
