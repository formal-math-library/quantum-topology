import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddlePushes
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.CoveredFibres
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.LocalHecke
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportLifts

/-!
# The middle spaces restrict to loci of labelled points

A point of the middle space is a chain of modifications with a point of `W` for each class of linked
labels of its tuple.  Along a map of operations whose labels reach those of the whole these points
move by a weak equivalence, so the middle spaces restrict to loci as the local Hecke spaces do.

## Main definitions and results

* `SatakeTheory.transportsFibres_toChains`: the points of `W` move by weak equivalences.
* `SatakeTheory.middleLabelledSpace`: the middle spaces, as a labelled space.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.FactorisationOperation (labelMap colour Label)

namespace SatakeTheory

/-- A map of operations whose labels reach those of the whole covers the output. -/
theorem ReachesSteps.coversOutput {ρ σ : FactorisationOperation.{u}} {f : ρ ⟶ σ}
    (hf : ReachesSteps f) : CoversOutput f :=
  ⟨hf.surjective, hf.isHecke_eq.trans⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) (W : Prestack k) (hP : PreservesFiniteProductsOfPoints W.obj)

/-- The chain of a point of the middle space over one operation. -/
@[reducible] def middlePrestackMap (σ : FactorisationOperation.{u + 1}) :
    operationPrestack _ _ (leftFibrations_middleSpace W hL) σ ⟶
      operationPrestack _ _ (leftFibrations_localPoints hL) σ :=
  operationPrestackMap (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl _ _ σ

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include hP in
/-- Along a map of operations that covers the output the points of `W` move by weak equivalences. -/
theorem transportsFibres_toChains {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : CoversOutput f)
    {t : operationPoints (automorphicPoints.toOperation k H X) ρ ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (automorphicPoints k H X).left}
    (hω : t ≫ automorphicPoints.toOperation k H X =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (ha : t ≫ automorphicPoints.toAlgebras k H X =
      fst _ _ ≫ operationPoints.base _ (automorphicPoints.toAlgebras k H X) ρ) :
    TransportsFibres (middleSpace.toChains k H (spectralSpace X W)) t := by
  let T := automorphicPoints.toTuples k H X
  have ht := automorphicPoints.toTuples_hom k H X
  have hV := IsPullback.of_hasPullback (spectralSpace X W).hom T
  intro _ _ _ _ _ _ h₀ h₁ J hJ₀ hJ c hc hcd
  exact hf.isWeakEquivalence_fibre (isEquivalence_toAnimated k) hP (t := t ≫ T)
    (b := operationPoints.base _ (automorphicPoints.toAlgebras k H X) ρ)
    (by rw [Category.assoc, ← Category.assoc T, ht]; exact hω)
    (by rw [Category.assoc, ← Category.assoc T, ht]; exact ha)
    (Category.assoc _ _ T ▸ h₀.paste_horiz hV) (Category.assoc _ _ T ▸ h₁.paste_horiz hV)
    (J := J ≫ pullback.fst _ _) (by rw [← hJ₀, Category.assoc])
    (by rw [Category.assoc, pullback.condition, reassoc_of% hJ])
    (by rw [← Category.assoc, hc, Category.assoc]) hcd

include hP in
/-- **Chains with a point of `W` for each class of labels**, over a part whose labels reach those of
the whole. -/
theorem exists_middleTransport {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    (hf : ReachesSteps f) :
    ∃ (h : operationPrestack _ _ (leftFibrations_middleSpace W hL) ρ ⟶
        operationPrestack _ _ (leftFibrations_middleSpace W hL) σ)
      (w : operationPrestack _ _ (leftFibrations_middleSpace W hL) ρ ⟶
        ((localLabelledSpace hL hH).labels σ).part (Setoid.ker (labelMap f))
          ((colour ρ).cluster.comap (labelMap f))
          (middlePrestackMap hL W σ ≫ (localLabelledSpace hL hH).map σ)),
      IsPointTransport (leftFibrations_middleSpace W hL) f h ∧ Prestack.IsPointwiseEquivalence w ∧
        w ≫ Prestack.subprestackMap _ _ = h := by
  obtain ⟨h, w, hh, hw, hwh⟩ := (localLabelledSpace hL hH).exists_transport hf
  obtain ⟨h', w', hh', hw', hwh'⟩ := exists_transport_of_leftFibrations
    (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl _ (leftFibrations_middleSpace W hL)
    (leftFibrations_toChains k H X W) hh hw hwh fun _ =>
      transportsFibres_toChains W hP hf.coversOutput
  exact ⟨h', w', hh', hw', hwh'⟩

/-- **The middle spaces** have the points around which their chains are. -/
def middleLabelledSpace : LabelledSpace X (leftFibrations_middleSpace W hL) where
  prestack := (localLabelledSpace hL hH).prestack
  labels := (localLabelledSpace hL hH).labels
  map σ := middlePrestackMap hL W σ ≫ (localLabelledSpace hL hH).map σ
  mem_locus := (localLabelledSpace hL hH).mem_locus
  exists_transport := exists_middleTransport hL hH W hP

end SatakeTheory

end
