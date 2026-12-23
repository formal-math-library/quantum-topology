import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack.Proofs.FrameData

/-!
# Natural transformations on the reduced points reached from charts

If a family of points reaches every point over a reduced algebra smooth locally, D-modules on a
prestack are those on the sub-prestack of the points with a morphism from the family, so a
transformation of two morphisms natural on these points over reduced algebras identifies their
pullbacks of D-modules.

## Main results

* `LanglandsSpectral.isEquivalence_pullback_reached`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat DerivedGeometry SatakeTheory.RankOne.DerivedGeometry

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {ι : Type (u + 1)}
  (a : ι → X.obj)

/-- The points with a morphism from the family. -/
abbrev reachedObjects : ObjectProperty X.obj := fun q => ∃ i, Nonempty (a i ⟶ q)

omit [CharZero k] in
/-- Targets of reached points are reached. -/
theorem reachedObjects_of_hom {p q : X.obj} (f : p ⟶ q) :
    reachedObjects a p → reachedObjects a q :=
  fun ⟨i, ⟨g⟩⟩ => ⟨i, ⟨g ≫ f⟩⟩

variable (ha : ∀ x : X.obj, _root_.IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include ha

/-- **D-modules are those on the reached points.** -/
theorem isEquivalence_pullback_reached :
    InfinityCat.IsEquivalence (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.restrictPointsι X (reachedObjects a) (reachedObjects_of_hom a)))) := by
  let hP : ∀ {p q : X.obj}, (p ⟶ q) → reachedObjects a p → reachedObjects a q :=
    reachedObjects_of_hom a
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let di := Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (ClassicalPrestack.restrictPointsι X (reachedObjects a) hP))
  have : Mono di := ClassicalPrestack.mono_dgPointsMap_restrictPointsι _ hP
  have hrange : Subcomplex.range di = InfinityCat.fullSubcomplex _ (X.reachedPoints a) :=
    ClassicalPrestack.range_dgPointsMap_restrictPointsι _ hP
  refine (MarkedPair.Descends.iff_isEquivalence hq.1 rfl
    (ClassicalPrestack.dgPointsMap_comp_baseAt _).symm
    (Prestack.whiskerLeft_underlyingPullback_family _)).2 ?_
  rw [show Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (ClassicalPrestack.restrictPointsι X (reachedObjects a) hP)) =
    (Subcomplex.toRange di ≫ (Subcomplex.eqToIso hrange).hom) ≫
      (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact (ClassicalPrestack.descends_reachedPoints X a ha).comp
    (MarkedPair.descends_of_isIso hq.1 _)

end SatakeTheory.RankOne.LanglandsSpectral

end
