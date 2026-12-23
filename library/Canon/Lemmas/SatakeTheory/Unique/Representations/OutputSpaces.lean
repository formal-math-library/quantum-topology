import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.SatakeTheory.Existence.RepresentationSpaces.Lifts
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Fibration

/-!
# Sheaves on spaces that depend on the labels of the output

Let spaces over the operations and the algebras lift backwards along maps of operations that keep
the labels of the output.  Then the sheaves on them form a coCartesian fibration over the operators,
and its homotopy category has tuples.  This applies to the spaces on which representations live.

## Main results

* `SatakeTheory.hasTuples_sheafFamily`: the sheaves over a tuple of colours.
* `SatakeTheory.hasTuples_representationFamily`: the family of representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement LanglandsTheory
open LanglandsSpectral (LiftsAlongOutputs leftFibrations_dgPointsOver
  isCoCartesianFibration_proj_of_liftsAlongOutputs hasPartitionExtensions_of_isCoCartesianFamily)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {V : SSet.{u + 1}} {ω : V ⟶ nerve FactorisationOperation.{u + 1}}
  {a : V ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  (hB : LiftsBackwardsAlong (π := FactorisationOperad.toFinPtd) (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) fun a => KeepsLabelsAt a.hom.post a.hom.map_root)

include hB

/-- Spaces that lift backwards along maps that keep the labels depend only on the output. -/
theorem liftsAlongOutputs_of_keepsLabels : LiftsAlongOutputs (π := FactorisationOperad.toFinPtd)
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) :=
  fun _ θ hθ => hB θ fun c => keepsLabelsAt_of_eq_eqToHom (hθ c).choose_spec _

variable [CharZero k]

include hV

/-- **The sheaves on the spaces form a coCartesian fibration** over the operators. -/
theorem isCoCartesianFibration_sheafFamily : IsCoCartesianFibration (sheafFamily.proj ω a) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianFibration_proj_of_liftsAlongOutputs hV (liftsAlongOutputs_of_keepsLabels hB)
    hm.1 (hasPartitionExtensions_of_isCoCartesianFamily hm)

/-- **The homotopy category of the sheaves has tuples.** -/
theorem hasTuples_sheafFamily : HasTuples (indexFunctor (sheafFamily.proj ω a)) := by
  have h := isCoCartesianFibration_sheafFamily hV hB
  have := h.1
  exact hasTuples_indexFunctor h fun S => hasProductFibre_sheafFamily hV
    (fun b => hB.mono fun _ ha =>
      (keepsColours_of_isPartArrow (keepsColours_positionMap S b) ha).2.keepsLabelsAt _) h

omit hV hB in
/-- The homotopy category of the family of representations has tuples. -/
theorem hasTuples_representationFamily (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) :
    HasTuples (indexFunctor (representationFamily.proj X W)) :=
  hasTuples_sheafFamily (leftFibrations_dgPointsOver X W)
    (liftsBackwardsAlong_representationPoints X W)

end SatakeTheory
