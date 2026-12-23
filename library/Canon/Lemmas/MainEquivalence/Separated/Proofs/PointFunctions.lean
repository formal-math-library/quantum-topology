import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars

/-!
# Functions on the affine prestack of a point

The points of a prestack under a point over an ordinary algebra form an affine prestack. Its
functions, the endomorphisms of the structure sheaf, are the elements of the algebra.

## Main results

* `SatakeTheory.MainEquivalence.exists_isOverResolution`
* `SatakeTheory.MainEquivalence.exists_algEquiv_end`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SatakeTheory.CoarseFunctor (unitObject functionAt functionAt_smul bijective_functionAt
  IsOverResolution)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Affine prestacks over an ordinary algebra** have an initial dg point over the resolution of
this algebra. -/
theorem exists_isOverResolution {T : Prestack k} {z : T.points _⦋0⦌} (hz : IsStronglyInitial z)
    {A : CommAlgCat.{u} k} (hA : T.proj.app _ z = discreteVertex A) :
    ∃ v : (dgPoints T : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial v ∧ IsOverResolution v A := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base T
  have hp : leftFibrations T.proj := T.property
  obtain ⟨j, hj⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated k).symm.exists_edge
    (nerveEquiv.symm A)
  obtain ⟨c, e, hc, he⟩ := hp.exists_edge_lift z (j.ofEq hA.symm rfl)
  have he' : IsInvertibleEdge e := by
    refine (isInvertibleEdge_iff_edge e).2 (hp.isInvertibleEdge_of_map (e := e.edge) ?_)
    rw [he]
    exact (isInvertibleEdge_iff_edge j).1 hj
  exact ⟨⟨(c, (resolvedPoints k).app _ (nerveEquiv.symm A)), hc⟩,
    isStronglyInitial_dgPoint_of_point (isEquivalence_toAnimated k) _
      (hz.of_invStruct he'.nonempty_invStruct.some), rfl⟩

/-- **Functions on an affine prestack** over an ordinary algebra are the elements of this
algebra. -/
theorem exists_algEquiv_end_of_isOverResolution {T : Prestack k}
    {v : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v) {A : CommAlgCat.{u} k}
    (hA : IsOverResolution v A) : Nonempty (A ≃ₐ[k] End (unitObject T)) :=
  ⟨(AlgEquiv.ofBijective (AlgHom.ofLinearMap
    { toFun := functionAt hA
      map_add' := map_add _
      map_smul' := functionAt_smul hA } (map_one (functionAt hA)) (map_mul (functionAt hA)))
    (bijective_functionAt hv hA)).symm⟩

/-- **Functions on the affine prestack of a point** over an ordinary algebra are the elements of
this algebra. -/
theorem exists_algEquiv_end {Y : Prestack k} (z : DiscretePoint Y.proj) :
    Nonempty (z.R ≃ₐ[k] End (unitObject (pointSlice Y z.pt))) := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨v, hv, hv'⟩ := exists_isOverResolution (T := pointSlice Y z.pt)
    (HomInitial.isStronglyInitial_identity z.pt)
    ((congrArg (Y.proj.app _) (pointSlice.toBase_identityPoint Y z.pt)).trans z.over)
  exact exists_algEquiv_end_of_isOverResolution hv hv'

end SatakeTheory.MainEquivalence

end
