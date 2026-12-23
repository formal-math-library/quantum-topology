import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveProjection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.SpreadTStructure

/-!
# The crystal of maps from a family of colours

Let `v` be a family of dualisable colours on the classifying stack of a reductive group.  The
functor that sends a crystal on tuples of points of a curve to the product of its pullback with the
exterior product of `v` has a right adjoint, and this adjoint is exact.

## Main result

* `SatakeTheory.CoarseFunctor.exists_rightAdjoint_spreadFunctor`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  AlgebraicGeometry DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori
open DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}
  (hη : IsClassifyingStack k H η) (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hH hL

/-- **The crystal of maps from a family of colours** is an exact functor. -/
theorem exists_rightAdjoint_spreadFunctor {J : Type u} [Fintype J] [Nonempty J]
    {v : J → SheafClasses B} (hv : ∀ i, v i ∈ dualisableClasses B) :
    ∃ (F : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J)) ⥤
        StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)))
      (R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)) ⥤
        StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))) (_ : F ⊣ R)
      (_ : R.CommShift ℤ), R.IsTriangulated ∧ F = spreadFunctor X v := by
  have := quasicategory_dgAlgebra k
  obtain ⟨T, hT, eT⟩ := exists_tensorClass_eq_map (spreadClass X v)
  obtain ⟨c', ⟨adjT⟩⟩ := exists_adjunction_tensorClass (spreadClass_mem_dualisableClasses X hv)
  obtain ⟨S, a, -, -⟩ := exists_cocontinuous_pushforward_reductive (X := X) (J := J) hη hH hL
    (isCoCartesianFamily_moduleFamilyProj k)
  have adj : sheafPullback (spreadProj X B J) ⊣ _ := a.homotopyCategoryAdjunction
  let P := underlyingPullback (spreadProj X B J)
  have hP : SSet.PreservesSmallColimits.{u} P := preservesSmallColimits_underlyingPullback_field _
  have hE := isStableCategory_qcoh (tuplesDeRham X J)
  have hC := isStableCategory_qcoh (spreadPrestack X B J)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hE) (hD := hC)
    (PresentableObj.preservesSmallColimits_comp hP hT)
  have e : spreadFunctor X v = StableHomotopy.map hE hC (P ≫ T) := by
    rw [spreadFunctor, eT]
    exact (StableHomotopy.map_comp (hD := hC) P T).symm
  let b : StableHomotopy.map hE hC (P ≫ T) ⊣ _ := (adj.comp adjT).ofNatIsoLeft (eqToIso e)
  let _ := b.rightAdjointCommShift ℤ
  have := b.commShift_of_leftAdjoint ℤ
  exact ⟨_, _, b, inferInstance, b.isTriangulated_rightAdjoint, e.symm⟩

end SatakeTheory.CoarseFunctor

end
