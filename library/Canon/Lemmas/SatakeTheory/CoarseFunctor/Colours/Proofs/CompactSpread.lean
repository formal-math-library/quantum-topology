import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CrystalAdjunction

/-!
# Compact sheaves from compact crystals

Let `v` be a family of dualisable colours on the classifying stack of a reductive group.  The
product of the pullback of a compact crystal on tuples of points of a curve with the exterior
product of `v` is compact.

## Main result

* `SatakeTheory.CoarseFunctor.factorsFiniteSums_spreadFunctor`
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.Tori
open DerivedGeometry.Prestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k H ⟶ B.obj}

/-- **Products of compact crystals with a family of colours are compact.** -/
theorem factorsFiniteSums_spreadFunctor (hη : IsClassifyingStack k H η)
    (hH : HopfAlgebra.IsReductive k H) (hL : IsPerfectArtinStack (localSystems X B)) {J : Type u}
    [Fintype J] [Nonempty J] {v : J → SheafClasses B} (hv : ∀ i, v i ∈ dualisableClasses B)
    {A : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X J))}
    (hA : factorsFiniteSums.{u} _ A) :
    factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh (spreadPrestack X B J)))
      ((spreadFunctor X v).obj A) := by
  have := quasicategory_dgAlgebra k
  have (Y : Prestack k) := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh _)
  obtain ⟨c', ⟨adjT⟩⟩ := exists_adjunction_tensorClass (spreadClass_mem_dualisableClasses X hv)
  obtain ⟨T, hT, eT⟩ := exists_tensorClass_eq_map c'
  obtain ⟨S, a, hS, -⟩ := exists_cocontinuous_pushforward_reductive (X := X) (J := J) hη hH hL
    (isCoCartesianFamily_moduleFamilyProj k)
  have hC := isStableCategory_qcoh (spreadPrestack X B J)
  have hE := isStableCategory_qcoh (tuplesDeRham X J)
  let a' : StableHomotopy.map hE hC (underlyingPullback (spreadProj X B J)) ⊣
      StableHomotopy.map hC hE S.hom := a.homotopyCategoryAdjunction
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hC) (hD := hE) hS
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1} (hC := hC) (hD := hC) hT
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) (StableHomotopy.map hC hE S.hom) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hS I
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) (StableHomotopy.map hC hC T) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hT I
  let L : StableHomotopy hC ⥤ StableHomotopy hC := tensorClass (spreadClass X v)
  have b : L ⊣ StableHomotopy.map hC hC T := eT ▸ adjT
  have h := Triangulated.factorsFiniteSums_obj a' hA
  exact Triangulated.factorsFiniteSums_obj b h

end SatakeTheory.CoarseFunctor
