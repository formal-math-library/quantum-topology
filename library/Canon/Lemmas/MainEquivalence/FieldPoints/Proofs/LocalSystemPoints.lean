import Canon.Lemmas.MainEquivalence.FieldPoints.HomBijective
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.AffineImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystems
import Canon.Lemmas.MainEquivalence.Separated.Proofs.FamilyGraph

/-!
# Bundles with connection over fields suffice

The points of the stack of local systems over ordinary algebras are the bundles with connection.
The direct images of sheaves from the spectra of fields generate the sheaves on the stack of local
systems.  So an exact functor that preserves coproducts is bijective on the maps from a compact
sheaf with compact image as soon as it is so on the maps to the direct images from bundles with
connection over fields.

## Main results

* `SatakeTheory.MainEquivalence.exists_edge_localSystemPoint`: points over ordinary algebras.
* `SatakeTheory.MainEquivalence.exists_pointImages_of_fieldImages`: direct images from fields.
* `SatakeTheory.MainEquivalence.homBijectiveFrom_of_localSystemPoints`: the statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicGeometry SSet
  DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands LanglandsStatement
  SatakeTheory.CoarseFunctor LanglandsSpectral

open InfinityCat hiding IsInvertibleEdge
open Pretriangulated CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}

section

variable [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

/-- **Every point over an ordinary algebra is a bundle with connection.** -/
theorem exists_edge_localSystemPoint (hf : IsLocalSystemDictionary η f)
    (p : DiscretePoint (localSystems X BG).proj) :
    ∃ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
      (e : SSet.Edge (localSystemPoint f A).pt p.pt), Nonempty (A.toBunPoint.algebra ≅ p.R) ∧
        (localSystems X BG).points.IsInvertibleEdge e.edge := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base (localSystems X BG)
  obtain ⟨A, e, he⟩ := exists_edge_discreteImage (P := classicalLocalSystems X H) f (fun R =>
    isWeakEquivalence_fibre_of_fibreFamily (P := classicalLocalSystems X H) f R (hf.2 R)) p
  let q := discreteImage (P := classicalLocalSystems X H) f A
  have : IsIso (DiscretePoint.hom (x := q) (y := p) e) := he
  exact ⟨A.obj, e, ⟨(asIso (DiscretePoint.hom (x := q) (y := p) e) :)⟩,
    (isInvertibleEdge_iff_edge e).1
      (DiscretePoint.isInvertibleEdge (localSystems X BG).property (x := q) (y := p) e)⟩

/-- Direct images from spectra of fields are direct images from bundles with connection. -/
theorem exists_pointImages_of_fieldImages (hf : IsLocalSystemDictionary η f)
    {N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
    (hN : fieldImages (localSystems X BG) N) :
    ∃ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))), IsField A.toBunPoint.algebra ∧
      pointImages (localSystems X BG) (localSystemPoint f A).pt N := by
  obtain ⟨K, T, z, σ, G, a, M, hK, hz, hzK, ⟨i⟩⟩ := hN
  obtain ⟨A, e, ⟨j⟩, he⟩ := exists_edge_localSystemPoint hf
    ⟨(Hom.points σ).app _ z, K, (congrArg (fun φ => φ.app _ z) (Hom.points_proj σ)).trans hzK⟩
  obtain ⟨G', a', M', ⟨i'⟩⟩ := pointImages_obj hz e he a M
  exact ⟨A, (CommAlgCat.algEquivOfIso j).isField hK, G', a', M', ⟨i ≪≫ i'⟩⟩

end

variable [IsSmoothProjectiveCurve X.hom] [ConnectedSpace (PrimeSpectrum H)] {D : Type*}
  [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCoproducts.{u} D]
  (F : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ D) [F.CommShift ℤ]
  [F.IsTriangulated] [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
  {O : StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
  {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

/-- **Bundles with connection over fields suffice**: a functor that is bijective on the maps from a
compact object to their direct images is so on all maps from this object. -/
theorem homBijectiveFrom_of_localSystemPoints (hG : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η) (hf : IsLocalSystemDictionary η f)
    (hO : factorsFiniteSums.{u} _ O) (hFO : factorsFiniteSums.{u} D (F.obj O))
    (h : ∀ A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsField A.toBunPoint.algebra →
        pointImages (localSystems X BG) (localSystemPoint f A).pt ≤ F.homBijectiveFrom O)
    (N : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) : F.homBijectiveFrom O N := by
  have : Algebra.Smooth k H := hG.1
  have := FurtherTheory.StableHomotopy.hasCoproducts
    (hC := isStableCategory_qcoh (localSystems X BG)) (isCocomplete_qcoh _)
  refine localizingClosure_fieldImages_localSystems hG hη N (F.homBijectiveFrom O)
    (isLocalizing_homBijectiveFrom F hO hFO) fun N hN => ?_
  obtain ⟨A, hA, hN⟩ := exists_pointImages_of_fieldImages hf hN
  exact h A hA _ hN

end SatakeTheory.MainEquivalence
