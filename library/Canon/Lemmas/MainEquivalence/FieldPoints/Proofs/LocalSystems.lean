import Canon.Lemmas.LanglandsSpectral.LS.Proofs.ParabolicClause
import Canon.Lemmas.MainEquivalence.FieldPoints.GeneralLinear
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.LocalSystemsTorsor
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.TorsorGeneration

/-!
# Points over fields generate the sheaves on local systems

The quasi-coherent sheaves on the stack of local systems for a connected reductive group on a smooth
projective curve form the smallest localizing subcategory with the direct images of sheaves from
spectra of fields.

## Main results

* `SatakeTheory.MainEquivalence.localizingClosure_fieldImages_localSystems`: the theorem.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicGeometry SSet InfinityCat
open ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

attribute [local instance] DivisionRing.toRatAlgebra

section

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Z B : Prestack k}

/-- A torsor over a stack with affine diagonal has affine diagonal. -/
theorem hasAffineDiagonal_torsor {η : classifyingPoints k H ⟶ B.obj}
    (hη : IsClassifyingStack k H η) (v : Z ⟶ B) (hZ : HasAffineDiagonal Z.proj) :
    HasAffineDiagonal (torsor η v).proj := by
  have := animatedAlgebras.quasicategory k
  have h := isAffineMorphism_torsor_proj v hη
  rw [← Hom.points_proj (torsor.proj η v)]
  have h' : leftFibrations (Hom.points (torsor.proj η v) ≫ Z.proj) := by
    rw [Hom.points_proj]
    exact (torsor η v).property
  exact (hasAffineDiagonal_iff h').2 (isAffineMorphism_diagonal_comp h.1 Z.property
    (isAffineMorphism_diagonal_of_affine (animatedAlgebras.hasPushouts k) Z.property h.1 h.2)
    ((hasAffineDiagonal_iff Z.property).1 hZ))

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [ConnectedSpace (PrimeSpectrum H)]

/-- **Field points generate the sheaves on local systems.** -/
theorem localizingClosure_fieldImages_localSystems (hG : HopfAlgebra.IsReductive k (A := H))
    {BG : DerivedGeometry.Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    (Z : StableHomotopy (isStableCategory_qcoh (localSystems X BG))) :
    ObjectProperty.localizingClosure.{u} (fieldImages (localSystems X BG)) Z := by
  obtain ⟨a, B, η₀, v, hη₀, hcov⟩ := exists_torsor_cover_localSystems (X := X) hG hη
  have hGL := HopfAlgebra.isReductive_coordRing k a
  have := hGL.1
  have := HopfAlgebra.connectedSpace_coordRing k a
  exact localizingClosure_fieldImages_of_torsor hGL hη₀ v
    (isQuasiSmoothStack_and_atlas_localSystems X hG BG η hη).1
    (hasAffineDiagonal_torsor hη₀ v (isPerfectArtinStack_localSystems hG hη).1.2.1) hcov Z

end SatakeTheory.MainEquivalence
