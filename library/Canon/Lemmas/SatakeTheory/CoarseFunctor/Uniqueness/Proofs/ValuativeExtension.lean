import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.LanglandsSpectral.HK.HeckeModification
import Canon.Lemmas.LanglandsStatement.Hecke.ModificationIndProjective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.ValuativePoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveTorsors

/-!
# Modifications over valuation rings

Let `V` be a valuation ring over `k` with fraction field `K`.  A modification `S → Q` over `K` of
bundles on a smooth projective curve comes from one over `V` as soon as `Q` does, because the
modifications of a bundle over `V` are ind-projective.  A bundle that is trivial off finitely many
points is a modification of the trivial one, so it comes from a bundle over `V`.  Over an
algebraically closed field every bundle is of this kind.

## Main results

* `SatakeTheory.CoarseFunctor.exists_modification_of_target`
* `SatakeTheory.CoarseFunctor.exists_bundle_over_valuationRing`
* `SatakeTheory.CoarseFunctor.exists_modification_of_trivial_off`
* `SatakeTheory.CoarseFunctor.exists_modification_over_valuationRing`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement LanglandsSpectral

namespace SatakeTheory.CoarseFunctor

variable {k H V K : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra k V] [Algebra k K] [Algebra V K]
  [IsScalarTower k V K] [IsFractionRing V K] {ι : Type u} [Fintype ι]
  {x : ι → (testScheme (.of k K) ⟶ X)}
  {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k K))}

include hH in
/-- **A modification extends over a valuation ring** if one of its two bundles does. -/
theorem exists_modification_of_target
    (β : S.pullback (graphsComplementι x) ≅ Q.pullback (graphsComplementι x))
    {P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k V))}
    (e : MapOver (X ◁ testHom (fractionHom k V K)) Q P) :
    ∃ (y : ι → (testScheme (.of k V) ⟶ X))
      (S' Q' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k V)))
      (β' : S'.pullback (graphsComplementι y) ≅ Q'.pullback (graphsComplementι y))
      (g : (⟨.of k V, y, S', Q', β'⟩ : HeckePoint X (hopfGroup k H) ι) ⟶ ⟨.of k K, x, S, Q, β⟩),
      HeckePoint.Hom.map g = fractionHom k V K := by
  choose y hy using fun i => exists_point_over_valuationRing (V := V) (x i)
  have hx : x = paramTuple y (IsScalarTower.toAlgHom k V K) := funext fun i => (hy i).symm
  obtain ⟨N⟩ := hH.nonempty_matrixModel
  let h : HeckePoint X (hopfGroup k H) ι := ⟨.of k K, x, S, Q, β⟩
  let a := modificationOf (R := .of k V) (x := y) (P := P) h (IsScalarTower.toAlgHom k V K) hx e
  obtain ⟨b, hb, -⟩ := exists_indPoint_over_valuationRing
    (isIndProjectiveOnAlgebras_modificationClassesProj y P N.isComatrix N.adjoin_eq_top
      N.isIntegral) (Quotient.mk _ a) (𝟙 _) (Category.comp_id _).symm
  obtain ⟨M, rfl⟩ := Quotient.exists_rep b
  obtain ⟨m, ⟨hm, -⟩, -⟩ := existsUnique_heckePointOf_hom (h := h) (hx := hx) (e := e) (M := M)
    (fractionHom k V K) (modificationClasses_map_mk_eq_iff.1 hb)
  exact ⟨_, _, _, _, m, hm⟩

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

open scoped MonObj in
include hH in
/-- **A bundle that is trivial off finitely many points extends over a valuation ring.** -/
theorem exists_bundle_over_valuationRing {J : Type u} [Fintype J]
    {z : J → (testScheme (.of k K) ⟶ X)}
    (α : (trivial (hopfGroup k H) _).pullback (graphsComplementι z) ≅
      Q.pullback (graphsComplementι z)) :
    ∃ P : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k V)),
      Nonempty (MapOver (X ◁ testHom (fractionHom k V K)) Q P) := by
  obtain ⟨e, -⟩ := exists_mapOver_trivial (G' := hopfGroup k H)
    (X ◁ testHom (fractionHom k V K)) 1
  obtain ⟨y, S', Q', β', g, hg⟩ := exists_modification_of_target hH α.symm e
  exact ⟨S', ⟨hg ▸ HeckePoint.Hom.source g⟩⟩

include hH in
/-- **Modifications of bundles that are trivial off finitely many points extend over valuation
rings.** -/
theorem exists_modification_of_trivial_off
    (β : S.pullback (graphsComplementι x) ≅ Q.pullback (graphsComplementι x))
    (hQ : ∃ (J : Type u) (_ : Fintype J) (z : J → (testScheme (.of k K) ⟶ X)),
      Nonempty ((trivial (hopfGroup k H) _).pullback (graphsComplementι z) ≅
        Q.pullback (graphsComplementι z))) :
    ∃ (y : ι → (testScheme (.of k V) ⟶ X))
      (S' Q' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k V)))
      (β' : S'.pullback (graphsComplementι y) ≅ Q'.pullback (graphsComplementι y))
      (g : (⟨.of k V, y, S', Q', β'⟩ : HeckePoint X (hopfGroup k H) ι) ⟶ ⟨.of k K, x, S, Q, β⟩),
      HeckePoint.Hom.map g = fractionHom k V K := by
  obtain ⟨J, _, z, ⟨α⟩⟩ := hQ
  obtain ⟨P, ⟨e⟩⟩ := exists_bundle_over_valuationRing (V := V) hH α
  exact exists_modification_of_target hH β e

omit [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom] in
include hH in
/-- **Modifications extend** from an algebraically closed field to a valuation ring. -/
theorem exists_modification_over_valuationRing [IsAlgClosed K]
    (β : S.pullback (graphsComplementι x) ≅ Q.pullback (graphsComplementι x)) :
    ∃ (y : ι → (testScheme (.of k V) ⟶ X))
      (S' Q' : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k V)))
      (β' : S'.pullback (graphsComplementι y) ≅ Q'.pullback (graphsComplementι y))
      (g : (⟨.of k V, y, S', Q', β'⟩ : HeckePoint X (hopfGroup k H) ι) ⟶ ⟨.of k K, x, S, Q, β⟩),
      HeckePoint.Hom.map g = fractionHom k V K := by
  have : Flat (hopfGroup k H).hom := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.flat_algebraMap_iff.2 (inferInstanceAs (Module.Flat k H)))
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  exact exists_modification_of_trivial_off hH β (exists_trivial_off_points hH Q)

end SatakeTheory.CoarseFunctor
