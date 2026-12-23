import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence

/-!
# Simple objects under an equivalence with the Satake category

The intersection cohomology system of a dominant cocharacter is the value of a simple object under
every equivalence with the Satake category.

## Main results

* `SatakeTheory.exists_simple_isIntersectionCohomologySystem`
-/

universe u

open CategoryTheory Limits LanglandsStatement

namespace SatakeTheory

/-- **Every intersection cohomology system** of a dominant cocharacter is the value of a simple
object under an equivalence with the Satake category. -/
theorem exists_simple_isIntersectionCohomologySystem {k H : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ} {ρ : MatrixRealisation k H}
    {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] (S : 𝒞 ⥤ ρ.SatakeCategory P)
    [S.PreservesZeroMorphisms] [S.IsEquivalence] {l : Λ →+ ℤ} (hl : P.IsDominant l) :
    ∃ V, Simple V ∧ ρ.IsIntersectionCohomologySystem P l (S.obj V) := by
  obtain ⟨N, hN⟩ := ρ.exists_isIntersectionCohomologySystem hH P hl
  have := MatrixRealisation.simple_intersectionCohomologySystem hH P ρ hl hN
  exact ⟨S.objPreimage N, (BraidRep.simple_map_iff S _).1 (Simple.of_iso (S.objObjPreimageIso N)),
    ObjectProperty.prop_of_iso _ (S.objObjPreimageIso N).symm hN⟩

end SatakeTheory
