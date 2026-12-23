import Canon.Lemmas.ClassicalLanglands.DeRham.Amplitude
import Canon.Lemmas.SatakeTheory.CohomologyNotions.PureDimension

/-!
# The upper bound of the pushforward to the point

Let `X` be smooth of pure dimension `d` and `M` a quasi-coherent left D-module. The pushforward of
`M` to the point has nothing in positive degrees if `X` is affine, and nothing above degree `d` if
`X` is separated and Noetherian.

## Main results

* `SatakeTheory.part_eq_bot_of_pos`: affine schemes.
* `SatakeTheory.part_eq_bot_of_dimension_lt`: separated Noetherian schemes.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))

/-- A degree without cohomology has no part. -/
theorem part_eq_bot_of_subsingleton [Smooth X.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (e : ℤ)
    [Subsingleton ((pointPushforward X e).obj M)] :
    (totalPointPushforwardGrading X).part M e = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  exact (congrArg _ (Subsingleton.elim x 0)).trans (map_zero _)

variable (d : ℕ) [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M) {e : ℤ}

include d hM

/-- The pushforward from an affine scheme has no cohomology in positive degrees. -/
theorem subsingleton_pointPushforward_of_pos [IsAffine X.left] (he : 0 < e) :
    Subsingleton ((pointPushforward X e).obj M) :=
  have := subsingleton_ext_of_isAffine d hM (m := (d + e).toNat) (by omega)
  (pointPushforwardEquiv X d M (m := (d + e).toNat) (by omega)).toEquiv.subsingleton

/-- The pushforward has no cohomology above the dimension. -/
theorem subsingleton_pointPushforward_of_dimension_lt [X.left.IsSeparated] [IsNoetherian X.left]
    (he : d < e) : Subsingleton ((pointPushforward X e).obj M) :=
  have := subsingleton_ext_of_isSeparated d hM (m := (d + e).toNat) (by omega)
  (pointPushforwardEquiv X d M (m := (d + e).toNat) (by omega)).toEquiv.subsingleton

/-- **The total pushforward from an affine scheme has nothing in positive degrees.** -/
theorem part_eq_bot_of_pos [IsAffine X.left] (he : 0 < e) :
    (totalPointPushforwardGrading X).part M e = ⊥ :=
  have := subsingleton_pointPushforward_of_pos X d hM he
  part_eq_bot_of_subsingleton X M e

/-- **The total pushforward has nothing above the dimension.** -/
theorem part_eq_bot_of_dimension_lt [X.left.IsSeparated] [IsNoetherian X.left] (he : d < e) :
    (totalPointPushforwardGrading X).part M e = ⊥ :=
  have := subsingleton_pointPushforward_of_dimension_lt X d hM he
  part_eq_bot_of_subsingleton X M e

end SatakeTheory

end
