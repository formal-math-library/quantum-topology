/-
The empty link of the thickened closed half-plane in its Kauffman bracket skein module.
-/
import Canon.Lemmas.Skein.HalfPlaneInclusion
import Canon.Lemmas.Skein.Bracket.Free

/-!
# The empty link of the thickened half-plane is not zero

The inclusion of the thickened closed half-plane into `ℝ³` induces a linear map of Kauffman
bracket skein modules, and the Kauffman bracket identifies the skein module of `ℝ³` with the
ring of scalars.  The composite is a linear functional on the skein module of the thickened
half-plane with value `1` on the class of the empty link, over every commutative ring and at
every unit `A`.  Hence the multiples of the class of the empty link form a copy of the ring of
scalars, and over a nontrivial ring this class is not zero.

## Main statements

* `Skein.HalfPlaneBand.exists_functional_mk_empty`: the functional.
* `Skein.HalfPlaneBand.smul_mk_empty_injective`: the scalars embed by `r ↦ r [∅]`.
* `Skein.HalfPlaneBand.mk_empty_ne_zero`: the class of the empty link is not zero.
-/

open scoped Manifold ContDiff

namespace Skein.HalfPlaneBand

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- There is a linear functional on the Kauffman bracket skein module of the thickened closed
half-plane with value `1` on the class of the empty link: the Kauffman bracket of the image of
a framed link in `ℝ³`. -/
theorem exists_functional_mk_empty :
    ∃ β : SkeinModule (thickenedOrientation halfPlaneOrientation) R A →ₗ[R] R,
      β (SkeinModule.mk (thickenedOrientation halfPlaneOrientation) R A ∅) = 1 := by
  refine ⟨(SkeinModule.bracketEquiv A).toLinearMap ∘ₗ
    SkeinModule.map (thickenedOrientation halfPlaneOrientation)
      (Manifold.Orientation.euclidean 3) R A thickenedInclusion, ?_⟩
  rw [LinearMap.comp_apply, SkeinModule.map_mk contMDiff_thickenedInclusion
    injective_thickenedInclusion preserves_thickenedInclusion, FramedLink.map_empty]
  exact (SkeinModule.bracketEquiv_mk A ∅).trans (FramedLink.bracket_empty A)

/-- In the Kauffman bracket skein module of the thickened closed half-plane the multiples of
the class of the empty link form a copy of the ring of scalars, at every unit `A`. -/
theorem smul_mk_empty_injective :
    Function.Injective fun r : R =>
      r • SkeinModule.mk (thickenedOrientation halfPlaneOrientation) R A ∅ := by
  obtain ⟨β, hβ⟩ := exists_functional_mk_empty R A
  intro r s h
  have h' := congrArg β h
  simp only [map_smul, hβ, smul_eq_mul, mul_one] at h'
  exact h'

/-- Over a nontrivial ring the class of the empty link in the Kauffman bracket skein module of
the thickened closed half-plane is not zero, at every unit `A`. -/
theorem mk_empty_ne_zero [Nontrivial R] :
    SkeinModule.mk (thickenedOrientation halfPlaneOrientation) R A ∅ ≠ 0 := by
  obtain ⟨β, hβ⟩ := exists_functional_mk_empty R A
  intro h
  rw [h, map_zero] at hβ
  exact zero_ne_one hβ

end Skein.HalfPlaneBand
