/-
The class of the unit circle in the skein algebra of the punctured plane is not a scalar.
-/
import Canon.Lemmas.Skein.PuncturedPlaneSign

/-!
# The unit circle of the punctured plane is not a scalar in the skein algebra

When `A + A⁻¹ = 1`, the skein algebra of the punctured plane has two sign characters
(`Skein.SkeinAlgebra.sqrtSignChar`): the one for the constant function `1`, which sends the class
of every framed link to `1`, and the one for the coordinate `z`, which sends the class of the
unit circle to `-1`, because `z` has no continuous square root along a curve that winds once
around the puncture.  Both send the unit to `1`.  So the class of the unit circle is not a
multiple of the unit when `2 ≠ 0` in the ring of coefficients.

## Main results

* `Surface.PuncturedPlane.range_unitCircle`: the unit circle is the set of the points of norm
  `1`.
* `Surface.PuncturedPlane.curveClass_unitCircle_notMem_span_one`: the class of the unit circle
  is not a scalar multiple of the unit, when `A + A⁻¹ = 1` and `2 ≠ 0`.
-/

open Set Function SqrtSection
open scoped Manifold ContDiff

namespace Surface.PuncturedPlane

/-- The unit circle of the punctured plane is the set of its points of norm `1`. -/
theorem range_unitCircle : range unitCircle = {z : opens | ‖(z : ℂ)‖ = 1} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact Circle.norm_coe w
  · intro hz
    exact ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, Subtype.ext rfl⟩

/-- The coordinate `z` has no continuous square root along the unit circle, which winds once
around the puncture. -/
theorem not_hasSqrtOn_range_unitCircle :
    ¬ HasSqrtOn (fun z : opens => (z : ℂ)) (range unitCircle) := fun hs => by
  have h := (hasSqrtOn_range_iff_even_degree unitCircle unitCircle_injective).1 hs
  have e : direction.comp unitCircle = ContinuousMap.id Circle :=
    ContinuousMap.ext direction_unitCircle
  rw [e, Circle.degree_id] at h
  exact absurd h (by decide)

/-- **The class of the unit circle of the punctured plane is not a scalar.**  Let
`A + A⁻¹ = 1` and `2 ≠ 0` in the ring of coefficients.  In the skein algebra of the punctured
plane the class of the unit circle is not a multiple of the unit: the sign character for the
coordinate `z` and the sign character for the constant function `1` agree on the unit and
differ on the class of the unit circle. -/
theorem curveClass_unitCircle_notMem_span_one {R : Type*} [CommRing R] (A : Rˣ)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) opens)
    (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) (h2 : (2 : R) ≠ 0) :
    Skein.curveClass o R A {z : opens | ‖(z : ℂ)‖ = 1} ∉
      Submodule.span R {(1 : Skein.SkeinAlgebra o R A)} := by
  rw [← range_unitCircle, Submodule.mem_span_singleton]
  rintro ⟨r, hr⟩
  have h1 := congrArg (Skein.SkeinAlgebra.sqrtSignChar o R A (fun _ : opens => (1 : ℂ))
    continuous_const (fun _ => one_ne_zero) hA) hr
  have h3 := congrArg (Skein.SkeinAlgebra.sqrtSignChar o R A (fun z : opens => (z : ℂ))
    continuous_subtype_val coe_ne_zero hA) hr
  rw [map_smul, map_one, Skein.SkeinAlgebra.sqrtSignChar_curveClass_range o R A _ _ _ hA
    unitCircle unitCircle_injective contMDiff_unitCircle mfderiv_unitCircle_ne_zero
    fun _ => isInteriorPoint _,
    Skein.pieceSign_of_hasSqrtOn ⟨fun _ => 1, continuousOn_const, fun _ _ => by simp⟩] at h1
  rw [map_smul, map_one, Skein.SkeinAlgebra.sqrtSignChar_curveClass_range o R A _ _ _ hA
    unitCircle unitCircle_injective contMDiff_unitCircle mfderiv_unitCircle_ne_zero
    fun _ => isInteriorPoint _,
    Skein.pieceSign_of_not_hasSqrtOn not_hasSqrtOn_range_unitCircle] at h3
  apply h2
  have h4 : ((1 : ℤ) : R) = ((-1 : ℤ) : R) := h1.symm.trans h3
  push_cast at h4
  linear_combination h4

end Surface.PuncturedPlane
