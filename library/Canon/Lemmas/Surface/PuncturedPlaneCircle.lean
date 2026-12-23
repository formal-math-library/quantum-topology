/-
The unit circle in the punctured plane: a simple closed curve around a puncture.
-/
import Canon.Surface.PeripheralAround
import Canon.CharacterVariety.Character
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FundamentalGroup.CircleIndex
import Canon.Lemmas.FundamentalGroup.WindingSign
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The unit circle in the punctured plane

The punctured plane `ℂ ∖ {0}`, as an open subset of `ℂ`, is the simplest surface with a puncture
and a nontrivial fundamental group.  Its unit circle is a smooth simple closed curve which goes
once around the puncture `0`, and an `SL₂(ℂ)`-character of the fundamental group takes the
value `-2` on it.

## Main definitions and results

* `Surface.PuncturedPlane.opens`: the punctured plane as an open subset of `ℂ`.
* `Surface.PuncturedPlane.unitCircle`: the unit circle as a map from the circle.
* `Surface.PuncturedPlane.unitCircle_injective`, `contMDiff_unitCircle`,
  `mfderiv_unitCircle_ne_zero`, `isInteriorPoint`: it is a smooth regular simple closed curve in
  the interior.
* `Surface.PuncturedPlane.exists_character_eq_neg_two`: a character with value `-2` on it.
-/

open scoped Manifold ContDiff

namespace CharacterVariety

/-- For a homomorphism `α` from a group to `{1, -1}`, the function with value `2` where `α` is
`1` and `-2` where `α` is `-1` is an `SL₂(ℂ)`-character: the character of the representation by
the matrices `1` and `-1`. -/
theorem exists_character_eq_two_mul_sign {G : Type*} [Group G] (α : G →* ℤˣ) :
    ∃ r : characterSet G, ∀ g, r.1 g = 2 * (((α g : ℤˣ) : ℤ) : ℂ) := by
  let f : ℤˣ →* Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    { toFun := fun u => if u = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro a b
        rcases Int.units_eq_one_or a with rfl | rfl <;>
          rcases Int.units_eq_one_or b with rfl | rfl <;> simp }
  refine ⟨⟨character (f.comp α), f.comp α, rfl⟩, fun g => ?_⟩
  show Matrix.trace (if α g = 1 then (1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) else -1).1 = _
  rcases Int.units_eq_one_or (α g) with hg | hg
  · simp [hg]
  · simp [hg]

end CharacterVariety

namespace Surface.PuncturedPlane

/-- The punctured plane: the open subset of nonzero complex numbers. -/
def opens : TopologicalSpace.Opens ℂ := ⟨{z | z ≠ 0}, isOpen_ne⟩

/-- The unit circle as a closed curve of the punctured plane. -/
def unitCircle : C(Circle, opens) where
  toFun z := ⟨(z : ℂ), z.coe_ne_zero⟩
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _

/-- The points of the unit circle of the punctured plane are the complex numbers of the
circle. -/
theorem coe_unitCircle (z : Circle) : ((unitCircle z : opens) : ℂ) = z := rfl

/-- The unit circle is a simple curve. -/
theorem unitCircle_injective : Function.Injective unitCircle := fun _ _ h =>
  Circle.ext (congrArg (fun p : opens => (p : ℂ)) h)

/-- As a curve in the complex numbers, the unit circle run by the angle is `t ↦ exp (t i)`. -/
theorem coe_unitCircle_exp (t : ℝ) :
    ((unitCircle (Circle.exp t) : opens) : ℂ) = Complex.exp (t * Complex.I) :=
  Circle.coe_exp t

/-- The unit circle is a smooth function of the angle. -/
theorem contMDiff_unitCircle :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t : ℝ => unitCircle (Circle.exp t)) := by
  refine (ContMDiff.subtypeVal_comp_iff opens _).1 (contMDiff_iff_contDiff.2 ?_)
  have h : (Subtype.val ∘ fun t : ℝ => unitCircle (Circle.exp t)) =
      fun t : ℝ => Complex.exp (t * Complex.I) := funext coe_unitCircle_exp
  rw [h]
  exact Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The unit circle is a regular curve: its differential in the angle does not vanish. -/
theorem mfderiv_unitCircle_ne_zero (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => unitCircle (Circle.exp t)) t ≠ 0 := by
  intro h0
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => unitCircle (Circle.exp t)) t :=
    contMDiff_unitCircle.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : opens → ℂ)
      (unitCircle (Circle.exp t)) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (Subtype.val ∘ fun t : ℝ => unitCircle (Circle.exp t)) t = 0 := by
    rw [mfderiv_comp t hval hγ, h0]
    exact ContinuousLinearMap.comp_zero _
  have h : (Subtype.val ∘ fun t : ℝ => unitCircle (Circle.exp t)) =
      fun t : ℝ => Complex.exp (t * Complex.I) := funext coe_unitCircle_exp
  have hd : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
      (Complex.exp (t * Complex.I) * Complex.I) t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    exact h1.cexp
  rw [h, mfderiv_eq_fderiv] at hcomp
  have h2 : deriv (fun s : ℝ => Complex.exp (s * Complex.I)) t = 0 := by
    rw [← fderiv_apply_one_eq_deriv, hcomp]
    rfl
  rw [hd.deriv] at h2
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero h2

/-- Every point of the punctured plane is an interior point: the plane has no boundary. -/
theorem isInteriorPoint (x : opens) : (𝓘(ℝ, ℂ)).IsInteriorPoint x :=
  BoundarylessManifold.isInteriorPoint

/-- The points of the punctured plane are nonzero complex numbers. -/
theorem coe_ne_zero (z : opens) : (z : ℂ) ≠ 0 := z.2

/-- The direction `z / |z|` of a point of the punctured plane, as a map to the circle. -/
noncomputable def direction : C(opens, Circle) :=
  Circle.unitVectorMap (fun z : opens => (z : ℂ)) continuous_subtype_val coe_ne_zero

/-- The direction of a point of the unit circle is the point. -/
theorem direction_unitCircle (z : Circle) : direction (unitCircle z) = z := by
  apply Circle.ext
  rw [direction, Circle.unitVectorMap_apply, Circle.coe_unitVector, coe_unitCircle,
    Circle.norm_coe]
  simp

/-- The mod 2 winding number around the puncture is `-1` on the elements of the fundamental
group represented by the unit circle. -/
theorem windingSign_direction {x₀ : opens} {g : FundamentalGroup opens x₀}
    (hg : FundamentalGroup.RepresentsLoop g unitCircle) :
    FundamentalGroup.windingSign direction x₀ g = -1 := by
  refine FundamentalGroup.windingSign_eq_neg_one_of_antipodal direction hg fun z => ?_
  rw [direction_unitCircle, direction_unitCircle]

/-- Some `SL₂(ℂ)`-character of the fundamental group of the punctured plane takes the value `-2`
on the elements represented by the unit circle. -/
theorem exists_character_eq_neg_two (x₀ : opens) :
    ∃ r : CharacterVariety.characterSet (FundamentalGroup opens x₀),
      ∀ g, FundamentalGroup.RepresentsLoop g unitCircle → r.1 g = -2 := by
  obtain ⟨r, hr⟩ := CharacterVariety.exists_character_eq_two_mul_sign
    (FundamentalGroup.windingSign direction x₀)
  refine ⟨r, fun g hg => ?_⟩
  rw [hr, windingSign_direction hg]
  simp

/-- The punctured plane is orientable. -/
theorem nonempty_orientation : Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) opens) :=
  ⟨(Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation).restrictOpens opens⟩

end Surface.PuncturedPlane
