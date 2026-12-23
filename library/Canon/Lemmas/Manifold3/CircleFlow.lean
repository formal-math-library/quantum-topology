/-
Maps to the circle that a flow turns at unit speed are fibre bundles; rotations of the sphere.
-/
import Canon.Topology.FiberBundle.Classical
import Canon.Lemmas.Knot.SphereTubeMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fibre bundles over the circle from flows

If a continuous flow multiplies a map `p` to the circle by `exp (i s)` in time `s`, then over an
arc the flow by minus the argument carries every fibre to the fibre of `1`, so `p` is a fibre
bundle.  Rotations of the two coordinate planes of `ℝ⁴` give such flows on the three-sphere.
-/

open scoped Real
open Set

noncomputable section

namespace Manifold3

/-- A continuous map to the circle that a continuous flow turns at unit speed is a fibre bundle
with fibre the preimage of `1`. -/
theorem isFiberBundle_of_flow {X : Type*} [TopologicalSpace X] (p : X → Circle)
    (hp : Continuous p) (T : ℝ → X → X) (hT : Continuous fun q : ℝ × X => T q.1 q.2)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T s (T t x) = T (s + t) x)
    (hp' : ∀ s x, p (T s x) = Circle.exp s * p x) :
    Bundle.IsFiberBundle (p ⁻¹' {1}) p := by
  intro z
  let ℓ : Circle → ℝ := fun w => Complex.arg ((z⁻¹ * w : Circle) : ℂ) + Complex.arg (z : ℂ)
  have hℓ : ∀ w, Circle.exp (ℓ w) = w := fun w => by
    rw [Circle.exp_add, Circle.exp_arg, Circle.exp_arg, mul_comm z⁻¹, inv_mul_cancel_right]
  let U : Set Circle := {w | ((z⁻¹ * w : Circle) : ℂ) ∈ Complex.slitPlane}
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_const.mul continuous_id))
  have hℓc : ContinuousOn ℓ U := fun w hw => by
    have h1 : ContinuousAt (fun w : Circle => ((z⁻¹ * w : Circle) : ℂ)) w :=
      (continuous_subtype_val.comp (continuous_const.mul continuous_id)).continuousAt
    have h2 : ContinuousAt (fun w : Circle => Complex.arg ((z⁻¹ * w : Circle) : ℂ)) w :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w : Circle => ((z⁻¹ * w : Circle) : ℂ))
        (Complex.continuousAt_arg hw) h1
    exact (h2.add continuousAt_const).continuousWithinAt
  refine ⟨
    { toFun := fun x => (p x, ⟨T (-ℓ (p x)) x, by
        rw [Set.mem_preimage, hp', Circle.exp_neg, hℓ, inv_mul_cancel, Set.mem_singleton_iff]⟩)
      invFun := fun q => T (ℓ q.1) q.2
      source := p ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun x hx => ⟨hx, trivial⟩
      map_target' := fun q hq => by
        rw [Set.mem_preimage, hp', q.2.2, mul_one, hℓ]
        exact hq.1
      left_inv' := fun x _ => by
        show T (ℓ (p x)) (T (-ℓ (p x)) x) = x
        rw [hadd, add_neg_cancel, h0]
      right_inv' := fun q _ => by
        have h : p (T (ℓ q.1) q.2) = q.1 := by rw [hp', q.2.2, mul_one, hℓ]
        refine Prod.ext h (Subtype.ext ?_)
        show T (-ℓ (p (T (ℓ q.1) q.2))) (T (ℓ q.1) q.2) = q.2
        rw [h, hadd, neg_add_cancel, h0]
      open_source := hU.preimage hp
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        refine hp.continuousOn.prodMk ?_
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        exact hT.comp_continuousOn (((hℓc.comp hp.continuousOn fun x hx => hx).neg).prodMk
          continuousOn_id)
      continuousOn_invFun := hT.comp_continuousOn
        ((hℓc.comp continuousOn_fst fun q hq => hq.1).prodMk
          (continuous_subtype_val.comp continuous_snd).continuousOn)
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun x _ => rfl }, ?_⟩
  show ((z⁻¹ * z : Circle) : ℂ) ∈ Complex.slitPlane
  simp

/-- The rotation of the first coordinate plane of `ℝ⁴` by `a` and of the second by `b`. -/
def rotatePlanes (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos a * y 0 - Real.sin a * y 1, Real.sin a * y 0 + Real.cos a * y 1,
    Real.cos b * y 2 - Real.sin b * y 3, Real.sin b * y 2 + Real.cos b * y 3]

/-- The rotations preserve the norm. -/
theorem norm_rotatePlanes (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖rotatePlanes a b y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp [rotatePlanes, Fin.sum_univ_four, sq_abs]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq a +
    (y 2 ^ 2 + y 3 ^ 2) * Real.sin_sq_add_cos_sq b

/-- The rotation by `0` is the identity. -/
theorem rotatePlanes_zero (y : EuclideanSpace ℝ (Fin 4)) : rotatePlanes 0 0 y = y := by
  ext i
  fin_cases i <;> simp [rotatePlanes]

/-- The rotations add. -/
theorem rotatePlanes_add (a b c d : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    rotatePlanes a b (rotatePlanes c d y) = rotatePlanes (a + c) (b + d) y := by
  ext i
  fin_cases i <;> simp [rotatePlanes, Real.sin_add, Real.cos_add] <;> ring

/-- The rotations are continuous in the angles and the point. -/
theorem continuous_rotatePlanes :
    Continuous fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 4) => rotatePlanes q.1.1 q.1.2 q.2 := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The rotation turns the two complex coordinates by the angles. -/
theorem coords_rotatePlanes (a b : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    Knot.SphereTube.zCoord (rotatePlanes a b y) =
        (Circle.exp a : ℂ) * Knot.SphereTube.zCoord y ∧
      Knot.SphereTube.wCoord (rotatePlanes a b y) =
        (Circle.exp b : ℂ) * Knot.SphereTube.wCoord y := by
  constructor <;> apply Complex.ext <;>
    simp [rotatePlanes, Knot.SphereTube.zCoord, Knot.SphereTube.wCoord,
      Circle.coe_exp, Complex.exp_re, Complex.exp_im] <;> ring

end Manifold3
