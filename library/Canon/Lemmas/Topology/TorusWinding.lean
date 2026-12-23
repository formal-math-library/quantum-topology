/-
The winding number of an embedded square of the torus around its centre.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle

/-!
# The winding number of a square in the torus

A continuous map `φ` of the unit square `I × I` into the torus `(ℝ/ℤ)²` lifts to the plane
`ℝ² = ℂ`.  If `φ` is injective, the displacement `x ↦ Φ x - Φ (1/2, 1/2)` of a lift `Φ` vanishes
only at the centre of the square, so it has a winding number along the boundary of the square,
run through counterclockwise.  This file defines this number, times `2π`, and proves the
properties that make "winding once counterclockwise" an orientation of the torus: the number
does not change along an isotopy, and it changes sign when the square is mirrored.

## Main definitions

* `TorusWinding.dAng g`: the change of angle along a path `g` in the circle.
* `TorusWinding.W V`: the winding number, times `2π`, of a vector field `V` on the square along
  its boundary.
* `TorusWinding.wind φ`: the winding number, times `2π`, of a square of the torus.
* `TorusWinding.halfSquare`: the square `(s, t) ↦ (s / 2, t / 2)` of the torus.
* `TorusWinding.posSquares`: the embedded squares of the torus that wind once counterclockwise.

## Main results

* `TorusWinding.W_const`, `TorusWinding.wind_isotopy`: invariance under homotopies of fields
  without zeros off the centre, and under isotopies of squares.
* `TorusWinding.W_swap`, `TorusWinding.wind_swap`: the mirror `(s, t) ↦ (t, s)` of the square
  changes the sign.
* `TorusWinding.W_const_mul`, `TorusWinding.W_conj`, `TorusWinding.W_shear`: a field multiplied
  by a nonzero constant or sheared keeps its winding number, and the conjugate field has the
  opposite one.
* `TorusWinding.wind_rot`, `TorusWinding.wind_shear`, `TorusWinding.wind_add`,
  `TorusWinding.wind_flip`: the quarter turn `(x, y) ↦ (-y, x)`, the shear
  `(x, y) ↦ (x + y, y)` and the translations of the torus keep the winding number of a square,
  and the flip `(x, y) ↦ (y, x)` changes its sign.
* `TorusWinding.wind_halfSquare`: the square `(s, t) ↦ (s / 2, t / 2)` winds once
  counterclockwise.
-/

noncomputable section

namespace TorusWinding

open Set Topology unitInterval

/-- The torus `(ℝ/ℤ)²`. -/
abbrev T2 : Type := UnitAddCircle × UnitAddCircle

/-- The unit interval is contractible. -/
theorem contractibleSpace_I : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num, by norm_num⟩

/-- The unit interval is locally path connected. -/
theorem locallyPathConnectedSpace_I : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

attribute [local instance] contractibleSpace_I locallyPathConnectedSpace_I

section Lift

variable {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]

/-- A real lift of a map to `ℝ/ℤ` from a simply connected space. -/
def liftR (f : C(A, UnitAddCircle)) : C(A, ℝ) :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f
    (Classical.arbitrary A) _
    (QuotientAddGroup.mk_surjective (f (Classical.arbitrary A))).choose_spec).exists.choose

/-- The real lift of a map to `ℝ/ℤ` lifts it. -/
theorem coe_liftR (f : C(A, UnitAddCircle)) (x : A) : ((liftR f x : ℝ) : UnitAddCircle) = f x :=
  congr_fun ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f
    (Classical.arbitrary A) _
    (QuotientAddGroup.mk_surjective (f (Classical.arbitrary A))).choose_spec).exists.choose_spec.2 x

/-- A real lift of a map to the circle from a simply connected space. -/
def liftC (f : C(A, Circle)) : C(A, ℝ) :=
  (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (Classical.arbitrary A)
    (Complex.arg (f (Classical.arbitrary A))) (Circle.exp_arg _)).exists.choose

/-- The real lift of a map to the circle lifts it. -/
theorem exp_liftC (f : C(A, Circle)) (x : A) : Circle.exp (liftC f x) = f x :=
  congr_fun (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (Classical.arbitrary A)
    (Complex.arg (f (Classical.arbitrary A))) (Circle.exp_arg _)).exists.choose_spec.2 x

end Lift

/-- Two real lifts of the same map to `ℝ/ℤ` on a preconnected space differ by a constant. -/
theorem liftR_sub_eq {A : Type} [TopologicalSpace A] [PreconnectedSpace A] (G G' : C(A, ℝ))
    (h : ∀ a, (G a : UnitAddCircle) = G' a) (a b : A) : G a - G' a = G b - G' b := by
  have key : (G : A → ℝ) = fun x => G' x + (G b - G' b) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq G.continuous (by fun_prop)
      (funext fun x => by
        simp only [Function.comp_apply, AddCircle.coe_add, AddCircle.coe_sub, h x, h b, sub_self,
          add_zero])
      b (by ring)
  have ha : G a = G' a + (G b - G' b) := congr_fun key a
  linarith

/-- Two real lifts of the same map to the circle on a preconnected space differ by a constant. -/
theorem liftC_sub_eq {A : Type} [TopologicalSpace A] [PreconnectedSpace A] (G G' : C(A, ℝ))
    (h : ∀ a, Circle.exp (G a) = Circle.exp (G' a)) (a b : A) : G a - G' a = G b - G' b := by
  have key : (G : A → ℝ) = fun x => G' x + (G b - G' b) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq G.continuous (by fun_prop)
      (funext fun x => by
        simp only [Function.comp_apply, Circle.exp_add, Circle.exp_sub, h x, h b, div_self',
          mul_one])
      b (by ring)
  have ha : G a = G' a + (G b - G' b) := congr_fun key a
  linarith

/-! ### Directions and changes of angle -/

/-- A nonzero complex number divided by its norm lies on the unit circle. -/
theorem div_norm_mem {z : ℂ} (h : z ≠ 0) : z / ‖z‖ ∈ Submonoid.unitSphere ℂ := by
  show z / ‖z‖ ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self (by simpa)]

/-- The direction `z / ‖z‖` of a complex number, a point of the circle (`1` if `z = 0`). -/
def nrm (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / ‖z‖, div_norm_mem h⟩

/-- The direction of a nonzero number is `z / ‖z‖`. -/
theorem coe_nrm {z : ℂ} (h : z ≠ 0) : (nrm z : ℂ) = z / ‖z‖ := by
  simp [nrm, h]

/-- The direction of a product is the product of the directions. -/
theorem nrm_mul {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0) : nrm (c * z) = nrm c * nrm z := by
  apply Subtype.ext
  rw [Circle.coe_mul, coe_nrm (mul_ne_zero hc hz), coe_nrm hc, coe_nrm hz, norm_mul,
    Complex.ofReal_mul, mul_div_mul_comm]

/-- The direction of the conjugate is the inverse of the direction. -/
theorem nrm_conj {z : ℂ} (hz : z ≠ 0) : nrm ((starRingEnd ℂ) z) = (nrm z)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj, coe_nrm ((map_ne_zero _).2 hz), coe_nrm hz, map_div₀,
    Complex.conj_ofReal, RCLike.norm_conj]

/-- The direction of a continuous map without zeros is continuous. -/
theorem continuous_nrm_comp {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => nrm (f x) := by
  have : (fun x => nrm (f x)) = fun x => (⟨f x / ‖f x‖, div_norm_mem (h x)⟩ :
      Circle) := funext fun x => dif_neg (h x)
  rw [this]
  exact Continuous.subtype_mk (hf.div (by fun_prop) fun x => by simpa using h x) _

/-- The change of angle `L 1 - L 0` along a path in the circle, where `L` is a real lift of the
path (`0` if the path is not continuous). -/
def dAng (g : I → Circle) : ℝ :=
  haveI := Classical.propDecidable (Continuous g)
  if h : Continuous g then liftC ⟨g, h⟩ 1 - liftC ⟨g, h⟩ 0 else 0

/-- The change of angle may be read off any real lift. -/
theorem dAng_eq {g : I → Circle} (hg : Continuous g) (L : C(I, ℝ))
    (hL : ∀ s, Circle.exp (L s) = g s) : dAng g = L 1 - L 0 := by
  rw [dAng, dif_pos hg]
  have := liftC_sub_eq (liftC ⟨g, hg⟩) L (fun s => (exp_liftC _ s).trans (hL s).symm) 1 0
  linarith

/-- The exponential of the change of angle is the quotient of the end points. -/
theorem exp_dAng {g : I → Circle} (hg : Continuous g) : Circle.exp (dAng g) = g 1 / g 0 := by
  rw [dAng, dif_pos hg, Circle.exp_sub, exp_liftC, exp_liftC]
  rfl

/-- The reversed path has the opposite change of angle. -/
theorem dAng_symm {g : I → Circle} (hg : Continuous g) : dAng (fun s => g (σ s)) = -dAng g := by
  change dAng (g ∘ σ) = _
  rw [dAng_eq (hg.comp continuous_symm) ((liftC ⟨g, hg⟩).comp ⟨σ, continuous_symm⟩)
    (fun s => exp_liftC _ _), dAng, dif_pos hg]
  simp

/-- A path in the circle multiplied by a constant has the same change of angle. -/
theorem dAng_const_mul {g : I → Circle} (hg : Continuous g) (c : Circle) :
    dAng (fun s => c * g s) = dAng g := by
  rw [dAng_eq (by fun_prop : Continuous fun s => c * g s)
    ⟨fun s => Complex.arg c + liftC ⟨g, hg⟩ s, by fun_prop⟩ (fun s => by
      show Circle.exp (Complex.arg c + liftC ⟨g, hg⟩ s) = c * g s
      rw [Circle.exp_add, Circle.exp_arg, exp_liftC]; rfl),
    dAng, dif_pos hg]
  simp

/-- The inverse of a path in the circle has the opposite change of angle. -/
theorem dAng_inv {g : I → Circle} (hg : Continuous g) : dAng (fun s => (g s)⁻¹) = -dAng g := by
  rw [dAng_eq (by fun_prop : Continuous fun s => (g s)⁻¹)
    ⟨fun s => -liftC ⟨g, hg⟩ s, by fun_prop⟩ (fun s => by
      show Circle.exp (-liftC ⟨g, hg⟩ s) = (g s)⁻¹
      rw [Circle.exp_neg, exp_liftC]; rfl),
    dAng, dif_pos hg]
  simp only [ContinuousMap.coe_mk]
  ring

/-- The change of angle depends continuously on a parameter. -/
theorem continuous_dAng (F : C(I × I, Circle)) : Continuous fun t => dAng fun s => F (t, s) := by
  have : (fun t => dAng fun s => F (t, s)) = fun t => liftC F (t, 1) - liftC F (t, 0) :=
    funext fun t => dAng_eq (by fun_prop) ((liftC F).comp ⟨fun s => (t, s), by fun_prop⟩)
      (fun s => exp_liftC F _)
  rw [this]
  fun_prop

/-- The exponential of the argument of a nonzero number is its direction. -/
theorem exp_arg_eq_nrm {z : ℂ} (h : z ≠ 0) : Circle.exp (Complex.arg z) = nrm z := by
  apply Subtype.ext
  change Complex.exp (Complex.arg z * Complex.I) = (nrm z : ℂ)
  rw [coe_nrm h]
  have h' : (‖z‖ : ℂ) ≠ 0 := by simpa using h
  rw [eq_div_iff h', mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Along a path in the slit plane the change of angle is the difference of the arguments. -/
theorem dAng_arg {f : I → ℂ} (hf : Continuous f) (hs : ∀ s, f s ∈ Complex.slitPlane) :
    dAng (fun s => nrm (f s)) = Complex.arg (f 1) - Complex.arg (f 0) := by
  have h0 : ∀ s, f s ≠ 0 := fun s => Complex.slitPlane_ne_zero (hs s)
  exact dAng_eq (continuous_nrm_comp hf h0) ⟨fun s => Complex.arg (f s),
    continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (hs s)).comp hf.continuousAt⟩ fun s => exp_arg_eq_nrm (h0 s)

/-- Along a path whose negative lies in the slit plane the change of angle is the difference of
the arguments of the negatives. -/
theorem dAng_arg_neg {f : I → ℂ} (hf : Continuous f) (hs : ∀ s, -f s ∈ Complex.slitPlane) :
    dAng (fun s => nrm (f s)) = Complex.arg (-f 1) - Complex.arg (-f 0) := by
  have h0 : ∀ s, f s ≠ 0 := fun s => by simpa using Complex.slitPlane_ne_zero (hs s)
  rw [dAng_eq (continuous_nrm_comp hf h0) ⟨fun s => Complex.arg (-f s) + Real.pi,
    (continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (f := fun s => -f s) (Complex.continuousAt_arg (hs s))
        hf.neg.continuousAt).add continuous_const⟩]
  · simp
  · intro s
    apply Subtype.ext
    change Complex.exp (((Complex.arg (-f s) + Real.pi : ℝ) : ℂ) * Complex.I) = (nrm (f s) : ℂ)
    rw [coe_nrm (h0 s), Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    have h' : (‖f s‖ : ℂ) ≠ 0 := by simpa using h0 s
    rw [eq_div_iff h']
    have := Complex.norm_mul_exp_arg_mul_I (-f s)
    rw [norm_neg] at this
    linear_combination -this

/-! ### The winding number of a field on the square -/

/-- The point `1/2` of the unit interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The centre `(1/2, 1/2)` of the square. -/
def ctr : I × I := (half, half)

/-- The bottom side of the square, from `(0, 0)` to `(1, 0)`. -/
def sideB : C(I, I × I) := ⟨fun s => (s, 0), by fun_prop⟩

/-- The right side of the square, from `(1, 0)` to `(1, 1)`. -/
def sideR : C(I, I × I) := ⟨fun s => (1, s), by fun_prop⟩

/-- The top side of the square, from `(1, 1)` to `(0, 1)`. -/
def sideT : C(I, I × I) := ⟨fun s => (σ s, 1), by fun_prop⟩

/-- The left side of the square, from `(0, 1)` to `(0, 0)`. -/
def sideL : C(I, I × I) := ⟨fun s => (0, σ s), by fun_prop⟩

/-- The point `1/2` of the unit interval is not `0`. -/
theorem half_ne_zero : half ≠ 0 := fun h => by
  have := congrArg Subtype.val h; norm_num [half] at this

/-- The point `1/2` of the unit interval is not `1`. -/
theorem half_ne_one : half ≠ 1 := fun h => by
  have := congrArg Subtype.val h; norm_num [half] at this

/-- The bottom side misses the centre. -/
theorem sideB_ne (s : I) : sideB s ≠ ctr := fun h => half_ne_zero (congrArg Prod.snd h).symm

/-- The right side misses the centre. -/
theorem sideR_ne (s : I) : sideR s ≠ ctr := fun h => half_ne_one (congrArg Prod.fst h).symm

/-- The top side misses the centre. -/
theorem sideT_ne (s : I) : sideT s ≠ ctr := fun h => half_ne_one (congrArg Prod.snd h).symm

/-- The left side misses the centre. -/
theorem sideL_ne (s : I) : sideL s ≠ ctr := fun h => half_ne_zero (congrArg Prod.fst h).symm

/-- The winding number, times `2π`, of the field `V` along the boundary of the square, run
through counterclockwise: the sum of the changes of angle of its direction along the four
sides. -/
def W (V : I × I → ℂ) : ℝ :=
  dAng (fun s => nrm (V (sideB s))) + dAng (fun s => nrm (V (sideR s))) +
    dAng (fun s => nrm (V (sideT s))) + dAng (fun s => nrm (V (sideL s)))

/-- The direction of a field without zeros off the centre is continuous along a path that misses
the centre. -/
theorem continuous_loop {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0)
    (γ : C(I, I × I)) (hγ : ∀ s, γ s ≠ ctr) : Continuous fun s => nrm (V (γ s)) :=
  continuous_nrm_comp (hV.comp γ.continuous) fun s => h0 _ (hγ s)

/-- The quotients of consecutive points around a cycle of four points multiply to one. -/
theorem telescope {G : Type} [CommGroup G] (a b c d : G) :
    b / a * (c / b) * (d / c) * (a / d) = 1 := by
  simp [div_eq_mul_inv, mul_left_comm, mul_assoc]

/-- The winding number, times `2π`, is an integer multiple of `2π`. -/
theorem exp_W {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0) :
    Circle.exp (W V) = 1 := by
  simp only [W, Circle.exp_add, exp_dAng (continuous_loop hV h0 _ sideB_ne),
    exp_dAng (continuous_loop hV h0 _ sideR_ne), exp_dAng (continuous_loop hV h0 _ sideT_ne),
    exp_dAng (continuous_loop hV h0 _ sideL_ne)]
  simp only [sideB, sideR, sideT, sideL, ContinuousMap.coe_mk, symm_zero, symm_one]
  exact telescope (nrm (V (0, 0))) (nrm (V (1, 0)))
    (nrm (V (1, 1))) (nrm (V (0, 1)))

/-- The winding number is constant along a homotopy of fields without zeros off the centre. -/
theorem W_const (F : C(I × (I × I), ℂ)) (hF : ∀ t x, x ≠ ctr → F (t, x) ≠ 0) :
    W (fun x => F (0, x)) = W (fun x => F (1, x)) := by
  have hc : ∀ γ : C(I, I × I), (∀ s, γ s ≠ ctr) →
      Continuous fun t => dAng fun s => nrm (F (t, γ s)) := fun γ hγ =>
    continuous_dAng ⟨fun p => nrm (F (p.1, γ p.2)),
      continuous_nrm_comp (by fun_prop) fun p => hF _ _ (hγ p.2)⟩
  have hcont : Continuous fun t => W fun x => F (t, x) :=
    (((hc _ sideB_ne).add (hc _ sideR_ne)).add (hc _ sideT_ne)).add (hc _ sideL_ne)
  have key := Circle.isCoveringMap_exp.eq_of_comp_eq hcont
    (continuous_const (y := W fun x => F (0, x)))
    (funext fun t => by
      simp only [Function.comp_apply]
      rw [exp_W (by fun_prop) (hF t), exp_W (by fun_prop) (hF 0)]) 0 rfl
  exact (congr_fun key 1).symm

/-- Two fields joined by a homotopy without zeros off the centre have the same winding
number. -/
theorem W_eq_of_homotopy {V V' : I × I → ℂ} (F : C(I × (I × I), ℂ))
    (hF : ∀ t x, x ≠ ctr → F (t, x) ≠ 0) (h0 : ∀ x, F (0, x) = V x) (h1 : ∀ x, F (1, x) = V' x) :
    W V = W V' := by
  have := W_const F hF
  rwa [show (fun x => F (0, x)) = V from funext h0, show (fun x => F (1, x)) = V' from funext h1]
    at this

/-- The mirror `(s, t) ↦ (t, s)` of the square changes the sign of the winding number. -/
theorem W_swap {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0) :
    W (fun x => V x.swap) = -W V := by
  have e1 : (fun s => nrm (V (sideB s).swap)) = fun s => nrm (V (sideL (σ s))) :=
    funext fun s => by simp [sideB, sideL]
  have e2 : (fun s => nrm (V (sideR s).swap)) = fun s => nrm (V (sideT (σ s))) :=
    funext fun s => by simp [sideR, sideT]
  have e3 : (fun s => nrm (V (sideT s).swap)) = fun s => nrm (V (sideR (σ s))) :=
    funext fun s => by simp [sideR, sideT]
  have e4 : (fun s => nrm (V (sideL s).swap)) = fun s => nrm (V (sideB (σ s))) :=
    funext fun s => by simp [sideB, sideL]
  simp only [W]
  rw [e1, e2, e3, e4, dAng_symm (continuous_loop hV h0 _ sideL_ne),
    dAng_symm (continuous_loop hV h0 _ sideT_ne), dAng_symm (continuous_loop hV h0 _ sideR_ne),
    dAng_symm (continuous_loop hV h0 _ sideB_ne)]
  ring

/-- A field multiplied by a nonzero constant has the same winding number. -/
theorem W_const_mul {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0) {c : ℂ}
    (hc : c ≠ 0) : W (fun x => c * V x) = W V := by
  have e : ∀ γ : C(I, I × I), (∀ s, γ s ≠ ctr) →
      dAng (fun s => nrm (c * V (γ s))) = dAng fun s => nrm (V (γ s)) := fun γ hγ => by
    rw [show (fun s => nrm (c * V (γ s))) = fun s => nrm c * nrm (V (γ s)) from
      funext fun s => nrm_mul hc (h0 _ (hγ s))]
    exact dAng_const_mul (continuous_loop hV h0 γ hγ) _
  simp only [W]
  rw [e _ sideB_ne, e _ sideR_ne, e _ sideT_ne, e _ sideL_ne]

/-- The conjugate field has the opposite winding number. -/
theorem W_conj {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0) :
    W (fun x => (starRingEnd ℂ) (V x)) = -W V := by
  have e : ∀ γ : C(I, I × I), (∀ s, γ s ≠ ctr) →
      dAng (fun s => nrm ((starRingEnd ℂ) (V (γ s)))) = -dAng fun s => nrm (V (γ s)) :=
    fun γ hγ => by
      rw [show (fun s => nrm ((starRingEnd ℂ) (V (γ s)))) = fun s => (nrm (V (γ s)))⁻¹ from
        funext fun s => nrm_conj (h0 _ (hγ s))]
      exact dAng_inv (continuous_loop hV h0 γ hγ)
  simp only [W]
  rw [e _ sideB_ne, e _ sideR_ne, e _ sideT_ne, e _ sideL_ne]
  ring

/-- The sheared field `(a, b) ↦ (a + b, b)` of a field has the same winding number. -/
theorem W_shear {V : I × I → ℂ} (hV : Continuous V) (h0 : ∀ x ≠ ctr, V x ≠ 0) :
    W (fun x => (⟨(V x).re + (V x).im, (V x).im⟩ : ℂ)) = W V := by
  symm
  refine W_eq_of_homotopy ⟨fun p => (⟨(V p.2).re + (p.1 : ℝ) * (V p.2).im, (V p.2).im⟩ : ℂ),
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun
      p : I × (I × I) => ((V p.2).re + (p.1 : ℝ) * (V p.2).im, (V p.2).im))⟩
    (fun t x hx h => ?_) (fun x => ?_) (fun x => ?_)
  · have him : (V x).im = 0 := congrArg Complex.im h
    have hre : (V x).re + (t : ℝ) * (V x).im = 0 := congrArg Complex.re h
    rw [him, mul_zero, add_zero] at hre
    exact h0 x hx (Complex.ext hre him)
  · exact Complex.ext (show (V x).re + ((0 : I) : ℝ) * (V x).im = (V x).re by simp) rfl
  · exact Complex.ext (show (V x).re + ((1 : I) : ℝ) * (V x).im = (V x).re + (V x).im by simp) rfl

/-- The field `x ↦ (x - (1/2, 1/2)) / 2` of the square `(s, t) ↦ (s / 2, t / 2)`. -/
def stdVec (x : I × I) : ℂ := ⟨(x.1 : ℝ) / 2 - 1 / 4, (x.2 : ℝ) / 2 - 1 / 4⟩

/-- The field `x ↦ (x - (1/2, 1/2)) / 2` winds once counterclockwise. -/
theorem W_stdVec : W stdVec = 2 * Real.pi := by
  have hc : Continuous stdVec :=
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun
      x : I × I => ((x.1 : ℝ) / 2 - 1 / 4, (x.2 : ℝ) / 2 - 1 / 4))
  simp only [W]
  rw [dAng_arg (f := fun s => stdVec (sideB s)) (hc.comp sideB.continuous)
      fun s => Complex.mem_slitPlane_iff.2 (Or.inr (by norm_num [stdVec, sideB])),
    dAng_arg (f := fun s => stdVec (sideR s)) (hc.comp sideR.continuous)
      fun s => Complex.mem_slitPlane_iff.2 (Or.inl (by norm_num [stdVec, sideR])),
    dAng_arg (f := fun s => stdVec (sideT s)) (hc.comp sideT.continuous)
      fun s => Complex.mem_slitPlane_iff.2 (Or.inr (by norm_num [stdVec, sideT])),
    dAng_arg_neg (f := fun s => stdVec (sideL s)) (hc.comp sideL.continuous)
      fun s => Complex.mem_slitPlane_iff.2 (Or.inl (by norm_num [stdVec, sideL]))]
  have e1 : sideB 1 = sideR 0 := rfl
  have e2 : sideT 0 = sideR 1 := by simp [sideT, sideR]
  have e3 : sideL 0 = sideT 1 := by simp [sideT, sideL]
  have e4 : sideL 1 = sideB 0 := by simp [sideB, sideL]
  simp only [e1, e2, e3, e4]
  have h1 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := stdVec (sideT 1))
    (by norm_num [stdVec, sideT])
  have h2 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := -stdVec (sideB 0))
    (by norm_num [stdVec, sideB])
  rw [neg_neg] at h2
  linarith

/-! ### The winding number of a square of the torus -/

/-- The displacement field `x ↦ Φ x - Φ (1/2, 1/2)` of a map `Φ = (P, Q)` of the square to the
plane `ℝ² = ℂ`. -/
def vecOf (P Q : I × I → ℝ) (x : I × I) : ℂ := ⟨P x - P ctr, Q x - Q ctr⟩

/-- The displacement field of a continuous map is continuous. -/
theorem continuous_vecOf {P Q : I × I → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    Continuous (vecOf P Q) :=
  Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun
    x : I × I => (P x - P ctr, Q x - Q ctr))

/-- The real lift of the first coordinate of a square of the torus. -/
def liftP (φ : C(I × I, T2)) : C(I × I, ℝ) := liftR (ContinuousMap.fst.comp φ)

/-- The real lift of the second coordinate of a square of the torus. -/
def liftQ (φ : C(I × I, T2)) : C(I × I, ℝ) := liftR (ContinuousMap.snd.comp φ)

/-- The displacement field of a square of the torus, read in a lift to the plane. -/
def vec (φ : C(I × I, T2)) : I × I → ℂ := vecOf (liftP φ) (liftQ φ)

/-- The displacement field of a square of the torus may be read in any lift. -/
theorem vec_eq (φ : C(I × I, T2)) (P Q : C(I × I, ℝ)) (hP : ∀ x, (P x : UnitAddCircle) = (φ x).1)
    (hQ : ∀ x, (Q x : UnitAddCircle) = (φ x).2) : vec φ = vecOf P Q := by
  funext x
  have h1 := liftR_sub_eq (liftP φ) P (fun a => (coe_liftR _ a).trans (hP a).symm) x ctr
  have h2 := liftR_sub_eq (liftQ φ) Q (fun a => (coe_liftR _ a).trans (hQ a).symm) x ctr
  apply Complex.ext <;> simp only [vec, vecOf] <;> linarith

/-- The displacement field of a lift of an injective map to the torus vanishes only at the
centre. -/
theorem vecOf_ne {φ : I × I → T2} (hφ : Function.Injective φ) {P Q : I × I → ℝ}
    (hP : ∀ x, (P x : UnitAddCircle) = (φ x).1) (hQ : ∀ x, (Q x : UnitAddCircle) = (φ x).2)
    {x : I × I} (hx : x ≠ ctr) : vecOf P Q x ≠ 0 := by
  intro h
  have h1 : P x = P ctr := by
    have := congrArg Complex.re h; simp only [vecOf, Complex.zero_re] at this; linarith
  have h2 : Q x = Q ctr := by
    have := congrArg Complex.im h; simp only [vecOf, Complex.zero_im] at this; linarith
  exact hx (hφ (Prod.ext (by rw [← hP, ← hP, h1]) (by rw [← hQ, ← hQ, h2])))

/-- The displacement field of a square of the torus is continuous. -/
theorem continuous_vec (φ : C(I × I, T2)) : Continuous (vec φ) :=
  continuous_vecOf (liftP φ).continuous (liftQ φ).continuous

/-- The displacement field of an injective square of the torus vanishes only at the centre. -/
theorem vec_ne {φ : C(I × I, T2)} (hφ : Function.Injective φ) {x : I × I} (hx : x ≠ ctr) :
    vec φ x ≠ 0 :=
  vecOf_ne hφ (coe_liftR _) (coe_liftR _) hx

/-- The winding number, times `2π`, of a square of the torus around its centre, read in a lift
to the plane along the boundary of the square run through counterclockwise. -/
def wind (φ : C(I × I, T2)) : ℝ := W (vec φ)

/-- The winding number of a square of the torus is constant along an isotopy. -/
theorem wind_isotopy (H : C(I × (I × I), T2)) (hH : ∀ t, IsEmbedding (H.curry t)) :
    wind (H.curry 0) = wind (H.curry 1) := by
  let P := liftR (ContinuousMap.fst.comp H)
  let Q := liftR (ContinuousMap.snd.comp H)
  have hv : ∀ t, vec (H.curry t) = vecOf (fun x => P (t, x)) (fun x => Q (t, x)) := fun t =>
    vec_eq _ (P.comp ⟨fun x => (t, x), by fun_prop⟩) (Q.comp ⟨fun x => (t, x), by fun_prop⟩)
      (fun x => coe_liftR _ (t, x)) (fun x => coe_liftR _ (t, x))
  refine W_eq_of_homotopy ⟨fun p => vecOf (fun x => P (p.1, x)) (fun x => Q (p.1, x)) p.2,
    Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun
      p : I × (I × I) => (P p - P (p.1, ctr), Q p - Q (p.1, ctr)))⟩ (fun t x hx => ?_)
    (fun x => by rw [hv]; rfl) (fun x => by rw [hv]; rfl)
  exact vecOf_ne (φ := H.curry t) (P := fun x => P (t, x)) (Q := fun x => Q (t, x))
    (hH t).injective (fun x => coe_liftR _ (t, x)) (fun x => coe_liftR _ (t, x)) hx

/-- The mirror of a square of the torus has the opposite winding number. -/
theorem wind_swap (φ : C(I × I, T2)) (hφ : Function.Injective φ) :
    wind (φ.comp ⟨Prod.swap, continuous_swap⟩) = -wind φ := by
  have hv : vec (φ.comp ⟨Prod.swap, continuous_swap⟩) = fun x => vec φ x.swap :=
    vec_eq _ ((liftP φ).comp ⟨Prod.swap, continuous_swap⟩)
      ((liftQ φ).comp ⟨Prod.swap, continuous_swap⟩)
      (fun x => coe_liftR _ x.swap) (fun x => coe_liftR _ x.swap)
  rw [wind, hv]
  exact W_swap (continuous_vec φ) fun x hx => vec_ne hφ hx

/-- The quarter turn `(x, y) ↦ (-y, x)` of the torus keeps the winding number of a square. -/
theorem wind_rot {φ ψ : C(I × I, T2)} (hφ : Function.Injective φ)
    (h : ∀ x, ψ x = (-(φ x).2, (φ x).1)) : wind ψ = wind φ := by
  have hv : vec ψ = fun x => Complex.I * vec φ x := by
    rw [vec_eq ψ ⟨fun x => -liftQ φ x, by fun_prop⟩ (liftP φ)
      (fun x => by rw [h, ContinuousMap.coe_mk, AddCircle.coe_neg, liftQ, coe_liftR]; rfl)
      (fun x => by rw [h, liftP, coe_liftR]; rfl)]
    funext x
    apply Complex.ext
    · simp [vec, vecOf]
      ring
    · simp [vec, vecOf]
  rw [wind, hv]
  exact W_const_mul (continuous_vec φ) (fun x hx => vec_ne hφ hx) Complex.I_ne_zero

/-- The shear `(x, y) ↦ (x + y, y)` of the torus keeps the winding number of a square. -/
theorem wind_shear {φ ψ : C(I × I, T2)} (hφ : Function.Injective φ)
    (h : ∀ x, ψ x = ((φ x).1 + (φ x).2, (φ x).2)) : wind ψ = wind φ := by
  have hv : vec ψ = fun x => (⟨(vec φ x).re + (vec φ x).im, (vec φ x).im⟩ : ℂ) := by
    rw [vec_eq ψ ⟨fun x => liftP φ x + liftQ φ x, by fun_prop⟩ (liftQ φ)
      (fun x => by
        rw [h, ContinuousMap.coe_mk, AddCircle.coe_add, liftP, liftQ, coe_liftR, coe_liftR]
        rfl)
      (fun x => by rw [h, liftQ, coe_liftR]; rfl)]
    funext x
    apply Complex.ext
    · simp [vec, vecOf]
      ring
    · simp [vec, vecOf]
  rw [wind, hv]
  exact W_shear (continuous_vec φ) fun x hx => vec_ne hφ hx

/-- The flip `(x, y) ↦ (y, x)` of the torus changes the sign of the winding number of a
square. -/
theorem wind_flip {φ ψ : C(I × I, T2)} (hφ : Function.Injective φ)
    (h : ∀ x, ψ x = ((φ x).2, (φ x).1)) : wind ψ = -wind φ := by
  have hv : vec ψ = fun x => Complex.I * (starRingEnd ℂ) (vec φ x) := by
    rw [vec_eq ψ (liftQ φ) (liftP φ) (fun x => by rw [h, liftQ, coe_liftR]; rfl)
      (fun x => by rw [h, liftP, coe_liftR]; rfl)]
    funext x
    apply Complex.ext <;> simp [vec, vecOf]
  have hc : Continuous fun x => (starRingEnd ℂ) (vec φ x) :=
    Complex.continuous_conj.comp (continuous_vec φ)
  rw [wind, hv, W_const_mul hc (fun x hx => (map_ne_zero _).2 (vec_ne hφ hx)) Complex.I_ne_zero]
  exact W_conj (continuous_vec φ) fun x hx => vec_ne hφ hx

/-- A translation of the torus keeps the winding number of a square. -/
theorem wind_add {φ ψ : C(I × I, T2)} (a : T2) (h : ∀ x, ψ x = φ x + a) : wind ψ = wind φ := by
  obtain ⟨a₁, ha₁⟩ := QuotientAddGroup.mk_surjective a.1
  obtain ⟨a₂, ha₂⟩ := QuotientAddGroup.mk_surjective a.2
  have hv : vec ψ = vec φ := by
    rw [vec_eq ψ ⟨fun x => liftP φ x + a₁, by fun_prop⟩ ⟨fun x => liftQ φ x + a₂, by fun_prop⟩
      (fun x => by
        rw [h, ContinuousMap.coe_mk, AddCircle.coe_add, liftP, coe_liftR]
        exact congrArg (fun z => (φ x).1 + z) ha₁)
      (fun x => by
        rw [h, ContinuousMap.coe_mk, AddCircle.coe_add, liftQ, coe_liftR]
        exact congrArg (fun z => (φ x).2 + z) ha₂)]
    funext x
    apply Complex.ext <;> simp [vec, vecOf]
  rw [wind, hv, wind]

/-! ### The squares that wind once counterclockwise -/

/-- The square `(s, t) ↦ (s / 2, t / 2)` of the torus. -/
def halfSquare : C(I × I, T2) :=
  ⟨fun p => ((((p.1 : ℝ) / 2 : ℝ) : UnitAddCircle), (((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle)), by
    fun_prop⟩

/-- The map `s ↦ s / 2 mod ℤ` of the unit interval to the circle is injective. -/
theorem half_coe_injective {a b : I}
    (h : (((a : ℝ) / 2 : ℝ) : UnitAddCircle) = (((b : ℝ) / 2 : ℝ) : UnitAddCircle)) : a = b := by
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
    ⟨by linarith [a.2.1], by linarith [a.2.2]⟩ ⟨by linarith [b.2.1], by linarith [b.2.2]⟩).1 h
  exact Subtype.ext (by linarith)

/-- The square `(s, t) ↦ (s / 2, t / 2)` of the torus is injective. -/
theorem halfSquare_injective : Function.Injective halfSquare := fun _ _ h =>
  Prod.ext (half_coe_injective (congrArg Prod.fst h)) (half_coe_injective (congrArg Prod.snd h))

/-- An injective square in a Hausdorff space is an embedding. -/
theorem isEmbedding_of_injective {X : Type*} [TopologicalSpace X] [T2Space X] (φ : C(I × I, X))
    (h : Function.Injective φ) : IsEmbedding φ :=
  (φ.continuous.isClosedEmbedding h).isEmbedding

/-- The square `(s, t) ↦ (s / 2, t / 2)` of the torus winds once counterclockwise. -/
theorem wind_halfSquare : wind halfSquare = 2 * Real.pi := by
  rw [wind, vec_eq _ ⟨fun x => (x.1 : ℝ) / 2, by fun_prop⟩ ⟨fun x => (x.2 : ℝ) / 2, by fun_prop⟩
    (fun _ => rfl) (fun _ => rfl), ← W_stdVec]
  congr 1
  funext x
  apply Complex.ext <;> simp [vecOf, stdVec, ctr, half] <;> ring

/-- The positive squares of the torus: the embedded squares that wind once counterclockwise
around their centre. -/
def posSquares : Set C(I × I, T2) := {φ | IsEmbedding φ ∧ wind φ = 2 * Real.pi}

/-- The square `(s, t) ↦ (s / 2, t / 2)` of the torus is positive. -/
theorem halfSquare_mem : halfSquare ∈ posSquares :=
  ⟨isEmbedding_of_injective _ halfSquare_injective, wind_halfSquare⟩

/-- A square isotopic to a positive square of the torus is positive. -/
theorem posSquares_isotopy (H : C(I × (I × I), T2)) (hH : ∀ t, IsEmbedding (H.curry t))
    (h0 : H.curry 0 ∈ posSquares) : H.curry 1 ∈ posSquares :=
  ⟨hH 1, (wind_isotopy H hH).symm.trans h0.2⟩

/-- The mirror of a positive square of the torus is not positive. -/
theorem posSquares_swap {φ : C(I × I, T2)} (h : φ ∈ posSquares) :
    φ.comp ⟨Prod.swap, continuous_swap⟩ ∉ posSquares := fun h' => by
  have := wind_swap φ h.1.injective
  rw [h.2, h'.2] at this
  linarith [Real.pi_pos]

/-- The mirror of an embedded square that is not positive but winds once is positive: an embedded
square of the torus that winds once clockwise has a positive mirror. -/
theorem swap_mem_posSquares {φ : C(I × I, T2)} (hφ : IsEmbedding φ)
    (h : wind φ = -(2 * Real.pi)) : φ.comp ⟨Prod.swap, continuous_swap⟩ ∈ posSquares :=
  ⟨hφ.comp (Homeomorph.prodComm I I).isEmbedding, by rw [wind_swap φ hφ.injective, h, neg_neg]⟩

end TorusWinding
