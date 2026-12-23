import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Displacement of paths in the punctured plane

The exponential is a covering map from the plane onto the plane without the origin. A path of
the punctured plane lifts through it, and the difference between the end and the start of a
lift depends neither on the lift nor on the path within its homotopy class with fixed end
points. This number is the displacement of the class: for a loop it is `2πi` times the winding
number about the origin.

## Main definitions and results

* `PuncturedPlanePath.disp γ`: the displacement of a homotopy class `γ` of paths.
* `PuncturedPlanePath.disp_trans`, `disp_symm`, `disp_refl`: it is additive under concatenation.
* `PuncturedPlanePath.eq_of_disp_eq`: two classes with the same end points and the same
  displacement are equal.
* `PuncturedPlanePath.arc u v`: the class of the image of the segment from `u` to `v`, of
  displacement `v - u`; `PuncturedPlanePath.turn u`: the class of the loop at `exp u` that runs
  once around the origin, of displacement `2πi`.
-/

open Complex

namespace PuncturedPlanePath

/-- The exponential, as a continuous map from the plane onto the punctured plane. -/
noncomputable def expMap : C(ℂ, {z : ℂ // z ≠ 0}) :=
  ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩, Complex.isCoveringMap_exp.continuous⟩

/-- The exponential is a covering map from the plane onto the punctured plane. -/
theorem isCoveringMap_expMap : IsCoveringMap expMap := Complex.isCoveringMap_exp

/-- The value of `expMap` at `z`, as a complex number, is `exp z`. -/
theorem coe_expMap (z : ℂ) : (expMap z : ℂ) = Complex.exp z := rfl

/-- For a homotopy class of paths of the punctured plane, the end point of its lift through the
exponential minus the starting point of the lift does not depend on the starting point chosen in the
fibre. -/
theorem sub_eq_sub_monodromy {x y : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient x y)
    (e e' : expMap ⁻¹' {x}) :
    (isCoveringMap_expMap.monodromy γ e' : ℂ) - e' = (isCoveringMap_expMap.monodromy γ e : ℂ) - e := by
  have hp := Complex.isAddQuotientCoveringMap_exp
  obtain ⟨g, rfl⟩ := hp.toMultiplicative.exists_toPermFiber_eq e e'
  have h := congrArg Subtype.val (hp.monodromy_toPermFiber (γ := γ) (e := e) (g := g))
  have h1 : ∀ (w : {z : ℂ // z ≠ 0}) (f : expMap ⁻¹' {w}),
      ((hp.toMultiplicative.toPermFiber w g f : expMap ⁻¹' {w}) : ℂ) =
        ((Multiplicative.toAdd g : AddSubgroup.zmultiples (2 * Real.pi * I)) : ℂ) + f := fun _ _ => rfl
  have key : ∀ A B M E c : ℂ, A = c + M → B = c + E → A - B = M - E := by
    intro A B M E c hA hB
    rw [hA, hB]
    ring
  exact key _ _ _ _ _ (h.trans (h1 y _)) (h1 x e)

/-- The displacement of a homotopy class of paths of the punctured plane: the end point minus the
starting point of a lift of the path through the exponential. It does not depend on the lift. -/
noncomputable def disp {x y : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient x y) : ℂ :=
  (isCoveringMap_expMap.monodromy γ ⟨Complex.log x, Subtype.ext (Complex.exp_log x.2)⟩ : ℂ) -
    Complex.log x

/-- The displacement of a class of paths is the end point minus the starting point of its lift that
starts at any point `e` of the fibre over its source. -/
theorem disp_eq {x y : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient x y)
    (e : expMap ⁻¹' {x}) : disp γ = (isCoveringMap_expMap.monodromy γ e : ℂ) - e :=
  sub_eq_sub_monodromy γ e _

/-- The displacement of the class of a constant path is zero. -/
theorem disp_refl (x : {z : ℂ // z ≠ 0}) : disp (Path.Homotopic.Quotient.refl x) = 0 := by
  rw [disp, isCoveringMap_expMap.monodromy_refl]
  simp

/-- The displacement of a concatenation is the sum of the displacements. -/
theorem disp_trans {x y z : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient x y)
    (γ' : Path.Homotopic.Quotient y z) : disp (γ.trans γ') = disp γ + disp γ' := by
  rw [disp, isCoveringMap_expMap.monodromy_trans_apply, disp_eq γ' (isCoveringMap_expMap.monodromy γ _), disp]
  ring

/-- The displacement of the reverse of a class of paths is the negative of its displacement. -/
theorem disp_symm {x y : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient x y) :
    disp γ.symm = -disp γ := by
  have h := disp_trans γ γ.symm
  rw [Path.Homotopic.Quotient.trans_symm, disp_refl] at h
  linear_combination -h

/-- Rewriting the end points of a class of paths along equalities does not change its displacement.
-/
theorem disp_cast {x y x' y' : {z : ℂ // z ≠ 0}} (γ : Path.Homotopic.Quotient x y) (hx : x' = x)
    (hy : y' = y) : disp (γ.cast hx hy) = disp γ := by
  subst hx hy
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- The displacement of the image under the exponential of a class of paths from `u` to `v` in
the plane is `v - u`. -/
theorem disp_map {u v : ℂ} (Γ : Path.Homotopic.Quotient u v) : disp (Γ.map expMap) = v - u := by
  rw [disp_eq _ ⟨u, rfl⟩]
  have h := isCoveringMap_expMap.monodromy_map Γ
  exact congrArg (fun w : expMap ⁻¹' {expMap v} => (w : ℂ) - u) h

/-- Two homotopy classes of paths of the punctured plane with the same end points and the same
displacement are equal. -/
theorem eq_of_disp_eq {x y : {z : ℂ // z ≠ 0}} {γ γ' : Path.Homotopic.Quotient x y}
    (h : disp γ = disp γ') : γ = γ' := by
  have hp := Complex.isAddQuotientCoveringMap_exp
  have h0 : disp (γ.trans γ'.symm) = 0 := by rw [disp_trans, disp_symm, h]; ring
  let e : expMap ⁻¹' {x} := ⟨Complex.log x, Subtype.ext (Complex.exp_log x.2)⟩
  have h1 : isCoveringMap_expMap.monodromy (γ.trans γ'.symm) e = e := by
    refine Subtype.ext ?_
    have h2 := disp_eq (γ.trans γ'.symm) e
    rw [h0] at h2
    exact (sub_eq_zero.mp h2.symm)
  have h3 : isCoveringMap_expMap.monodromyPerm x (FundamentalGroup.fromPath (γ.trans γ'.symm)) =
      isCoveringMap_expMap.monodromyPerm x 1 := by
    rw [map_one]
    exact DFunLike.ext' ((hp.monodromy_eq_id_iff e).mpr h1)
  have h4 : γ.trans γ'.symm = Path.Homotopic.Quotient.refl x := hp.monodromyPerm_injective h3
  calc γ = γ.trans (γ'.symm.trans γ') := by
        rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    _ = (γ.trans γ'.symm).trans γ' := (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    _ = γ' := by rw [h4, Path.Homotopic.Quotient.refl_trans]

/-- The class of the image under the exponential of the segment from `u` to `v`: a path of the
punctured plane from `exp u` to `exp v`. -/
noncomputable def arc (u v : ℂ) : Path.Homotopic.Quotient (expMap u) (expMap v) :=
  (Path.Homotopic.Quotient.mk (Path.segment u v)).map expMap

/-- The displacement of the arc from `exp u` to `exp v` is `v - u`. -/
theorem disp_arc (u v : ℂ) : disp (arc u v) = v - u :=
  disp_map _

/-- The exponential map takes the same value at `u + 2πi` as at `u`. -/
theorem expMap_add_two_pi_I (u : ℂ) : expMap (u + 2 * Real.pi * I) = expMap u :=
  Subtype.ext (by rw [coe_expMap, coe_expMap, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])

/-- The class of the loop at `exp u` that runs once around the origin, counterclockwise: the image
under the exponential of the segment from `u` to `u + 2πi`. -/
noncomputable def turn (u : ℂ) : Path.Homotopic.Quotient (expMap u) (expMap u) :=
  (arc u (u + 2 * Real.pi * I)).cast rfl (expMap_add_two_pi_I u).symm

/-- The displacement of the loop at `exp u` that runs once around the origin is `2πi`. -/
theorem disp_turn (u : ℂ) : disp (turn u) = 2 * Real.pi * I := by
  rw [turn, disp_cast, disp_arc]
  ring

/-- The displacement of the loop at `exp u` that runs once around the origin is not zero. -/
theorem disp_turn_ne_zero (u : ℂ) : disp (turn u) ≠ 0 := by
  rw [disp_turn]
  exact Complex.two_pi_I_ne_zero

end PuncturedPlanePath
