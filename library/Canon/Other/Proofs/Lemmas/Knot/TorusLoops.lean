import Canon.Other.Proofs.Lemmas.Manifold.Curve.Class
import Canon.Other.Proofs.Manifold.Slope
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The loops `a μ + b λ` on a torus

Their classes add with the coefficients, and a curve that winds `k ≠ 0` times under a map to
the circle is not null-homologous.
-/

noncomputable section

open Topology

namespace Canon

variable {Y : Type*} [TopologicalSpace Y]

/-- The straight path in the plane from `(c, d)` by the vector `(a, b)`. -/
def planePath (c d a b : ℝ) : Path (c, d) (c + a, d + b) where
  toFun t := (c + t * a, d + t * b)
  source' := by simp
  target' := by simp

/-- The covering of the torus by the plane based at `p`, the meridian being the first
coordinate. -/
def torusExp (p : Torus) : C(ℝ × ℝ, Torus) :=
  ⟨fun v => p * (Circle.exp (2 * Real.pi * v.2), Circle.exp (2 * Real.pi * v.1)), by fun_prop⟩

theorem torusExp_add_int (p : Torus) (v : ℝ × ℝ) (a b : ℤ) :
    torusExp p (a + v.1, b + v.2) = torusExp p v := by
  have key : ∀ (n : ℤ) (x : ℝ), Circle.exp (2 * Real.pi * (n + x)) =
      Circle.exp (2 * Real.pi * x) := fun n x => by
    rw [show 2 * Real.pi * (n + x) = n * (2 * Real.pi) + 2 * Real.pi * x by ring, Circle.exp_add,
      Circle.exp_int_mul_two_pi, one_mul]
  exact congrArg (p * ·) (Prod.ext (key b v.2) (key a v.1))

/-- The class of the loop of type `(a, b)` through `f p`. -/
theorem torusLoop_eq (f : C(Torus, Y)) (p : Torus) (a b : ℤ)
    (h : (f.comp ((ContinuousMap.mk (p * ·) (continuous_const_mul p)).comp (torusCurve a b))) 1 =
      f p)
    (h0 : f p = (f.comp (torusExp p)) (0, 0))
    (h1 : f p = (f.comp (torusExp p)) (0 + (a : ℝ), 0 + (b : ℝ))) :
    FundamentalGroup.mapOfEq
        (f.comp ((ContinuousMap.mk (p * ·) (continuous_const_mul p)).comp (torusCurve a b))) h
        (FundamentalGroup.fromPath ⟦circlePath⟧) =
      FundamentalGroup.fromPath
        ⟦((planePath 0 0 a b).map (f.comp (torusExp p)).continuous).cast h0 h1⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
  show f (p * ((Circle.exp (2 * Real.pi * t)) ^ b, (Circle.exp (2 * Real.pi * t)) ^ a)) =
    f (p * (Circle.exp (2 * Real.pi * (0 + (t : ℝ) * b)),
      Circle.exp (2 * Real.pi * (0 + (t : ℝ) * a))))
  simp only [← Circle.exp_zsmul, zero_add, zsmul_eq_mul]
  ring_nf

theorem torusLoop_base (p : Torus) (a b : ℤ) :
    p = torusExp p (0 + (a : ℝ), 0 + (b : ℝ)) ∧ p = torusExp p (0, 0) := by
  have h := torusExp_add_int p (0, 0) a b
  have h0 : torusExp p (0, 0) = p := by simp [torusExp, ← Prod.one_eq_mk]
  exact ⟨by rw [zero_add, zero_add]; simpa [h0] using h.symm, h0.symm⟩

/-- The classes of the loops on a torus add with their coefficients. -/
theorem torusLoop_mul (f : C(Torus, Y)) (p : Torus) (a b a' b' : ℤ)
    (h : ∀ a b, (f.comp ((ContinuousMap.mk (p * ·) (continuous_const_mul p)).comp
      (torusCurve a b))) 1 = f p) :
    FundamentalGroup.mapOfEq _ (h a b) (FundamentalGroup.fromPath ⟦circlePath⟧) *
      FundamentalGroup.mapOfEq _ (h a' b') (FundamentalGroup.fromPath ⟦circlePath⟧) =
      FundamentalGroup.mapOfEq _ (h (a + a') (b + b'))
        (FundamentalGroup.fromPath ⟦circlePath⟧) := by
  have e0 : f p = (f.comp (torusExp p)) (0, 0) := congrArg f (torusLoop_base p a b).2
  have e1 : ∀ a b : ℤ, f p = (f.comp (torusExp p)) (0 + (a : ℝ), 0 + (b : ℝ)) :=
    fun a b => congrArg f (torusLoop_base p a b).1
  rw [torusLoop_eq f p a b (h a b) e0 (e1 a b), torusLoop_eq f p a' b' (h a' b') e0 (e1 a' b'),
    torusLoop_eq f p _ _ (h _ _) e0 (e1 _ _)]
  let Q := planePath 0 0 a' b'
  let P : Path ((0 : ℝ) + a', (0 : ℝ) + b') ((0 : ℝ) + (a + a' : ℤ), (0 : ℝ) + (b + b' : ℤ)) :=
    (planePath (0 + a') (0 + b') a b).cast rfl (by push_cast; ext <;> ring)
  have hom : (Q.trans P).Homotopic (planePath 0 0 (a + a' : ℤ) (b + b' : ℤ)) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hP : ((planePath 0 0 (a : ℝ) b).map (f.comp (torusExp p)).continuous).cast e0 (e1 a b) =
      (P.map (f.comp (torusExp p)).continuous).cast (e1 a' b') (e1 (a + a') (b + b')) := by
    refine Path.ext (funext fun t => congrArg f ?_)
    show torusExp p (0 + (t : ℝ) * a, 0 + (t : ℝ) * b) =
      torusExp p (0 + (a' : ℝ) + t * a, 0 + (b' : ℝ) + t * b)
    simp only [zero_add]
    exact (torusExp_add_int p ((t : ℝ) * a, (t : ℝ) * b) a' b').symm
  rw [hP]
  have hom' : Path.Homotopic (((Q.trans P).map (f.comp (torusExp p)).continuous).cast e0 (e1 _ _))
      (((planePath 0 0 (a + a' : ℤ) (b + b' : ℤ)).map (f.comp (torusExp p)).continuous).cast e0
        (e1 _ _)) :=
    Nonempty.map (fun H => Path.Homotopy.pathCast H e0 (e1 _ _)) (hom.map (f.comp (torusExp p)))
  refine Eq.trans ?_ (congrArg FundamentalGroup.fromPath (Quotient.sound hom'))
  refine congrArg (Quotient.mk _) (Path.ext (funext fun t => ?_))
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- A curve that winds `k ≠ 0` times under a map to the circle is not null-homologous. -/
theorem not_isNullHomologousCurve_of_winds {γ : C(Circle, Y)} (π : C(Y, Circle)) {c : Circle}
    {k : ℤ} (hk : k ≠ 0) (h : ∀ z, π (γ z) = c * z ^ k) : ¬ IsNullHomologousCurve γ := fun hγ => by
  obtain ⟨l, hl⟩ := exists_lift_of_isNullHomologousCurve hγ π
  let u : ℝ → ℝ := fun t => l (Circle.exp t) - k * t
  have hu : ∀ t, Circle.exp (u t) = c := fun t => by
    rw [Circle.exp_sub, hl, h, ← zsmul_eq_mul, Circle.exp_zsmul]
    simp
  have := Circle.isCoveringMap_exp.const_of_comp (g := u) (by fun_prop)
    (fun s t => (hu s).trans (hu t).symm) 0 (2 * Real.pi)
  simp only [u, Circle.exp_zero, Circle.exp_two_pi, mul_zero, sub_zero] at this
  have h2 : (k : ℝ) * (2 * Real.pi) = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hk (by exact_mod_cast h3)
  · linarith [Real.pi_pos]

theorem isNullHomologous_mapOfEq_iff {γ : C(Circle, Y)} {y : Y} (h : γ 1 = y) :
    IsNullHomologous (FundamentalGroup.mapOfEq γ h (FundamentalGroup.fromPath ⟦circlePath⟧)) ↔
      IsNullHomologousCurve γ := by
  subst h
  rw [show FundamentalGroup.mapOfEq γ (Eq.refl (γ 1)) (FundamentalGroup.fromPath ⟦circlePath⟧) =
    curveClass γ from (FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)]
  rfl

end Canon

end
