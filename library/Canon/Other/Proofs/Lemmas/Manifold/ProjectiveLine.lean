import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The line in the projective plane

The circle maps onto a line of the projective plane by sending a square to the class of its roots
on the equator. This loop is not null-homotopic, but its composite with squaring is, so maps to
the circle which have a square root become null-homotopic in the projective plane.

## Main results

* `Canon.RealProjectivePlane.line`
* `Canon.RealProjectivePlane.not_nullhomotopic_line`
* `Canon.RealProjectivePlane.nullhomotopic_line_comp_sq`
-/

noncomputable section

open Metric Topology
open scoped unitInterval Real

namespace Canon

namespace RealProjectivePlane

/-- The equator of the sphere, parametrised by the circle. -/
def equator : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun z => ⟨!₂[(z : ℂ).re, (z : ℂ).im, 0], by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, sq, hz]⟩, by fun_prop⟩

/-- The equator shrinks to the pole. -/
theorem nullhomotopic_equator : equator.Nullhomotopic := by
  have hmem : ∀ p : I × Circle, !₂[Real.cos (π / 2 * p.1) * (p.2 : ℂ).re,
      Real.cos (π / 2 * p.1) * (p.2 : ℂ).im, Real.sin (π / 2 * p.1)] ∈
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun p => by
    have hz := Circle.normSq_coe p.2
    rw [Complex.normSq_apply] at hz
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [Fin.sum_univ_three]
    linear_combination (Real.cos (π / 2 * p.1)) ^ 2 * hz + Real.cos_sq_add_sin_sq (π / 2 * p.1)
  refine ⟨⟨!₂[0, 0, 1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩, ⟨{
    toFun := fun p => ⟨_, hmem p⟩
    continuous_toFun := (by fun_prop : Continuous fun p : I × Circle =>
      !₂[Real.cos (π / 2 * p.1) * (p.2 : ℂ).re, Real.cos (π / 2 * p.1) * (p.2 : ℂ).im,
        Real.sin (π / 2 * p.1)]).subtype_mk hmem
    map_zero_left := fun z => Subtype.ext (by simp [equator])
    map_one_left := fun z => Subtype.ext (by simp) }⟩⟩

/-- The classes of the points of the equator. -/
def equatorClass : C(Circle, RealProjectivePlane) :=
  (⟨mk, continuous_mk⟩ : C(_, RealProjectivePlane)).comp equator

/-- Squaring is a quotient map of the circle. -/
theorem isQuotientMap_circle_sq : IsQuotientMap fun z : Circle => z * z := by
  refine IsQuotientMap.of_surjective_continuous (fun z => ?_) (by fun_prop)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact ⟨Circle.exp (t / 2), by rw [← Circle.exp_add, add_halves]⟩

/-- Opposite points of the circle give one class on the equator. -/
theorem factorsThrough_equatorClass :
    Function.FactorsThrough equatorClass fun z : Circle => z * z := fun z w h => by
  have h' : ((z : ℂ)) * z = (w : ℂ) * w := congrArg Subtype.val h
  rcases mul_self_eq_mul_self_iff.1 h' with e | e
  · exact congrArg equatorClass (Subtype.ext e)
  · refine mk_eq_mk_iff.2 (Or.inr (Subtype.ext ?_))
    ext i
    fin_cases i <;> simp [equator, e]

/-- The line of the equator's classes, the class of `z` standing at its square. -/
def line : C(Circle, RealProjectivePlane) :=
  IsQuotientMap.lift (f := (⟨fun z => z * z, by fun_prop⟩ : C(Circle, Circle)))
    isQuotientMap_circle_sq equatorClass factorsThrough_equatorClass

theorem line_mul_self (z : Circle) : line (z * z) = mk (equator z) :=
  DFunLike.congr_fun (IsQuotientMap.lift_comp
    (f := (⟨fun z => z * z, by fun_prop⟩ : C(Circle, Circle))) isQuotientMap_circle_sq equatorClass
    factorsThrough_equatorClass) z

/-- The line is not null-homotopic. -/
theorem not_nullhomotopic_line : ¬ line.Nullhomotopic := by
  rintro ⟨y, h⟩
  obtain ⟨H⟩ := h.symm
  obtain ⟨x, rfl⟩ := surjective_mk y
  let G := isCoveringMap_mk.liftHomotopy H.toContinuousMap (ContinuousMap.const Circle x)
    (fun z => by simp)
  let a : Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z => G (1, z * z)
  have ha : mk ∘ a = mk ∘ equator := funext fun z => by
    have := congr_fun (isCoveringMap_mk.liftHomotopy_lifts H.toContinuousMap
      (ContinuousMap.const Circle x) (fun z => by simp)) (1, z * z)
    simpa [a, G, line_mul_self] using this
  have hn : equator (-1 : Circle) ≠ equator 1 := fun e => by
    have := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (v : EuclideanSpace ℝ (Fin 3)) 0) e
    norm_num [equator] at this
  have hsq : a (-1) = a 1 := by simp [a]
  rcases mk_eq_mk_iff.1 (congr_fun ha 1) with h1 | h1
  · have e := congr_fun (isCoveringMap_mk.eq_of_comp_eq (g₁ := a) (g₂ := equator)
      (by fun_prop) equator.continuous ha 1 h1) (-1)
    exact hn (e.symm.trans (hsq.trans h1))
  · have e := congr_fun (isCoveringMap_mk.eq_of_comp_eq (g₁ := a) (g₂ := fun z => -equator z)
      (by fun_prop) equator.continuous.neg
      (ha.trans (funext fun z => (mk_neg (equator z)).symm)) 1 h1) (-1)
    exact hn (neg_injective (e.symm.trans (hsq.trans h1)))

/-- A square root makes a map to the line null-homotopic. -/
theorem nullhomotopic_line_comp_sq {Z : Type*} [TopologicalSpace Z] (h : C(Z, Circle)) :
    (line.comp ⟨fun z => h z * h z, by fun_prop⟩).Nullhomotopic := by
  rw [show line.comp (⟨fun z => h z * h z, by fun_prop⟩ : C(Z, Circle)) = equatorClass.comp h from
    ContinuousMap.ext fun z => line_mul_self (h z)]
  exact (nullhomotopic_equator.comp_right _).comp_left h

end RealProjectivePlane

end Canon
