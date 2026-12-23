/-
The space of framed curves as the total space of a torus quotient: size, and degree zero of the
base.
-/
import Canon.Lemmas.SingularCohomology.RingMap
import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.StableMappingClass.Recon.Framed.Basic
import Mathlib.Logic.Small.Basic

/-!
# Size of the space of framed curves, scalars in degree zero

Two framed curves with isomorphic curves differ by scalars at the marks, so there are no more
classes of framed curves than classes of curves with families of scalars; in particular they form
a small type when the moduli space is small.  The cohomology of degree zero of a path connected
space consists of the scalars.  These are hypotheses of the theorem on polynomials in the
classes of the marks.

## Main results

* `StableMappingClass.Recon.FramedModuli.small`.
* `StableMappingClass.exists_eq_smul_one_of_pathConnectedSpace`.
-/

universe u

open StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open AlgebraicTopology

/-- The cohomology of degree zero of a path connected space consists of the scalars. -/
theorem exists_eq_smul_one_of_pathConnectedSpace {R : Type} [CommRing R] {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] (a : singularCohomologyB R X R 0) :
    ∃ c : R, a = c • GradedMonoid.GOne.one := by
  let e := singularCohomologyZeroEquivOfPathConnected (R := R) (X := X) (A := R)
  refine ⟨e a, e.injective ?_⟩
  rw [map_smul]
  have h1 : e GradedMonoid.GOne.one = 1 := by
    refine (singularCohomologyZeroEquivOfPathConnected_mk _ (Classical.arbitrary X)).trans ?_
    rfl
  rw [h1, smul_eq_mul, mul_one]

end StableMappingClass

namespace StableMappingClass.Recon

variable {g n : ℕ}

namespace FramedModuli

/-- **Two framed curves with the same curve differ by scalars at the marks.** -/
theorem exists_smul_eq_of_forget_eq {x y : FramedModuli g n} (h : forget x = forget y) :
    ∃ t : Fin n → ℂˣ, t • x = y := by
  induction x using Quotient.inductionOn with | h X => ?_
  induction y using Quotient.inductionOn with | h Y => ?_
  obtain ⟨e, he⟩ := Moduli.mk_eq_mk_iff.1 h
  have hne : ∀ j, curveDeriv e.toEquiv (X.curve.mark j) (X.vector j) ≠ 0 := fun j =>
    curveDeriv_biholomorph_ne_zero e _ (X.vector_ne j)
  let t : Fin n → ℂˣ := fun j =>
    Units.mk0 (Y.vector j / curveDeriv e.toEquiv (X.curve.mark j) (X.vector j))
      (div_ne_zero (Y.vector_ne j) (hne j))
  refine ⟨t, (smul_mk t X).trans (mk_eq_mk_iff.2 ⟨e, he, fun j => ?_⟩)⟩
  show curveDeriv e.toEquiv (X.curve.mark j) ((t j : ℂ) • X.vector j) = Y.vector j
  rw [map_smul, smul_eq_mul, Units.val_mk0, div_mul_cancel₀ _ (hne j)]

/-- **The classes of framed curves form a small type** when those of the curves do. -/
theorem small [Small.{0} (StableNodalCurve.Moduli g n)] : Small.{0} (FramedModuli g n) := by
  let F := {z : StableNodalCurve.Moduli g n // z ∈ Set.range (forget (g := g) (n := n))}
  let sec : F → FramedModuli g n := fun z => z.2.choose
  refine small_of_surjective (f := fun a : F × (Fin n → ℂˣ) => a.2 • sec a.1) fun y => ?_
  obtain ⟨t, ht⟩ := exists_smul_eq_of_forget_eq
    (Exists.choose_spec (Set.mem_range_self (f := forget) y) :
      forget (Set.mem_range_self (f := forget) y).choose = forget y)
  exact ⟨(⟨forget y, Set.mem_range_self y⟩, t), ht⟩

end FramedModuli

end StableMappingClass.Recon
