/-
The real special linear group is Zariski dense in the complex one, and complex conjugation of
regular functions on it.
-/
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.TangleGeneral.Shear.Factor
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The real points of the special linear group

A regular function on `GL n ℂ` that vanishes on the matrices of determinant one with real entries
vanishes on all matrices of determinant one: along a transvection it is a polynomial in the
parameter, the Zariski closure of a group is a group, and transvections generate.

## Main results

* `RefinedNotions.eq_zero_of_forall_real`: the density.
* `RefinedNotions.exists_regular_conj`: the complex conjugate of a regular function agrees on the real
  matrices with a regular function.
-/

open LinearAlgebraicGroup Matrix

noncomputable section

namespace RefinedNotions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A regular function is a polynomial in the parameter of a transvection. -/
theorem exists_polynomial_transvection {i j : n} (hij : i ≠ j) {f : GL n ℂ → ℂ}
    (hf : f ∈ regularFunctions n ℂ) :
    ∃ p : Polynomial ℂ, ∀ (c : ℂ) (u : GL n ℂ), (u : Matrix n n ℂ) = transvection i j c →
      f u = p.eval c := by
  refine Algebra.adjoin_induction (p := fun f _ => ∃ p : Polynomial ℂ, ∀ (c : ℂ) (u : GL n ℂ),
    (u : Matrix n n ℂ) = transvection i j c → f u = p.eval c) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨⟨a, b⟩, rfl⟩ | rfl)
    · refine ⟨.C ((1 : Matrix n n ℂ) a b) + .X * .C (single i j (1 : ℂ) a b), fun c u hu => ?_⟩
      simp only [hu, transvection, Matrix.add_apply, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, single_apply]
      split_ifs <;> simp
    · exact ⟨1, fun c u hu => by simp [hu, det_transvection_of_ne i j hij]⟩
  · exact fun c => ⟨.C c, fun _ _ _ => by simp⟩
  · rintro f g - - ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, fun c u hu => by simp [hp c u hu, hq c u hu]⟩
  · rintro f g - - ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p * q, fun c u hu => by simp [hp c u hu, hq c u hu]⟩

/-- The matrices of determinant one lie in the Zariski closure of those with real entries. -/
theorem toGL_mem_zariskiClosure (g : SpecialLinearGroup n ℂ) :
    SpecialLinearGroup.toGL g ∈ zariskiClosure
      (SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (n := n) (algebraMap ℝ ℂ))).range := by
  set H : Subgroup (GL n ℂ) :=
    (SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (n := n) (algebraMap ℝ ℂ))).range
  suffices h : ∃ u ∈ zariskiClosure H, (u : Matrix n n ℂ) = g by
    obtain ⟨u, hu, hug⟩ := h
    rwa [show SpecialLinearGroup.toGL g = u from Units.ext hug.symm]
  refine Submonoid.closure_induction (motive := fun M _ => ∃ u ∈ zariskiClosure H,
    (u : Matrix n n ℂ) = M) ?_ ⟨1, one_mem _, rfl⟩ ?_
    (TangleGeneral.mem_transvections_of_det_eq_one g.det_coe)
  · rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
    have hdet : ∀ {R : Type} [Field R] (c : R), (transvection i j c).det = 1 :=
      fun c => det_transvection_of_ne i j hij c
    refine ⟨SpecialLinearGroup.toGL ⟨transvection i j c, hdet c⟩, ?_, rfl⟩
    obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) _).1
      (isClosed_zariskiClosure H)
    rw [← SetLike.mem_coe, hS]
    intro f hf
    obtain ⟨p, hp⟩ := exists_polynomial_transvection hij f.2
    rw [hp c _ rfl]
    suffices hp0 : p = 0 by rw [hp0, Polynomial.eval_zero]
    refine Polynomial.eq_zero_of_infinite_isRoot p
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
    rintro _ ⟨r, rfl⟩
    have hr : SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ)
        ⟨transvection i j r, hdet r⟩) ∈ (zariskiClosure H : Set (GL n ℂ)) :=
      le_zariskiClosure H ⟨_, rfl⟩
    rw [hS] at hr
    have hv : ((SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ)
        ⟨transvection i j r, hdet r⟩) : GL n ℂ) : Matrix n n ℂ) = transvection i j (r : ℂ) := by
      ext a b
      change (((1 + single i j r : Matrix n n ℝ) a b : ℝ) : ℂ) = _
      simp only [transvection, Matrix.add_apply, single_apply, one_apply, Complex.ofReal_add,
        apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
    exact (hp _ _ hv).symm.trans (hr f hf)
  · rintro _ _ - - ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, mul_mem hu hv, rfl⟩

/-- **Density.**  A regular function that vanishes on the real matrices of determinant one vanishes
on the complex ones. -/
theorem eq_zero_of_forall_real {f : GL n ℂ → ℂ} (hf : f ∈ regularFunctions n ℂ)
    (h : ∀ g : SpecialLinearGroup n ℝ,
      f (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ) g)) = 0)
    (g : SpecialLinearGroup n ℂ) : f (SpecialLinearGroup.toGL g) = 0 :=
  zariskiClosure_subset (isClosed_zariskiTopology_setOf_eq_zero ℂ hf)
    (by rintro _ ⟨g, rfl⟩; exact h g) (toGL_mem_zariskiClosure g)

/-- The complex conjugate of a regular function agrees on the real matrices with a regular
function. -/
theorem exists_regular_conj {f : GL n ℂ → ℂ} (hf : f ∈ regularFunctions n ℂ) :
    ∃ f' ∈ regularFunctions n ℂ, ∀ u : GL n ℂ, (∀ i j, ((u : Matrix n n ℂ) i j).im = 0) →
      f' u = starRingEnd ℂ (f u) := by
  refine Algebra.adjoin_induction (p := fun f _ => ∃ f' ∈ regularFunctions n ℂ, ∀ u : GL n ℂ,
    (∀ i j, ((u : Matrix n n ℂ) i j).im = 0) → f' u = starRingEnd ℂ (f u)) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨⟨a, b⟩, rfl⟩ | rfl)
    · exact ⟨_, entry_mem_regularFunctions ℂ a b, fun u hu => (Complex.conj_eq_iff_im.2 (hu a b)).symm⟩
    · refine ⟨_, det_inv_mem_regularFunctions ℂ, fun u hu => ?_⟩
      have h : (u : Matrix n n ℂ).map (starRingEnd ℂ) = u :=
        Matrix.ext fun i j => Complex.conj_eq_iff_im.2 (hu i j)
      rw [map_inv₀, RingHom.map_det, RingHom.mapMatrix_apply, h]
  · exact fun c => ⟨_, const_mem_regularFunctions ℂ (starRingEnd ℂ c), fun _ _ => rfl⟩
  · rintro f g - - ⟨f', hf, hf'⟩ ⟨g', hg, hg'⟩
    exact ⟨f' + g', add_mem hf hg, fun u hu => by simp [hf' u hu, hg' u hu]⟩
  · rintro f g - - ⟨f', hf, hf'⟩ ⟨g', hg, hg'⟩
    exact ⟨f' * g', mul_mem hf hg, fun u hu => by simp [hf' u hu, hg' u hu]⟩

end RefinedNotions
