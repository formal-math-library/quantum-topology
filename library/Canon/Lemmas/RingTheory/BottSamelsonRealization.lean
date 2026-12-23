import Canon.Lemmas.RingTheory.BottSamelsonGraded
import Canon.Lemmas.RingTheory.RealizationReflection

/-!
# The simple reflections of a realization and the bimodule `R ⊗ R`

Let `P` be a realization of a Coxeter system over a field `k` in which `2` is invertible, `R` the
polynomial functions on `h`, graded with the linear forms in degree two, and `s` a simple
reflection. The action of `s` on `R` is a graded involution that sends the root `α_s`, a regular
element of degree two, to `-α_s`, and `α_s` divides every `r - s r`. Hence the parts of total
degree `d + 1` of `R ⊗ R`, the tensor product over the subring fixed by `s`, decompose it.
-/

open Module

namespace BottSamelsonBimodule

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [Field k] [Invertible (2 : k)]
  [AddCommGroup h] [Module k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

omit [Invertible (2 : k)] in
/-- The simple reflection `s` sends the linear form `γ` to `γ - γ(α_s^∨) α_s`. -/
theorem simpleReflection_ι (s : B) (γ : Dual k h) :
    simpleReflection P cs s (SymmetricAlgebra.ι k (Dual k h) γ) =
      SymmetricAlgebra.ι k (Dual k h) γ - γ (P.coroot s) • simpleRoot P s :=
  P.polynomialAction_simple_ι cs s γ

omit [Invertible (2 : k)] in
/-- The action of a simple reflection on the polynomial functions is an involution. -/
theorem simpleReflection_simpleReflection (s : B) (r : SymmetricAlgebra k (Dual k h)) :
    simpleReflection P cs s (simpleReflection P cs s r) = r :=
  P.polynomialAction_simple_simple cs s r

omit [Invertible (2 : k)] in
/-- The simple reflection `s` sends its root `α_s` to `-α_s`. -/
theorem simpleReflection_simpleRoot (s : B) :
    simpleReflection P cs s (simpleRoot P s) = -simpleRoot P s :=
  P.polynomialAction_simple_root cs s

omit [Invertible (2 : k)] in
/-- The root `α_s` divides `r - s r` for every polynomial function `r`. -/
theorem simpleRoot_dvd_sub (s : B) (r : SymmetricAlgebra k (Dual k h)) :
    simpleRoot P s ∣ r - simpleReflection P cs s r :=
  P.root_dvd_sub_polynomialAction_simple cs s r

omit [Invertible (2 : k)] in
/-- The action of a simple reflection on the polynomial functions preserves the degrees. -/
theorem simpleReflection_mem (s : B) (i : ℤ) (r : SymmetricAlgebra k (Dual k h))
    (hr : r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    simpleReflection P cs s r ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i :=
  P.polynomialAction_mem_doubledIntGrading cs (cs.simple s) i r hr

omit [Invertible (2 : k)] in
/-- The root `α_s` has degree two. -/
theorem simpleRoot_mem (s : B) :
    simpleRoot P s ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) 2 :=
  P.ι_root_mem_doubledIntGrading s

/-- The root `α_s` is not a zero divisor among the polynomial functions. -/
theorem simpleRoot_mul_eq_zero (s : B) (r : SymmetricAlgebra k (Dual k h))
    (hr : simpleRoot P s * r = 0) : r = 0 :=
  P.ι_root_mul_eq_zero (isUnit_of_invertible (2 : k)).ne_zero s r hr

/-- The root `α_s` is not zero as a polynomial function. -/
theorem simpleRoot_ne_zero (s : B) : simpleRoot P s ≠ 0 :=
  P.ι_root_ne_zero (isUnit_of_invertible (2 : k)).ne_zero s

/-- The simple reflection `s` moves its root. -/
theorem simpleReflection_simpleRoot_ne (s : B) :
    simpleReflection P cs s (simpleRoot P s) ≠ simpleRoot P s := fun h0 => by
  rw [simpleReflection_simpleRoot] at h0
  have h1 : (2 : SymmetricAlgebra k (Dual k h)) * simpleRoot P s = 0 := by
    linear_combination -h0
  let _ := invertibleTwo k h
  have h2 := congrArg (fun x => ⅟(2 : SymmetricAlgebra k (Dual k h)) * x) h1
  simp only [invOf_mul_cancel_left', mul_zero] at h2
  exact simpleRoot_ne_zero P s h2

/-- For a simple reflection of a realization the parts of total degree `d + 1` of `R ⊗ R`
decompose it. -/
theorem isInternal_piece_simpleReflection (s : B) :
    DirectSum.IsInternal
      (piece (simpleReflection P cs s) (SymmetricAlgebra.doubledIntGrading k (Dual k h))) :=
  letI := invertibleTwo k h
  isInternal_piece_of_reflection _ (simpleReflection_simpleReflection P cs s)
    (simpleReflection_simpleRoot P cs s) (simpleRoot_mul_eq_zero P s)
    (simpleRoot_dvd_sub P cs s) (simpleReflection_mem P cs s)

end BottSamelsonBimodule
