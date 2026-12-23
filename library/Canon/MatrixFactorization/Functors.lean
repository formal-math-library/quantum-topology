import Canon.MatrixFactorization.Operations
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Functoriality of the operations on graded matrix factorizations

The change of the potential along an equality, the shift `⟨1⟩` and the grading shifts `{k}` as
additive functors, and the zero object of the category of graded factorizations of a potential.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- The change of the potential along an equality `w = w'` as a functor: the identity on the
underlying modules and maps. -/
noncomputable def ofEqFunctor {w' : MvPolynomial ι ℚ} (h : w = w') :
    GradedFactorization ι n w ⥤ GradedFactorization ι n w' where
  obj M := M.ofEq h
  map f := ⟨f.1, f.2.1, f.2.2⟩

instance {w' : MvPolynomial ι ℚ} (h : w = w') : (ofEqFunctor (n := n) h).Additive where

/-- A map that preserves parity for given parities preserves it for the opposite parities. -/
theorem IsGradedMap.parity_add_one {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ} (hf : IsGradedMap b pb db c pc dc f ε k) :
    IsGradedMap b (fun g => pb g + 1) db c (fun h => pc h + 1) dc f ε k := by
  intro g h
  refine ⟨fun hne => (hf g h).1 fun e => hne ?_, (hf g h).2⟩
  show pc h + 1 = pb g + 1 + ε
  rw [e]
  ring

/-- A map of degree `k` for given degrees has degree `k` for the degrees raised by `j`. -/
theorem IsGradedMap.deg_add {M N : Type} [AddCommGroup M] [Module (MvPolynomial ι ℚ) M]
    [AddCommGroup N] [Module (MvPolynomial ι ℚ) N] {G H : Type}
    {b : Module.Basis G (MvPolynomial ι ℚ) M} {pb : G → ZMod 2} {db : G → ℤ}
    {c : Module.Basis H (MvPolynomial ι ℚ) N} {pc : H → ZMod 2} {dc : H → ℤ}
    {f : M →ₗ[MvPolynomial ι ℚ] N} {ε : ZMod 2} {k : ℤ} (hf : IsGradedMap b pb db c pc dc f ε k)
    (j : ℤ) : IsGradedMap b pb (fun g => db g + j) c pc (fun h => dc h + j) f ε k := by
  intro g h
  refine ⟨(hf g h).1, ?_⟩
  have e : db g + j + k - (dc h + j) = db g + k - dc h := by ring
  rw [e]
  exact (hf g h).2

/-- The shift `⟨1⟩` as a functor: a homomorphism goes to the same map of the underlying
modules. -/
noncomputable def shiftFunctor (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) :
    GradedFactorization ι n w ⥤ GradedFactorization ι n w where
  obj M := M.shift
  map {M N} f := ⟨f.1, f.2.1.parity_add_one, by
    show f.1 ∘ₗ (-M.d) = (-N.d) ∘ₗ f.1
    rw [LinearMap.comp_neg, LinearMap.neg_comp, f.2.2]⟩

instance : (shiftFunctor ι n w).Additive where

/-- The grading shift `{k}` as a functor: a homomorphism goes to the same map of the underlying
modules. -/
noncomputable def gradingShiftFunctor (ι : Type) (n : ℕ) (w : MvPolynomial ι ℚ) (k : ℤ) :
    GradedFactorization ι n w ⥤ GradedFactorization ι n w where
  obj M := M.gradingShift k
  map f := ⟨f.1, f.2.1.deg_add k, f.2.2⟩

instance (k : ℤ) : (gradingShiftFunctor ι n w k).Additive where

/-- The direct sum of the empty family is a zero object. -/
theorem GradedFactorization.isZero_directSum_empty :
    Limits.IsZero (GradedFactorization.directSum (ι := ι) (n := n) (w := w)
      (fun e : Empty => e.elim)) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  refine Subtype.ext (LinearMap.ext fun x => ?_)
  exact DFinsupp.ext fun j => j.elim

instance : Limits.HasZeroObject (GradedFactorization ι n w) :=
  ⟨⟨_, GradedFactorization.isZero_directSum_empty⟩⟩

end MatrixFactorization
