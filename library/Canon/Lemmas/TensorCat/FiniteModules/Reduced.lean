/-
Nilpotent elements of a tensor product of algebras as nilpotent endomorphisms in a Deligne
tensor product of their categories of modules.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Deligne
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Reduced endomorphism rings in categories of modules

* `isReduced_of_isReduced_end_ring`: a ring `R` is reduced as soon as the endomorphism ring
  of the module `R` is, because right multiplication by a nilpotent element is a nilpotent
  endomorphism (`mulRight_pow`).
* `isReduced_tensorProduct_of_isDeligneTensorProduct`: for finite-dimensional algebras `A`
  and `B` over a field `k` and a Deligne tensor product `T` of their categories of modules,
  the ring `A ⊗[k] B` is reduced as soon as the endomorphism ring of the object `T (A, B)`
  is. Indeed the target of `T` is equivalent to the category of modules over `A ⊗[k] B`,
  the object `T (A, B)` corresponding to the module `A ⊗[k] B`.
-/

open CategoryTheory TensorProduct

universe v w

namespace TensorCat.FiniteModules

section Ring

variable {R : Type v} [Ring R]

/-- The powers of a right multiplication are the right multiplications by the powers. -/
theorem mulRight_pow (r : R) (n : ℕ) :
    End.of (mulRight r) ^ n = End.of (mulRight (r ^ n)) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, mulRight_one]
    rfl
  | succ n ih => rw [pow_succ, End.mul_def, ih, ← mulRight_mul, ← pow_succ']

/-- A ring is reduced when the endomorphism ring of the ring, as a module over itself, is
reduced. -/
theorem isReduced_of_isReduced_end_ring (h : IsReduced (End (FGModuleCat.of R R))) :
    IsReduced R := by
  refine ⟨fun r ⟨n, hn⟩ => ?_⟩
  have h0 : End.of (mulRight r) = 0 :=
    h.eq_zero _ ⟨n, by rw [mulRight_pow, hn, mulRight_zero]⟩
  have h1 := congrArg (fun f : FGModuleCat.of R R ⟶ FGModuleCat.of R R => f.hom.hom (1 : R)) h0
  exact (one_smul R r).symm.trans h1

end Ring

section Deligne

variable (k : Type w) [Field k] (A B : Type v) [Ring A] [Ring B] [Algebra k A] [Algebra k B]
variable [Module.Finite k A] [Module.Finite k B]
variable {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- Let `T` be a Deligne tensor product of the categories of modules over two
finite-dimensional algebras `A` and `B`. If the endomorphism ring of the object `T (A, B)`
is reduced, then so is the ring `A ⊗[k] B`. -/
theorem isReduced_tensorProduct_of_isDeligneTensorProduct
    {T : FGModuleCat.{v} A ⥤ FGModuleCat.{v} B ⥤ P} (hT : IsDeligneTensorProduct k T)
    (h : IsReduced (End ((T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B)))) :
    IsReduced (A ⊗[k] B) := by
  obtain ⟨e, ⟨hadd, -, -⟩, ⟨θ⟩⟩ :=
    (isDeligneTensorProduct_tensorFunctor k A B).exists_equivalence hT
  let R : FGModuleCat.{v} (A ⊗[k] B) := FGModuleCat.of (A ⊗[k] B) (A ⊗[k] B)
  let i : e.functor.obj R ≅ (T.obj (FGModuleCat.of A A)).obj (FGModuleCat.of B B) :=
    e.functor.mapIso (tensorRingIso k A B).symm ≪≫
      (θ.app (FGModuleCat.of A A)).app (FGModuleCat.of B B)
  have h1 : IsReduced (End (e.functor.obj R)) := isReduced_of_injective i.conj i.conj.injective
  refine isReduced_of_isReduced_end_ring ⟨fun f ⟨n, hn⟩ => ?_⟩
  have hz : e.functor.mapEnd R f = 0 :=
    h1.eq_zero _ ⟨n, by
      rw [← map_pow, hn]
      exact e.functor.map_zero R R⟩
  exact e.functor.map_injective (hz.trans (e.functor.map_zero R R).symm)

end Deligne

end TensorCat.FiniteModules
