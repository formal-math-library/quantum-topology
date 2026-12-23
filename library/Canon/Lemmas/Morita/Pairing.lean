/-
The two pairings of a Morita context, as elements of the two algebras.
-/
import Canon.Lemmas.Morita.Context
import Canon.Lemmas.Morita.Ext

/-!
# The pairings of a Morita context as elements

For a Morita context `f = (M, N, ε, η)` between algebras `A` and `B`, `f.pairA n m` is the
element `ε (n ⊗ m)` of `A` and `f.pairB m n` is the element `η⁻¹ (m ⊗ n)` of `B`. Both pairings
are maps of bimodules.
-/

universe u

open CategoryTheory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The value `ε (n ⊗ m)` of the counit of a Morita context, as an element of `A`. -/
abbrev pairA (f : Context A B) (n : f.N.carrier) (m : f.M.carrier) : A.carrier :=
  f.counit.hom (tmul f.N.str f.M.str n m)

/-- The value `η⁻¹ (m ⊗ n)` of the inverse of the unit of a Morita context, as an element of
`B`. -/
abbrev pairB (f : Context A B) (m : f.M.carrier) (n : f.N.carrier) : B.carrier :=
  f.unit.inv (tmul f.M.str f.N.str m n)

theorem pairA_rsmul (f : Context A B) (a : A.carrier) (n : f.N.carrier) (m : f.M.carrier) :
    f.pairA n (f.M.str.rsmul (op a) m) = f.pairA n m * a :=
  (Alg2.map_tmul_rsmul f.counit.hom (op a) n m).trans (Alg2.id_rsmul_apply _ _)

theorem pairA_lsmul (f : Context A B) (a : A.carrier) (n : f.N.carrier) (m : f.M.carrier) :
    f.pairA (f.N.str.lsmul a n) m = a * f.pairA n m :=
  (Alg2.map_lsmul_tmul f.counit.hom a n m).trans (Alg2.id_lsmul_apply _ _)

theorem pairB_lsmul (f : Context A B) (b : B.carrier) (m : f.M.carrier) (n : f.N.carrier) :
    f.pairB (f.M.str.lsmul b m) n = b * f.pairB m n :=
  (Alg2.map_lsmul_tmul f.unit.inv b m n).trans (Alg2.id_lsmul_apply _ _)

theorem pairB_rsmul (f : Context A B) (b : B.carrier) (m : f.M.carrier) (n : f.N.carrier) :
    f.pairB m (f.N.str.rsmul (op b) n) = f.pairB m n * b :=
  (Alg2.map_tmul_rsmul f.unit.inv (op b) m n).trans (Alg2.id_rsmul_apply _ _)

/-- The first triangle condition: `m · (n, m') = [m, n] · m'`. -/
theorem rsmul_pairA (f : Context A B) (m : f.M.carrier) (n : f.N.carrier) (m' : f.M.carrier) :
    f.M.str.rsmul (op (f.pairA n m')) m = f.M.str.lsmul (f.pairB m n) m' :=
  f.rsmul_counit m n m'

/-- The second triangle condition: `(n, m) · n' = n · [m, n']`. -/
theorem lsmul_pairA (f : Context A B) (n : f.N.carrier) (m : f.M.carrier) (n' : f.N.carrier) :
    f.N.str.lsmul (f.pairA n m) n' = f.N.str.rsmul (op (f.pairB m n')) n :=
  f.lsmul_counit n m n'

/-- Some value of the pairing `ε` of a Morita context is non-zero, unless `A` is the zero
algebra. -/
theorem exists_pairA_ne_zero [Nontrivial A.carrier] (f : Context A B) :
    ∃ (n : f.N.carrier) (m : f.M.carrier), f.pairA n m ≠ 0 := by
  by_contra h
  have h₁ : ∀ z : (f.N ≫ f.M).carrier, (f.counit.hom z : A.carrier) = 0 := fun z => by
    induction z using Tensor.induction_on with
    | zero => exact map_zero _
    | tmul n m => exact not_not.1 fun hnm => h ⟨n, m, hnm⟩
    | add z w hz hw => rw [map_add, hz, hw, add_zero]
  have h₂ : (1 : A.carrier) = 0 :=
    (Alg2.inv_hom_apply f.counit (1 : A.carrier)).symm.trans (h₁ (f.counit.inv (1 : A.carrier)))
  exact one_ne_zero h₂

end Context

end Morita
