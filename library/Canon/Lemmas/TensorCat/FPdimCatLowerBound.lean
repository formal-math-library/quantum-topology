/-
The Frobenius–Perron dimension of a fusion category is at least one.
-/
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.TensorCat.FPdim

/-!
# A lower bound for the Frobenius–Perron dimension of a fusion category

The Frobenius–Perron dimension of a fusion category over an algebraically closed field is at
least the number of isomorphism classes of simple objects, hence at least `1`
(`TensorCat.one_le_FPdimCat_of_isFusion`): the unit object is simple. This is the base of the
inductions on the Frobenius–Perron dimension.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- The Frobenius–Perron dimension of a fusion category is at least `1`. -/
theorem one_le_FPdimCat_of_isFusion (A : Type u) [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] [IsFusion k A] : 1 ≤ FPdimCat k A := by
  have h : (Nat.card (SimpleClass A) : ℝ) ≤ FPdimCat k A :=
    GrothendieckRing.natCard_simpleClass_le_finsum_sq k
  have hfin := SimpleClass.finite_of_isFiniteAbelian k A
  have hne : Nonempty (SimpleClass A) := ⟨SimpleClass.unit k A⟩
  have h1 : 1 ≤ Nat.card (SimpleClass A) := Nat.card_pos
  exact le_trans (by exact_mod_cast h1) h

end TensorCat
