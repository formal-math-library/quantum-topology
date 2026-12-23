import Canon.MainEquivalence.ParabolicComodules
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic

/-!
# Tests for kernel classes

The abelian groups killed by `2` are closed under retracts, subobjects, quotients and coproducts, but
the cyclic group of order four is an extension of two of them. So they are no kernel class.
-/

namespace MainEquivalence.ParabolicComodulesSanity

/-- The abelian groups killed by `2` are not closed under extensions. -/
theorem not_isKernelClass_killed_by_two :
    ¬ IsKernelClass.{0} fun M : ModuleCat.{0} ℤ => ∀ x : M, 2 • x = 0 := by
  intro h
  have hd : 2 ∣ 4 := by norm_num
  have hf : Function.Surjective (ZMod.castHom hd (ZMod 2)).toAddMonoidHom.toIntLinearMap :=
    ZMod.castHom_surjective hd
  have h₁ : ∀ x : ZMod 4, (x.cast : ZMod 2) = 0 → 2 • x = 0 := by decide
  have h₂ : ¬ ∀ x : ZMod 4, 2 • x = 0 := by decide
  have h₃ : ∀ x : ZMod 2, 2 • x = 0 := by decide
  exact h₂ (h.of_shortExact₂ (LinearMap.shortExact_shortComplexKer hf)
    (fun x => Subtype.ext (h₁ x.1 x.2)) h₃)

end MainEquivalence.ParabolicComodulesSanity
