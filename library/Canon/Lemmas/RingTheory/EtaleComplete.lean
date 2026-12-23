import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Étale algebras and complete rings

A point of an étale algebra `R` over `O` extends to exactly one map to a complete `O`-algebra.

## Main result

* `Algebra.FormallyEtale.existsUnique_algHom`
-/

namespace Algebra.FormallyEtale

variable {O R S : Type*} [CommRing O] [CommRing R] [CommRing S] [Algebra O R]
  [Algebra.FormallyEtale O R] [Algebra O S]

/-- **Points of étale algebras extend to complete rings** in exactly one way. -/
theorem existsUnique_algHom (m : Ideal S) [IsAdicComplete m S] (f : R →ₐ[O] S ⧸ m) :
    ∃! F : R →ₐ[O] S, (Ideal.Quotient.mkₐ O m).comp F = f := by
  obtain ⟨F, hF⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨F, hF, fun G hG => FormallyUnramified.ext_of_iInf m ?_ fun x => ?_⟩
  · simpa using (IsHausdorff.iInf_pow_smul (I := m) (M := S) inferInstance)
  · exact DFunLike.congr_fun (hG.trans hF.symm) x

end Algebra.FormallyEtale
