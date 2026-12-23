/-
The Chebyshev-Frobenius homomorphism of a surface and its uniqueness.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Existence
import Canon.Lemmas.Skein.ChebyshevFrobenius.KnotCurve
import Canon.Skein.ChebyshevFrobeniusHom

/-!
# The Chebyshev-Frobenius homomorphism of a surface

At a root of unity `ξ` the homomorphism of algebras threading `T_m` along every framed link is
the Chebyshev-Frobenius homomorphism, and it is the only one.

## Main results

* `Skein.KCF.isChebyshevFrobeniusHom_iff_eq`: being the Chebyshev-Frobenius homomorphism means
  being equal to the homomorphism threading `T_m` along every framed link.
* `Skein.KCF.existsUnique_isChebyshevFrobeniusHom`: there is exactly one.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **The Chebyshev-Frobenius homomorphism of a surface.**  At a root of unity `ξ`, a homomorphism
of skein algebras is the Chebyshev-Frobenius homomorphism exactly when it is equal to a given
homomorphism that threads `T_m` along every framed link. -/
theorem isChebyshevFrobeniusHom_iff_eq (hE : Module.finrank ℝ E = 2)
    {o : Manifold.Orientation I F} {ξ : ℂˣ} (hξ : IsOfFinOrder ξ)
    {Ch g : SkeinAlgebra o ℂ (IsChebyshevFrobeniusHom.parameter ξ) →ₐ[ℂ] SkeinAlgebra o ℂ ξ}
    (hCh : IsChebyshevFrobenius (IsChebyshevFrobeniusHom.order ξ) Ch.toLinearMap) :
    IsChebyshevFrobeniusHom o ξ g ↔ g = Ch := by
  refine ⟨fun hg => algHom_eq_of_isChebyshevFrobenius_of_carrier hE hCh fun K hK => hg.2 K hK,
    ?_⟩
  rintro rfl
  exact ⟨hξ, fun K _ => hCh.map_curveClass_carrier K⟩

/-- **There is exactly one Chebyshev-Frobenius homomorphism** of an oriented surface at a root of
unity. -/
theorem existsUnique_isChebyshevFrobeniusHom (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {ξ : ℂˣ} (hξ : IsOfFinOrder ξ) :
    ∃! Ch, IsChebyshevFrobeniusHom o ξ Ch := by
  obtain ⟨Ch, hCh⟩ := exists_algHom_isChebyshevFrobenius hE o ξ hξ.pow.orderOf_pos
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (ξ ^ 4)))
  exact ⟨Ch, (isChebyshevFrobeniusHom_iff_eq hE hξ hCh).2 rfl,
    fun _ h => (isChebyshevFrobeniusHom_iff_eq hE hξ hCh).1 h⟩

end Skein.KCF
