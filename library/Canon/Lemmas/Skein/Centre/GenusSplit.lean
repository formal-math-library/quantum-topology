/-
The Chebyshev–Frobenius homomorphism of a closed surface at a root of unity is injective and
its image contains the centre: all genera.
-/
import Canon.Lemmas.Skein.Centre.ClosedModel
import Canon.Lemmas.Skein.Domain.Genus0Center
import Canon.Lemmas.Skein.TorusFrobeniusCenter

/-!
# The Chebyshev–Frobenius homomorphism of a closed surface: all genera

Let `ζ` be a complex root of unity whose order is not divisible by `4`, `N` the order of `ζ ^ 4`
and `ε = ζ ^ (N ^ 2)`.  For every closed oriented surface `F`, every Chebyshev–Frobenius
homomorphism `K_ε(F) → K_ζ(F)` of level `N` is injective and its image contains the centre of
`K_ζ(F)`.

* For the sphere both skein algebras are the ground field
  (`Skein.SkeinAlgebra.injective_and_range_eq_center_of_isOfType_sphere`).
* For the torus it is the description of the centre of the symmetric part of the quantum torus
  (`Skein.SkeinAlgebra.injective_and_range_eq_center_of_isOfType_torus`).
* For each genus `g ≥ 2` it holds for one closed surface, triangulated along a pants pattern
  (`Skein.SkeinAlgebra.exists_closedModel_injective_and_center_le_range`).  Two closed oriented
  surfaces of the same genus are diffeomorphic by an orientation-preserving diffeomorphism, which
  induces isomorphisms of the skein algebras at `ε` and at `ζ` commuting with the
  Chebyshev–Frobenius homomorphisms and preserving the centres.

## Main results

* `Skein.SkeinAlgebra.injective_and_center_le_range_of_isOfType`: the statement for every closed
  oriented surface, charted over any model.
-/

open scoped Manifold ContDiff

namespace Skein

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **The Chebyshev–Frobenius homomorphism of a closed surface is injective and its image
contains the centre.**  Let `F` be a closed oriented surface, charted over any model, `ζ` a
complex root of unity whose order is not divisible by `4`, `N` the order of `ζ ^ 4` and
`ε = ζ ^ (N ^ 2)`.  Every Chebyshev–Frobenius homomorphism of level `N` from the skein algebra of
`F` at `ε` to its skein algebra at `ζ` is injective, and every central element of the skein
algebra at `ζ` lies in its image. -/
theorem injective_and_center_le_range_of_isOfType (o : Manifold.Orientation I F) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) (ζ : ℂˣ) (h4 : ¬ 4 ∣ orderOf ζ) {N : ℕ}
    (hN : N = orderOf (ζ ^ 4)) {ε : ℂˣ} (hε : ε = ζ ^ (N ^ 2))
    (Ch : SkeinModule (thickenedOrientation o) ℂ ε →ₐ[ℂ] SkeinModule (thickenedOrientation o) ℂ ζ)
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap) :
    Function.Injective Ch ∧
      Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) ≤ Ch.range := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · -- the sphere and the torus
    have h : Function.Injective Ch ∧
        Ch.range = Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) := by
      interval_cases g
      · exact injective_and_range_eq_center_of_isOfType_sphere o hF Ch
      · exact injective_and_range_eq_center_of_isOfType_torus o hF ζ h4 hN hε Ch hCh
    exact ⟨h.1, h.2.ge⟩
  · -- genus at least two: transfer from the model by a diffeomorphism
    obtain ⟨K, _, _, _, _, oK, hK, hK'⟩ :=
      exists_closedModel_injective_and_center_le_range ζ h4 hN hε g hg
    obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_punctured o oK hF hK
    have hζ : IsOfFinOrder ζ :=
      orderOf_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => h4 (h0 ▸ dvd_zero 4))
    have hN0 : 0 < N := by
      rw [hN]
      exact (hζ.pow (n := 4)).orderOf_pos
    have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N := by
      have h := IsPrimitiveRoot.orderOf (ζ ^ 4)
      rwa [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val, ← hN] at h
    subst hε
    obtain ⟨Ch', hCh'⟩ := KCF.exists_algHom_isChebyshevFrobenius
      (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) oK ζ hN0 hprim
    obtain ⟨hinj, hcen⟩ := hK' Ch' hCh'
    exact ⟨(injective_chebyshevFrobenius_iff_of_diffeomorph Φ hΦ hCh hCh').1 hinj, fun z hz =>
      (mapAlgEquiv_mem_range_chebyshevFrobenius_iff Φ hΦ hCh hCh' z).1
        (hcen ((mapAlgEquiv_mem_center_iff Φ hΦ ζ z).2 hz))⟩

end SkeinAlgebra

end Skein
