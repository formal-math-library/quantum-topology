/-
The projections of the sphere onto a lens space are its quotient map, up to diffeomorphism.
-/
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel

/-!
# The quotient map onto a lens space

## Main result

* `Manifold3.exists_isLensSpaceProjection_iff_diffeomorph`: a map of the sphere is the projection
  onto the lens space `L(p, q)` exactly if it is the quotient map of the action of `ℤ/p` followed by
  a diffeomorphism.
-/

open Metric
open scoped Manifold ContDiff

universe u v w

namespace Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- **The projections onto a lens space are the quotient maps.**  For `q` coprime to `p ≥ 1` the
orbit space `L(p, q) = S³/(ℤ/p)` is a smooth manifold and its quotient map a local diffeomorphism.
A map `π` of the sphere to a smooth manifold `M` satisfies `Manifold3.IsLensSpaceProjection` exactly
if some diffeomorphism of `L(p, q)` onto `M` takes the quotient map to `π`. -/
theorem exists_isLensSpaceProjection_iff_diffeomorph {p : ℕ} (hp : 0 < p) {q : ℤ}
    (hpq : IsCoprime (p : ℤ) q) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p q))
      (_ : IsManifold (𝓡 3) ∞ (LensSpace p q)),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (LensSpace.mk p q) ∧
      ∀ {E : Type u} {H : Type v} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] (π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M),
        IsLensSpaceProjection I p q π ↔
          ∃ Φ : LensSpace p q ≃ₘ^∞⟮𝓡 3, I⟯ M, ∀ x, Φ (LensSpace.mk p q x) = π x := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  have h₀ : IsLensSpaceProjection (𝓡 3) p q (LensSpace.mk p q) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  refine ⟨cs, hM, hloc, fun I _ _ _ π => ⟨h₀.exists_diffeomorph, fun ⟨Φ, hΦ⟩ => ?_⟩⟩
  rw [← funext hΦ]
  exact h₀.comp_diffeomorph Φ

end Manifold3
