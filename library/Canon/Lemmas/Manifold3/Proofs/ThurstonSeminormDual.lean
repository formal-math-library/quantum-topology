/-
The Thurston seminorm and surfaces dual to a class in homology.
-/
import Canon.Manifold3.ThurstonSeminorm
import Canon.Manifold3.ThurstonSeminorm.LefschetzDual.Proofs

/-!
# The Thurston seminorm by dual surfaces

## Main result

* `Manifold3.isThurstonSeminorm_iff_forall_dual`: a seminorm on `H¹(M; ℝ)` extends the Thurston norm
  exactly when its value at an integral class is the least complexity of a surface whose fundamental
  class is dual to the class.
-/

open AlgebraicTopology ComparisonTheorems.ThurstonNorm TopManifold

namespace Manifold3

/-- **The Thurston norm by dual surfaces.**  In a compact connected oriented 3-manifold a seminorm
on `H¹(M; ℝ)` extends the Thurston norm if and only if its value at every integral class `φ` is the
least complexity `χ₋(S)` of a properly embedded surface `S` whose fundamental class, for one of its
orientations, is the Poincaré–Lefschetz dual of `φ`. -/
theorem isThurstonSeminorm_iff_forall_dual {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : IsTopologicalManifold 3 M)
    (μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) {x₀ : M} (p : Seminorm ℝ (RealFirstCohomology M x₀)) :
    IsThurstonSeminorm p ↔ ∀ φ : IntegralFirstCohomology M x₀,
      ∃ S : Set M, IsHomologicalDualSurface μ φ S ∧ p (realClass φ) = negEulerCharacteristic S ∧
        ∀ S' : Set M, IsHomologicalDualSurface μ φ S' →
          negEulerCharacteristic S ≤ negEulerCharacteristic S' := by
  have key (φ : IntegralFirstCohomology M x₀) :=
    (isFibreDualSurface_iff_and_thurstonNormOfHom_eq_proved hM μ x₀ φ).2.1
  constructor <;> intro h φ <;> obtain ⟨n, hn, hn'⟩ := key φ
  · obtain ⟨m, hm, hp⟩ := h φ
    obtain rfl : m = n := by exact_mod_cast hm.symm.trans hn
    have hn'' := hn'
    rw [homologicalNorm, iInf_subtype'] at hn''
    have : Nonempty {S // IsHomologicalDualSurface μ φ S} := by
      by_contra he
      rw [not_nonempty_iff] at he
      exact ENat.natCast_ne_top m (hn''.symm.trans (iInf_of_empty _))
    obtain ⟨⟨S, hS⟩, hSm⟩ := ENat.exists_eq_iInf
      fun S : {S // IsHomologicalDualSurface μ φ S} => (negEulerCharacteristic S.1 : ℕ∞)
    have hSm : negEulerCharacteristic S = m := by exact_mod_cast hSm.trans hn''
    refine ⟨S, hS, by rw [hp, hSm], fun S' hS' => ?_⟩
    have := hn'.symm.le.trans (iInf₂_le S' hS')
    rw [hSm]
    exact_mod_cast this
  · obtain ⟨S, hS, hp, hmin⟩ := h φ
    refine ⟨negEulerCharacteristic S, ?_, hp⟩
    rw [hn, ← hn']
    exact le_antisymm (iInf₂_le S hS) (le_iInf₂ fun S' hS' => by exact_mod_cast hmin S' hS')

end Manifold3
