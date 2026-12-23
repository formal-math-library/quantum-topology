import Canon.Lemmas.TorusBundle.Existence
import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Lemmas.TorusBundle.SolGeometry
import Canon.Manifold3.TorusBundle.Statements

/-!
# Sol torus bundles with inequivalent monodromies are not homeomorphic

A homeomorphism of two torus bundles lifts to `ℝ² × ℝ` and conjugates the deck groups `ℤ² ⋊ ℤ`;
so, the traces not being two, the monodromies are conjugate in `GL(2, ℤ)` up to inversion.
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Sol torus bundles with inequivalent hyperbolic monodromies are not homeomorphic.**

Route: Funar's Proposition 1.2 (the groups `Γ_A`, `Γ_B` are isomorphic only for `A` conjugate to
`B^±1` in `GL(2, ℤ)`) is `TorusBundle.Deck.exists_conj_of_mulEquiv`, proved for traces other than
two as there. Departures: the elements of the group are pairs of a vector and an integer, and
`TorusBundle.Deck.deg_map_translation` takes the place of the radical of the commutator subgroup, so
Britton's lemma and Hall's identities are not needed. The generator goes to one of degree `±1` by
`TorusBundle.Deck.deg_map_generator`, as there, but `TorusBundle.Deck.matrix_mul_eq_of_hom` compares
matrices without removing its translation part first. The remark that the bundles are aspherical
Haken manifolds, hence determined by their fundamental groups, is not needed: a homeomorphism gives
isomorphic deck groups by lifting to the universal cover,
`TorusBundle.exists_conj_of_homeomorph_torusBundle`. The Sol geometry of the bundle, which the
source takes for known, is `Manifold3.hasSolGeometry_torusBundle`. -/
theorem not_nonempty_homeomorph_torusBundle_of_not_conj_proved :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      (∃ M : BordismB.ClosedOrientedManifold 3, Nonempty (TorusBundle A ≃ₜ M.carrier)) ∧
        HasSolGeometry (TorusBundle A)) ∧
    ∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)| →
      (¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        (P : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
            (B : Matrix (Fin 2) (Fin 2) ℤ)) →
      (¬ ∃ P : Matrix.GeneralLinearGroup (Fin 2) ℤ,
        (P : Matrix (Fin 2) (Fin 2) ℤ) * (A : Matrix (Fin 2) (Fin 2) ℤ) *
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
            ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) →
      ¬ Nonempty (TorusBundle A ≃ₜ TorusBundle B) := by
  refine ⟨fun A hA => ⟨?_, hasSolGeometry_torusBundle hA⟩, fun A B hA hB h₁ h₂ ⟨e⟩ => ?_⟩
  · obtain ⟨M, q, hq⟩ := exists_isTorusBundle A
    exact ⟨M, ⟨(MappingTorusB.isPresentation_mk _).homeomorph hq.isPresentation⟩⟩
  · obtain ⟨P, hP | hP⟩ := _root_.TorusBundle.exists_conj_of_homeomorph_torusBundle hA hB e
    · exact h₁ ⟨P, congrArg Units.val hP⟩
    · exact h₂ ⟨P, congrArg Units.val (hP.trans (map_inv _ B).symm)⟩

end Manifold3
