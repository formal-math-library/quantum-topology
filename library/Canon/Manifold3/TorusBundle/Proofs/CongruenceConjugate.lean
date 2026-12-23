import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.BundleValue
import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundleInvariant
import Canon.Lemmas.TorusBundle.Existence
import Canon.Lemmas.TorusBundle.HyperbolicPsi
import Canon.Manifold3.TorusBundle.Statements

/-!
# Congruence-conjugate monodromies give equal Reshetikhin–Turaev invariants

The invariant of a torus bundle is a power of the anomaly, the exponent Rademacher's `Ψ`, times
the trace of the monodromy in a linear lift of the modular representation, and every lift has a
congruence kernel.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe u v

namespace Manifold3

/-- **Congruence-conjugate Anosov monodromies give equal Reshetikhin–Turaev invariants.**

Route: Funar's two propositions: the invariant of a bundle is the trace of its
monodromy in a linear lift times a power of the anomaly by `Ψ` (`Canon.exists_monodromyValue`),
and the trace sees the reductions alone when the lift has a congruence kernel
(`ModularGroup.trace_eq_of_isConj_map`), as the modular group is mapped onto its reductions
(`ModularGroup.map_intCast_surjective`).  Departures: the congruence kernel is proved for every
modular category (`TensorCat.lift_modularRep_congruence_proved`), where the source has it as a
hypothesis or a conjecture; and the value of a bundle is computed by surgery on a necklace of
rings round an unknot (`Canon.TorusNecklace.exists_isNecklaceModel_isPresentedBy`) and not quoted
from the gluing property of the theory. -/
theorem isInvariant_torusBundle_eq_of_rademacherPsi_eq_proved :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle A M.orientation) ∧
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      A 1 0 ≠ 0 ∧ A 0 0 + A 1 1 ≠ 0 ∧
      (∃ m : ℤ, Matrix.SpecialLinearGroup.rademacherPsi A = m) ∧
      ∀ P : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        Matrix.SpecialLinearGroup.rademacherPsi (P * A * P⁻¹) =
          Matrix.SpecialLinearGroup.rademacherPsi A) ∧
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RigidCategory C] [HasFiniteBiproducts C] (θ : 𝟭 C ≅ 𝟭 C),
      IsModular ℂ θ → ∀ D : ℂ, D ^ 2 = premodularDim ℂ θ →
      (∀ M : BordismB.ClosedOrientedManifold 3,
        ∃! z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation z) ∧
      (∀ M M' : BordismB.ClosedOrientedManifold 3,
        (∃ h : M.carrier ≃ₜ M'.carrier, M.orientation.HomeomorphPreserves M'.orientation h) →
        ∀ z : ℂ, ReshetikhinTuraev.IsInvariant ℂ θ D M.carrier M.orientation z ↔
          ReshetikhinTuraev.IsInvariant ℂ θ D M'.carrier M'.orientation z) ∧
      ∀ A B : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
        2 < |Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ)| →
        Matrix.SpecialLinearGroup.rademacherPsi A = Matrix.SpecialLinearGroup.rademacherPsi B →
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A)
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) B)) →
        ∀ MA MB : BordismB.ClosedOrientedManifold 3,
          IsTorusBundle A MA.orientation → IsTorusBundle B MB.orientation →
          ∃ τ : ℂ,
            ReshetikhinTuraev.IsInvariant ℂ θ D MA.carrier MA.orientation τ ∧
            ReshetikhinTuraev.IsInvariant ℂ θ D MB.carrier MB.orientation τ := by
  refine ⟨exists_isTorusBundle, fun A hA => _root_.TorusBundle.rademacherPsi_spec hA, ?_⟩
  intro C _ _ _ _ _ _ _ θ hmod D hD
  refine ⟨fun M => ReshetikhinTuraev.existsUnique_isInvariant hmod hD M, fun M M' ⟨h, hh⟩ z =>
    ReshetikhinTuraev.isInvariant_iff_of_homeomorphPreserves hmod hD hh z, ?_⟩
  intro A B hA hB hΨ hAB MA MB hMA hMB
  obtain ⟨x, hx⟩ := exists_isInvariant_torusBundle_eq hmod hD hA hB hΨ hAB hMA hMB
  exact ⟨x, (hx x).1.2 rfl, (hx x).2.2 rfl⟩

end Manifold3
