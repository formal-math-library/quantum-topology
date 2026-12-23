import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.BundleValue
import Canon.Lemmas.TorusBundle.Existence
import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Lemmas.TorusBundle.HyperbolicPsi
import Canon.Lemmas.TorusBundle.SolGeometry
import Canon.Manifold3.TorusBundle.Statements

/-!
# Infinitely many pairs of torus bundles that Reshetikhin–Turaev invariants do not tell apart

The powers of one of Funar's pairs of symmetric matrices: they are conjugate modulo every number,
not conjugate, and have vanishing `Ψ`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open scoped Manifold ContDiff

universe u v

namespace Manifold3

/-- **Infinitely many Sol torus bundle pairs indistinguishable by Reshetikhin–Turaev invariants.**

Route: Funar's proof of Theorem `RTagree`. The two matrices of a pair are symmetric, so `Ψ` vanishes
on them (`TorusBundle.rademacherPsi_eq_zero_of_isConj_inv`), and conjugate modulo every number, so
their bundles have equal invariants (`Manifold3.exists_isInvariant_torusBundle_eq`, his Proposition
`modular`). The bundles are not homeomorphic, since the matrices are not conjugate in `GL(2, ℤ)` up
to inversion (`TorusBundle.exists_conj_of_homeomorph_torusBundle`, his Proposition `classif`). The
congruence property of the lifts, due to Ng and Schauenburg, is proved for every modular category
(`TensorCat.lift_modularRep_congruence_proved`). Departures: his Proposition `invar`, a consequence
of Turaev's formula for mapping tori, is replaced by a surgery presentation of the bundles
(`Canon.TorusNecklace.exists_isNecklaceModel_isPresentedBy`), which shows that the invariant depends
on `Ψ` and on the conjugacy classes modulo all numbers
(`ReshetikhinTuraev.exists_monodromyInvariant`). The infinite family is the powers of the first
listed pair (`TorusBundle.series_pairs`), so neither the class groups of his Proposition
`reciprocal` (Gauss, Rédei and Reichardt, Sarnak) nor the density theorem of Fouvry and Klüners,
which gives him infinitely many discriminants, is needed. The Sol geometry of the bundles, which the
source takes for known, is `Manifold3.hasSolGeometry_torusBundle`. -/
theorem exists_infinite_torusBundle_pairs_isInvariant_eq_proved :
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ∃ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle A M.orientation) ∧
    (∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ, 2 < |Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ)| →
      HasSolGeometry (TorusBundle A)) ∧
    ∃ A B : ℕ → Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (∀ k : ℕ,
        2 < |Matrix.trace (A k : Matrix (Fin 2) (Fin 2) ℤ)| ∧
        2 < |Matrix.trace (B k : Matrix (Fin 2) (Fin 2) ℤ)| ∧
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (A k))
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) (B k))) ∧
        ¬ IsConj (A k) (B k) ∧
        ¬ Nonempty (TorusBundle (A k) ≃ₜ TorusBundle (B k)) ∧
        ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
          [BraidedCategory C] [RigidCategory C] [HasFiniteBiproducts C] (θ : 𝟭 C ≅ 𝟭 C),
          IsModular ℂ θ → ∀ D : ℂ, D ^ 2 = premodularDim ℂ θ →
          ∀ MA MB : BordismB.ClosedOrientedManifold 3,
            IsTorusBundle (A k) MA.orientation → IsTorusBundle (B k) MB.orientation →
            ∃ τ : ℂ, ∀ z : ℂ,
              (ReshetikhinTuraev.IsInvariant ℂ θ D MA.carrier MA.orientation z ↔ z = τ) ∧
              (ReshetikhinTuraev.IsInvariant ℂ θ D MB.carrier MB.orientation z ↔ z = τ)) ∧
      ∀ k l : ℕ, k ≠ l →
        ¬ ((Nonempty (TorusBundle (A k) ≃ₜ TorusBundle (A l)) ∧
              Nonempty (TorusBundle (B k) ≃ₜ TorusBundle (B l))) ∨
            (Nonempty (TorusBundle (A k) ≃ₜ TorusBundle (B l)) ∧
              Nonempty (TorusBundle (B k) ≃ₜ TorusBundle (A l)))) := by
  refine ⟨exists_isTorusBundle, fun A hA => hasSolGeometry_torusBundle hA, _, _, fun k => ?_,
    _root_.TorusBundle.series_pairs.2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := _root_.TorusBundle.series_pairs.1 k
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  intro C _ _ _ _ _ _ _ θ hmod D hD MA MB hMA hMB
  refine exists_isInvariant_torusBundle_eq hmod hD h1 h2 ?_ h3 hMA hMB
  obtain ⟨hA, hB⟩ := _root_.TorusBundle.rademacherPsi_series_pow k
  rw [hA, hB]

end Manifold3
