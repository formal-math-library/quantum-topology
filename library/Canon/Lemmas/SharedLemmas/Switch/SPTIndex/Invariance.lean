/-
The index of a symmetric split state is invariant under symmetric equivalence, with automorphisms
of regions.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.RestrictedRepresentation
import Canon.Lemmas.SharedLemmas.Switch.SPTIndex.ChainFlow
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers

/-!
# The index of a symmetric split state is invariant

The time-one flow of a symmetric path is, on the half chain, a symmetric automorphism of the half
chain in the sense of `IsAutOn`, followed by conjugation with a symmetric unitary. Composing the
irreducible representation of the first state with this automorphism gives one of the second, with
the same implementers.
-/

open groupCohomology SharedLemmas

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {G : Type} [Group G] [Finite G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

set_option linter.unusedSectionVars false in
/-- **The index is invariant under symmetric equivalence.**

Route: the flow exists and is unique by `existsUnique_isTimeOneFlow`, and the index by
`existsUnique_isSymmetryIndex`. As in Ogata's proof, the flow is factorised along the cut
(`exists_isAutOn_factorisation`: conjugation by a symmetric unitary after a symmetric automorphism
of the half chain), here through the interaction picture of the interval-grouped terms instead of
her estimate on the difference of the two flows. The GNS representation of the first state
restricts to a factor quasi-equivalent to that of its restriction
(`IsSplit.isQuasiEquivalent_restrict`); the second state composed with the inverse of the
automorphism is one of its vector functionals, so it gives the same quasi-equivalence class
(`StarAlgHom.isQuasiEquivalent_of_vectorFunctional`), and the irreducible representation composed
with the automorphism keeps its implementers. -/
theorem isSymmetryIndex_eq_of_areSymmetricallyEquivalent_switched (_hn : 2 ≤ n)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ) :
    (∃! β, hι.IsOnSiteAction U Set.univ β) ∧
    ∀ β, hι.IsOnSiteAction U Set.univ β →
    (∀ Φ, IsSymmetricChainPath hι β Φ → ∃! α, hι.IsTimeOneFlow Φ α) ∧
    (∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω → (∀ g a, ω (β g a) = ω a) →
      hι.IsSplit (Set.Ici 0) ω →
      (∃! κ, hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
        (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)),
        π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω → ρ.IsIrreducibleRep →
        ρ.IsQuasiEquivalent π →
        (∃ w, hι.Implements (Set.Ici 0) β ρ w) ∧
        (∀ w w', hι.Implements (Set.Ici 0) β ρ w → hι.Implements (Set.Ici 0) β ρ w' →
          ∀ g, ∃ z : Circle, (w' g : K →L[ℂ] K) = (z : ℂ) • (w g : K →L[ℂ] K)) ∧
        ∀ w, hι.Implements (Set.Ici 0) β ρ w →
          ∃ κ, Representation.HasProjectiveClass w κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
    ∀ ω₀ ω₁ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω₀ → CStarAlgebra.IsPureState ω₁ →
      (∀ g a, ω₀ (β g a) = ω₀ a) → (∀ g a, ω₁ (β g a) = ω₁ a) →
      hι.IsSplit (Set.Ici 0) ω₀ → hι.IsSplit (Set.Ici 0) ω₁ →
      hι.AreSymmetricallyEquivalent β ω₀ ω₁ →
      ∀ κ₀ κ₁, hι.IsSymmetryIndex (Set.Ici 0) β ω₀ κ₀ →
        hι.IsSymmetryIndex (Set.Ici 0) β ω₁ κ₁ → κ₀ = κ₁ := by
  refine ⟨hι.existsUnique_isOnSiteAction U Set.univ, fun β hβU => ?_⟩
  set Γ : Set ℤ := Set.Ici 0
  have hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ := fun g =>
    hβU.image_regionAlgebra g Γ
  have hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a := fun g h a _ =>
    hβU.apply_apply g h a
  refine ⟨fun Φ hΦ => existsUnique_isTimeOneFlow hι hΦ,
    fun ω hω hinv hs => ⟨existsUnique_isSymmetryIndex hβ hgrp hω hinv hs,
      fun H _ _ _ π Ω K _ _ _ ρ hπ hρ he => ⟨exists_implements hβ hinv hπ hρ he,
        fun _ _ hw hw' => Implements.exists_circle_smul hβ hρ hw hw', fun w hw => by
          have := hρ.1
          obtain ⟨κ, hκ⟩ := Representation.HasProjectiveClass.exists_class w fun g h =>
            Implements.exists_circle_smul_mul hβ hgrp hρ hw g h
          exact ⟨κ, hκ, H, inferInstance, inferInstance, inferInstance, π, Ω, K, inferInstance,
            inferInstance, inferInstance, ρ, w, hπ, hρ, he, hw, hκ⟩⟩⟩,
    fun ω₀ ω₁ hω₀ hω₁ _ hinv₁ hs₀ hs₁ heq κ₀ κ₁ hκ₀ hκ₁ => ?_⟩
  obtain ⟨Φ, α, hΦ, hα, hω₁α⟩ := heq
  obtain ⟨W, -, -, η, hη, hηβ, hαW⟩ := exists_isAutOn_factorisation hι hΦ hα
  let αR := restrictAut hη
  obtain ⟨H₀, _, _, _, π₀, Ω₀, K, iK, iK', iK'', ρ, u, hπ₀, hρ, hρπ₀, hu, hc⟩ := hκ₀
  obtain ⟨H₁, iH, iH', iH'', π₁, Ω₁, _, _, _, _, _, _, hπ₁, _⟩ := id hκ₁
  obtain ⟨L, _, _, _, π, Ω, hπ⟩ := IsSplit.exists_isGNSTriple_of_isState hω₀.1
  suffices hq : (ρ.comp (αR : _ →⋆ₐ[ℂ] hι.regionAlgebra Γ)).IsQuasiEquivalent π₁ by
    have hu' : hι.Implements Γ β (ρ.comp (αR : _ →⋆ₐ[ℂ] hι.regionAlgebra Γ)) u :=
      fun g a b hab => hu g (αR a) (αR b) ((congrArg η hab).trans (hηβ g a))
    have hi := hρ.comp_starAlgEquiv αR
    exact (existsUnique_isSymmetryIndex hβ hgrp hω₁ hinv₁ hs₁).unique
      ⟨H₁, iH, iH', iH'', π₁, Ω₁, K, iK, iK', iK'', _, u, hπ₁, hi, hq, hu', hc⟩ hκ₁
  -- the second state composed with the inverse of `αR` is a vector functional of the first
  have hvec : ∀ c : hι.regionAlgebra Γ,
      hι.restrictRegion Γ ω₁ (αR.symm c) = inner ℂ (π W Ω) (π (c : A) (π W Ω)) := fun c => by
    show ω₁ ((αR.symm c : hι.regionAlgebra Γ) : A) = _
    rw [hω₁α, hαW _ (αR.symm c).2, show η (αR.symm c) = c from η.apply_symm_apply c,
      ← hπ.inner_apply, map_mul, map_mul, map_star,
      mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hπ₁' : (π.comp (hι.regionAlgebra Γ).subtype).IsQuasiEquivalent
      (π₁.comp (αR.symm : _ →⋆ₐ[ℂ] hι.regionAlgebra Γ)) :=
    StarAlgHom.isQuasiEquivalent_of_vectorFunctional
      (VonNeumannAlgebra.isFactor_iff_isFactorB.mp (IsSplit.isTypeI_restrict hs₀ hω₀ hπ).1)
      (hπ₁.comp_starAlgEquiv αR.symm) (hπ₁.ne_zero (by exact hω₁.1.apply_one)) (π W Ω) hvec
  have hqe :=
    ((IsSplit.isQuasiEquivalent_restrict hs₀ hω₀ hπ hπ₀).symm.trans hπ₁').comp_starAlgEquiv αR
  have h1 : (π₁.comp (αR.symm : _ →⋆ₐ[ℂ] hι.regionAlgebra Γ)).comp
      (αR : _ →⋆ₐ[ℂ] hι.regionAlgebra Γ) = π₁ := StarAlgHom.ext fun a => by simp
  exact (hρπ₀.comp_starAlgEquiv αR).trans (h1 ▸ hqe)

end Quantum.Lattice.IsQuasiLocalAlgebra
