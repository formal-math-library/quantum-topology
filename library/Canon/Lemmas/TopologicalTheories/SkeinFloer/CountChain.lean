/-
The space of representations as as many rigid orbits as there are characters.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CharacterPoints
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.OrbitCohomology

/-!
# As many orbits as characters

Neithalath's hypothesis on a group is that it has finitely many characters, that its reducible
representations are diagonalisable and that every first-order deformation of a representation is a
first-order conjugation. The space of representations is then cut into as many open conjugacy
orbits as there are characters, and each of them has, over a ring in which `2` is invertible, the
cohomology of that ring in a single positive degree `3` or `2`, or is a point. A perfect group
with a finite reduced character scheme satisfies the hypothesis.

## Main results

* `FarTopology.SkeinFloer.finrank_range_commutatorMap_mem`: the three degrees.
* `FarTopology.SkeinFloer.exists_orbit_decomposition`: the decomposition.
* `FarTopology.SkeinFloer.regular_of_isPerfect`: perfect groups.
-/

open Matrix CharacterVariety TrivSqZeroExt Topology AlgebraicTopology
open scoped MatrixGroups

universe w

noncomputable section

namespace FarTopology.SkeinFloer

variable {G : Type} [Group G]

/-- The degree of an orbit is `0`, `2` or `3` when the reducible representations are
diagonalisable. -/
theorem finrank_range_commutatorMap_mem
    (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
      ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)
    (ρ : G →* SL(2, ℂ)) :
    Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) ∈ ({0, 2, 3} : Set ℕ) := by
  rcases irreducible_or_regular_value_or_central hd ρ with h | ⟨g₀, h₀, hc⟩ | ⟨hz, -⟩
  · simp [finrank_range_commutator_irreducible h]
  · simp [finrank_range_commutator_abelian h₀ hc]
  · simp [finrank_range_commutator_central (ρ := ρ) fun g => by
      rcases hz g with h | h <;> simp [h]]

/-- **The space of representations as orbits.** With finitely many characters, diagonalisable
reducible representations and no first-order deformations but conjugations, it is the disjoint
union of as many open orbits as there are characters, each rigid and with the cohomology `R` in
its degree `0`, `2` or `3`. -/
theorem exists_orbit_decomposition
    (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
      ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0)
    (hrig : ∀ (ρ : G →* SL(2, ℂ)) (σ : G →* SL(2, DualNumber ℂ)),
      (∀ g, (σ g).1.map fst = (ρ g).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A)
    [Finite (CharRing ℂ G →ₐ[ℂ] ℂ)] (R : Type w) [CommRing R] (h2 : IsUnit (2 : R)) :
    letI := repTopology G
    ∃ (ι : Type) (_ : Finite ι) (ρ : ι → G →* SL(2, ℂ)),
      Nat.card ι = (characterSet G).ncard ∧
      (∀ i, IsOpenEmbedding (Subtype.val : conjOrbit (ρ i) → G →* SL(2, ℂ))) ∧
      (Pairwise fun i j => Disjoint (conjOrbit (ρ i)) (conjOrbit (ρ j))) ∧
      (∀ τ, ∃ i, τ ∈ conjOrbit (ρ i)) ∧
      ∀ i, (∀ σ : G →* SL(2, DualNumber ℂ), (∀ g, (σ g).1.map fst = (ρ i g).1) →
          ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
            A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ i g).1 - (ρ i g).1 * A) ∧
        ∃ k ∈ ({0, 2, 3} : Set ℕ), k = Module.finrank ℂ (LinearMap.range (commutatorMap (ρ i))) ∧
          Nonempty (singularCohomologyB R (conjOrbit (ρ i)) R k ≃ₗ[R] R) ∧
          ∀ n, n ≠ 0 → n ≠ k → Subsingleton (singularCohomologyB R (conjOrbit (ρ i)) R n) := by
  let _ := repTopology G
  choose ρ hρ using exists_charPoint_eq (G := G)
  have hmem : ∀ χ τ, τ ∈ conjOrbit (ρ χ) ↔ charPoint τ = χ := fun χ τ => by
    rw [conjOrbit_eq_fibre hd]
    exact iff_of_eq (congrArg (charPoint τ = ·) (hρ χ))
  refine ⟨CharRing ℂ G →ₐ[ℂ] ℂ, inferInstance, ρ, natCard_charRing_points,
    fun χ => (isClopen_conjOrbit_of_diagonalisable hd (ρ χ)).isOpen.isOpenEmbedding_subtypeVal,
    fun a b hab => Set.disjoint_left.2 fun τ ha hb =>
      hab (((hmem a τ).1 ha).symm.trans ((hmem b τ).1 hb)),
    fun τ => ⟨charPoint τ, (hmem _ τ).2 rfl⟩, fun χ => ⟨hrig (ρ χ), ?_⟩⟩
  exact ⟨_, finrank_range_commutatorMap_mem hd (ρ χ), rfl,
    singularCohomology_conjOrbit_of_diagonalisable hd R h2 (ρ χ)⟩

/-- A perfect group with a finite reduced character scheme has diagonalisable reducible
representations and no first-order deformations but conjugations. -/
theorem regular_of_isPerfect {H : Type*} [Group H] [Group.IsPerfect H] [Group.FG H]
    [IsReduced (CharRing ℂ H)] [Finite (CharRing ℂ H →ₐ[ℂ] ℂ)] :
    (∀ τ : H →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (τ g).1 *ᵥ v = k • v) →
      ∃ P : SL(2, ℂ), ∀ g, (P * τ g * P⁻¹).1 0 1 = 0 ∧ (P * τ g * P⁻¹).1 1 0 = 0) ∧
    ∀ (ρ : H →* SL(2, ℂ)) (σ : H →* SL(2, DualNumber ℂ)),
      (∀ g, (σ g).1.map fst = (ρ g).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  refine ⟨fun τ hτ => ⟨1, fun g => by simp [eq_one_of_exists_eigenvector hτ]⟩, fun ρ σ hσ => ?_⟩
  by_cases hρ : ρ = 1
  · subst hρ
    exact ⟨0, Matrix.trace_zero _ _, fun g => by
      simp [deformation_one_eq_zero (fun k => by simpa using hσ k) g]⟩
  · exact (existsUnique_deformation_eq_commutator (not_exists_eigenvector_of_ne_one hρ) hσ).exists

end FarTopology.SkeinFloer

end
