/-
The hypotheses of the count of orbits at every base point.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountChain
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# The hypotheses of the count of orbits

That reducible representations are diagonalisable, that first-order deformations are conjugations
and that there are finitely many characters passes along isomorphisms of groups, so in a path
connected space it holds at all base points or at none, with one number of characters.  A space
with the integral homology of a sphere of dimension at least two is path connected and has a
perfect fundamental group.

## Main results

* `FarTopology.SkeinFloer.regular_comp_mulEquiv`
* `FarTopology.SkeinFloer.isPerfect_fundamentalGroup_of_hasHomologyOfSphere`
-/

open Matrix CharacterVariety TrivSqZeroExt
open scoped MatrixGroups

universe u

noncomputable section

namespace FarTopology.SkeinFloer

/-- The hypotheses of the count of orbits pass along an isomorphism, and so does the number of
characters. -/
theorem regular_comp_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hd : ∀ τ : H →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ h, ∃ c : ℂ, (τ h).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ h, (P * τ h * P⁻¹).1 0 1 = 0 ∧ (P * τ h * P⁻¹).1 1 0 = 0)
    (hrig : ∀ (ρ : H →* SL(2, ℂ)) (σ : H →* SL(2, DualNumber ℂ)),
      (∀ h, (σ h).1.map fst = (ρ h).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ h, (σ h).1.map snd = A * (ρ h).1 - (ρ h).1 * A)
    [Finite (CharRing ℂ H →ₐ[ℂ] ℂ)] :
    (∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0) ∧
    (∀ (ρ : G →* SL(2, ℂ)) (σ : G →* SL(2, DualNumber ℂ)),
      (∀ a, (σ a).1.map fst = (ρ a).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ a, (σ a).1.map snd = A * (ρ a).1 - (ρ a).1 * A) ∧
    Finite (CharRing ℂ G →ₐ[ℂ] ℂ) ∧ (characterSet G).ncard = (characterSet H).ncard := by
  have hset : characterSet G = (fun χ => χ ∘ e) '' characterSet H := by
    refine Set.Subset.antisymm ?_ (Set.image_subset_iff.2 ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨_, ⟨σ.comp e.symm.toMonoidHom, rfl⟩, funext fun a => by simp [character]⟩
    · rintro _ ⟨σ, rfl⟩
      exact ⟨σ.comp e.toMonoidHom, rfl⟩
  have hfin : (characterSet H).Finite :=
    Set.finite_coe_iff.1 (characterPointsEquiv.finite_iff.1 inferInstance)
  refine ⟨fun τ hτ => ?_, fun ρ σ hσ => ?_,
    characterPointsEquiv.finite_iff.2 (hset ▸ (hfin.image _).to_subtype),
    by rw [hset, Set.ncard_image_of_injective _ e.surjective.injective_comp_right]⟩
  · obtain ⟨v, hv, hev⟩ := hτ
    obtain ⟨P, hP⟩ := hd (τ.comp e.symm.toMonoidHom) ⟨v, hv, fun h => hev (e.symm h)⟩
    exact ⟨P, fun a => by simpa using hP (e a)⟩
  · obtain ⟨A, hA, hA'⟩ :=
      hrig (ρ.comp e.symm.toMonoidHom) (σ.comp e.symm.toMonoidHom) fun h => hσ (e.symm h)
    exact ⟨A, hA, fun a => by simpa using hA' (e a)⟩

/-- A space with the integral homology of a sphere of dimension at least two is path connected,
with perfect fundamental groups. -/
theorem isPerfect_fundamentalGroup_of_hasHomologyOfSphere {d : ℕ} (hd : 2 ≤ d) {X : Type u}
    [TopologicalSpace X] (h : AlgebraicTopology.HasHomologyOfSphere ℤ d X) :
    PathConnectedSpace X ∧ ∀ x : X, Group.IsPerfect (FundamentalGroup X x) := by
  have hS : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d + 1)
  obtain ⟨e⟩ := AlgebraicTopology.nonempty_zerothHomotopy_equiv_of_singularHomologyZero
    (A := ModuleCat.of ℤ (ULift.{u} ℤ)) (B := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv ULift.moduleEquiv (h 0).some
  have hu := pathConnectedSpace_iff_zerothHomotopy.1 hS
  have hX : PathConnectedSpace X :=
    pathConnectedSpace_iff_zerothHomotopy.2 ⟨hu.1.map e.symm, e.subsingleton⟩
  refine ⟨hX, fun x => ⟨(Hurewicz.subsingleton_homology_one_iff_commutator
    (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x).1 ?_⟩⟩
  have : Subsingleton (AlgebraicTopology.singularHomology ℤ 1
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
    AlgebraicTopology.subsingleton_singularHomology_sphere one_ne_zero (by omega)
  exact (h 1).some.toEquiv.subsingleton

end FarTopology.SkeinFloer

end
