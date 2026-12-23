/-
The hypercohomology of the pieces of the intersection of the framed Lagrangians.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.OrbitHypercohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.IntersectionOrbits

/-!
# The hypercohomology of the pieces of the intersection

When the fundamental group of a space with a marked splitting satisfies Neithalath's hypotheses,
the intersection of the framed Lagrangians is a union of disjoint open pieces, as many as the
characters, on each of which the constant sheaf, placed in minus the dimension of the
coboundaries, has degree zero hypercohomology of rank one.

## Main results

* `FarTopology.SkeinFloer.exists_intersection_pieces_hypercohomology`
-/

open Set Topology Manifold3 CharacterVariety Matrix TrivSqZeroExt CategoryTheory
open scoped MatrixGroups

noncomputable section

namespace FarTopology.SkeinFloer

variable {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y] {U₀ U₁ : Set Y}

/-- **The pieces and their hypercohomology**, in the form the count of hypercohomology over open
pieces consumes; `k i` is the dimension of the coboundaries at every representation of piece
`i`. -/
theorem exists_intersection_pieces_hypercohomology (K : Type) [CommRing K] (h2 : IsUnit (2 : K))
    (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)
    (hd : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0)
    (hrig : ∀ (ρ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y μ.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
    [Finite (CharRing ℂ (FundamentalGroup Y μ.base.1) →ₐ[ℂ] ℂ)] :
    ∃ (ι : Type) (_ : Finite ι) (Z : ι → TopCat.{0}) (e : ∀ i, Z i ⟶ μ.framedPair.intersection)
      (k : ι → ℕ),
      Nat.card ι = (characterSet (FundamentalGroup Y μ.base.1)).ncard ∧
      (∀ i, IsOpenEmbedding (e i)) ∧
      (Pairwise fun a b => Disjoint (range (e a)) (range (e b))) ∧
      (∀ x, ∃ i, x ∈ range (e i)) ∧
      (∀ i, ∀ x ∈ range (e i), ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
        (∀ s, matrixAt x.1 s = (η (Splitting.surfaceToSpace U₀ U₁ μ.base
          (μ.surfaceGroup (PresentedGroup.of s)))).1) →
          Module.finrank ℂ (LinearMap.range (commutatorMap η)) = k i) ∧
      ∀ i, k i ∈ ({0, 2, 3} : Set ℕ) ∧
        Nonempty ((ClassicalLanglands.hypercohomology K (Z i) 0).obj
          (singlePlus (-(k i : ℤ)) (CochainSheaf.unitSheaf K (Z i))) ≃ₗ[K] K) := by
  obtain ⟨Γ, _, _, ι, _, ρ, Z, hdΓ, hcard, hcl, hdis, hcov, hdeg, he⟩ :=
    exists_intersection_orbits h μ hd hrig
  let e : ∀ i, TopCat.of (Z i) ⟶ μ.framedPair.intersection := fun i =>
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hrange : ∀ i, range (e i) = Z i := fun i => Subtype.range_coe
  refine ⟨ι, inferInstance, fun i => TopCat.of (Z i), e,
    fun i => Module.finrank ℂ (LinearMap.range (commutatorMap (ρ i))), hcard,
    fun i => (hcl i).isOpen.isOpenEmbedding_subtypeVal, ?_,
    fun x => (hcov x).imp fun i hi => (hrange i).symm ▸ hi,
    fun i x hx => hdeg i x ((hrange i) ▸ hx), fun i => ⟨finrank_range_commutatorMap_mem hdΓ (ρ i),
      nonempty_hypercohomology_orbit_equiv K hdΓ h2 (ρ i) (TopCat.of (Z i)) (he i).some⟩⟩
  intro a b hab
  rw [hrange a, hrange b]
  exact hdis hab

end FarTopology.SkeinFloer

end
