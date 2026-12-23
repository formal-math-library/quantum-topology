/-
Inverses of maps that are affine on each simplex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ConvexFan
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inverses of maps affine on simplices

The weights on a family of simplices form a compact set, so an inverse of a continuous injective
map on them is continuous.  If the map is affine on each simplex, an affine map undoes it on the
image of each, and the inverse has as many affine pieces as there are simplices.

## Main results

* `LowDimensionalTopology.Tower.Bundle.exists_inverse_pieces`, `hasPiecesOn_leftInverse`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V U : Type*} [Fintype V] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The weights on a set of vertices form a convex set. -/
theorem convex_weightsOn (σ : Finset V) : Convex ℝ (weightsOn σ) := by
  rintro x ⟨h0, h1, hx⟩ y ⟨g0, g1, hy⟩ s t hs ht hst
  refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
  · exact add_nonneg (mul_nonneg hs (h0 v)) (mul_nonneg ht (g0 v))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, h1, g1, hst]
  · simp [hx v hv, hy v hv]

/-- The weights on a family of sets of vertices form a compact set. -/
theorem isCompact_trianglesSpace (K : Set (Finset V)) : IsCompact (trianglesSpace K) := by
  refine K.toFinite.isCompact_biUnion fun σ _ => ?_
  have : weightsOn σ = stdSimplex ℝ V ∩ ⋂ v, ⋂ (_ : v ∉ σ), {x | x v = 0} := by
    ext x
    simp [weightsOn, stdSimplex, and_assoc]
  rw [this]
  exact (isCompact_stdSimplex ℝ V).inter_right (isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const)

omit [NormedSpace ℝ U] in
/-- A left inverse on triangles of a continuous map is continuous on the image. -/
theorem continuousOn_leftInverse {K : Set (Finset V)} {L : (V → ℝ) → U} (hL : Continuous L)
    {g : U → V → ℝ} (hg : LeftInvOn g L (trianglesSpace K)) :
    ContinuousOn g (L '' trianglesSpace K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ⟨L '' (trianglesSpace K ∩ t),
    (((isCompact_trianglesSpace K).inter_right ht).image hL).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, by rwa [mem_preimage, hg hx] at hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    exact ⟨by rw [mem_preimage, hg hx.1]; exact hx.2, x, hx.1, rfl⟩

variable [FiniteDimensional ℝ U]

/-- **A bijection affine on each simplex has an inverse with as many pieces.** -/
theorem exists_inverse_pieces
    (S : Finset (Finset V)) (f : (V → ℝ) → U) (A : Finset V → (V → ℝ) →ᵃ[ℝ] U)
    (hA : ∀ σ ∈ S, EqOn f (A σ) (weightsOn σ))
    (hinj : InjOn f (trianglesSpace (S : Set (Finset V)))) :
    ∃ g : U → V → ℝ, LeftInvOn g f (trianglesSpace (S : Set (Finset V))) ∧
      ContinuousOn f (trianglesSpace (S : Set (Finset V))) ∧
      ContinuousOn g (f '' trianglesSpace (S : Set (Finset V))) ∧
      LowDimensionalTopology.Tower.HasPiecesOn S.card f (trianglesSpace (S : Set (Finset V))) ∧
      LowDimensionalTopology.Tower.HasPiecesOn S.card g (f '' trianglesSpace (S : Set (Finset V))) := by
  classical
  have hX : trianglesSpace (S : Set (Finset V)) = ⋃ σ : S, weightsOn (σ : Finset V) := by
    rw [trianglesSpace, biUnion_eq_iUnion]; rfl
  have hsub : ∀ σ : S, weightsOn (σ : Finset V) ⊆ trianglesSpace (S : Set (Finset V)) :=
    fun σ => subset_biUnion_of_mem σ.2
  have hcompact : ∀ σ : S, IsCompact (weightsOn (σ : Finset V)) := fun σ => by
    simpa [trianglesSpace] using isCompact_trianglesSpace ({(σ : Finset V)} : Set (Finset V))
  have himg : ∀ σ : S, f '' weightsOn (σ : Finset V) = A σ '' weightsOn (σ : Finset V) :=
    fun σ => (hA σ σ.2).image_eq
  choose B hB using fun σ : S => LowDimensionalTopology.Tower.exists_affine_leftInverse
    (convex_weightsOn (σ : Finset V)) (A σ)
    ((hinj.mono (hsub σ)).congr (hA σ σ.2))
  refine ⟨Function.invFunOn f (trianglesSpace (S : Set (Finset V))), hinj.leftInvOn_invFunOn,
    ?_, ?_, ⟨fun i => A (S.equivFin.symm i), fun x hx => ?_⟩,
    ⟨fun i => B (S.equivFin.symm i), ?_⟩⟩
  · rw [hX]
    exact (locallyFinite_of_finite _).continuousOn_iUnion (fun σ => (hcompact σ).isClosed)
      fun σ => (A σ).continuous_of_finiteDimensional.continuousOn.congr (hA σ σ.2)
  · rw [hX, image_iUnion]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun σ => ?_) fun σ => ?_
    · rw [himg]
      exact ((hcompact σ).image (A σ).continuous_of_finiteDimensional).isClosed
    · refine (B σ).continuous_of_finiteDimensional.continuousOn.congr ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← hX, hinj.leftInvOn_invFunOn (hsub σ hx), hA σ σ.2 hx, hB σ x hx]
  · obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
    exact ⟨S.equivFin ⟨σ, hσ⟩, by simpa using hA σ hσ hxσ⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.1 hx
    refine ⟨S.equivFin ⟨σ, hσ⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [hinj.leftInvOn_invFunOn hx, hA σ hσ hxσ, hB ⟨σ, hσ⟩ x hxσ]

/-- **An inverse of an affine map on triangles** has one piece for each triangle. -/
theorem hasPiecesOn_leftInverse {K : Set (Finset V)} (L : (V → ℝ) →ᵃ[ℝ] U) {g : U → V → ℝ}
    (hg : LeftInvOn g L (trianglesSpace K)) :
    LowDimensionalTopology.Tower.HasPiecesOn K.ncard g (L '' trianglesSpace K) := by
  classical
  obtain ⟨g', hg', -, -, -, hp⟩ := exists_inverse_pieces K.toFinite.toFinset L (fun _ => L)
    (fun _ _ => eqOn_refl _ _) (by rw [Set.Finite.coe_toFinset]; exact hg.injOn)
  rw [Set.Finite.coe_toFinset] at hg' hp
  rw [K.ncard_eq_toFinset_card K.toFinite]
  refine hp.congr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [hg' hx, hg hx]

end LowDimensionalTopology.Tower.Bundle
