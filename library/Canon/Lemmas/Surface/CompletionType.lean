/-
The type of a surface completed by circles at its punctures.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Surface.CirclePunctures
import Canon.Lemmas.Surface.CompletionPieces
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Circles in place of punctures

A surface of genus `g` with `n` punctures, completed to a compact space by circles, has genus `g`
and `n` boundary circles.

## Main result

* `Surface.IsCircleCompletion.isOfType`
-/

open Set Metric Topology TopologicalSpace
open scoped NNReal

namespace Surface

/-- Around a planar point there is room for any finite number of disjoint planes. -/
theorem IsPlanarAt.exists_planes {X : Type*} [TopologicalSpace X] {x : X} (hx : IsPlanarAt x)
    (n : ℕ) : ∃ Λ : Fin n × ℂ → X, IsOpenEmbedding Λ := by
  obtain ⟨ι, hι, -⟩ := hx.exists_isOpenEmbedding
  let φ := fun k : Fin n => OpenPartialHomeomorph.univBall (gridPoint k) 1
  let L := Complex.orthonormalBasisOneI.repr
  have hφ : ∀ k, IsOpenEmbedding (φ k) := fun k =>
    (φ k).isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hr : ∀ k v, ‖φ k v - gridPoint k‖ < 1 := fun k v => by
    have h := (φ k).map_source (x := v) (by
      rw [OpenPartialHomeomorph.univBall_source]
      trivial)
    rw [OpenPartialHomeomorph.univBall_target _ one_pos] at h
    exact mem_ball_iff_norm.1 h
  have h1 : ∀ k, IsOpenEmbedding fun z : ℂ => ι (φ k (L z)) := fun k =>
    hι.comp ((hφ k).comp L.toHomeomorph.isOpenEmbedding)
  refine ⟨fun p => ι (φ p.1 (L p.2)), .of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact continuous_prod_of_discrete_left.2 fun k => (h1 k).continuous
  · rintro ⟨k, z⟩ ⟨l, w⟩ h
    have h2 : φ k (L z) = φ l (L w) := hι.injective h
    have h3 : k = l := by
      by_contra hne
      have h4 := three_le_norm_gridPoint_sub fun h => hne (Fin.ext h)
      have h5 := norm_sub_le (φ l (L w) - gridPoint l) (φ k (L z) - gridPoint k)
      rw [h2, sub_sub_sub_cancel_left] at h5
      have h6 := hr k (L z)
      rw [h2] at h6
      linarith [hr l (L w)]
    subst h3
    exact Prod.ext rfl ((h1 k).injective h)
  · intro U hU
    have h2 : (fun p : Fin n × ℂ => ι (φ p.1 (L p.2))) '' U =
        ⋃ k, (fun z => ι (φ k (L z))) '' (Prod.mk k ⁻¹' U) := by
      ext y
      simp
    rw [h2]
    exact isOpen_iUnion fun k => (h1 k).isOpenMap _ (hU.preimage (by fun_prop))

/-- **Circles in place of punctures.**  A compact space which completes a surface of genus `g` with
`n` punctures by circles is a surface of genus `g` with `n` boundary circles. -/
theorem IsCircleCompletion.isOfType {T F κ : Type*} [TopologicalSpace T] [TopologicalSpace F]
    [TopologicalSpace κ] [CompactSpace F] [T2Space F] [Finite κ] [DiscreteTopology κ] {j : T → F}
    {c : κ × Circle × ℝ≥0 → F} (hF : IsCircleCompletion j c) {g n : ℕ} (hT : IsOfType T g 0 n) :
    IsOfType F g n 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hT.compactSpace
    refine hT.of_homeomorph (hF.interior.toHomeomorphOfSurjective (range_eq_univ.1 ?_))
    rw [← hF.denseRange.closure_range]
    exact (isCompact_range hF.interior.continuous).isClosed.closure_eq.symm
  obtain ⟨x, hx⟩ := (StandardModel.isPathConnected_carrier g).nonempty
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Fin n × ℂ → standard g, IsOpenEmbedding Λ :=
    IsPlanarAt.exists_planes (StandardModel.exists_chart g ⟨x, hx⟩) n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  let U : Opens (standard g) := ⟨(range fun k => Λ (k, 0))ᶜ, (finite_range _).isClosed.isOpen_compl⟩
  let Q : Set (standard g) := {x | ∀ k z, ‖z‖ < 1 → Λ (k, z) ≠ x}
  obtain ⟨j', c', hQ, -, -⟩ := exists_isCircleCompletion_compl_balls hΛ (U := U) (Q := Q)
    (fun x => by
      show x ∈ (range fun k => Λ (k, 0))ᶜ ↔ _
      simp) fun x => Iff.rfl
  let L := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hL : ∀ z, ‖L z‖ = ‖z‖ := fun z => Complex.orthonormalBasisOneI.repr.norm_map z
  have hU : IsOfType U g 0 n := by
    refine ⟨Fin.elim0, Finset.univ.image fun k => Λ (k, 0), fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, ?_, ⟨.setCongr ?_⟩⟩
    · rw [Finset.card_image_of_injective _ fun k l h => congrArg Prod.fst (hΛ.injective h)]
      simp
    · simp [U]
  have hQT : IsOfType Q g n 0 := by
    refine ⟨fun k v => Λ (k, L.symm v), ∅, fun k => ?_, fun k l hkl => ?_, fun k => by simp,
      Finset.card_empty, ⟨.setCongr ?_⟩⟩
    · exact hΛ.comp ((Manifold.isOpenEmbedding_copy k).comp L.symm.isOpenEmbedding)
    · refine disjoint_left.2 ?_
      rintro _ ⟨v, -, rfl⟩ ⟨w, -, h⟩
      exact hkl (congrArg Prod.fst (hΛ.injective h)).symm
    · ext x
      simp only [Q, mem_ofPred_eq, Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion,
        mem_image, mem_ball_zero_iff, not_exists, not_and]
      exact forall_congr' fun k => ⟨fun h v hv => h _ (by rwa [← hL, L.apply_symm_apply]),
        fun h z hz hx => h (L z) (by rwa [hL]) (by rwa [L.symm_apply_apply])⟩
  have := hQT.compactSpace
  obtain ⟨α⟩ := nonempty_homeomorph_of_isOfType hU hT
  obtain ⟨β, -⟩ := hQ.exists_homeomorph hF α one_pos
  exact hQT.of_homeomorph β

end Surface
