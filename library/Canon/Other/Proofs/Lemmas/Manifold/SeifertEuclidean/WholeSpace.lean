import Canon.Other.Proofs.Lemmas.Manifold.SeifertEuclidean.MultiplicityOne
import Canon.Other.Proofs.Lemmas.Manifold.SeifertEuclidean.NoFibration
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred

/-!
# Space has no Seifert fibration

The fibres through a compact set of a Seifert fibred space fill a compact set only. So in `ℝ³`
there are fibres arbitrarily far away and balls each containing the fibres through the one
before: the first rules out exceptional fibres, the second all fibrations.

## Main results

* `Canon.IsSeifertFibration.exists_isCompact_saturation`
* `Canon.SeifertEuclidean.not_isSeifertFibration`
-/

noncomputable section

open Set Topology Filter Metric

namespace Canon

/-- The fibres through a compact set lie in a compact set. -/
theorem IsSeifertFibration.exists_isCompact_saturation {M : Type*} [TopologicalSpace M]
    {F : Set (Set M)} (hF : IsSeifertFibration F) {K : Set M} (hK : IsCompact K) :
    ∃ K' : Set M, IsCompact K' ∧ ∀ C ∈ F, (C ∩ K).Nonempty → C ⊆ K' := by
  have hC : ∀ x, ∃ V ∈ 𝓝 x, IsCompact V ∧ ∀ C ∈ F, (C ∩ V).Nonempty → C ⊆ V := fun x => by
    obtain ⟨C, ⟨hC, hx⟩, -⟩ := hF.1.2 x
    obtain ⟨p, k, φ, -, -, hφ, hn, hfib⟩ := hF.2.2 C hC
    refine ⟨range φ, mem_nhdsSet_iff_forall.1 hn x hx, isCompact_range hφ.continuous, ?_⟩
    rintro D hD ⟨_, hyD, t, rfl⟩
    rw [(hF.1.2 (φ t)).unique ⟨hD, hyD⟩
      ⟨hfib t, mem_image_of_mem φ (self_mem_fibredSolidTorusFiber t)⟩]
    exact image_subset_range φ _
  choose V hV hVc hVs using hC
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover V fun x _ => hV x
  refine ⟨⋃ x ∈ s, V x, s.isCompact_biUnion fun x _ => hVc x, fun C hC ⟨y, hyC, hyK⟩ => ?_⟩
  obtain ⟨x, hxs, hy⟩ := mem_iUnion₂.1 (hs hyK)
  exact fun z hz => mem_biUnion hxs (hVs x C hC ⟨y, hyC, hy⟩ hz)

namespace SeifertEuclidean

/-- Three-dimensional Euclidean space has no Seifert fibration. -/
theorem not_isSeifertFibration (F₀ : Set (Set Space)) : ¬IsSeifertFibration F₀ := fun h₀ => by
  obtain ⟨F, hF⟩ : ∃ F : Set (Set (univ : Set Space)), IsSeifertFibration F :=
    ⟨_, h₀.image_homeomorph (Homeomorph.Set.univ Space).symm⟩
  have hbound : ∀ R : ℝ, ∃ R', ∀ C ∈ F, ∀ x ∈ C, ‖(x : Space)‖ ≤ R →
      ∀ y ∈ C, ‖(y : Space)‖ ≤ R' := fun R => by
    obtain ⟨K, hK, hKs⟩ := hF.exists_isCompact_saturation
      ((Homeomorph.Set.univ Space).isCompact_preimage.2 (isCompact_closedBall (0 : Space) R))
    obtain ⟨R', hR'⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall (0 : Space)
    exact ⟨R', fun C hC x hx hxR y hy => mem_closedBall_zero_iff.1 (hR' (mem_image_of_mem _
      (hKs C hC ⟨x, hx, mem_closedBall_zero_iff.2 hxR⟩ hy)))⟩
  choose B hB using hbound
  have hfar : ∀ R : ℝ, ∃ C ∈ F, ∀ x ∈ C, R ≤ ‖(x : Space)‖ := fun R => by
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm ℝ Space (B R)
    obtain ⟨C, ⟨hC, hxC⟩, -⟩ := hF.1.2 ⟨x, trivial⟩
    exact ⟨C, hC, fun y hy => le_of_lt <| not_le.1 fun hyR =>
      (hB R C hC y hy hyR _ hxC).not_gt hx⟩
  let R : ℕ → ℝ := fun i => Nat.rec 0 (fun _ r => max r (B r)) i
  have hR : ∀ i, 0 ≤ R i := fun i => by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (le_max_left _ _)
  refine false_of_saturated_convex isOpen_univ hF
    (fun p k φ hk hpk hφ hfib => multiplicity_eq_one isOpen_univ isPreconnected_univ hF hfar hk
      hpk hφ hfib)
    (fun i => closedBall 0 (R i)) (fun i => isCompact_closedBall _ _)
    (fun i => convex_closedBall _ _) (fun i => nonempty_closedBall.2 (hR i))
    (fun i => subset_univ _) fun i C hC x hx hxR y hy => ?_
  refine mem_closedBall_zero_iff.2 ((hB _ C hC x hx (mem_closedBall_zero_iff.1 hxR) y hy).trans ?_)
  simp only [Fin.val_succ, Fin.val_castSucc]
  exact le_max_right _ _

end SeifertEuclidean

end Canon

end
