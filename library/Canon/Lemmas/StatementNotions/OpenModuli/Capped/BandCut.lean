/-
Cutting a compact connected surface along its bands.
-/
import Canon.Lemmas.FloerApplications.Contact.StripMove
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Banded
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Strip

/-!
# Cutting a disc with bands

The middles of the bands cut a disc with bands into a contractible piece, and so do other cross
sections. So every compact connected oriented surface with boundary has a cut system, and its strips
avoid finitely many given points.

## Main results

* `StatementNotions.OpenModuli.exists_isCutSystem_of_connectedSpace`: the cut system.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarFloer.Contact.BandedDisc

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [T2Space P] {d : ℕ}
  {e : Fin d × Bool → Fin (2 * d)} {Q : ℂ → P} {S : Fin d → ℝ × ℝ → P} {G : Fin d → P → ℝ × ℝ}

/-- The middles of the bands cut a disc with bands into a contractible piece. -/
theorem IsBandedModel.contractibleSpace_compl (h : IsBandedModel e Q S G) :
    ContractibleSpace ↥(⋃ i, S i '' (Icc 0 1 ×ˢ {0}))ᶜ := by
  let D : Set ℂ := {z | ‖z‖ ≤ 1 ∧ ∀ p, z ∉ side e p '' Icc (-1) 1}
  have hD : ContractibleSpace D := by
    refine StarConvex.contractibleSpace (x := 0) (fun z hz a b _ hb hab => ?_) ⟨0, by simp,
      fun p ⟨s, _, hs⟩ => by simpa [norm_side] using congrArg norm hs⟩
    have hb1 : b ≤ 1 := by linarith
    rw [smul_zero, zero_add]
    refine ⟨(norm_smul_of_nonneg hb z).trans_le (mul_le_one₀ hb1 (norm_nonneg z) hz.1), ?_⟩
    rintro p ⟨s, hs, hsz⟩
    have h1 := congrArg norm hsz
    rw [norm_side, norm_smul_of_nonneg hb] at h1
    obtain rfl : b = 1 := le_antisymm hb1 (h1.trans_le (mul_le_of_le_one_right hb hz.1))
    exact hz.2 p ⟨s, hs, hsz.trans (one_smul ℝ z)⟩
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, Q z ∈ (⋃ i, S i '' (Icc 0 1 ×ˢ {0}))ᶜ ↔ z ∈ D := by
    intro z hz
    have h1 : z ∈ D ↔ ∀ p, z ∉ side e p '' Icc (-1) 1 :=
      and_iff_right (mem_closedBall_zero_iff.1 hz)
    rw [h1, mem_compl_iff, ← not_exists, not_iff_not, mem_iUnion]
    constructor
    · rintro ⟨i, ⟨s, _⟩, ⟨hs, rfl⟩, hsz⟩
      have h2 : 2 * s - 1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h3 := h.apply_side i true _ h2
      rw [show (2 * s - 1 + 1) / 2 = s by ring, hsz] at h3
      rcases h.eq_or_of_apply_eq (mem_closedBall_zero_iff.2 (norm_side _ _).le) hz h3 with
        h4 | ⟨j, c, u, hu, -, h4⟩
      exacts [⟨_, _, h2, h4⟩, ⟨_, u, hu, h4.symm⟩]
    · rintro ⟨⟨i, c⟩, s, hs, rfl⟩
      exact ⟨i, ((s + 1) / 2, 0), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩,
        (h.apply_side i c s hs).symm⟩
  have hmap : ∀ z : D, Q z ∈ (⋃ i, S i '' (Icc 0 1 ×ˢ {0}))ᶜ := fun z =>
    (hmem z (mem_closedBall_zero_iff.2 z.2.1)).2 z.2
  let f : D → ↥(⋃ i, S i '' (Icc 0 1 ×ˢ {0}))ᶜ := fun z => ⟨Q z, hmap z⟩
  have hfc : Continuous f := (h.continuousOn.comp_continuous continuous_subtype_val
    fun z => mem_closedBall_zero_iff.2 z.2.1).subtype_mk _
  have hfi : Injective f := fun z w hzw => by
    rcases h.eq_or_of_apply_eq (mem_closedBall_zero_iff.2 z.2.1) (mem_closedBall_zero_iff.2 w.2.1)
      (congrArg Subtype.val hzw) with h1 | ⟨i, c, s, hs, h1, -⟩
    exacts [Subtype.ext h1, absurd ⟨s, hs, h1.symm⟩ (z.2.2 _)]
  have hfs : Surjective f := fun y => by
    obtain ⟨z, hz, hzy⟩ := h.image_eq.ge (mem_univ y.1)
    exact ⟨⟨z, (hmem z hz).1 (hzy ▸ y.2)⟩, Subtype.ext hzy⟩
  have hfcl : IsClosedMap f := fun C hC => by
    obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
    have hcl : IsClosed (Q '' (C' ∩ closedBall 0 1)) :=
      (((isCompact_closedBall 0 1).inter_left hC').image_of_continuousOn
        (h.continuousOn.mono inter_subset_right)).isClosed
    convert hcl.preimage continuous_subtype_val using 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, mem_closedBall_zero_iff.2 z.2.1⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzc⟩, hzy⟩
      exact ⟨⟨z, (hmem z hzc).1 (hzy ▸ y.2)⟩, hz, Subtype.ext hzy⟩
  let φ := (IsClosedEmbedding.of_continuous_injective_isClosedMap hfc hfi
      hfcl).isEmbedding.toHomeomorphOfSurjective hfs
  exact φ.symm.contractibleSpace

/-- Cross sections of the bands cut a disc with bands into a contractible piece. -/
theorem IsBandedModel.contractibleSpace_compl_crossSections [CompactSpace P]
    (h : IsBandedModel e Q S G) {t : Fin d → ℝ} (ht : ∀ i, |t i| < 1) :
    ContractibleSpace ↥(⋃ i, S i '' (Icc 0 1 ×ˢ {t i}))ᶜ := by
  obtain ⟨K, hK, hKb, hKS, -⟩ := exists_stripMove (fun i => (h.contMDiffOn_strip i).continuousOn)
    h.isOpen_image (fun i => (h.contMDiffOn_inv i).continuousOn) h.inv_apply h.disjoint_image
    (γ := fun i _ => t i) (fun i => continuous_const) (fun i _ => ht i)
  let φ : P ≃ₜ P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective K hKb) hK
  have h1 := h.contractibleSpace_compl
  have h2 : φ '' (⋃ i, S i '' (Icc 0 1 ×ˢ {0}))ᶜ = (⋃ i, S i '' (Icc 0 1 ×ˢ {t i}))ᶜ := by
    rw [image_compl_eq φ.bijective, image_iUnion]
    refine congrArg compl (iUnion_congr fun i => ?_)
    have h3 : ∀ s ∈ Icc (0 : ℝ) 1, φ (S i (s, 0)) = S i (s, t i) := fun s hs => by
      refine (hKS i (s, 0) ⟨hs, by norm_num⟩).trans (congrArg (S i) ?_)
      simp [crossMove]
    ext y
    constructor
    · rintro ⟨_, ⟨⟨s, _⟩, ⟨hs, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(s, t i), ⟨hs, rfl⟩, (h3 s hs).symm⟩
    · rintro ⟨⟨s, _⟩, ⟨hs, rfl⟩, rfl⟩
      exact ⟨_, ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩, h3 s hs⟩
  rw [← h2]
  exact (φ.image _).symm.contractibleSpace

end FarFloer.Contact.BandedDisc

namespace StatementNotions.OpenModuli

open FarFloer.Contact.BandedDisc

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [IsManifold (𝓡∂ 2) ∞ P]

/-- **A compact connected oriented surface with boundary has a cut system**, away from finitely many
given points. -/
theorem exists_isCutSystem_of_connectedSpace [CompactSpace P] [T2Space P] [ConnectedSpace P]
    (o : Manifold.Orientation (𝓡∂ 2) P) (hP : ((𝓡∂ 2).boundary P).Nonempty) {X : Set P}
    (hX : X.Finite) :
    ∃ (d : ℕ) (κ : Fin d → Strip P) (C : Set P), IsCutSystem κ ∧ IsCompact C ∧ Disjoint C X ∧
      ∀ i, range (κ i).toFun ⊆ C := by
  obtain ⟨d, e, Q, S, G, h⟩ := exists_isBandedModel o hP
  have ht : ∀ i, ∃ t : ℝ, |t| < 1 ∧ ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo (-2 : ℝ) 2 ∧
      Disjoint (S i '' (Icc 0 1 ×ˢ Icc (t - ε) (t + ε))) X := fun i => by
    have hT : ((fun x => (G i x).2) '' X).Finite := hX.image _
    obtain ⟨t, ht, htT⟩ := ((Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).sdiff hT).nonempty
    obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_Ioo.sdiff hT.isClosed).mem_nhds ⟨ht, htT⟩)
    rw [Real.closedBall_eq_Icc] at hεt
    have h1 : Icc (t - ε) (t + ε) ⊆ Ioo (-2 : ℝ) 2 := fun u hu =>
      ⟨by linarith [(hεt hu).1.1], by linarith [(hεt hu).1.2]⟩
    refine ⟨t, abs_lt.2 ht, ε, hε, h1, disjoint_left.2 ?_⟩
    rintro _ ⟨p, hp, rfl⟩ hx
    exact (hεt hp.2).2 ⟨_, hx, congrArg Prod.snd (h.inv_apply i p ⟨hp.1, h1 hp.2⟩)⟩
  choose t ht1 ε hε hε2 hd using ht
  choose κ hκ hκr using fun i => exists_strip (h.contMDiffOn_strip i) (h.isOpen_image i)
    (h.contMDiffOn_inv i) (h.inv_apply i) (hε i) (hε2 i)
  have hr : ∀ i, range (κ i).arc.1 = S i '' (Icc 0 1 ×ˢ {t i}) := fun i => by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨(s, t i), ⟨s.2, rfl⟩, (hκ i s).symm⟩
    · rintro ⟨⟨s, _⟩, ⟨hs, rfl⟩, rfl⟩
      exact ⟨⟨s, hs⟩, hκ i _⟩
  have hsub : ∀ i, Icc (0 : ℝ) 1 ×ˢ Icc (t i - ε i) (t i + ε i) ⊆ stripBox := fun i =>
    prod_mono Subset.rfl (hε2 i)
  have hrS : ∀ i, range (κ i).arc.1 ⊆ S i '' stripBox := fun i =>
    (hr i).trans_subset (image_mono (prod_mono Subset.rfl (singleton_subset_iff.2
      (hε2 i ⟨by linarith [hε i], by linarith [hε i]⟩))))
  have hc : ContractibleSpace ↥(⋃ i, range (κ i).arc.1)ᶜ := by
    rw [iUnion_congr hr]
    exact h.contractibleSpace_compl_crossSections ht1
  refine ⟨d, κ, ⋃ i, S i '' (Icc 0 1 ×ˢ Icc (t i - ε i) (t i + ε i)),
    ⟨fun i j hij => ?_, fun x hx => ?_⟩, ?_, ?_, fun i => ?_⟩
  · exact (h.disjoint_image hij).mono (hrS i) (hrS j)
  · have h1 : IsPreconnected (⋃ i, range (κ i).arc.1)ᶜ :=
      isPreconnected_iff_preconnectedSpace.2 inferInstance
    rw [h1.connectedComponentIn hx]
    infer_instance
  · exact isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((h.contMDiffOn_strip i).continuousOn.mono (hsub i))
  · exact disjoint_iUnion_left.2 hd
  · exact (hκr i).trans (subset_iUnion (fun i => S i '' (Icc 0 1 ×ˢ Icc (t i - ε i) (t i + ε i))) i)

end StatementNotions.OpenModuli
