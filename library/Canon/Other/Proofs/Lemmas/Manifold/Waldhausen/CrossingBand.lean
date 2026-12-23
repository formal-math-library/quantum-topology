import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CrossingOfTransverse
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# A band of a surface that respects a cutting function

A function that is regular on a surface along its compact zero set in the interior divides it; the
surface then has a band whose projection keeps the function near that set and its sign everywhere.
Also a homeomorphism that is smooth with smooth local inverses in the interior and the identity
near the boundary has a smooth inverse.

## Main results

* `Canon.exists_signBand`: the band.
* `Canon.contMDiff_symm_of_eqOn`: the inverse is smooth.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A homeomorphism that is a local diffeomorphism in the interior and the identity near the
boundary has a smooth inverse, and is smooth. -/
theorem contMDiff_symm_of_eqOn {f : M ≃ₜ M}
    (hfs : ∀ x ∉ (𝓡∂ 3).boundary M, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f x) {V : Set M}
    (hV : IsOpen V) (hbV : (𝓡∂ 3).boundary M ⊆ V) (hfV : EqOn f id V) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ f.symm ∧ ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ f := by
  have hsV : EqOn f.symm id V := fun y hy => f.symm_apply_eq.2 (hfV hy).symm
  refine ⟨fun z => ?_, fun x => ?_⟩
  · by_cases hz : f.symm z ∈ (𝓡∂ 3).boundary M
    · have hzV : z ∈ V := by
        have h : z = f.symm z := (f.apply_symm_apply z).symm.trans (hfV (hbV hz))
        exact h.symm ▸ hbV hz
      exact contMDiffAt_id.congr_of_eventuallyEq (eventuallyEq_of_mem (hV.mem_nhds hzV) hsV)
    · have hl := hfs _ hz
      have hi := hl.localInverse_contMDiffAt
      rw [f.apply_symm_apply] at hi
      refine hi.congr_of_eventuallyEq ?_
      have ho := hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source
      rw [f.apply_symm_apply] at ho
      filter_upwards [ho] with y hy
      exact f.symm_apply_eq.2 (hl.localInverse_right_inv hy).symm
  · by_cases hx : x ∈ (𝓡∂ 3).boundary M
    · exact contMDiffAt_id.congr_of_eventuallyEq (eventuallyEq_of_mem (hV.mem_nhds (hbV hx)) hfV)
    · exact (hfs x hx).contMDiffAt

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- A surface has a band whose projection keeps a function near its zeros on the surface, where
the two are independent, and its sign everywhere. -/
theorem exists_signBand [T2Space M] [CompactSpace M] {S U : Set M} {l g : M → ℝ}
    (hS : IsClosed S) (hU : IsOpen U) (hl : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ l U)
    (hSl : S = {x ∈ U | l x = 0})
    (hreg : ∀ x ∈ S, ∃ v : E3, (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v ≠ (0 : ℝ))
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g)
    (hint : ∀ x ∈ S, g x = 0 → x ∈ manifoldInterior 3 M)
    (hind : ∀ x ∈ S, g x = 0 → ∃ v : E3, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l x v = (0 : ℝ) ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ)) :
    ∃ (ε : ℝ) (r : M → M) (k : S × Ioo (-1 : ℝ) 1 → M) (Ω : Set M), 0 < ε ∧
      IsOpenEmbedding k ∧ range k ⊆ U ∧ S ⊆ range k ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ r (range k) ∧
      (∀ x (t : Ioo (-1 : ℝ) 1), r (k (x, t)) = x ∧ l (k (x, t)) = ε * t) ∧
      (∀ x, k (x, ⟨0, by simp⟩) = x) ∧
      (∀ x t, k (x, t) ∈ (𝓡∂ 3).boundary M ↔ (x : M) ∈ (𝓡∂ 3).boundary M) ∧
      IsOpen Ω ∧ S ∩ g ⁻¹' {0} ⊆ Ω ∧ (∀ z ∈ range k ∩ Ω, g (r z) = g z) ∧
      ∀ z ∈ range k, (g z = 0 ↔ g (r z) = 0) ∧ (0 < g z ↔ 0 < g (r z)) := by
  set C := {z ∈ U | l z = 0} ∩ {z ∈ (univ : Set M) | g z = 0} ∩ manifoldInterior 3 M
  have hCeq : C = S ∩ g ⁻¹' {0} := by
    ext x
    simp only [C, hSl]
    refine ⟨fun h => ⟨h.1.1, h.1.2.2⟩, fun h => ⟨⟨h.1, trivial, h.2⟩, ?_⟩⟩
    exact hint x (hSl ▸ h.1) h.2
  have hC : IsCompact C := by
    rw [hCeq]
    exact hS.isCompact.inter_right (isClosed_singleton.preimage hg.continuous)
  have hCS : ∀ p ∈ C, p ∈ S ∧ g p = 0 := fun p hp => ⟨hSl ▸ hp.1.1, hp.1.2.2⟩
  obtain ⟨π, Nπ, -, hπc⟩ := exists_crossRetraction hU hl isOpen_univ hg.contMDiffOn hC
    (fun p hp => (hind p (hCS p hp).1 (hCS p hp).2).imp fun v hv => hv.2) (fun p hp => by
      obtain ⟨u, hu, hu'⟩ := hind p (hCS p hp).1 (hCS p hp).2
      obtain ⟨w, -, hw⟩ := hreg p (hCS p hp).1
      set Dl : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) l p
      set Dg : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g p
      change Dl u = 0 at hu
      change Dg u ≠ 0 at hu'
      change Dl w ≠ 0 at hw
      refine ⟨w - (Dg w / Dg u) • u, show Dg _ = 0 from ?_, show Dl _ ≠ 0 from ?_⟩
      · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu', sub_self]
      · rwa [map_sub, map_smul, hu, smul_zero, sub_zero])
  choose e c hc hpc hcsub hec using fun p : C => hπc p p.2
  set G₀ : Set M := ⋃ p : C, (c p).source
  obtain ⟨Ω, hΩ, hCΩ, hΩG, -⟩ := exists_open_between_and_isCompact_closure hC
    (isOpen_iUnion fun p => (c p).open_source : IsOpen G₀)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hpc _⟩
  obtain ⟨r, N, hr, hSN⟩ := exists_adaptedRetraction (Ω := Ω) (π := π) (ν := g) (i := 2) (j := 1)
    (⟨hS, U, l, hU, hl, hSl, hreg⟩ : IsSmoothTwoSidedSurface S) hS.isCompact
    (by decide) (by decide) fun x hx => by
      obtain ⟨p, hxp⟩ := mem_iUnion.1 (hΩG hx.2)
      refine ⟨c p, hc p, hxp, fun z hz => (hcsub p hz).2.2, fun z hz => ?_, fun z hz w hw => ?_⟩
      · rw [((hec p).coord z hz).2.2, hSl]
        exact and_iff_right (hcsub p hz).2.1.1
      · rw [(hec p).map_eq_iff hz hw, ((hec p).coord z hz).2.1, ((hec p).coord w hw).2.1]
        exact and_comm
  have hgr : ContinuousOn (g ∘ r) N := hg.continuous.comp_continuousOn hr.smooth.continuousOn
  set N' : Set M := (N ∩ Ω) ∪ (g ⁻¹' Ioi 0 ∩ (N ∩ (g ∘ r) ⁻¹' Ioi 0)) ∪
    (g ⁻¹' Iio 0 ∩ (N ∩ (g ∘ r) ⁻¹' Iio 0))
  have hN' : IsOpen N' := ((hr.isOpen.inter hΩ).union ((isOpen_Ioi.preimage hg.continuous).inter
    (hgr.isOpen_inter_preimage hr.isOpen isOpen_Ioi))).union ((isOpen_Iio.preimage
      hg.continuous).inter (hgr.isOpen_inter_preimage hr.isOpen isOpen_Iio))
  have hN'N : N' ⊆ N := fun z hz => by
    rcases hz with (hz | hz) | hz
    exacts [hz.1, hz.2.1, hz.2.1]
  have hSN' : S ⊆ N' := fun x hx => by
    have he : g (r x) = g x := by rw [hr.eq_self x ⟨hSN hx, hx⟩]
    rcases lt_trichotomy (g x) 0 with h | h | h
    · exact Or.inr ⟨h, hSN hx, show g (r x) < 0 from he.symm ▸ h⟩
    · exact Or.inl (Or.inl ⟨hSN hx, hCΩ (hCeq.symm.subset ⟨hx, h⟩)⟩)
    · exact Or.inl (Or.inr ⟨h, hSN hx, show 0 < g (r x) from he.symm ▸ h⟩)
  obtain ⟨ε, k, hε, hk, hkN, hSk, hkv, hk0, hkb⟩ :=
    exists_productNeighbourhood_of_retraction hS.isCompact hU hl hSl hreg (r := r) (N := N')
      ⟨hN', hr.smooth.mono hN'N, fun z hz => hr.mem z (hN'N hz),
        fun z hz => hr.eq_self z ⟨hN'N hz.1, hz.2⟩, fun z hz => (hr.cond z (hN'N hz)).1⟩ hSN'
  refine ⟨ε, r, k, Ω, hε, hk, fun z hz => (hkN hz).1, hSk,
    hr.smooth.mono fun z hz => hN'N (hkN hz).2, hkv, hk0, hkb, hΩ, hCeq ▸ hCΩ,
    fun z hz => ((hr.cond z (hN'N (hkN hz.1).2)).2 hz.2).1, fun z hz => ?_⟩
  rcases (hkN hz).2 with (⟨hN, hzΩ⟩ | ⟨h1, -, h2⟩) | ⟨h1, -, h2⟩
  · rw [((hr.cond z hN).2 hzΩ).1]
    simp
  · exact ⟨iff_of_false h1.out.ne' h2.out.ne', iff_of_true h1.out h2.out⟩
  · exact ⟨iff_of_false h1.out.ne h2.out.ne, iff_of_false h1.out.not_gt h2.out.not_gt⟩

end Canon

end
