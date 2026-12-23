import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarGrowth
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# An embedded disc cut down to a closed set

Where the frontier of a closed set crosses an embedded disc in finitely many disjoint arcs with
ends outside it, straightening the crosscuts shows that a connected part of the inside of the set
lies in a convex piece of the disc, so in an embedded disc in the set.

## Main results

* `Canon.IsDiscMap.exists_isDiscMap_subset`
-/

noncomputable section

open Complex Set Metric Function
open scoped Topology

namespace Canon

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A convex compact subset of the plane with interior is the image of the closed disc. -/
theorem exists_isDiscMap_image_eq {A : Set ℂ} (hc : Convex ℝ A) (hA : IsCompact A)
    (hne : (interior A).Nonempty) : ∃ ψ : ℂ → ℂ, IsDiscMap ψ ∧ ψ '' closedBall 0 1 = A ∧
      ψ '' ball 0 1 = interior A := by
  obtain ⟨h, hi, hh, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hA.isBounded
  rw [hA.isClosed.closure_eq] at hh
  exact ⟨h.symm, ⟨h.symm.continuous.continuousOn, h.symm.injective.injOn⟩,
    by rw [← hh, image_image]; simp, by rw [← hi, image_image]; simp⟩

/-- If the frontier of a closed set crosses an embedded disc only in finitely many disjoint arcs
with ends outside the disc, a connected set inside with closure inside the disc lies in an
embedded disc in the closed set, with its closure. -/
theorem IsDiscMap.exists_isDiscMap_subset {p : ℂ → S} (hp : IsDiscMap p) (hS : HasPlaneCharts S)
    {W O : Set S} (hW : IsClosed W) (hO : IsPreconnected O) (hOne : O.Nonempty)
    (hOW : O ⊆ interior W) (hOp : closure O ⊆ p '' ball 0 1) {ι : Type} [Finite ι]
    (c : ι → ℝ → S) (hcc : ∀ i, Continuous (c i)) (w w' : ι → ℝ)
    (hw : ∀ i, c i (w i) ∉ p '' closedBall 0 1) (hw' : ∀ i, c i (w' i) ∉ p '' closedBall 0 1)
    (hinj : ∀ i j, ∀ s ∈ Ioo (w i) (w' i), ∀ t ∈ Ioo (w j) (w' j), c i s = c j t →
      i = j ∧ s = t)
    (hout : ∀ i, ∀ t ∈ Icc (w i) (w' i), c i t ∉ interior W)
    (hfr : frontier W ∩ p '' ball 0 1 ⊆ ⋃ i, c i '' Icc (w i) (w' i)) :
    ∃ q : ℂ → S, IsDiscMap q ∧ q '' closedBall 0 1 ⊆ W ∧ closure O ⊆ q '' closedBall 0 1 := by
  classical
  have : Nonempty S := ⟨p 0⟩
  obtain ⟨κ, e, he, hd, hend, hnull, hcov⟩ :=
    hp.exists_crosscuts hS c hcc w w' hw hw' hinj
  -- the closure lies in a smaller concentric disc
  set pi := invFunOn p (closedBall (0 : ℂ) 1) with hpi
  have hpic : ContinuousOn pi (p '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn hp.injOn
  have hOc : closure O ⊆ p '' closedBall 0 1 := hOp.trans (image_mono ball_subset_closedBall)
  have hOK : IsCompact (closure O) := hp.isCompact_image.of_isClosed_subset isClosed_closure hOc
  have hlt : ∀ y ∈ closure O, ‖pi y‖ < 1 := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hOp hy
    rw [hpi, hp.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz)]
    exact mem_ball_zero_iff.1 hz
  obtain ⟨y₀, hy₀, hmax⟩ := hOK.exists_isMaxOn hOne.closure (hpic.mono hOc).norm
  obtain ⟨G, s, u, v, hGc, hGi, hGm, hGb, hρG, huv, -, hsG⟩ := exists_disc_of_crosscuts he hd
    hend hnull (ρ := max ‖pi y₀‖ (1 / 2)) (lt_max_of_lt_right (by norm_num))
    (max_lt (hlt y₀ hy₀) (by norm_num))
  set q₁ := p ∘ G with hq₁def
  have hq₁ : IsDiscMap q₁ := hp.comp ⟨hGc, hGi⟩ hGm
  have hsub : closure O ⊆ q₁ '' ball 0 1 := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := hρG (mem_closedBall_zero_iff.2 ((hmax hy).trans (le_max_left _ _)))
    exact ⟨z, hz, by rw [hq₁def, comp_apply, hzy, hpi, invFunOn_eq (hOc hy)]⟩
  set O' := invFunOn q₁ (closedBall (0 : ℂ) 1) '' O
  have hOq : O ⊆ q₁ '' closedBall 0 1 :=
    subset_closure.trans (hsub.trans (image_mono ball_subset_closedBall))
  have hO'p : IsPreconnected O' := hO.image _ ((continuousOn_invFunOn (isCompact_closedBall _ _)
    hq₁.continuousOn hq₁.injOn).mono hOq)
  have hO'b : ∀ z ∈ O', ‖z‖ < 1 ∧ q₁ z ∈ O := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub (subset_closure hy)
    rw [hq₁.injOn.leftInvOn_invFunOn (ball_subset_closedBall hz)]
    exact ⟨mem_ball_zero_iff.1 hz, hy⟩
  -- a point of a chord is on an arc
  have hchord : ∀ z ∈ ball (0 : ℂ) 1, q₁ z ∈ ⋃ i, c i '' Icc (w i) (w' i) ↔
      ∃ k ∈ s, z ∈ openSegment ℝ (u k) (v k) := fun z hz ↦ (hcov _ (hGb hz)).trans (hsG z hz)
  have hne : ∀ k : s, u k ≠ v k := fun k ↦ (huv k k.2).2.2
  have hline : ∀ (k : s), ∀ z ∈ O', sideLine (u k) (v k) z ≠ 0 := fun k z hz h0 ↦ by
    obtain ⟨h1, h2, h3⟩ := huv k k.2
    obtain ⟨i, t, ht, hti⟩ := mem_iUnion.1 ((hchord z (mem_ball_zero_iff.2 (hO'b z hz).1)).2
      ⟨k, k.2, (mem_openSegment_iff_sideLine h1 h2 h3).2 ⟨(hO'b z hz).1, h0⟩⟩)
    exact hout i t ht (hti ▸ hOW (hO'b z hz).2)
  obtain ⟨σ, hσ⟩ : ∃ σ : s → Bool, O' ⊆ openChordRegion (fun k : s ↦ u k) (fun k ↦ v k) σ := by
    have : ∀ k : s, ∃ b : Bool, ∀ z ∈ O',
        0 < (if b then 1 else -1 : ℝ) * sideLine (u k) (v k) z := fun k ↦ by
      rcases forall_sign_of_isPreconnected hO'p
        (continuous_sideLine (u k) (v k)).continuousOn (hline k) with h | h
      · exact ⟨true, fun z hz ↦ by simpa using h z hz⟩
      · exact ⟨false, fun z hz ↦ by simpa using h z hz⟩
    choose σ hσ using this
    exact ⟨σ, fun z hz ↦ ⟨mem_ball_zero_iff.2 (hO'b z hz).1, mem_iInter.2 fun k ↦ hσ k z hz⟩⟩
  set R := chordRegion (fun k : s ↦ u k) (fun k ↦ v k) σ
  set X := openChordRegion (fun k : s ↦ u k) (fun k ↦ v k) σ
  obtain ⟨x₀, hx₀⟩ := hOne
  have hO'ne : X.Nonempty := ⟨_, hσ (mem_image_of_mem _ hx₀)⟩
  have hXR : interior R = X := interior_chordRegion hne σ
  have hXW : q₁ '' X ⊆ interior W := by
    have hXp : IsPreconnected (q₁ '' X) :=
      (hXR ▸ (convex_chordRegion σ).interior : Convex ℝ X).isPreconnected.image _
        (hq₁.continuousOn.mono (inter_subset_left.trans ball_subset_closedBall))
    refine hXp.subset_left_of_subset_union isOpen_interior hW.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun y hy ↦ ?_) ⟨x₀, ?_, hOW hx₀⟩
    · by_cases hyW : y ∈ W
      · refine Or.inl (by_contra fun hyi ↦ ?_)
        obtain ⟨z, hz, rfl⟩ := hy
        obtain ⟨k, hk, hzk⟩ := (hchord z hz.1).1 (hfr ⟨hW.frontier_eq.symm ▸ ⟨hyW, hyi⟩,
          mem_image_of_mem p (hGb hz.1)⟩)
        obtain ⟨h1, h2, h3⟩ := huv k hk
        have := mem_iInter.1 hz.2 ⟨k, hk⟩
        rw [mem_ofPred_eq, ((mem_openSegment_iff_sideLine h1 h2 h3).1 hzk).2, mul_zero] at this
        exact lt_irrefl _ this
      · exact Or.inr hyW
    · exact ⟨_, hσ (mem_image_of_mem _ hx₀), invFunOn_eq (hOq hx₀)⟩
  obtain ⟨ψ, hψ, hψR, -⟩ := exists_isDiscMap_image_eq (convex_chordRegion σ)
    (isCompact_chordRegion σ) (hXR ▸ hO'ne)
  have hψm : MapsTo ψ (closedBall 0 1) (closedBall 0 1) := fun z hz ↦
    (hψR.subset (mem_image_of_mem ψ hz)).1
  refine ⟨q₁ ∘ ψ, hq₁.comp hψ hψm, ?_, ?_⟩
  · rw [image_comp, hψR, ← closure_openChordRegion hne hO'ne]
    refine ((hq₁.continuousOn.mono ?_).image_closure).trans (closure_minimal ?_ hW)
    · rw [closure_openChordRegion hne hO'ne]
      exact inter_subset_left
    · exact hXW.trans interior_subset
  · rw [image_comp, hψR]
    refine closure_minimal (fun y hy ↦ ⟨_, openChordRegion_subset σ (hσ (mem_image_of_mem _ hy)),
      invFunOn_eq (hOq hy)⟩) ?_
    exact ((isCompact_chordRegion σ).image_of_continuousOn
      (hq₁.continuousOn.mono inter_subset_left)).isClosed

end Canon

end
