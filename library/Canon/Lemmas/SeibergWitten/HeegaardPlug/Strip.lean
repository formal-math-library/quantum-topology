/-
The lines of a three-manifold after the changes below and above the Heegaard surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ChartForms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LowerBox

/-!
# The lines after both changes

The changes of the lines below and above the surface have disjoint supports, so they combine.

## Main result

* `SeibergWitten.HeegaardPlug.Skeleton.exists_strip`
-/

open Complex Manifold Metric Module Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}
  {o o' : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S} {N N' D D' K : Set S}
  {μ μ' : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ}

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The reversal of the time is its own inverse. -/
theorem reverseTime_reverseTime (q : S × ℝ) : reverseTime (reverseTime q) = q :=
  Prod.ext rfl (sub_sub_cancel 3 q.2)

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The reversal of the time is its own inverse. -/
theorem reverseTime_symm_apply (q : S × ℝ) : reverseTime.symm q = reverseTime q :=
  Prod.ext rfl ((neg_add_eq_sub q.2 3))

/-- The changes of the lines below and above the surface, together. -/
private theorem Skeleton.exists_bend (L : Skeleton o ι a b) (lo : Band o L.time L.line a N D μ)
    (up : Band o' (fun x => 3 - L.time x) (reverseTime.trans L.line) b N' D' μ')
    (hN : Disjoint N K) (hN' : Disjoint N' K) :
    ∃ e : OpenPartialHomeomorph (S × ℝ) (S × ℝ),
      IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) e ∧
      e.source = {q ∈ L.line.source | q.2 ∈ Ioo (1 / 2) (5 / 2)} ∧
      e.target = {q ∈ L.line.source | q.2 ∈ Ioo (1 / 2) (5 / 2)} ∧
      (∀ q ∈ e.source, (e q).2 = q.2) ∧ (∀ q ∈ e.source, q.1 ∈ K → e q = q) ∧
      (∀ q ∈ e.source, q.2 ≤ 7 / 4 → e q = lo.bend q) ∧
      ∀ q ∈ e.source, 5 / 4 ≤ q.2 → e q = reverseTime (up.bend (reverseTime q)) := by
  let B : OpenPartialHomeomorph (S × ℝ) (S × ℝ) := reverseTime.trans (up.bend.trans reverseTime)
  have hr (q : S × ℝ) : reverseTime q ∈ {q ∈ (reverseTime.trans L.line).source | 1 / 2 < q.2} ↔
      q ∈ L.line.source ∧ q.2 < 5 / 2 := by
    refine and_congr ((and_iff_right (mem_univ _)).trans ?_) ?_
    · exact iff_of_eq (congrArg (· ∈ L.line.source) (reverseTime_reverseTime q))
    · exact ⟨fun h => by linarith [show 1 / 2 < 3 - q.2 from h],
        fun h => show 1 / 2 < 3 - q.2 by linarith⟩
  have hBs (q : S × ℝ) : q ∈ B.source ↔ q ∈ L.line.source ∧ q.2 < 5 / 2 := by
    rw [← hr, ← up.bend_source]
    exact ⟨fun h => h.2.1, fun h => ⟨mem_univ _, h, mem_univ _⟩⟩
  have hBt (q : S × ℝ) : q ∈ B.target ↔ q ∈ L.line.source ∧ q.2 < 5 / 2 := by
    rw [← hr, ← up.bend_target, ← reverseTime_symm_apply]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ _, h⟩, mem_univ _⟩⟩
  have hB2 (q : S × ℝ) (hq : q ∈ B.source) : (B q).2 = q.2 := by
    have h1 := up.bend_snd (reverseTime q) hq.2.1
    exact (congrArg (3 - ·) h1).trans (sub_sub_cancel 3 q.2)
  have hBe (q : S × ℝ) (hq : q ∈ B.source) (h : q.1 ∈ K ∨ q.2 ≤ 7 / 4) : B q = q := by
    have h1 := up.bend_eq (reverseTime q) hq.2.1 (h.imp (fun h h' => disjoint_left.1 hN' h' h)
      fun h => show 5 / 4 ≤ 3 - q.2 by linarith)
    exact (congrArg reverseTime h1).trans (reverseTime_reverseTime q)
  have hls (q : S × ℝ) : q ∈ lo.bend.source ↔ q ∈ L.line.source ∧ 1 / 2 < q.2 := by
    rw [lo.bend_source]
    exact Iff.rfl
  have hlt (q : S × ℝ) : q ∈ lo.bend.target ↔ q ∈ L.line.source ∧ 1 / 2 < q.2 := by
    rw [lo.bend_target]
    exact Iff.rfl
  have hle (q : S × ℝ) (hq : q ∈ lo.bend.source) (h : q.1 ∈ K ∨ 5 / 4 ≤ q.2) : lo.bend q = q :=
    lo.bend_eq q hq (h.imp_left fun h h' => disjoint_left.1 hN h' h)
  refine ⟨lo.bend.trans B, lo.isSmoothChart_bend.trans (isSmoothChart_reverseTime.trans
    (up.isSmoothChart_bend.trans isSmoothChart_reverseTime)), ?_, ?_, fun q hq => ?_,
    fun q hq h => ?_, fun q hq h => ?_, fun q hq h => ?_⟩
  · ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h1 := ((hBs (lo.bend q)).1 hq.2).2
      rw [lo.bend_snd q hq.1] at h1
      exact ⟨((hls q).1 hq.1).1, ((hls q).1 hq.1).2, h1⟩
    · have h1 : q ∈ lo.bend.source := (hls q).2 ⟨hq.1, hq.2.1⟩
      refine ⟨h1, (hBs (lo.bend q)).2 ⟨((hlt _).1 (lo.bend.map_source h1)).1, ?_⟩⟩
      rw [lo.bend_snd q h1]
      exact hq.2.2
  · ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have h1 := (hlt _).1 hq.2
      have h2 := hB2 _ (B.map_target hq.1)
      rw [B.right_inv hq.1] at h2
      exact ⟨((hBt q).1 hq.1).1, h2.symm ▸ h1.2, ((hBt q).1 hq.1).2⟩
    · have h1 : q ∈ B.target := (hBt q).2 ⟨hq.1, hq.2.2⟩
      have h2 := hB2 _ (B.map_target h1)
      rw [B.right_inv h1] at h2
      exact ⟨h1, (hlt _).2 ⟨((hBs _).1 (B.map_target h1)).1, h2 ▸ hq.2.1⟩⟩
  · exact (hB2 _ hq.2).trans (lo.bend_snd q hq.1)
  · have h1 := hle q hq.1 (.inl h)
    have h2 := hq.2
    exact (congrArg B h1).trans (hBe q (h1 ▸ h2) (.inl h))
  · refine hBe (lo.bend q) hq.2 (.inr ?_)
    rw [lo.bend_snd q hq.1]
    exact h
  · exact congrArg B (hle q hq.1 (.inr h))

/-- **The lines after both changes**, away from a closed set `K` of the surface. -/
theorem Skeleton.exists_strip (L : Skeleton o ι a b) (lo : Band o L.time L.line a N D μ)
    (up : Band o' (fun x => 3 - L.time x) (reverseTime.trans L.line) b N' D' μ') (hK : IsClosed K)
    (hN : Disjoint N K) (hN' : Disjoint N' K) :
    ∃ s : OpenPartialHomeomorph (S × ℝ) M, IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) s ∧
      s.source = pageDomain a b K (5 / 8) (19 / 8) ∧
      (∀ q ∈ s.source, L.time (s q) = q.2) ∧
      (∀ q ∈ s.source, q.2 ≤ 7 / 4 → q ∈ lo.bend.source ∧ s q = L.line (lo.bend q)) ∧
      (∀ q ∈ s.source, 5 / 4 ≤ q.2 → reverseTime q ∈ up.bend.source ∧
        s q = L.line (reverseTime (up.bend (reverseTime q)))) ∧
      ∀ x, x ∈ s.target ↔ L.time x ∈ Ioo (5 / 8) (19 / 8) ∧ x ∈ L.line.target ∧
        ∀ q ∈ L.line.source, q.1 ∈ K → L.line q ≠ x := by
  obtain ⟨e, he, hes, het, he2, heK, hel, heu⟩ := L.exists_bend lo up hN hN'
  have hU : IsOpen {q : S × ℝ | q.1 ∉ K ∧ q.2 ∈ Ioo (5 / 8) (19 / 8)} :=
    (hK.isOpen_compl.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd)
  have hel' (q : S × ℝ) (hq : q ∈ e.source) : e q ∈ L.line.source :=
    (het.subset (e.map_source hq)).1
  have hss (q : S × ℝ) : q ∈ ((e.trans L.line).restrOpen _ hU).source ↔
      q ∈ L.line.source ∧ q.1 ∉ K ∧ q.2 ∈ Ioo (5 / 8) (19 / 8) := by
    refine ⟨fun hq => ⟨(hes.subset hq.1.1).1, hq.2⟩, fun hq => ?_⟩
    have h1 : q ∈ e.source :=
      hes.symm.subset ⟨hq.1, by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩
    exact ⟨⟨h1, hel' q h1⟩, hq.2⟩
  refine ⟨(e.trans L.line).restrOpen _ hU, (he.trans L.isSmoothChart_line).restrOpen hU, ?_,
    fun q hq => ?_, fun q hq h => ⟨?_, ?_⟩, fun q hq h => ⟨?_, ?_⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · ext q
    rw [hss, L.line_source]
    exact ⟨fun h => ⟨h.2.1, h.2.2, h.1.2.2⟩, fun h => ⟨⟨notMem_empty _,
      ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩, h.2.2⟩, h.1, h.2.1⟩⟩
  · exact (L.time_line (e q) (hel' q hq.1.1)).trans (he2 q hq.1.1)
  · rw [lo.bend_source]
    exact ⟨((hss q).1 hq).1, by linarith [((hss q).1 hq).2.2.1]⟩
  · exact congrArg L.line (hel q hq.1.1 h)
  · rw [up.bend_source]
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · show reverseTime (reverseTime q) ∈ L.line.source
      rw [reverseTime_reverseTime]
      exact ((hss q).1 hq).1
    · exact show 1 / 2 < 3 - q.2 by linarith [((hss q).1 hq).2.2.2]
  · exact congrArg L.line (heu q hq.1.1 h)
  · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ ((e.trans L.line).restrOpen _ hU).source, L.line (e q) = x :=
      ⟨_, OpenPartialHomeomorph.map_target _ hx, OpenPartialHomeomorph.right_inv _ hx⟩
    have h1 := hel' q hq.1.1
    rw [L.time_line _ h1, he2 q hq.1.1]
    refine ⟨hq.2.2, L.line.map_source h1, fun q' hq' hK' h2 => hq.2.1 ?_⟩
    obtain rfl := L.line.injOn hq' h1 h2
    have h3 : e q ∈ e.source := hes.symm ▸ het ▸ e.map_source hq.1.1
    rw [← e.injOn h3 hq.1.1 (heK _ h3 hK')]
    exact hK'
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨q', hq', rfl⟩ : ∃ q ∈ L.line.source, L.line q = x :=
      ⟨_, L.line.map_target h2, L.line.right_inv h2⟩
    rw [L.time_line _ hq'] at h1
    have h4 : q' ∈ e.target :=
      het.symm.subset ⟨hq', by linarith [h1.1], by linarith [h1.2]⟩
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ e.source, e q = q' := ⟨_, e.map_target h4, e.right_inv h4⟩
    refine OpenPartialHomeomorph.map_source ((e.trans L.line).restrOpen _ hU) (x := q)
      ((hss q).2 ⟨(hes.subset hq).1, fun h => ?_, he2 q hq ▸ h1⟩)
    exact h3 _ hq' (by rwa [heK q hq h]) rfl

end SeibergWitten.HeegaardPlug
