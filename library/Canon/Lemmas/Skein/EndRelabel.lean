/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.Stated
import Canon.Lemmas.Skein.TangleEnds

/-!
# Relabelling two ends of a stated tangle

The state of a stated tangle gives each end a label.  When the state is written as a state of
some of the ends together with two more ends carrying two labels (`Skein.addEnds`), and the two
ends are the standard ends of the pictures in a chart of the surface at a boundary point
(`Skein.upperEnd`, `Skein.lowerEnd`), the two labels can be replaced by any other two: the
result is again the state of a stated tangle with the same bands.  The point is that an end of
the tangle which meets one of the two standard ends is equal to it.

## Main statements

* `Skein.IsTangleParam.endSegment_subset_of_addEnds`: an end of a boundary tangle which meets a
  vertical segment in the box of a chart at the boundary, one of two ends added to a state of
  ends outside the box, is contained in this segment.
* `Skein.StatedTangle.exists_addEnds_relabel`: the two labels of the standard ends can be
  changed.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An end of a boundary tangle which meets a vertical segment of the box of a half-disc chart,
where the state of the tangle is a state of the other ends (none of them in the box) with two
more ends, this segment and a set over other boundary points of the half-disc, is contained in
that segment. -/
theorem IsTangleParam.endSegment_subset_of_addEnds {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {L : Type*} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hp : IsTangleParam I (I.boundary S) c a)
    {σ : Fin m → Bool → L} {E : L → Set (S × ℝ)} {V : Set (EuclideanHalfSpace 2 × ℝ)}
    {μ ν : L} {y z : ℝ} (hy : |y| ≤ 3) (hz : |z| ≤ 2)
    (hst : bandEnds a σ = addEnds E
      (Prod.map ψ f '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = y ∧ |p.2 - z| ≤ 1 / 4}) (Prod.map ψ f '' V)
      μ ν ∨ bandEnds a σ = addEnds E (Prod.map ψ f '' V)
      (Prod.map ψ f '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = y ∧ |p.2 - z| ≤ 1 / 4}) μ ν)
    (hEout : ∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall))
    (hV : ∀ p ∈ V, p.1 ∈ standardHalfDisc ∧ p.1.1 1 ≠ y) {e : Fin m × Bool}
    (hne : (endSegment a e ∩
      Prod.map ψ f '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = y ∧ |p.2 - z| ≤ 1 / 4}).Nonempty) :
    endSegment a e ⊆ Prod.map ψ f '' {p | p.1.1 0 = 0 ∧ p.1.1 1 = y ∧ |p.2 - z| ≤ 1 / 4} := by
  classical
  set U : Set (EuclideanHalfSpace 2 × ℝ) := {p | p.1.1 0 = 0 ∧ p.1.1 1 = y ∧ |p.2 - z| ≤ 1 / 4}
    with hU
  have hmono : StrictMono f := strictMono_of_deriv_pos hf.2
  have hcont : Continuous f := hf.1.continuous
  obtain ⟨_, hp₀, ⟨y₀, k₀⟩, ⟨hy0, hy1, hk₀⟩, rfl⟩ := hne
  have hy₀ : y₀ ∈ standardHalfDisc := by
    intro k
    fin_cases k
    · simp only [Fin.zero_eta]; rw [hy0]; norm_num
    · simp only [Fin.mk_one]; rw [hy1]; exact hy
  -- the points of the end lie over `ψ y₀`
  have hfst : ∀ q ∈ endSegment a e, q.1 = ψ y₀ := fun q hq =>
    (hp.fst_eq_of_mem_endSegment hq).trans (hp.fst_eq_of_mem_endSegment hp₀).symm
  -- a point of the end is in the segment or outside the box
  have hcase : ∀ q ∈ endSegment a e, q ∈ Prod.map ψ f '' U ∨
      q ∉ Prod.map ψ f '' standardHalfBall := by
    intro q hq
    have hq1 : q ∈ bandEnds a σ (σ e.1 e.2) := by
      obtain ⟨s, hs, rfl⟩ := hq
      exact mem_bandEnds_iff.2 ⟨e, rfl, s, hs, rfl⟩
    have hVno : q ∉ Prod.map ψ f '' V := by
      rintro ⟨⟨y', k'⟩, hv, rfl⟩
      have h1 : ψ y' = ψ y₀ := hfst _ hq
      have h2 : y' = y₀ := hψ.2.2.1 (hV _ hv).1 hy₀ h1
      exact (hV _ hv).2 (by rw [h2]; exact hy1)
    rcases hst with hst | hst
    · rw [hst] at hq1
      rcases hq1 with (hq1 | hq1) | hq1
      · exact Or.inr fun hb => (Set.disjoint_left.1 (hEout _) hq1) hb
      · exact Or.inl hq1.1
      · exact absurd hq1.1 hVno
    · rw [hst] at hq1
      rcases hq1 with (hq1 | hq1) | hq1
      · exact Or.inr fun hb => (Set.disjoint_left.1 (hEout _) hq1) hb
      · exact absurd hq1.1 hVno
      · exact Or.inl hq1.1
  -- no point of the end over `ψ y₀` at a height of the box off the segment
  have hstar : ∀ k : ℝ, |k| ≤ 3 → 1 / 4 < |k - z| → (ψ y₀, f k) ∉ endSegment a e := by
    intro k hk hkz hmem
    rcases hcase _ hmem with ⟨⟨y', k'⟩, ⟨-, -, hk'⟩, h⟩ | h
    · have h2 : f k' = f k := congrArg Prod.snd h
      have h3 : k' = k := hmono.injective h2
      rw [h3] at hk'
      exact absurd hk' (not_le.2 hkz)
    · exact h ⟨(y₀, k), ⟨hy₀, abs_le.1 hk⟩, rfl⟩
  -- the heights of the end form an interval
  have hJ : IsPreconnected (Prod.snd '' endSegment a e) :=
    (hp.isPreconnected_endSegment e).image _ continuous_snd.continuousOn
  have hk₀J : f k₀ ∈ Prod.snd '' endSegment a e := ⟨_, hp₀, rfl⟩
  have hk₀' := abs_le.1 hk₀
  have hz' := abs_le.1 hz
  intro q hq
  rcases hcase q hq with h | h
  · exact h
  · exfalso
    have hq1 : q.1 = ψ y₀ := hfst q hq
    have hqJ : q.2 ∈ Prod.snd '' endSegment a e := ⟨q, hq, rfl⟩
    have hnot : q.2 ∉ f '' Icc (-3 : ℝ) 3 := by
      rintro ⟨k, hk, hkq⟩
      exact h ⟨(y₀, k), ⟨hy₀, hk⟩, Prod.ext hq1.symm hkq⟩
    have hivt : Icc (f (-3)) (f 3) ⊆ f '' Icc (-3 : ℝ) 3 :=
      intermediate_value_Icc (by norm_num) hcont.continuousOn
    rcases lt_or_ge q.2 (f (-3)) with hlt | hge
    · -- below the box: the height `f (z - 1)` is on the end
      have h1 : f (z - 1) ∈ Icc q.2 (f k₀) :=
        ⟨(hlt.trans_le (hmono.monotone (by linarith))).le, hmono.monotone (by linarith)⟩
      obtain ⟨q', hq', hq'2⟩ := hJ.Icc_subset hqJ hk₀J h1
      refine hstar (z - 1) (abs_le.2 ⟨by linarith, by linarith⟩) ?_ ?_
      · rw [show z - 1 - z = -1 by ring]; norm_num
      · have : q' = (ψ y₀, f (z - 1)) := Prod.ext (hfst q' hq') hq'2
        rw [← this]; exact hq'
    · rcases lt_or_ge (f 3) q.2 with hgt | hle
      · have h1 : f (z + 1) ∈ Icc (f k₀) q.2 :=
          ⟨hmono.monotone (by linarith), ((hmono.monotone (by linarith)).trans_lt hgt).le⟩
        obtain ⟨q', hq', hq'2⟩ := hJ.Icc_subset hk₀J hqJ h1
        refine hstar (z + 1) (abs_le.2 ⟨by linarith, by linarith⟩) ?_ ?_
        · rw [show z + 1 - z = 1 by ring]; norm_num
        · have : q' = (ψ y₀, f (z + 1)) := Prod.ext (hfst q' hq') hq'2
          rw [← this]; exact hq'
      · exact hnot (hivt ⟨hge, hle⟩)

/-- **Relabelling the two standard ends.**  If the state of a stated tangle is a state `E` of
ends outside the box of a half-disc chart together with the two standard ends `upperEnd` and
`lowerEnd` in the chart, with some labels, then the same bands with the state `E` and any other
two labels on these two ends form a stated tangle. -/
theorem StatedTangle.exists_addEnds_relabel {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {L : Type*} (T : StatedTangle I (I.boundary S) L)
    {E : L → Set (S × ℝ)} {μ ν : L}
    (hE : T.1.2 = addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν)
    (hEout : ∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) (μ' ν' : L) :
    ∃ T' : StatedTangle I (I.boundary S) L, T'.1.1 = T.1.1 ∧
      T'.1.2 = addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ' ν' := by
  classical
  obtain ⟨n, m, c, a, σ, hp, hB, hst⟩ := T.2
  have hlow : lowerEnd =
      {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 = 0 ∧ p.1.1 1 = 1 ∧ |p.2 - 0| ≤ 1 / 4} := by
    ext p
    simp
  have hst' : bandEnds a σ =
      addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν := hst.symm.trans hE
  have hUsub : ∀ e, (endSegment a e ∩ Prod.map ψ f '' upperEnd).Nonempty →
      endSegment a e ⊆ Prod.map ψ f '' upperEnd := fun e he =>
    hp.endSegment_subset_of_addEnds hψ hf (y := -1) (z := 1) (V := lowerEnd) (by norm_num)
      (by norm_num) (Or.inl hst') hEout
      (fun p hp => ⟨fun k => by
        fin_cases k
        · simp only [Fin.zero_eta]; rw [hp.1]; norm_num
        · simp only [Fin.mk_one]; rw [hp.2.1]; norm_num, by rw [hp.2.1]; norm_num⟩) he
  have hVsub : ∀ e, (endSegment a e ∩ Prod.map ψ f '' lowerEnd).Nonempty →
      endSegment a e ⊆ Prod.map ψ f '' lowerEnd := by
    intro e he
    rw [hlow] at he ⊢
    refine hp.endSegment_subset_of_addEnds hψ hf (y := 1) (z := 0) (V := upperEnd) (by norm_num)
      (by norm_num) (Or.inr (by rw [← hlow]; exact hst')) hEout
      (fun p hp => ⟨fun k => ?_, by rw [hp.2.1]; norm_num⟩) he
    fin_cases k
    · simp only [Fin.zero_eta]; rw [hp.1]; norm_num
    · simp only [Fin.mk_one]; rw [hp.2.1]; norm_num
  have hUbox : Prod.map ψ f '' upperEnd ⊆ Prod.map ψ f '' standardHalfBall := by
    refine image_mono fun p hp => ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simp only [Fin.zero_eta]; rw [hp.1]; norm_num
      · simp only [Fin.mk_one]; rw [hp.2.1]; norm_num
    · have := abs_le.1 hp.2.2
      exact ⟨by linarith, by linarith⟩
  have hVbox : Prod.map ψ f '' lowerEnd ⊆ Prod.map ψ f '' standardHalfBall := by
    refine image_mono fun p hp => ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simp only [Fin.zero_eta]; rw [hp.1]; norm_num
      · simp only [Fin.mk_one]; rw [hp.2.1]; norm_num
    · have := abs_le.1 hp.2.2
      exact ⟨by linarith, by linarith⟩
  have hUV : Disjoint (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨y, k⟩, hy, rfl⟩ ⟨⟨y', k'⟩, hy', h⟩
    have h1 : ψ y' = ψ y := congrArg Prod.fst h
    have h2 : y' = y := by
      refine hψ.2.2.1 (fun k => ?_) (fun k => ?_) h1
      · fin_cases k
        · simp only [Fin.zero_eta]; rw [hy'.1]; norm_num
        · simp only [Fin.mk_one]; rw [hy'.2.1]; norm_num
      · fin_cases k
        · simp only [Fin.zero_eta]; rw [hy.1]; norm_num
        · simp only [Fin.mk_one]; rw [hy.2.1]; norm_num
    have h3 := hy'.2.1
    rw [h2, hy.2.1] at h3
    norm_num at h3
  set σ' : Fin m → Bool → L := fun j b =>
    if (endSegment a (j, b) ∩ Prod.map ψ f '' upperEnd).Nonempty then μ'
    else if (endSegment a (j, b) ∩ Prod.map ψ f '' lowerEnd).Nonempty then ν' else σ j b
    with hσ'
  refine ⟨⟨(T.1.1, bandEnds a σ'), n, m, c, a, σ', hp, hB, rfl⟩, rfl, ?_⟩
  funext l
  ext p
  show p ∈ bandEnds a σ' l ↔ _
  rw [mem_bandEnds_iff]
  constructor
  · rintro ⟨e, hl, s, hs, rfl⟩
    have hq : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
    by_cases h1 : (endSegment a e ∩ Prod.map ψ f '' upperEnd).Nonempty
    · have hl' : μ' = l := by
        rw [hσ'] at hl
        simpa [h1] using hl
      exact Or.inl (Or.inr ⟨hUsub e h1 hq, hl'⟩)
    · by_cases h2 : (endSegment a e ∩ Prod.map ψ f '' lowerEnd).Nonempty
      · have hl' : ν' = l := by
          rw [hσ'] at hl
          simpa [h1, h2] using hl
        exact Or.inr ⟨hVsub e h2 hq, hl'⟩
      · have hl' : σ e.1 e.2 = l := by
          rw [hσ'] at hl
          simpa [h1, h2] using hl
        have hq1 : a e.1 (endParam e.2, s) ∈ bandEnds a σ l :=
          mem_bandEnds_iff.2 ⟨e, hl', s, hs, rfl⟩
        rw [hst'] at hq1
        rcases hq1 with (hq1 | hq1) | hq1
        · exact Or.inl (Or.inl hq1)
        · exact absurd ⟨_, hq, hq1.1⟩ h1
        · exact absurd ⟨_, hq, hq1.1⟩ h2
  · rintro ((hp1 | ⟨hp1, rfl⟩) | ⟨hp1, rfl⟩)
    · have h0 : p ∈ bandEnds a σ l := by
        rw [hst']
        exact Or.inl (Or.inl hp1)
      obtain ⟨e, hσ, s, hs, rfl⟩ := mem_bandEnds_iff.1 h0
      have hq : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
      have h1 : ¬(endSegment a e ∩ Prod.map ψ f '' upperEnd).Nonempty := fun h =>
        Set.disjoint_left.1 (hEout l) hp1 (hUbox (hUsub e h hq))
      have h2 : ¬(endSegment a e ∩ Prod.map ψ f '' lowerEnd).Nonempty := fun h =>
        Set.disjoint_left.1 (hEout l) hp1 (hVbox (hVsub e h hq))
      refine ⟨e, ?_, s, hs, rfl⟩
      rw [hσ']
      simpa [h1, h2] using hσ
    · have h0 : p ∈ bandEnds a σ μ := by
        rw [hst']
        exact Or.inl (Or.inr ⟨hp1, rfl⟩)
      obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 h0
      have hq : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
      have h1 : (endSegment a e ∩ Prod.map ψ f '' upperEnd).Nonempty := ⟨_, hq, hp1⟩
      refine ⟨e, ?_, s, hs, rfl⟩
      rw [hσ']
      simp [h1]
    · have h0 : p ∈ bandEnds a σ ν := by
        rw [hst']
        exact Or.inr ⟨hp1, rfl⟩
      obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 h0
      have hq : a e.1 (endParam e.2, s) ∈ endSegment a e := ⟨s, hs, rfl⟩
      have h1 : ¬(endSegment a e ∩ Prod.map ψ f '' upperEnd).Nonempty := fun h =>
        Set.disjoint_left.1 hUV (hUsub e h hq) hp1
      have h2 : (endSegment a e ∩ Prod.map ψ f '' lowerEnd).Nonempty := ⟨_, hq, hp1⟩
      refine ⟨e, ?_, s, hs, rfl⟩
      rw [hσ']
      simp [h1, h2]

end Skein
