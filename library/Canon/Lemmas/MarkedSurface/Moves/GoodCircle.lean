/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.Moves.TransverseFamily
import Canon.Lemmas.MarkedSurface.Parallel.BridgeRegion

/-!
# The good circle around a segment of the real axis

Let `A i` be finitely many closed subsets of the plane, and suppose that arcs in general
position with all of them exist in the connected open subsets of an open set `V`: two points off
the sets are joined, in a given connected open subset of `V`, by an arc which meets each `A i`
in finitely many points, where the arc and the set cross (the transverse arc lemma for the
family).  Then every segment `[a, b]` of the real axis in `V` whose end points are off the sets
lies in the closed domain of a Jordan curve in `V` which meets the real axis exactly in `a` and
`b`, is a vertical segment near each of the two points, and meets each `A i` only in finitely
many crossings.

The curve consists of the vertical segments of half height `ρ` through `a` and `b` and of two
bridges, one on each side of the real axis: a bridge is an arc of the transverse arc lemma in
the open half rectangle over the segment, cut down between its last point on a short horizontal
segment at `a` and its next point on a short horizontal segment at `b`, and continued by the
parts of these segments up to the vertical lines.  The squares of half side `ρ` at `a` and `b`
miss the sets `A i`, so the curve meets them on the two arcs only.

## Main results

* `Jordan.exists_Ioo_forall_notMem`: a path from a closed set to a disjoint closed set has a
  piece which meets them exactly in its two end points.
* `MarkedSurface.exists_isArc_bridge`: the bridge.
* `MarkedSurface.exists_isJordanCurve_transverse_family_of`: the good circle, from transverse arcs.
* `MarkedSurface.exists_isJordanCurve_transverse_family`: the good circle for finitely many closed
  sets which are locally a line or a cross.
-/

open Set Metric Topology

namespace Jordan

/-- The points of the horizontal segment at the height `y` between the real parts `x₁` and
`x₂`. -/
theorem mem_image_vertical_left {y x₁ x₂ : ℝ} {z : ℂ} :
    z ∈ (fun x => vertical x y) '' Icc x₁ x₂ ↔ z.im = y ∧ x₁ ≤ z.re ∧ z.re ≤ x₂ := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z.re, ⟨h2, h3⟩, by rw [← h1]; exact vertical_re_im z⟩

/-- The points of the vertical segment with the real part `a` between the heights `t₁` and
`t₂`. -/
theorem mem_image_vertical {a t₁ t₂ : ℝ} {z : ℂ} :
    z ∈ vertical a '' Icc t₁ t₂ ↔ z.re = a ∧ t₁ ≤ z.im ∧ z.im ≤ t₂ := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z.im, ⟨h2, h3⟩, by rw [← h1]; exact vertical_re_im z⟩

/-- A horizontal segment is an arc. -/
theorem isArc_horizontal_Icc (y : ℝ) {x₁ x₂ : ℝ} (h : x₁ < x₂) :
    IsArc ((fun x => vertical x y) '' Icc x₁ x₂) (vertical x₁ y) (vertical x₂ y) := by
  refine IsArc.of_Icc h (γ := fun x => vertical x y) ?_ ?_
  · have : Continuous fun x : ℝ => vertical x y := by
      unfold vertical
      fun_prop
    exact this.continuousOn
  · intro s _ t _ hst
    simpa using congrArg Complex.re hst

/-- **Cutting an arc down between two closed sets.**  A path on `[0, 1]` which starts in the
closed set `F₁` and ends in the closed set `F₂`, disjoint from `F₁`, has a piece between two
times `s₁ < s₂` which starts in `F₁`, ends in `F₂`, and misses both sets in between. -/
theorem exists_Ioo_forall_notMem {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc 0 1)) {F₁ F₂ : Set X} (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂)
    (hd : Disjoint F₁ F₂) (h0 : γ 0 ∈ F₁) (h1 : γ 1 ∈ F₂) :
    ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 1 ∧ γ s₁ ∈ F₁ ∧ γ s₂ ∈ F₂ ∧
      ∀ s ∈ Ioo s₁ s₂, γ s ∉ F₁ ∧ γ s ∉ F₂ := by
  -- the first time in `F₂`
  have hT₂ : IsClosed (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₂) :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc hF₂
  have hT₂ne : (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₂).Nonempty := ⟨1, right_mem_Icc.2 zero_le_one, h1⟩
  have hT₂b : BddBelow (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₂) := ⟨0, fun t ht => ht.1.1⟩
  have hm₂ := hT₂.csInf_mem hT₂ne hT₂b
  set s₂ := sInf (Icc (0 : ℝ) 1 ∩ γ ⁻¹' F₂) with hs₂
  -- the last time in `F₁` before it
  have hsub : Icc (0 : ℝ) s₂ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hm₂.1.2
  have hT₁ : IsClosed (Icc (0 : ℝ) s₂ ∩ γ ⁻¹' F₁) :=
    (hγ.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hF₁
  have hT₁ne : (Icc (0 : ℝ) s₂ ∩ γ ⁻¹' F₁).Nonempty := ⟨0, left_mem_Icc.2 hm₂.1.1, h0⟩
  have hT₁b : BddAbove (Icc (0 : ℝ) s₂ ∩ γ ⁻¹' F₁) := ⟨s₂, fun t ht => ht.1.2⟩
  have hm₁ := hT₁.csSup_mem hT₁ne hT₁b
  set s₁ := sSup (Icc (0 : ℝ) s₂ ∩ γ ⁻¹' F₁) with hs₁
  have hne : s₁ ≠ s₂ := fun h => hd.le_bot ⟨hm₁.2, by rw [h]; exact hm₂.2⟩
  refine ⟨s₁, s₂, hm₁.1.1, lt_of_le_of_ne hm₁.1.2 hne, hm₂.1.2, hm₁.2, hm₂.2,
    fun s hs => ⟨?_, ?_⟩⟩
  · intro hF
    have : s ≤ s₁ := le_csSup hT₁b ⟨⟨hm₁.1.1.trans hs.1.le, hs.2.le⟩, hF⟩
    exact absurd hs.1 (not_lt.2 this)
  · intro hF
    have : s₂ ≤ s := csInf_le hT₂b ⟨⟨hm₁.1.1.trans hs.1.le, hs.2.le.trans hm₂.1.2⟩, hF⟩
    exact absurd hs.2 (not_lt.2 this)

/-- The points of a segment of the real axis. -/
theorem mem_segment_ofReal {a b : ℝ} (hab : a ≤ b) {z : ℂ} :
    z ∈ segment ℝ (a : ℂ) b ↔ z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b := by
  have h : segment ℝ (a : ℂ) b = Complex.ofRealCLM '' Icc a b := by
    rw [← segment_eq_Icc hab]
    exact (image_segment ℝ Complex.ofRealCLM.toAffineMap a b).symm
  rw [h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · rintro ⟨h1, h2, h3⟩
    exact ⟨z.re, ⟨h2, h3⟩, Complex.ext (by simp) (by simp [h1])⟩

end Jordan

namespace MarkedSurface

open Jordan

variable {ι : Type*} {A : ι → Set ℂ}

/-- **A bridge over the segment.**  Let the squares of half side `ρ` around `a` and `b` miss
all sets `A i`, and let arcs in general position with the `A i` exist in the open half
rectangle of the side `σ = ±1` of the real axis.  Then the two points at the height `σ ρ` over
`a` and `b` are joined by an arc which lies over `[a, b]` on the side `σ`, below the height
`η`, meets the vertical lines through `a` and `b` in its end points only, and meets each `A i`
in finitely many points, where they cross. -/
theorem exists_isArc_bridge {a b ρ η σ : ℝ} (hρ : 0 < ρ) (hρη : ρ < η) (hab : a + 2 * ρ < b)
    (hσ : σ = 1 ∨ σ = -1)
    (harc : ∀ p q : ℂ, p ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < σ * z.im ∧ σ * z.im < η} →
      q ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < σ * z.im ∧ σ * z.im < η} → p ≠ q →
      (∀ i, p ∉ A i) → (∀ i, q ∉ A i) →
      ∃ Γ : Set ℂ, IsArc Γ p q ∧
        Γ ⊆ {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < σ * z.im ∧ σ * z.im < η} ∧
        ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z)
    (hQa : ∀ i, ∀ z ∈ A i, ρ < |z.re - a| ∨ ρ < |z.im|)
    (hQb : ∀ i, ∀ z ∈ A i, ρ < |z.re - b| ∨ ρ < |z.im|) :
    ∃ U : Set ℂ, IsArc U (vertical a (σ * ρ)) (vertical b (σ * ρ)) ∧
      (∀ z ∈ U, a ≤ z.re ∧ z.re ≤ b ∧ 0 < σ * z.im ∧ σ * z.im < η) ∧
      (∀ z ∈ U, z.re = a → z = vertical a (σ * ρ)) ∧
      (∀ z ∈ U, z.re = b → z = vertical b (σ * ρ)) ∧
      ∀ i, (U ∩ A i).Finite ∧ ∀ z ∈ U ∩ A i, CrossesAt U (A i) z := by
  have hσσ : σ * (σ * ρ) = ρ := by
    rcases hσ with rfl | rfl <;> ring
  have habs : |σ * ρ| = ρ := by
    rcases hσ with rfl | rfl
    · rw [one_mul, abs_of_pos hρ]
    · rw [neg_one_mul, abs_neg, abs_of_pos hρ]
  set Ω : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < σ * z.im ∧ σ * z.im < η} with hΩ
  set p : ℂ := vertical (a + ρ) (σ * ρ) with hp
  set q : ℂ := vertical (b - ρ) (σ * ρ) with hq
  have hpΩ : p ∈ Ω := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hp, vertical_re, vertical_im, hσσ] <;> linarith
  have hqΩ : q ∈ Ω := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hq, vertical_re, vertical_im, hσσ] <;> linarith
  have hpq : p ≠ q := by
    intro h
    have := congrArg Complex.re h
    simp only [hp, hq, vertical_re] at this
    linarith
  -- the two horizontal pieces miss the sets `A i`
  set F₁ : Set ℂ := (fun x => vertical x (σ * ρ)) '' Icc a (a + ρ) with hF₁
  set F₂ : Set ℂ := (fun x => vertical x (σ * ρ)) '' Icc (b - ρ) b with hF₂
  have hF₁A : ∀ i, ∀ z ∈ F₁, z ∉ A i := by
    intro i z hz hzA
    obtain ⟨h1, h2, h3⟩ := mem_image_vertical_left.1 hz
    rcases hQa i z hzA with h | h
    · rw [abs_of_nonneg (by linarith)] at h
      linarith
    · rw [h1, habs] at h
      exact lt_irrefl _ h
  have hF₂A : ∀ i, ∀ z ∈ F₂, z ∉ A i := by
    intro i z hz hzA
    obtain ⟨h1, h2, h3⟩ := mem_image_vertical_left.1 hz
    rcases hQb i z hzA with h | h
    · rw [abs_of_nonpos (by linarith)] at h
      linarith
    · rw [h1, habs] at h
      exact lt_irrefl _ h
  have hpF₁ : p ∈ F₁ :=
    mem_image_vertical_left.2 ⟨by simp [hp], by simp [hp]; linarith, by simp [hp]⟩
  have hqF₂ : q ∈ F₂ :=
    mem_image_vertical_left.2 ⟨by simp [hq], by simp [hq], by simp [hq]; linarith⟩
  have hF₁c : IsClosed F₁ :=
    (isArc_horizontal_Icc (σ * ρ) (by linarith : a < a + ρ)).isClosed
  have hF₂c : IsClosed F₂ :=
    (isArc_horizontal_Icc (σ * ρ) (by linarith : b - ρ < b)).isClosed
  have hF₁₂ : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨-, -, h3⟩ := mem_image_vertical_left.1 hz₁
    obtain ⟨-, h2, -⟩ := mem_image_vertical_left.1 hz₂
    linarith
  -- the arc in the open half rectangle, and its piece between the two horizontal pieces
  obtain ⟨Γ, hΓ, hΓΩ, hΓA⟩ := harc p q hpΩ hqΩ hpq (fun i => hF₁A i p hpF₁)
    (fun i => hF₂A i q hqF₂)
  obtain ⟨γ, hγc, hγinj, rfl, hγ0, hγ1⟩ := hΓ
  obtain ⟨s₁, s₂, hs₁0, hs₁₂, hs₂1, hs₁F, hs₂F, hbetween⟩ :=
    exists_Ioo_forall_notMem hγc hF₁c hF₂c hF₁₂ (hγ0 ▸ hpF₁) (hγ1 ▸ hqF₂)
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁0, (hs₁₂.trans_le hs₂1).le⟩
  have hs₂I : s₂ ∈ Icc (0 : ℝ) 1 := ⟨hs₁0.trans hs₁₂.le, hs₂1⟩
  have hsub : Icc s₁ s₂ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs₁0 hs₂1
  obtain ⟨hp'im, hp're, hp're'⟩ := mem_image_vertical_left.1 hs₁F
  obtain ⟨hq'im, hq're, hq're'⟩ := mem_image_vertical_left.1 hs₂F
  have hp'Ω : γ s₁ ∈ Ω := hΓΩ (mem_image_of_mem γ hs₁I)
  have hq'Ω : γ s₂ ∈ Ω := hΓΩ (mem_image_of_mem γ hs₂I)
  have hp'v : vertical (γ s₁).re (σ * ρ) = γ s₁ := by rw [← hp'im]; exact vertical_re_im _
  have hq'v : vertical (γ s₂).re (σ * ρ) = γ s₂ := by rw [← hq'im]; exact vertical_re_im _
  -- the three pieces of the bridge
  set H₁ : Set ℂ := (fun x => vertical x (σ * ρ)) '' Icc a (γ s₁).re with hH₁
  set Γ' : Set ℂ := γ '' Icc s₁ s₂ with hΓ'
  set H₂ : Set ℂ := (fun x => vertical x (σ * ρ)) '' Icc (γ s₂).re b with hH₂
  have hH₁F : H₁ ⊆ F₁ := image_mono (Icc_subset_Icc le_rfl hp're')
  have hH₂F : H₂ ⊆ F₂ := image_mono (Icc_subset_Icc hq're le_rfl)
  have hH₁arc : IsArc H₁ (vertical a (σ * ρ)) (γ s₁) := by
    have := isArc_horizontal_Icc (σ * ρ) hp'Ω.1
    rwa [hp'v] at this
  have hH₂arc : IsArc H₂ (γ s₂) (vertical b (σ * ρ)) := by
    have := isArc_horizontal_Icc (σ * ρ) hq'Ω.2.1
    rwa [hq'v] at this
  have hΓ'arc : IsArc Γ' (γ s₁) (γ s₂) :=
    IsArc.of_Icc hs₁₂ (hγc.mono hsub) (hγinj.mono hsub)
  have hΓ'F₁ : Γ' ∩ F₁ = {γ s₁} := by
    ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hz⟩
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [mem_singleton_iff, h]
      · rcases eq_or_lt_of_le hs.2 with h' | h'
        · rw [h'] at hz
          exact absurd hs₂F (Set.disjoint_left.1 hF₁₂ hz)
        · exact absurd hz (hbetween s ⟨h, h'⟩).1
    · rintro rfl
      exact ⟨mem_image_of_mem γ (left_mem_Icc.2 hs₁₂.le), hs₁F⟩
  have hΓ'F₂ : Γ' ∩ F₂ = {γ s₂} := by
    ext z
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hz⟩
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [mem_singleton_iff, h]
      · rcases eq_or_lt_of_le hs.1 with h' | h'
        · rw [← h'] at hz
          exact absurd hz (Set.disjoint_left.1 hF₁₂ hs₁F)
        · exact absurd hz (hbetween s ⟨h', h⟩).2
    · rintro rfl
      exact ⟨mem_image_of_mem γ (right_mem_Icc.2 hs₁₂.le), hs₂F⟩
  have h1 : H₁ ∩ Γ' = {γ s₁} := by
    apply Subset.antisymm
    · rintro z ⟨hz₁, hz₂⟩
      exact hΓ'F₁ ▸ ⟨hz₂, hH₁F hz₁⟩
    · rintro z rfl
      exact ⟨hH₁arc.right_mem, hΓ'arc.left_mem⟩
  have h2 : (H₁ ∪ Γ') ∩ H₂ = {γ s₂} := by
    apply Subset.antisymm
    · rintro z ⟨hz₁ | hz₁, hz₂⟩
      · exact absurd (hH₂F hz₂) (Set.disjoint_left.1 hF₁₂ (hH₁F hz₁))
      · exact hΓ'F₂ ▸ ⟨hz₁, hH₂F hz₂⟩
    · rintro z rfl
      exact ⟨Or.inr hΓ'arc.right_mem, hH₂arc.left_mem⟩
  have hU : IsArc ((H₁ ∪ Γ') ∪ H₂) (vertical a (σ * ρ)) (vertical b (σ * ρ)) :=
    (hH₁arc.union hΓ'arc h1).union hH₂arc h2
  have hΓ'Γ : Γ' ⊆ γ '' Icc 0 1 := image_mono hsub
  refine ⟨(H₁ ∪ Γ') ∪ H₂, hU, ?_, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · rintro z ((hz | hz) | hz)
    · obtain ⟨e1, e2, e3⟩ := mem_image_vertical_left.1 hz
      refine ⟨e2, by linarith [hp'Ω.2.1], ?_, ?_⟩ <;> rw [e1, hσσ] <;> linarith
    · obtain ⟨e1, e2, e3, e4⟩ := hΓΩ (hΓ'Γ hz)
      exact ⟨e1.le, e2.le, e3, e4⟩
    · obtain ⟨e1, e2, e3⟩ := mem_image_vertical_left.1 hz
      refine ⟨by linarith [hq'Ω.1], e3, ?_, ?_⟩ <;> rw [e1, hσσ] <;> linarith
  · rintro z ((hz | hz) | hz) hza
    · obtain ⟨e1, -, -⟩ := mem_image_vertical_left.1 hz
      rw [← hza, ← e1]
      exact (vertical_re_im z).symm
    · exact absurd hza (hΓΩ (hΓ'Γ hz)).1.ne'
    · obtain ⟨-, e2, -⟩ := mem_image_vertical_left.1 hz
      linarith [hq'Ω.1]
  · rintro z ((hz | hz) | hz) hzb
    · obtain ⟨-, -, e3⟩ := mem_image_vertical_left.1 hz
      linarith [hp'Ω.2.1]
    · exact absurd hzb (hΓΩ (hΓ'Γ hz)).2.1.ne
    · obtain ⟨e1, -, -⟩ := mem_image_vertical_left.1 hz
      rw [← hzb, ← e1]
      exact (vertical_re_im z).symm
  · refine (hΓA i).1.subset ?_
    rintro z ⟨(hz | hz) | hz, hzA⟩
    · exact absurd hzA (hF₁A i z (hH₁F hz))
    · exact ⟨hΓ'Γ hz, hzA⟩
    · exact absurd hzA (hF₂A i z (hH₂F hz))
  · rintro z ⟨hzU, hzA⟩
    have hzΓ' : z ∈ Γ' := by
      rcases hzU with (hz | hz) | hz
      · exact absurd hzA (hF₁A i z (hH₁F hz))
      · exact hz
      · exact absurd hzA (hF₂A i z (hH₂F hz))
    have hzF₁ : z ∉ F₁ := fun h => hF₁A i z h hzA
    have hzF₂ : z ∉ F₂ := fun h => hF₂A i z h hzA
    obtain ⟨s, hs, rfl⟩ := hzΓ'
    have hs₁ne : s ≠ s₁ := fun h => hzF₁ (h ▸ hs₁F)
    have hs₂ne : s ≠ s₂ := fun h => hzF₂ (h ▸ hs₂F)
    have hsI : s ∈ Icc (0 : ℝ) 1 := hsub hs
    -- the neighbourhood on which the bridge is the arc
    set C : Set ℂ := γ '' (Icc 0 s₁ ∪ Icc s₂ 1) with hC
    have hCsub : Icc 0 s₁ ∪ Icc s₂ 1 ⊆ Icc (0 : ℝ) 1 :=
      union_subset (Icc_subset_Icc le_rfl hs₁I.2) (Icc_subset_Icc hs₂I.1 le_rfl)
    have hCc : IsClosed C :=
      ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hγc.mono hCsub)).isClosed
    have hN : IsOpen (C ∪ F₁ ∪ F₂)ᶜ := ((hCc.union hF₁c).union hF₂c).isOpen_compl
    have hzN : γ s ∈ (C ∪ F₁ ∪ F₂)ᶜ := by
      rintro ((⟨t, ht, hts⟩ | h) | h)
      · have := hγinj (hCsub ht) hsI hts
        rw [this] at ht
        rcases ht with ht | ht
        · exact hs₁ne (le_antisymm ht.2 hs.1)
        · exact hs₂ne (le_antisymm hs.2 ht.1)
      · exact hzF₁ h
      · exact hzF₂ h
    refine ((hΓA i).2 (γ s) ⟨mem_image_of_mem γ hsI, hzA⟩).of_inter_eq hN hzN ?_ rfl
    ext w
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hwN⟩
      refine ⟨Or.inl (Or.inr ⟨t, ⟨?_, ?_⟩, rfl⟩), hwN⟩
      · by_contra hlt
        exact hwN (Or.inl (Or.inl ⟨t, Or.inl ⟨ht.1, (not_le.1 hlt).le⟩, rfl⟩))
      · by_contra hlt
        exact hwN (Or.inl (Or.inl ⟨t, Or.inr ⟨(not_le.1 hlt).le, ht.2⟩, rfl⟩))
    · rintro ⟨(hw | hw) | hw, hwN⟩
      · exact absurd (Or.inl (Or.inr (hH₁F hw))) hwN
      · exact ⟨hΓ'Γ hw, hwN⟩
      · exact absurd (Or.inr (hH₂F hw)) hwN

/-- The open half rectangle over the segment `[a, b]` on the side `σ` of the real axis. -/
theorem isOpen_halfRectangle (a b η σ : ℝ) :
    IsOpen {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < σ * z.im ∧ σ * z.im < η} := by
  have h1 : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | z.re < b} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | 0 < σ * z.im} :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have h4 : IsOpen {z : ℂ | σ * z.im < η} :=
    isOpen_lt (continuous_const.mul Complex.continuous_im) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- The open half rectangle is convex. -/
theorem convex_halfRectangle (a b η σ : ℝ) :
    Convex ℝ {z : ℂ | a < z.re ∧ z.re < b ∧ 0 < σ * z.im ∧ σ * z.im < η} := by
  have h3 : Convex ℝ {z : ℂ | 0 < σ * z.im} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (σ • Complex.imLm)
  have h4 : Convex ℝ {z : ℂ | σ * z.im < η} :=
    (convex_Iio η).linear_preimage (σ • Complex.imLm)
  exact (convex_halfSpace_re_gt a).inter ((convex_halfSpace_re_lt b).inter (h3.inter h4))

/-- **The good circle, from transverse arcs.**  Let arcs in general position with the closed
sets `A i` exist in the connected open subsets of the open set `V` (this is the transverse arc
lemma for the family).  Around a segment `[a, b]` of the real axis in `V` whose end points are
off all `A i` there is a Jordan curve in `V` that meets the real axis exactly in `a` and `b`,
is a vertical segment near each of them, and meets each `A i` only in finitely many crossings;
the segment lies in its closed domain. -/
theorem exists_isJordanCurve_transverse_family_of [Finite ι] {V : Set ℂ} (hV : IsOpen V)
    (hA : ∀ i, IsClosed (A i))
    (harc : ∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω → Ω ⊆ V → ∀ p q : ℂ, p ∈ Ω → q ∈ Ω → p ≠ q →
      (∀ i, p ∉ A i) → (∀ i, q ∉ A i) →
      ∃ Γ : Set ℂ, IsArc Γ p q ∧ Γ ⊆ Ω ∧
        ∀ i, (Γ ∩ A i).Finite ∧ ∀ z ∈ Γ ∩ A i, CrossesAt Γ (A i) z)
    {a b : ℝ} (hab : a < b) (hseg : segment ℝ (a : ℂ) b ⊆ V)
    (haA : ∀ i, (a : ℂ) ∉ A i) (hbA : ∀ i, (b : ℂ) ∉ A i) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ cell J ⊆ V ∧
      J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} ∧ segment ℝ (a : ℂ) b ⊆ cell J ∧
      (∃ r > 0, J ∩ ball (a : ℂ) r = {z | z.re = a} ∩ ball (a : ℂ) r ∧
        J ∩ ball (b : ℂ) r = {z | z.re = b} ∩ ball (b : ℂ) r) ∧
      ∀ i, (J ∩ A i).Finite ∧ ∀ z ∈ J ∩ A i, CrossesAt J (A i) z := by
  -- a rectangle around the segment inside `V`
  have hsegc : IsCompact (segment ℝ (a : ℂ) b) := by
    have h : segment ℝ (a : ℂ) b = Complex.ofRealCLM '' Icc a b := by
      rw [← segment_eq_Icc hab.le]
      exact (image_segment ℝ Complex.ofRealCLM.toAffineMap a b).symm
    rw [h]
    exact isCompact_Icc.image Complex.ofRealCLM.continuous
  obtain ⟨δ, hδ, hthick⟩ := hsegc.exists_thickening_subset_open hV hseg
  have hrect : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → |z.im| < δ → z ∈ V := by
    intro z h1 h2 h3
    refine hthick (mem_thickening_iff.2 ⟨(z.re : ℂ), ?_, ?_⟩)
    · exact (mem_segment_ofReal hab.le).2 ⟨by simp, by simpa using h1, by simpa using h2⟩
    · have h4 : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, h4, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      exact h3
  -- balls around the end points which miss the sets `A i`
  have hUc : IsClosed (⋃ i, A i) := isClosed_iUnion_of_finite hA
  have haU : (a : ℂ) ∈ (⋃ i, A i)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact haA
  have hbU : (b : ℂ) ∈ (⋃ i, A i)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact hbA
  obtain ⟨εa, hεa, hballa⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl _ haU
  obtain ⟨εb, hεb, hballb⟩ := Metric.isOpen_iff.1 hUc.isOpen_compl _ hbU
  -- the size of the squares
  obtain ⟨ρ, hρ, hρδ, hρab, hρa, hρb⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < δ ∧ a + 2 * ρ < b ∧
      2 * ρ < εa ∧ 2 * ρ < εb := by
    refine ⟨min (min (δ / 4) ((b - a) / 4)) (min (εa / 4) (εb / 4)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    · have := (min_le_left (min (δ / 4) ((b - a) / 4)) (min (εa / 4) (εb / 4))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_left (min (δ / 4) ((b - a) / 4)) (min (εa / 4) (εb / 4))).trans
        (min_le_right _ _)
      linarith
    · have := (min_le_right (min (δ / 4) ((b - a) / 4)) (min (εa / 4) (εb / 4))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_right (min (δ / 4) ((b - a) / 4)) (min (εa / 4) (εb / 4))).trans
        (min_le_right _ _)
      linarith
  set η : ℝ := 2 * ρ with hη
  have hQ : ∀ (c : ℝ) (ε : ℝ), 2 * ρ < ε → ball (c : ℂ) ε ⊆ (⋃ i, A i)ᶜ →
      ∀ i, ∀ z ∈ A i, ρ < |z.re - c| ∨ ρ < |z.im| := by
    intro c ε hε hball i z hz
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    have h1 : dist z (c : ℂ) < ε := by
      rw [dist_eq_norm]
      have h2 := Complex.norm_le_abs_re_add_abs_im (z - (c : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at h2
      linarith [hcon.1, hcon.2]
    exact hball (mem_ball.2 h1) (mem_iUnion.2 ⟨i, hz⟩)
  have hQa := hQ a εa hρa hballa
  have hQb := hQ b εb hρb hballb
  -- the two bridges
  have hbridge : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ U : Set ℂ, IsArc U (vertical a (σ * ρ)) (vertical b (σ * ρ)) ∧
        (∀ z ∈ U, a ≤ z.re ∧ z.re ≤ b ∧ 0 < σ * z.im ∧ σ * z.im < η) ∧
        (∀ z ∈ U, z.re = a → z = vertical a (σ * ρ)) ∧
        (∀ z ∈ U, z.re = b → z = vertical b (σ * ρ)) ∧
        ∀ i, (U ∩ A i).Finite ∧ ∀ z ∈ U ∩ A i, CrossesAt U (A i) z := by
    intro σ hσ
    refine exists_isArc_bridge hρ (by linarith) hρab hσ (fun p q hp hq hpq hpA hqA => ?_)
      hQa hQb
    refine harc _ (isOpen_halfRectangle a b η σ)
      ⟨⟨p, hp⟩, (convex_halfRectangle a b η σ).isPreconnected⟩ (fun z hz => ?_) p q hp hq hpq
      hpA hqA
    refine hrect z hz.1.le hz.2.1.le ?_
    have h1 : |z.im| = |σ * z.im| := by
      rcases hσ with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, abs_neg]
    rw [h1, abs_of_pos hz.2.2.1]
    linarith [hz.2.2.2]
  obtain ⟨U₁, hU₁, hU₁c, hU₁a, hU₁b, hU₁A⟩ := hbridge 1 (Or.inl rfl)
  obtain ⟨U₂, hU₂, hU₂c, hU₂a, hU₂b, hU₂A⟩ := hbridge (-1) (Or.inr rfl)
  rw [one_mul] at hU₁ hU₁a hU₁b
  rw [neg_one_mul] at hU₂ hU₂a hU₂b
  have hU₁im : ∀ z ∈ U₁, 0 < z.im ∧ z.im < η := fun z hz => by
    have := hU₁c z hz
    rw [one_mul] at this
    exact this.2.2
  have hU₂im : ∀ z ∈ U₂, z.im < 0 ∧ -η < z.im := fun z hz => by
    have := hU₂c z hz
    rw [neg_one_mul] at this
    exact ⟨by linarith [this.2.2.1], by linarith [this.2.2.2]⟩
  -- the two vertical segments
  set Va : Set ℂ := vertical a '' Icc (-ρ) ρ with hVa
  set Vb : Set ℂ := vertical b '' Icc (-ρ) ρ with hVb
  have hVaarc : IsArc Va (vertical a (-ρ)) (vertical a ρ) :=
    isArc_vertical_Icc a (by linarith)
  have hVbarc : IsArc Vb (vertical b (-ρ)) (vertical b ρ) :=
    isArc_vertical_Icc b (by linarith)
  have hVaA : ∀ i, ∀ z ∈ Va, z ∉ A i := by
    intro i z hz hzA
    obtain ⟨e1, e2, e3⟩ := mem_image_vertical.1 hz
    rcases hQa i z hzA with h | h
    · rw [e1, sub_self, abs_zero] at h
      linarith
    · exact absurd (abs_le.2 ⟨e2, e3⟩) (not_le.2 h)
  have hVbA : ∀ i, ∀ z ∈ Vb, z ∉ A i := by
    intro i z hz hzA
    obtain ⟨e1, e2, e3⟩ := mem_image_vertical.1 hz
    rcases hQb i z hzA with h | h
    · rw [e1, sub_self, abs_zero] at h
      linarith
    · exact absurd (abs_le.2 ⟨e2, e3⟩) (not_le.2 h)
  -- the curve
  have i1 : Va ∩ U₁ = {vertical a ρ} := by
    apply Subset.antisymm
    · rintro z ⟨hz₁, hz₂⟩
      exact hU₁a z hz₂ (mem_image_vertical.1 hz₁).1
    · rintro z rfl
      exact ⟨hVaarc.right_mem, hU₁.left_mem⟩
  have arcA : IsArc (Va ∪ U₁) (vertical a (-ρ)) (vertical b ρ) := hVaarc.union hU₁ i1
  have i2 : (Va ∪ U₁) ∩ Vb = {vertical b ρ} := by
    apply Subset.antisymm
    · rintro z ⟨hz₁ | hz₁, hz₂⟩
      · have e1 := (mem_image_vertical.1 hz₁).1
        have e2 := (mem_image_vertical.1 hz₂).1
        linarith
      · exact hU₁b z hz₁ (mem_image_vertical.1 hz₂).1
    · rintro z rfl
      exact ⟨Or.inr hU₁.right_mem, hVbarc.right_mem⟩
  have arcB : IsArc ((Va ∪ U₁) ∪ Vb) (vertical a (-ρ)) (vertical b (-ρ)) :=
    arcA.union hVbarc.symm i2
  have i3 : ((Va ∪ U₁) ∪ Vb) ∩ U₂ = {vertical a (-ρ), vertical b (-ρ)} := by
    apply Subset.antisymm
    · rintro z ⟨(hz₁ | hz₁) | hz₁, hz₂⟩
      · exact Or.inl (hU₂a z hz₂ (mem_image_vertical.1 hz₁).1)
      · linarith [(hU₁im z hz₁).1, (hU₂im z hz₂).1]
      · exact Or.inr (hU₂b z hz₂ (mem_image_vertical.1 hz₁).1)
    · rintro z (rfl | rfl)
      · exact ⟨Or.inl (Or.inl hVaarc.left_mem), hU₂.left_mem⟩
      · exact ⟨Or.inr hVbarc.left_mem, hU₂.right_mem⟩
  have hJ : IsJordanCurve (((Va ∪ U₁) ∪ Vb) ∪ U₂) := arcB.isJordanCurve_union hU₂.symm i3
  set J : Set ℂ := ((Va ∪ U₁) ∪ Vb) ∪ U₂ with hJdef
  -- the curve lies in the rectangle
  have hJrect : ∀ z ∈ J, a ≤ z.re ∧ z.re ≤ b ∧ -η ≤ z.im ∧ z.im ≤ η := by
    rintro z (((hz | hz) | hz) | hz)
    · obtain ⟨e1, e2, e3⟩ := mem_image_vertical.1 hz
      exact ⟨e1.ge, by linarith, by linarith, by linarith⟩
    · have h1 := hU₁c z hz
      have h2 := hU₁im z hz
      exact ⟨h1.1, h1.2.1, by linarith, by linarith⟩
    · obtain ⟨e1, e2, e3⟩ := mem_image_vertical.1 hz
      exact ⟨by linarith, e1.le, by linarith, by linarith⟩
    · have h1 := hU₂c z hz
      have h2 := hU₂im z hz
      exact ⟨h1.1, h1.2.1, by linarith, by linarith⟩
  have hinrect := inside_subset_rectangle hJ.isCompact hJrect
  have hcellV : cell J ⊆ V := by
    rintro z (hz | hz)
    · obtain ⟨h1, h2, h3, h4⟩ := hinrect z hz
      exact hrect z h1 h2 (abs_lt.2 ⟨by linarith, by linarith⟩)
    · obtain ⟨h1, h2, h3, h4⟩ := hJrect z hz
      exact hrect z h1 h2 (abs_lt.2 ⟨by linarith, by linarith⟩)
  -- the points of the curve on the real axis
  have haJ : (a : ℂ) ∈ Va :=
    mem_image_vertical.2 ⟨by simp, by simp; linarith, by simp; linarith⟩
  have hbJ : (b : ℂ) ∈ Vb :=
    mem_image_vertical.2 ⟨by simp, by simp; linarith, by simp; linarith⟩
  have haxis : J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} := by
    apply Subset.antisymm
    · rintro z ⟨((hz | hz) | hz) | hz, hz0⟩
      · exact Or.inl
          (Complex.ext (by simpa using (mem_image_vertical.1 hz).1) (by simpa using hz0))
      · exact absurd hz0 (hU₁im z hz).1.ne'
      · exact Or.inr
          (Complex.ext (by simpa using (mem_image_vertical.1 hz).1) (by simpa using hz0))
      · exact absurd hz0 (hU₂im z hz).1.ne
    · rintro z (rfl | rfl)
      · exact ⟨Or.inl (Or.inl (Or.inl haJ)), by simp⟩
      · exact ⟨Or.inl (Or.inr hbJ), by simp⟩
  -- near the two points the curve is a vertical line
  have hlocal : ∀ (c : ℝ) (Vc K : Set ℂ), Vc = vertical c '' Icc (-ρ) ρ → IsClosed K →
      (c : ℂ) ∉ K → J = Vc ∪ K →
      ∃ r > 0, ∀ r' : ℝ, r' ≤ r → r' ≤ ρ →
        J ∩ ball (c : ℂ) r' = {z | z.re = c} ∩ ball (c : ℂ) r' := by
    intro c Vc K hVc hK hcK hJK
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ hcK
    refine ⟨r, hr, fun r' hr' hr'ρ => ?_⟩
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      refine ⟨?_, hzb⟩
      rw [hJK] at hz
      rcases hz with hz | hz
      · rw [hVc] at hz
        exact (mem_image_vertical.1 hz).1
      · exact absurd hz (hball (ball_subset_ball hr' hzb))
    · rintro ⟨hz, hzb⟩
      refine ⟨?_, hzb⟩
      rw [hJK, hVc]
      refine Or.inl (mem_image_vertical.2 ⟨hz, ?_⟩)
      have h1 : |z.im| ≤ dist z (c : ℂ) := by
        have := Complex.abs_im_le_norm (z - (c : ℂ))
        rw [dist_eq_norm]
        simpa using this
      have h2 : |z.im| < ρ := (h1.trans_lt (mem_ball.1 hzb)).trans_le hr'ρ
      exact ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
  have hVac : IsClosed Va := hVaarc.isClosed
  have hVbc : IsClosed Vb := hVbarc.isClosed
  have hU₁cl : IsClosed U₁ := hU₁.isClosed
  have hU₂cl : IsClosed U₂ := hU₂.isClosed
  obtain ⟨ra, hra, hlocala⟩ := hlocal a Va ((U₁ ∪ Vb) ∪ U₂) rfl
    ((hU₁cl.union hVbc).union hU₂cl)
    (by
      rintro ((h | h) | h)
      · have := (hU₁im _ h).1
        simp at this
      · have := (mem_image_vertical.1 h).1
        simp at this
        linarith
      · have := (hU₂im _ h).1
        simp at this)
    (by rw [hJdef]; ac_rfl)
  obtain ⟨rb, hrb, hlocalb⟩ := hlocal b Vb ((Va ∪ U₁) ∪ U₂) rfl
    ((hVac.union hU₁cl).union hU₂cl)
    (by
      rintro ((h | h) | h)
      · have := (mem_image_vertical.1 h).1
        simp at this
        linarith
      · have := (hU₁im _ h).1
        simp at this
      · have := (hU₂im _ h).1
        simp at this)
    (by rw [hJdef]; ac_rfl)
  set r : ℝ := min ρ (min ra rb) with hr
  have hr0 : 0 < r := lt_min hρ (lt_min hra hrb)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrra : r ≤ ra := (min_le_right _ _).trans (min_le_left _ _)
  have hrrb : r ≤ rb := (min_le_right _ _).trans (min_le_right _ _)
  have hJa := hlocala r hrra hrρ
  have hJb := hlocalb r hrrb hrρ
  -- the segment lies in the closed domain
  have hsegcell : segment ℝ (a : ℂ) b ⊆ cell J := by
    -- a point of the inside near `a`
    have haJ' : (a : ℂ) ∈ J := Or.inl (Or.inl (Or.inl haJ))
    have hcl : (a : ℂ) ∈ closure (inside J) := by
      have h1 : (a : ℂ) ∈ frontier (inside J) := by rw [hJ.frontier_inside]; exact haJ'
      exact frontier_subset_closure h1
    obtain ⟨w, hwb, hwin⟩ := mem_closure_iff_nhds.1 hcl (ball (a : ℂ) r) (ball_mem_nhds _ hr0)
    have hwb' : w ∈ ball (a : ℂ) r := hwb
    have hwJ : w ∉ J := fun h => (disjoint_inside J).le_bot ⟨hwin, h⟩
    have hwre : a < w.re := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.1 hle) with h | h
      · have : w ∈ J ∩ ball (a : ℂ) r := by rw [hJa]; exact ⟨h, hwb'⟩
        exact hwJ this.1
      · exact absurd (hinrect w hwin).1 (not_le.2 h)
    -- the right half disc is inside
    set D : Set ℂ := ball (a : ℂ) r ∩ {z | a < z.re} with hD
    have hDconv : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_re_gt a)
    have hDJ : Disjoint D J := by
      rw [Set.disjoint_left]
      rintro z ⟨hzb, hzre⟩ hzJ
      have : z ∈ J ∩ ball (a : ℂ) r := ⟨hzJ, hzb⟩
      rw [hJa] at this
      exact (ne_of_gt hzre) this.1
    have hDin : D ⊆ inside J :=
      subset_inside_of_isPreconnected hDconv.isPreconnected hDJ ⟨hwb', hwre⟩ hwin
    -- the open segment is inside
    set S : Set ℂ := Complex.ofRealCLM '' Ioo a b with hS
    have hSpre : IsPreconnected S :=
      isPreconnected_Ioo.image _ Complex.ofRealCLM.continuous.continuousOn
    have hSJ : Disjoint S J := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ hzJ
      have : (Complex.ofRealCLM x : ℂ) ∈ J ∩ {z | z.im = 0} := ⟨hzJ, by simp⟩
      rw [haxis] at this
      rcases this with h | h
      · have := congrArg Complex.re h
        simp at this
        linarith [hx.1]
      · have := congrArg Complex.re h
        simp at this
        linarith [hx.2]
    have hcS : Complex.ofRealCLM (a + r / 2) ∈ S :=
      ⟨a + r / 2, ⟨by linarith, by linarith⟩, rfl⟩
    have hcD : Complex.ofRealCLM (a + r / 2) ∈ D := by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have : (Complex.ofRealCLM (a + r / 2) : ℂ) - (a : ℂ) = ((r / 2 : ℝ) : ℂ) := by
          simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        linarith
      · show a < (Complex.ofRealCLM (a + r / 2) : ℂ).re
        simp
        linarith
    have hSin : S ⊆ inside J :=
      subset_inside_of_isPreconnected hSpre hSJ hcS (hDin hcD)
    intro z hz
    obtain ⟨h1, h2, h3⟩ := (mem_segment_ofReal hab.le).1 hz
    have hzeq : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h1])
    rcases eq_or_lt_of_le h2 with h | h
    · refine Or.inr ?_
      rw [hzeq, ← h]
      exact haJ'
    · rcases eq_or_lt_of_le h3 with h' | h'
      · refine Or.inr ?_
        rw [hzeq, h']
        exact Or.inl (Or.inr hbJ)
      · refine Or.inl (hSin ⟨z.re, ⟨h, h'⟩, ?_⟩)
        rw [hzeq]
        simp
  refine ⟨J, hJ, hcellV, haxis, hsegcell, ⟨r, hr0, hJa, hJb⟩, fun i => ⟨?_, ?_⟩⟩
  · refine ((hU₁A i).1.union (hU₂A i).1).subset ?_
    rintro z ⟨((hz | hz) | hz) | hz, hzA⟩
    · exact absurd hzA (hVaA i z hz)
    · exact Or.inl ⟨hz, hzA⟩
    · exact absurd hzA (hVbA i z hz)
    · exact Or.inr ⟨hz, hzA⟩
  · rintro z ⟨hzJ, hzA⟩
    have hzVa : z ∉ Va := fun h => hVaA i z h hzA
    have hzVb : z ∉ Vb := fun h => hVbA i z h hzA
    have hVc : IsClosed (Va ∪ Vb) := hVac.union hVbc
    rcases hzJ with ((hz | hz) | hz) | hz
    · exact absurd hz hzVa
    · -- on the upper bridge
      have hN : IsOpen ({w : ℂ | 0 < w.im} ∩ (Va ∪ Vb)ᶜ) :=
        (isOpen_lt continuous_const Complex.continuous_im).inter hVc.isOpen_compl
      refine ((hU₁A i).2 z ⟨hz, hzA⟩).of_inter_eq hN ⟨(hU₁im z hz).1, ?_⟩ ?_ rfl
      · rintro (h | h)
        · exact hzVa h
        · exact hzVb h
      · ext w
        constructor
        · rintro ⟨hw, hwN⟩
          exact ⟨Or.inl (Or.inl (Or.inr hw)), hwN⟩
        · rintro ⟨((hw | hw) | hw) | hw, hwN⟩
          · exact absurd (Or.inl hw) hwN.2
          · exact ⟨hw, hwN⟩
          · exact absurd (Or.inr hw) hwN.2
          · exact absurd hwN.1 (not_lt.2 (hU₂im w hw).1.le)
    · exact absurd hz hzVb
    · -- on the lower bridge
      have hN : IsOpen ({w : ℂ | w.im < 0} ∩ (Va ∪ Vb)ᶜ) :=
        (isOpen_lt Complex.continuous_im continuous_const).inter hVc.isOpen_compl
      refine ((hU₂A i).2 z ⟨hz, hzA⟩).of_inter_eq hN ⟨(hU₂im z hz).1, ?_⟩ ?_ rfl
      · rintro (h | h)
        · exact hzVa h
        · exact hzVb h
      · ext w
        constructor
        · rintro ⟨hw, hwN⟩
          exact ⟨Or.inr hw, hwN⟩
        · rintro ⟨((hw | hw) | hw) | hw, hwN⟩
          · exact absurd (Or.inl hw) hwN.2
          · exact absurd hwN.1 (not_lt.2 (hU₁im w hw).1.le)
          · exact absurd (Or.inr hw) hwN.2
          · exact ⟨hw, hwN⟩

/-- **The good circle.**  Let `A i` be finitely many closed subsets of the plane, each locally a
line or a cross at its points in the open set `V`.  Around a segment `[a, b]` of the real axis
in `V` whose end points are off all `A i` there is a Jordan curve in `V` that meets the real
axis exactly in `a` and `b`, is a vertical segment near each of them, and meets each `A i` only
in finitely many crossings; the segment lies in its closed domain. -/
theorem exists_isJordanCurve_transverse_family {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    {V : Set ℂ} (hV : IsOpen V) (hA : ∀ i, IsClosed (A i))
    (hloc : ∀ i, ∀ z ∈ A i, z ∈ V → PlanarAt (A i) z {w | w.im = 0} ∨ PlanarAt (A i) z cross)
    {a b : ℝ} (hab : a < b) (hseg : segment ℝ (a : ℂ) b ⊆ V)
    (haA : ∀ i, (a : ℂ) ∉ A i) (hbA : ∀ i, (b : ℂ) ∉ A i) :
    ∃ J : Set ℂ, IsJordanCurve J ∧ cell J ⊆ V ∧
      J ∩ {z | z.im = 0} = {(a : ℂ), (b : ℂ)} ∧ segment ℝ (a : ℂ) b ⊆ cell J ∧
      (∃ r > 0, J ∩ ball (a : ℂ) r = {z | z.re = a} ∩ ball (a : ℂ) r ∧
        J ∩ ball (b : ℂ) r = {z | z.re = b} ∩ ball (b : ℂ) r) ∧
      ∀ i, (J ∩ A i).Finite ∧ ∀ z ∈ J ∩ A i, CrossesAt J (A i) z :=
  exists_isJordanCurve_transverse_family_of hV hA
    (fun _ hΩ hΩc hΩV _ _ hp hq hpq hpA hqA =>
      (exists_isArc_transverse_family hΩ hΩc hA (fun i z hz hzΩ => hloc i z hz (hΩV hzΩ))
        Set.finite_empty hp hq hpq hpA hqA (Set.notMem_empty _) (Set.notMem_empty _)).imp
        fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
    hab hseg haA hbA

end MarkedSurface
