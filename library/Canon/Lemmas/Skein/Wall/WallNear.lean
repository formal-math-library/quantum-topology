/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallGap

/-!
# Core points near the wall are near the wall points

Let a germ of a tangle have only two wall points over the domain of a wall chart at the heights
of a given window.  Then the points of its cores over a thin box about a segment of the wall,
at the heights of the window, have their parameters near those of the two wall points.  The proof
is the compactness of the parameters in `[0, 1]` over a box of the chart - the chart is onto the
plane, so the boxes of the plane are compact sets of the surface - on which the distance to the
wall is bounded below away from the two wall points.

## Main results

* `Skein.KRel.SameParam.add_right`, `Skein.KRel.isOpen_setOf_exists_sameParam`: the relation of
  being the same point of the tangle is invariant under shifts of both parameters, and the
  parameters which are the same point as a parameter of an open set form an open set.
* `Skein.KRel.IsWallChart.exists_pos_forall_sameParam_of_abs_le`: core points over a thin box
  about the wall are near the wall points.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- Parameters which are the same point of the tangle remain so when both are shifted by the
same amount. -/
theorem SameParam.add_right {k k' : Fin n ⊕ Fin m} {s s' : ℝ} (h : SameParam k k' s s')
    (d : ℝ) : SameParam k k' (s + d) (s' + d) := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · exact SameParam.rfl
  · exact ⟨Eq.refl k, Or.inr ⟨hk, z, by ring⟩⟩

/-- The parameters which are the same point of the tangle as a parameter of an open set form an
open set. -/
theorem isOpen_setOf_exists_sameParam (k k' : Fin n ⊕ Fin m) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {s : ℝ | ∃ s' ∈ U, SameParam k k' s s'} := by
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨s', hs', hsame⟩
  have hc : ContinuousAt (fun t : ℝ => s' + (t - s)) s := by fun_prop
  have hmem : ∀ᶠ t in 𝓝 s, s' + (t - s) ∈ U :=
    hc.eventually (hU.mem_nhds (by simpa using hs'))
  filter_upwards [hmem] with t ht
  refine ⟨s' + (t - s), ht, ?_⟩
  have h := hsame.add_right (t - s)
  rwa [add_sub_cancel] at h

/-- A box of the plane is compact. -/
theorem isCompact_setOf_abs_le_and_abs_le (ν R : ℝ) :
    IsCompact {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ ν ∧ |v 1| ≤ R} := by
  have hc : ∀ i : Fin 2, Continuous fun v : EuclideanSpace ℝ (Fin 2) => |v i| := fun i =>
    continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 2) | |v 0| ≤ ν ∧ |v 1| ≤ R} :=
    (isClosed_le (hc 0) continuous_const).inter (isClosed_le (hc 1) continuous_const)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|ν| + |R|)).of_isClosed_subset
    hclosed ?_
  rintro v ⟨h0, h1⟩
  rw [mem_closedBall_zero_iff]
  have a0 : v 0 ^ 2 ≤ |ν| ^ 2 := by
    rw [← sq_abs (v 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h0.trans (le_abs_self ν)) 2
  have a1 : v 1 ^ 2 ≤ |R| ^ 2 := by
    rw [← sq_abs (v 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (le_abs_self R)) 2
  have hsq : ‖v‖ ^ 2 ≤ (|ν| + |R|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith [mul_nonneg (abs_nonneg ν) (abs_nonneg R)]
  exact (sq_le_sq₀ (norm_nonneg v) (by positivity)).1 hsq

/-- Let `p₁ = (k₁, s₁)` and `p₂ = (k₂, s₂)` be the only wall points of a germ
of a tangle over the domain of a wall chart `e` with height within `L` of `h`.  For every
`δ > 0` and every `R` there is `ν > 0` such that every point of the cores over the thin box
`|x₀| ≤ ν`, `|x₁| ≤ R` of the chart with height within `L` of `h` has its parameter within `δ`
of `s₁` or of `s₂`, up to the period of a closed core. -/
theorem IsWallChart.exists_pos_forall_sameParam_of_abs_le [T2Space S]
    (hψ : IsWallChart o W e ψ) (hg : IsTangleGerm I X c a)
    {k₁ k₂ : Fin n ⊕ Fin m} {s₁ s₂ h L : ℝ}
    (hiso : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ W →
      (core c a k s).1 ∈ e.source → |(core c a k s).2 - h| ≤ L →
      SameParam k k₁ s s₁ ∨ SameParam k k₂ s s₂)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∃ ν > 0, ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ e.source →
      |e (core c a k s).1 0| ≤ ν → |e (core c a k s).1 1| ≤ R → |(core c a k s).2 - h| ≤ L →
      (∃ s' ∈ Icc (s₁ - δ) (s₁ + δ), SameParam k k₁ s s') ∨
        ∃ s' ∈ Icc (s₂ - δ) (s₂ + δ), SameParam k k₂ s s' := by
  -- the parameters near the two wall points
  set G : Fin n ⊕ Fin m → Set ℝ := fun k =>
    {s | ∃ s' ∈ Ioo (s₁ - δ) (s₁ + δ), SameParam k k₁ s s'} ∪
      {s | ∃ s' ∈ Ioo (s₂ - δ) (s₂ + δ), SameParam k k₂ s s'} with hG
  have hGopen : ∀ k, IsOpen (G k) := fun k =>
    (isOpen_setOf_exists_sameParam k k₁ isOpen_Ioo).union
      (isOpen_setOf_exists_sameParam k k₂ isOpen_Ioo)
  -- one component, parameters in `[0, 1]`
  have hk : ∀ k : Fin n ⊕ Fin m, ∃ ν : ℝ, 0 < ν ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      (core c a k s).1 ∈ e.source → |e (core c a k s).1 0| ≤ ν → |e (core c a k s).1 1| ≤ R →
      |(core c a k s).2 - h| ≤ L → s ∈ G k := by
    intro k
    -- the parameters over the box `|x₀| ≤ 1`, `|x₁| ≤ R` at the heights of the window
    set B : Set (EuclideanSpace ℝ (Fin 2)) := {v | |v 0| ≤ 1 ∧ |v 1| ≤ R} with hB
    have hBc : IsClosed (e.symm '' B) :=
      (hψ.isFibreChart.isCompact_symm_image (isCompact_setOf_abs_le_and_abs_le 1 R)).isClosed
    have hcore : ContinuousOn (core c a k) (Icc (0 : ℝ) 1) :=
      (hg.continuousOn_core k).mono (Icc_subset_coreDom k)
    have hLc : IsClosed {p : S × ℝ | |p.2 - h| ≤ L} :=
      isClosed_le (by fun_prop) continuous_const
    set T : Set ℝ := Icc (0 : ℝ) 1 ∩
      core c a k ⁻¹' (Prod.fst ⁻¹' (e.symm '' B) ∩ {p : S × ℝ | |p.2 - h| ≤ L}) with hT
    have hTclosed : IsClosed T :=
      hcore.preimage_isClosed_of_isClosed isClosed_Icc ((hBc.preimage continuous_fst).inter hLc)
    have hKc : IsCompact (T ∩ (G k)ᶜ) :=
      isCompact_Icc.of_isClosed_subset (hTclosed.inter (hGopen k).isClosed_compl)
        fun s hs => hs.1.1
    have hTsrc : ∀ s ∈ T, (core c a k s).1 ∈ e.source := fun s hs =>
      (hψ.isFibreChart.mem_symm_image_iff.1 hs.2.1).1
    have hφ : ContinuousOn (fun s => |e (core c a k s).1 0|) (T ∩ (G k)ᶜ) := by
      intro s hs
      have h1 : ContinuousWithinAt (fun s => (core c a k s).1) (T ∩ (G k)ᶜ) s :=
        continuous_fst.continuousAt.comp_continuousWithinAt
          ((hcore s hs.1.1).mono fun t ht => ht.1.1)
      have h2 : ContinuousWithinAt (fun s => e (core c a k s).1) (T ∩ (G k)ᶜ) s :=
        ContinuousAt.comp_continuousWithinAt (g := e) (f := fun s => (core c a k s).1)
          (e.continuousAt (hTsrc s hs.1)) h1
      exact continuous_abs.continuousAt.comp_continuousWithinAt
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.comp_continuousWithinAt h2)
    have hpos : ∀ s ∈ T ∩ (G k)ᶜ, 0 < |e (core c a k s).1 0| := by
      intro s hs
      rw [abs_pos]
      intro h0
      have hsrc := hTsrc s hs.1
      have hW : (core c a k s).1 ∈ W := (hψ.mem_wall_iff _ hsrc).2 h0
      refine hs.2 ?_
      rcases hiso k s (Icc_subset_coreDom k hs.1.1) hW hsrc hs.1.2.2 with h1 | h2
      · exact Or.inl ⟨s₁, ⟨by linarith, by linarith⟩, h1⟩
      · exact Or.inr ⟨s₂, ⟨by linarith, by linarith⟩, h2⟩
    rcases (T ∩ (G k)ᶜ).eq_empty_or_nonempty with hem | hne
    · refine ⟨1, one_pos, fun s hs hsrc h0 h1 hL => ?_⟩
      by_contra hsG
      have hsK : s ∈ T ∩ (G k)ᶜ :=
        ⟨⟨hs, hψ.isFibreChart.mem_symm_image_iff.2 ⟨hsrc, h0, h1⟩, hL⟩, hsG⟩
      rw [hem] at hsK
      exact hsK
    · obtain ⟨t, ht, hmin⟩ := hKc.exists_isMinOn hne hφ
      refine ⟨min 1 (|e (core c a k t).1 0| / 2), lt_min one_pos (half_pos (hpos t ht)),
        fun s hs hsrc h0 h1 hL => ?_⟩
      by_contra hsG
      have hsK : s ∈ T ∩ (G k)ᶜ :=
        ⟨⟨hs, hψ.isFibreChart.mem_symm_image_iff.2 ⟨hsrc, h0.trans (min_le_left _ _), h1⟩, hL⟩,
          hsG⟩
      have h2 : |e (core c a k t).1 0| ≤ |e (core c a k s).1 0| := hmin hsK
      have h3 := h0.trans (min_le_right _ _)
      linarith [hpos t ht]
  -- all the components
  choose ν hν hνk using hk
  obtain ⟨ε, hε, hεν⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε ≤ ν k := by
    rcases isEmpty_or_nonempty (Fin n ⊕ Fin m) with hι | hι
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · obtain ⟨k₀, hk₀⟩ := Finite.exists_min ν
      exact ⟨ν k₀, hν k₀, hk₀⟩
  refine ⟨ε, hε, fun k s hs hsrc h0 h1 hL => ?_⟩
  obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k hs
  have heq : core c a k s = core c a k s₀ := SameParam.core_eq hg hsame
  rw [heq] at hsrc h0 h1 hL
  rcases hνk k s₀ hs₀ hsrc (h0.trans (hεν k)) h1 hL with ⟨s', hs', h'⟩ | ⟨s', hs', h'⟩
  · exact Or.inl ⟨s', Ioo_subset_Icc_self hs', hsame.trans h'⟩
  · exact Or.inr ⟨s', Ioo_subset_Icc_self hs', hsame.trans h'⟩

end Skein.KRel
