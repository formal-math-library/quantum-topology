/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.ExactVertical
import Canon.Lemmas.Skein.Wall.ExchangeChart

/-!
# Thin bands near an exchange chart

Two compactness statements about the points of the bands of a germ of a tangle which are close
to the cores across the bands.

## Main results

* `Skein.KRel.IsExchangeChart.exists_pos_forall_thin_mem_arc`: near an exchange chart, the points
  of sufficiently thin bands of a framing of the cores which lie over the square `|x₀|, |x₁| ≤ 4`
  of the chart, with height within `L' < L` of `h`, lie on the transversals of the two arcs.
* `Skein.KRel.IsTangleGerm.exists_pos_forall_abs_height_sub_le`: the heights of the points of
  thin bands are uniformly close to the heights of the cores.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-- The points of the transversals of a germ of a tangle depend continuously on the parameter of
the core and the parameter of the transversal. -/
theorem IsTangleGerm.continuousOn_sumElim {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) :
    ContinuousOn (Sum.elim c a k) (coreDom (n := n) (m := m) k ×ˢ univ) := by
  rcases k with i | j
  · exact (hg.closed.1 i).continuous.continuousOn
  · exact (hg.contMDiffOn j).continuousOn

/-- Finitely many positive numbers, one for each component, have a positive lower bound. -/
theorem exists_pos_forall_le_component {w : Fin n ⊕ Fin m → ℝ} (hw : ∀ k, 0 < w k) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ k, w₀ ≤ w k := by
  rcases isEmpty_or_nonempty (Fin n ⊕ Fin m) with hemp | hne
  · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty w,
      (Finset.lt_inf'_iff _).2 fun k _ => hw k, fun k => Finset.inf'_le _ (Finset.mem_univ k)⟩

/-- **Heights of thin bands.**  The heights of the points of the bands of a germ of a tangle at
a small distance from the core across the band are close to the heights of the core,
uniformly. -/
theorem IsTangleGerm.exists_pos_forall_abs_height_sub_le {X : Set S}
    {c' : Fin n → ℝ × ℝ → S × ℝ} {a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg' : IsTangleGerm I X c' a') {δ : ℝ} (hδ : 0 < δ) :
    ∃ w₂ : ℝ, 0 < w₂ ∧ ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w₂ →
      |(Sum.elim c' a' k (s, t)).2 - (core c' a' k s).2| ≤ δ := by
  have key : ∀ k : Fin n ⊕ Fin m, ∃ w : ℝ, 0 < w ∧ ∀ s ∈ coreDom (n := n) (m := m) k,
      ∀ t : ℝ, |t| ≤ w → |(Sum.elim c' a' k (s, t)).2 - (core c' a' k s).2| ≤ δ := by
    intro k
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (Sum.elim c' a' k q).2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      continuous_snd.comp_continuousOn ((hg'.continuousOn_sumElim k).mono
        (prod_mono (Icc_subset_coreDom k) (subset_univ _)))
    obtain ⟨η, hη, hηd⟩ :=
      Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hcont) δ hδ
    refine ⟨min (η / 2) 1, lt_min (half_pos hη) one_pos, fun s hs t ht => ?_⟩
    obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k hs
    have h1 : Sum.elim c' a' k (s, t) = Sum.elim c' a' k (s₀, t) := hsame.sumElim_eq hg' t
    have h2 : core c' a' k s = Sum.elim c' a' k (s₀, 0) := by
      rw [hsame.core_eq hg']
      cases k <;> rfl
    rw [h1, h2]
    have ht1 : |t| ≤ 1 := ht.trans (min_le_right _ _)
    have hdist : dist ((s₀, t) : ℝ × ℝ) (s₀, 0) < η := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg t)]
      exact lt_of_le_of_lt (ht.trans (min_le_left _ _)) (half_lt_self hη)
    have hd := hηd (s₀, t) ⟨hs₀, abs_le.1 ht1⟩ (s₀, 0) ⟨hs₀, by norm_num⟩ hdist
    rw [Real.dist_eq] at hd
    exact hd.le
  choose w hw hwle using key
  obtain ⟨w₀, hw₀, hle⟩ := exists_pos_forall_le_component hw
  exact ⟨w₀, hw₀, fun k s hs t ht => hwle k s hs t (ht.trans (hle k))⟩

omit [TopologicalSpace S] in
/-- The parameters near a parameter which is the same point of the tangle as an interior
parameter of an arc are the same points as parameters of the arc. -/
theorem SameParam.eventually_exists_mem_Icc {k k₀ : Fin n ⊕ Fin m} {s s' α β : ℝ}
    (h : SameParam k k₀ s s') (hs' : s' ∈ Ioo α β) :
    ∀ᶠ r in 𝓝 s, ∃ r' ∈ Icc α β, SameParam k k₀ r r' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with r hr
    exact ⟨r, Ioo_subset_Icc_self hr, SameParam.rfl⟩
  · have hcont : ContinuousAt (fun r : ℝ => r + (z : ℝ)) s := by fun_prop
    filter_upwards [hcont (Ioo_mem_nhds hs'.1 hs'.2)] with r hr
    exact ⟨r + z, Ioo_subset_Icc_self hr, Eq.refl k, Or.inr ⟨hk, z, Eq.refl _⟩⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **Isolation of thin bands.**  Near an exchange chart, the points of the bands of a framing
of the cores which lie over the square `|x₀|, |x₁| ≤ 4` with height within `L' < L` of `h`, at a
distance at most `w₁` from the core across the band, lie on the transversals of the two
arcs. -/
theorem IsExchangeChart.exists_pos_forall_thin_mem_arc [T2Space S]
    {o : Manifold.Orientation I S} {W X : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {c c' : Fin n → ℝ × ℝ → S × ℝ} {a a' : Fin m → ℝ × ℝ → S × ℝ}
    (hg' : IsTangleGerm I X c' a') (hcore : SameCores c' c a' a)
    {k₁ k₂ : Fin n ⊕ Fin m} {α₁ β₁ α₂ β₂ h L : ℝ} {ζ₁ ζ₂ : ℝ → ℝ}
    (hchart : IsExchangeChart e c a k₁ k₂ α₁ β₁ α₂ β₂ ζ₁ ζ₂ h L) {L' : ℝ} (hL' : L' < L) :
    ∃ w₁ : ℝ, 0 < w₁ ∧ ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∀ t : ℝ, |t| ≤ w₁ →
      (Sum.elim c' a' k (s, t)).1 ∈ e.source → |e (Sum.elim c' a' k (s, t)).1 0| ≤ 4 →
      |e (Sum.elim c' a' k (s, t)).1 1| ≤ 4 → |(Sum.elim c' a' k (s, t)).2 - h| ≤ L' →
      (∃ s' ∈ Icc α₁ β₁, SameParam k k₁ s s') ∨ ∃ s' ∈ Icc α₂ β₂, SameParam k k₂ s s' := by
  have hF := hψ.isFibreChart
  -- the closed box of the thickened surface
  set Q : Set (EuclideanSpace ℝ (Fin 2)) := {v | |v 0| ≤ 4 ∧ |v 1| ≤ 4} with hQdef
  have hQ : IsCompact Q := by
    have h : Q = (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-4 : ℝ) 4) := by
      ext v
      constructor
      · intro hv i _
        fin_cases i
        · exact abs_le.1 hv.1
        · exact abs_le.1 hv.2
      · intro hv
        exact ⟨abs_le.2 (hv 0 (mem_univ _)), abs_le.2 (hv 1 (mem_univ _))⟩
    rw [h]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hK : IsClosed (e.symm '' Q) := (hF.isCompact_symm_image hQ).isClosed
  set Z : Set (S × ℝ) := {p | p.1 ∈ e.symm '' Q ∧ |p.2 - h| ≤ L'} with hZdef
  have hZ : IsClosed Z :=
    (hK.preimage continuous_fst).inter
      (isClosed_le (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
  -- the conclusion for a parameter
  set P : Fin n ⊕ Fin m → ℝ → Prop := fun k s =>
    (∃ s' ∈ Icc α₁ β₁, SameParam k k₁ s s') ∨ ∃ s' ∈ Icc α₂ β₂, SameParam k k₂ s s' with hPdef
  -- a core point of the box is an interior point of one of the two arcs
  have harc : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, core c' a' k s ∈ Z →
      (∃ s' ∈ Ioo α₁ β₁, SameParam k k₁ s s') ∨ ∃ s' ∈ Ioo α₂ β₂, SameParam k k₂ s s' := by
    intro k s hs hmem
    obtain ⟨hsrc, hbox⟩ := hF.mem_symm_image_iff.1 hmem.1
    have hle4 : |e (core c' a' k s).1 0| ≤ 4 := hbox.1
    rw [hcore k s hs] at hsrc hbox hmem
    rcases hchart.isolated k s hs hsrc (hbox.1.trans (by norm_num)) (hbox.2.trans (by norm_num))
      (hmem.2.trans hL'.le) with ⟨s', hs', hsame⟩ | ⟨s', hs', hsame⟩
    · have heq : core c a k₁ s' = core c' a' k s := by
        rw [← hcore k₁ s' (interior_subset (hchart.subset₁ hs')), hsame.core_eq hg']
      refine Or.inl ⟨s', ⟨lt_of_le_of_ne hs'.1 ?_, lt_of_le_of_ne hs'.2 ?_⟩, hsame⟩
      · rintro rfl
        have h5 := hchart.ends₁.1
        rw [heq] at h5
        linarith
      · rintro rfl
        have h5 := hchart.ends₁.2
        rw [heq] at h5
        linarith
    · have heq : core c a k₂ s' = core c' a' k s := by
        rw [← hcore k₂ s' (interior_subset (hchart.subset₂ hs')), hsame.core_eq hg']
      refine Or.inr ⟨s', ⟨lt_of_le_of_ne hs'.1 ?_, lt_of_le_of_ne hs'.2 ?_⟩, hsame⟩
      · rintro rfl
        have h5 := hchart.ends₂.1
        rw [heq] at h5
        linarith
      · rintro rfl
        have h5 := hchart.ends₂.2
        rw [heq] at h5
        linarith
  -- the local statement
  have hloc : ∀ k, ∀ s₀ ∈ coreDom (n := n) (m := m) k, ∃ U ∈ 𝓝[coreDom (n := n) (m := m) k] s₀,
      ∃ w : ℝ, 0 < w ∧ ∀ s ∈ U, s ∈ coreDom (n := n) (m := m) k → ∀ t : ℝ, |t| ≤ w →
        Sum.elim c' a' k (s, t) ∈ Z → P k s := by
    intro k s₀ hs₀
    by_cases hmem : core c' a' k s₀ ∈ Z
    · rcases harc k s₀ hs₀ hmem with ⟨s', hs', hsame⟩ | ⟨s', hs', hsame⟩
      · refine ⟨_, mem_nhdsWithin_of_mem_nhds (hsame.eventually_exists_mem_Icc hs'), 1, one_pos,
          fun s hs _ t _ _ => Or.inl hs⟩
      · refine ⟨_, mem_nhdsWithin_of_mem_nhds (hsame.eventually_exists_mem_Icc hs'), 1, one_pos,
          fun s hs _ t _ _ => Or.inr hs⟩
    · have hcore0 : core c' a' k s₀ = Sum.elim c' a' k (s₀, 0) := by cases k <;> rfl
      rw [hcore0] at hmem
      have hnhds : Sum.elim c' a' k ⁻¹' Zᶜ ∈
          𝓝[coreDom (n := n) (m := m) k ×ˢ univ] ((s₀, 0) : ℝ × ℝ) :=
        (hg'.continuousOn_sumElim k (s₀, 0) ⟨hs₀, mem_univ _⟩) (hZ.isOpen_compl.mem_nhds hmem)
      rw [nhdsWithin_prod_eq, nhdsWithin_univ, Filter.mem_prod_iff] at hnhds
      obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
      refine ⟨U, hU, ε / 2, half_pos hε, fun s hs _ t ht hmem' => ?_⟩
      have htV : t ∈ V := hεV (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt ht (half_lt_self hε))
      exact absurd hmem' (hUV (mk_mem_prod hs htV))
  -- compactness of the parameters in `[0, 1]`
  have hcomp : ∀ k : Fin n ⊕ Fin m, ∃ w : ℝ, 0 < w ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, |t| ≤ w →
      Sum.elim c' a' k (s, t) ∈ Z → P k s := by
    intro k
    have hind := isCompact_Icc.induction_on (s := Icc (0 : ℝ) 1)
      (p := fun T => ∃ w : ℝ, 0 < w ∧ ∀ s ∈ T, s ∈ coreDom (n := n) (m := m) k → ∀ t : ℝ,
        |t| ≤ w → Sum.elim c' a' k (s, t) ∈ Z → P k s)
      ⟨1, one_pos, fun s hs => absurd hs (notMem_empty s)⟩
      (fun T T' hTT' ⟨w, hw, hT'⟩ => ⟨w, hw, fun s hs => hT' s (hTT' hs)⟩)
      (fun T T' ⟨w, hw, hT⟩ ⟨w', hw', hT'⟩ => ⟨min w w', lt_min hw hw', fun s hs hdom t ht => by
        rcases hs with hs | hs
        · exact hT s hs hdom t (ht.trans (min_le_left _ _))
        · exact hT' s hs hdom t (ht.trans (min_le_right _ _))⟩)
      (fun s₀ hs₀ => by
        obtain ⟨U, hU, hw⟩ := hloc k s₀ (Icc_subset_coreDom k hs₀)
        exact ⟨U, nhdsWithin_mono s₀ (Icc_subset_coreDom k) hU, hw⟩)
    obtain ⟨w, hw, hT⟩ := hind
    exact ⟨w, hw, fun s hs => hT s hs (Icc_subset_coreDom k hs)⟩
  choose w hw hwP using hcomp
  obtain ⟨w₀, hw₀, hle⟩ := exists_pos_forall_le_component hw
  refine ⟨w₀, hw₀, fun k s hs t ht hsrc h0 h1 hh => ?_⟩
  obtain ⟨s₀, hs₀, hsame⟩ := exists_mem_Icc_sameParam k hs
  have hmem : Sum.elim c' a' k (s₀, t) ∈ Z := by
    rw [← hsame.sumElim_eq hg' t]
    exact ⟨hF.mem_symm_image_iff.2 ⟨hsrc, h0, h1⟩, hh⟩
  rcases hwP k s₀ hs₀ t (ht.trans (hle k)) hmem with ⟨s', hs', hsame'⟩ | ⟨s', hs', hsame'⟩
  · exact Or.inl ⟨s', hs', hsame.trans hsame'⟩
  · exact Or.inr ⟨s', hs', hsame.trans hsame'⟩

end Skein.KRel
