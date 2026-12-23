/-
The two ends of an open arc in a compact set.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.UnitInterval

/-!
# The two ends of an open arc in a compact set

Let `K` be a compact subset of a Hausdorff space and `M` a set that meets `K` in finitely many
points. If `K \ M` is an open arc, the image of an open embedding of the real line, then the arc
converges at each of its two ends to a point of `K ∩ M`, and, if every point of `K ∩ M` is a
limit of points of `K \ M`, the arc with its two end points is all of `K`: a path that is
injective except that its two end points may agree.

## Main results

* `OpenArc.exists_path_of_isOpenEmbedding_diff`: the path that closes up an open arc.
* `OpenArc.exists_continuous_unitInterval_of_isOpenEmbedding_diff`: the same path as a map of the
  unit interval.
-/

open Topology Filter Set

namespace OpenArc

variable {S : Type*} [TopologicalSpace S]

/-- An open arc that is a compact set without finitely many points converges to one of these
points at its positive end. -/
private theorem exists_tendsto_atTop_of_isOpenEmbedding_diff [T2Space S] {M K : Set S}
    (hK : IsCompact K) (hM : (K ∩ M).Finite) {χ : ℝ → ↥(K \ M)} (hχ : IsOpenEmbedding χ)
    (hsurj : Set.range χ = Set.univ) :
    ∃ m ∈ K ∩ M, Tendsto (fun t => (χ t : S)) atTop (𝓝 m) := by
  set c : ℝ → S := fun t => (χ t : S) with hc
  have hcK : ∀ t, c t ∈ K := fun t => (χ t).2.1
  have hcont : Continuous c := continuous_subtype_val.comp hχ.continuous
  -- a cluster point of the arc at its end is no point of the arc
  have hA : ∀ x ∈ K, ClusterPt x (map c atTop) → x ∈ M := by
    intro x hxK hx
    by_contra hxM
    obtain ⟨s, hs⟩ : ∃ s, χ s = ⟨x, hxK, hxM⟩ := by
      have h : (⟨x, hxK, hxM⟩ : ↥(K \ M)) ∈ Set.range χ := hsurj ▸ Set.mem_univ _
      exact h
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 (hχ.isOpenMap _ (isOpen_Iio (a := s + 1)))
    have hxO : x ∈ O := by
      have h : χ s ∈ Subtype.val ⁻¹' O := hOeq ▸ ⟨s, by simp, rfl⟩
      rw [hs] at h
      exact h
    have hfreq : ∃ᶠ t in atTop, c t ∈ O :=
      frequently_map.1 (clusterPt_iff_frequently.1 hx O (hO.mem_nhds hxO))
    obtain ⟨t, htO, ht⟩ := (hfreq.and_eventually (eventually_ge_atTop (s + 1))).exists
    have h : χ t ∈ χ '' Iio (s + 1) := hOeq ▸ (show χ t ∈ Subtype.val ⁻¹' O from htO)
    obtain ⟨u, hu, hut⟩ := h
    rw [hχ.injective hut] at hu
    exact absurd hu (not_lt.2 ht)
  obtain ⟨m, hmK, hm⟩ := hK.exists_clusterPt (f := map c atTop)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hcK)))
  have hmM := hA m hmK hm
  refine ⟨m, ⟨hmK, hmM⟩, tendsto_nhds.2 fun V hV hmV => ?_⟩
  -- separate `m` from the other marked points
  obtain ⟨W', W, hW', hW, hsub, hmW, hdisj⟩ :=
    (hM.subset (sdiff_subset (t := {m}))).isCompact.separation_of_notMem
      (fun h : m ∈ (K ∩ M) \ {m} => h.2 rfl)
  have hW1 : IsOpen (W ∩ V) := hW.inter hV
  have hdisj1 : Disjoint (W ∩ V) W' := (hdisj.mono_right inter_subset_left).symm
  have hev : ∀ᶠ t in atTop, c t ∈ W ∩ V ∪ W' := by
    by_contra hne
    have hfreq : ∃ᶠ y in map c atTop, y ∈ K \ (W ∩ V ∪ W') :=
      frequently_map.2 ((not_eventually.1 hne).mono fun t ht => ⟨hcK t, ht⟩)
    obtain ⟨x, hxC, hx⟩ := (hK.diff (hW1.union hW')).exists_clusterPt_of_frequently hfreq
    have hxM := hA x hxC.1 hx
    refine hxC.2 ?_
    by_cases hxm : x = m
    · exact Or.inl (hxm ▸ ⟨hmW, hmV⟩)
    · exact Or.inr (hsub ⟨⟨hxC.1, hxM⟩, hxm⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have hconn : IsPreconnected (c '' Ici T) := isPreconnected_Ici.image c hcont.continuousOn
  have hor := hconn.subset_or_subset hW1 hW' hdisj1
    (by rintro _ ⟨t, ht, rfl⟩; exact hT t ht)
  have hfreq1 : ∃ᶠ t in atTop, c t ∈ W ∩ V :=
    frequently_map.1 (clusterPt_iff_frequently.1 hm _ (hW1.mem_nhds ⟨hmW, hmV⟩))
  obtain ⟨t, htW, htT⟩ := (hfreq1.and_eventually (eventually_ge_atTop T)).exists
  have hin : c '' Ici T ⊆ W ∩ V :=
    hor.resolve_right fun h => Set.disjoint_left.1 hdisj1 htW (h ⟨t, htT, rfl⟩)
  filter_upwards [eventually_ge_atTop T] with t ht using (hin ⟨t, ht, rfl⟩).2

/-- If a compact set `K` without its finitely many marked points is an open arc, and
every marked point of `K` is a limit of unmarked points of `K`, then `K` is the image of a path
that starts and ends at marked points, avoids them in between and is injective except that its
two end points may agree. -/
theorem exists_path_of_isOpenEmbedding_diff [T2Space S] {M K : Set S} (hK : IsCompact K)
    (hM : (K ∩ M).Finite) (hcl : ∀ m ∈ K ∩ M, m ∈ closure (K \ M))
    {χ : ℝ → ↥(K \ M)} (hχ : IsOpenEmbedding χ) (hsurj : Set.range χ = Set.univ) :
    ∃ γ : ℝ → S, ContinuousOn γ (Set.Icc 0 1) ∧ γ '' Set.Icc 0 1 = K ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∉ M) ∧ Set.InjOn γ (Set.Ico 0 1) ∧
      Set.InjOn γ (Set.Ioc 0 1) := by
  -- the limits of the arc at its two ends
  obtain ⟨m₁, hm₁, h₁⟩ := exists_tendsto_atTop_of_isOpenEmbedding_diff hK hM hχ hsurj
  obtain ⟨m₀, hm₀, h₀'⟩ := exists_tendsto_atTop_of_isOpenEmbedding_diff hK hM
    (hχ.comp (Homeomorph.neg ℝ).isOpenEmbedding)
    (by rw [Set.range_comp, (Homeomorph.neg ℝ).surjective.range_eq, Set.image_univ, hsurj])
  set c : ℝ → S := fun t => (χ t : S) with hc
  have h₀ : Tendsto c atBot (𝓝 m₀) := by
    have h := h₀'.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using h
  have hcinj : Function.Injective c := Subtype.val_injective.comp hχ.injective
  have hcont : Continuous c := continuous_subtype_val.comp hχ.continuous
  -- the parameter change from the open unit interval to the line
  set a : ℝ → ℝ := fun s => Real.pi * s - Real.pi / 2 with ha
  have hacont : Continuous a := by fun_prop
  have hamem : ∀ s ∈ Ioo (0 : ℝ) 1, a s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro s hs
    constructor <;> simp only [ha] <;> nlinarith [Real.pi_pos, hs.1, hs.2]
  set g : ℝ → ℝ := fun s => Real.tan (a s) with hg
  have hgcont : ∀ s ∈ Ioo (0 : ℝ) 1, ContinuousAt g s := fun s hs =>
    ContinuousAt.comp (g := Real.tan) (f := a)
      (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo (hamem s hs)).ne') hacont.continuousAt
  have hginj : InjOn g (Ioo 0 1) := by
    intro s hs s' hs' h
    have h' : a s = a s' := Real.injOn_tan (hamem s hs) (hamem s' hs') h
    simp only [ha] at h'
    exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hgsurj : ∀ t : ℝ, ∃ s ∈ Ioo (0 : ℝ) 1, g s = t := by
    intro t
    obtain ⟨y, hy, rfl⟩ := Real.surjOn_tan (mem_univ t)
    have hpi := Real.pi_pos
    refine ⟨(y + Real.pi / 2) / Real.pi, ⟨div_pos (by linarith [hy.1]) hpi, ?_⟩, ?_⟩
    · rw [div_lt_one hpi]
      linarith [hy.2]
    · simp only [hg, ha]
      congr 1
      field_simp
      ring
  have hg0 : Tendsto g (𝓝[>] 0) atBot := by
    refine Real.tendsto_tan_neg_pi_div_two.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have h := (hacont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [ha] using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (0 : ℝ) < s := hs
      simp only [ha, mem_Ioi]
      nlinarith [Real.pi_pos]
  have hg1 : Tendsto g (𝓝[<] 1) atTop := by
    refine Real.tendsto_tan_pi_div_two.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have h := (hacont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      have h2 : a 1 = Real.pi / 2 := by simp only [ha]; ring
      rwa [h2] at h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < (1 : ℝ) := hs
      simp only [ha, mem_Iio]
      nlinarith [Real.pi_pos]
  -- the path
  let γ : ℝ → S := fun s => if s ≤ 0 then m₀ else if 1 ≤ s then m₁ else c (g s)
  have hγ0 : γ 0 = m₀ := by simp [γ]
  have hγ1 : γ 1 = m₁ := by simp [γ]
  have hγIoo : ∀ s ∈ Ioo (0 : ℝ) 1, γ s = c (g s) := by
    intro s hs
    simp [γ, not_le.2 hs.1, not_le.2 hs.2]
  have hγM : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ M := fun s hs => by
    rw [hγIoo s hs]
    exact (χ (g s)).2.2
  have hγcont : ContinuousOn γ (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have h : ContinuousWithinAt γ (Ioi 0) 0 := by
        refine Tendsto.congr' ?_ (hγ0 ▸ h₀.comp hg0)
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs using (hγIoo s hs).symm
      exact (continuousWithinAt_Ioi_iff_Ici.1 h).mono Icc_subset_Ici_self
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · have h : ContinuousWithinAt γ (Iio 1) 1 := by
          refine Tendsto.congr' ?_ (hγ1 ▸ h₁.comp hg1)
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using (hγIoo s hs).symm
        exact (continuousWithinAt_Iio_iff_Iic.1 h).mono Icc_subset_Iic_self
      · have h : ContinuousAt (c ∘ g) s := hcont.continuousAt.comp (hgcont s ⟨hs0, hs1⟩)
        refine (h.congr ?_).continuousWithinAt
        filter_upwards [Ioo_mem_nhds hs0 hs1] with u hu using (hγIoo u hu).symm
  have hsubK : γ '' Icc 0 1 ⊆ K := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · exact hγ0 ▸ hm₀.1
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · exact hγ1 ▸ hm₁.1
      · rw [hγIoo s ⟨hs0, hs1⟩]
        exact (χ (g s)).2.1
  have hdiff : K \ M ⊆ γ '' Icc 0 1 := by
    intro x hx
    obtain ⟨t, ht⟩ : ∃ t, χ t = ⟨x, hx⟩ := by
      have h : (⟨x, hx⟩ : ↥(K \ M)) ∈ Set.range χ := hsurj ▸ Set.mem_univ _
      exact h
    obtain ⟨s, hs, rfl⟩ := hgsurj t
    exact ⟨s, Ioo_subset_Icc_self hs, by rw [hγIoo s hs]; exact congrArg Subtype.val ht⟩
  have hclosed : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hγcont).isClosed
  refine ⟨γ, hγcont, Subset.antisymm hsubK fun x hx => ?_, hγ0 ▸ hm₀.2, hγ1 ▸ hm₁.2, hγM, ?_, ?_⟩
  · by_cases hxM : x ∈ M
    · exact closure_minimal hdiff hclosed (hcl x ⟨hx, hxM⟩)
    · exact hdiff ⟨hx, hxM⟩
  · intro s hs s' hs' h
    rcases eq_or_lt_of_le hs.1 with rfl | hs0 <;> rcases eq_or_lt_of_le hs'.1 with rfl | hs0'
    · rfl
    · exact absurd (h ▸ hγ0 ▸ hm₀.2) (hγM s' ⟨hs0', hs'.2⟩)
    · exact absurd (h ▸ hγ0 ▸ hm₀.2) (hγM s ⟨hs0, hs.2⟩)
    · rw [hγIoo s ⟨hs0, hs.2⟩, hγIoo s' ⟨hs0', hs'.2⟩] at h
      exact hginj ⟨hs0, hs.2⟩ ⟨hs0', hs'.2⟩ (hcinj h)
  · intro s hs s' hs' h
    rcases eq_or_lt_of_le hs.2 with rfl | hs1 <;> rcases eq_or_lt_of_le hs'.2 with rfl | hs1'
    · rfl
    · exact absurd (h ▸ hγ1 ▸ hm₁.2) (hγM s' ⟨hs'.1, hs1'⟩)
    · exact absurd (h ▸ hγ1 ▸ hm₁.2) (hγM s ⟨hs.1, hs1⟩)
    · rw [hγIoo s ⟨hs.1, hs1⟩, hγIoo s' ⟨hs'.1, hs1'⟩] at h
      exact hginj ⟨hs.1, hs1⟩ ⟨hs'.1, hs1'⟩ (hcinj h)

/-- The path of `exists_path_of_isOpenEmbedding_diff` as a map of the unit interval: a compact
set `K` that is an open arc away from its finitely many marked points, each of them a limit of
unmarked points of `K`, is the image of a continuous map of the unit interval that starts and
ends at marked points, avoids them in between and is injective except that its two end points
may agree. -/
theorem exists_continuous_unitInterval_of_isOpenEmbedding_diff [T2Space S] {M K : Set S}
    (hK : IsCompact K) (hM : (K ∩ M).Finite) (hcl : ∀ m ∈ K ∩ M, m ∈ closure (K \ M))
    {χ : ℝ → ↥(K \ M)} (hχ : IsOpenEmbedding χ) (hsurj : Set.range χ = Set.univ) :
    ∃ γ : unitInterval → S, Continuous γ ∧ Set.range γ = K ∧ γ 0 ∈ M ∧ γ 1 ∈ M ∧
      (∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M) ∧
      ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨γ, hγc, hγK, h0, h1, hγM, hinj0, hinj1⟩ :=
    exists_path_of_isOpenEmbedding_diff hK hM hcl hχ hsurj
  have hIoo : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    fun t ht0 ht1 => ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
      lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩
  refine ⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 hγc, ?_, by simpa using h0,
    by simpa using h1, fun t ht0 ht1 => hγM t (hIoo t ht0 ht1), fun s t hst => ?_⟩
  · rw [← hγK]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  · by_cases hs1 : s = 1
    · by_cases ht1 : t = 1
      · exact Or.inl (hs1.trans ht1.symm)
      · by_cases ht0 : t = 0
        · exact Or.inr (Or.inr ⟨hs1, ht0⟩)
        · exfalso
          have hsM : γ (s : ℝ) ∈ M := by rw [hs1]; simpa using h1
          rw [show γ (s : ℝ) = γ (t : ℝ) from hst] at hsM
          exact hγM t (hIoo t ht0 ht1) hsM
    · by_cases ht1 : t = 1
      · by_cases hs0 : s = 0
        · exact Or.inr (Or.inl ⟨hs0, ht1⟩)
        · exfalso
          have htM : γ (t : ℝ) ∈ M := by rw [ht1]; simpa using h1
          rw [← show γ (s : ℝ) = γ (t : ℝ) from hst] at htM
          exact hγM s (hIoo s hs0 hs1) htM
      · exact Or.inl (Subtype.ext (hinj0
          ⟨s.2.1, lt_of_le_of_ne s.2.2 fun h => hs1 (Subtype.ext h)⟩
          ⟨t.2.1, lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩ hst))

end OpenArc
