/-
Isotopies of levels along an isotopy equivalence of disc-like subsets of the interval.
-/
import Canon.Lemmas.Topology.Conical.LevelMove
import Canon.Lemmas.FactorizationHomology.IntervalExpansion

/-!
# Isotopies of levels

For an isotopy equivalence `U ⊆ U'` of disc-like subsets of `[-1, 1]` the contractions of its
intervals form a family of changes of levels on an open set that meets `[-1, 1]` in `U'`, with a
smooth inverse on its image: it starts at the identity, keeps `U` and ends in `U`.

## Main results

* `Topology.exists_levelIsotopy`.
-/

open Set Filter FactorizationHomology
open FactorizationHomology.IntervalOp (IsExpansion expand contraction)
open scoped Topology

noncomputable section

namespace Topology

/-- The levels whose nearest point of `[-1, 1]` lies in `I`. -/
def levelExtension (I : Set ℝ) : Set ℝ :=
  {s | max (-1) (min 1 s) ∈ I}

theorem clamp_eq_self {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : max (-1) (min 1 s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

theorem levelExtension_inter_Icc {I : Set ℝ} (hI : I ⊆ Icc (-1 : ℝ) 1) :
    levelExtension I ∩ Icc (-1 : ℝ) 1 = I := by
  ext s
  constructor
  · rintro ⟨h, hs⟩
    have h' : max (-1) (min 1 s) ∈ I := h
    rwa [clamp_eq_self hs] at h'
  · intro h
    refine ⟨?_, hI h⟩
    show max (-1) (min 1 s) ∈ I
    rwa [clamp_eq_self (hI h)]

/-- The extension of a set that is open in `[-1, 1]` is open. -/
theorem isOpen_levelExtension {I O : Set ℝ} (hO : IsOpen O) (hI : I = O ∩ Icc (-1 : ℝ) 1) :
    IsOpen (levelExtension I) := by
  have : levelExtension I = (fun s => max (-1 : ℝ) (min 1 s)) ⁻¹' O := by
    ext s
    show max (-1) (min 1 s) ∈ I ↔ max (-1) (min 1 s) ∈ O
    rw [hI]
    exact ⟨fun h => h.1, fun h => ⟨h, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  rw [this]
  exact hO.preimage (continuous_const.max (continuous_const.min continuous_id))

theorem ordConnected_levelExtension {I : Set ℝ} (hI : I.OrdConnected) :
    (levelExtension I).OrdConnected :=
  hI.preimage_mono fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

variable {k : ℕ} (I I' : Fin k → Set ℝ) (c : Fin k → ℝ) (κ : Fin k → ℝ → ℝ)

open scoped Classical in
/-- The change of levels that is `F i` over the extension of the `i`-th interval. -/
def intervalwise (F : Fin k → ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  if h : ∃ i, z.2 ∈ levelExtension (I' i) then F h.choose z else z.2

theorem intervalwise_eq (hd : Pairwise (Function.onFun Disjoint I')) (F : Fin k → ℝ × ℝ → ℝ)
    {z : ℝ × ℝ} {i : Fin k} (hi : z.2 ∈ levelExtension (I' i)) :
    intervalwise I' F z = F i z := by
  have h : ∃ i, z.2 ∈ levelExtension (I' i) := ⟨i, hi⟩
  rw [intervalwise, dif_pos h]
  congr 1
  by_contra hne
  exact disjoint_left.1 (hd hne) h.choose_spec hi

theorem intervalwise_eventuallyEq (hd : Pairwise (Function.onFun Disjoint I'))
    (F : Fin k → ℝ × ℝ → ℝ) {z : ℝ × ℝ} {i : Fin k} (hopen : IsOpen (levelExtension (I' i)))
    (hi : z.2 ∈ levelExtension (I' i)) : intervalwise I' F =ᶠ[𝓝 z] F i := by
  filter_upwards [(hopen.preimage continuous_snd).mem_nhds hi] with w hw
  exact intervalwise_eq I' hd F hw

variable {I I' c κ}

/-- An expansion keeps the inner levels of its larger interval inner. -/
theorem expand_mem_Ioo {J J' : Set ℝ} {a : ℝ} {μ : ℝ → ℝ} (h : IsExpansion J J' a μ) {e s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hJ : expand μ (e, s) ∈ levelExtension J') :
    expand μ (e, s) ∈ Ioo (-1 : ℝ) 1 := by
  have hJ' : max (-1) (min 1 (expand μ (e, s))) ∈ J' := hJ
  constructor
  · by_contra hle
    rw [max_eq_left ((min_le_right _ _).trans (not_lt.1 hle))] at hJ'
    obtain ⟨d, hd, hd0⟩ := h.lower hJ'
    rcases le_total s d with hsd | hsd
    · exact hle (by simpa [expand, hd0 s hsd] using hs.1)
    · refine hle (hd.trans_le ?_)
      have := (h.strictMono_expand e).monotone hsd
      simpa [expand, hd0 d le_rfl] using this
  · by_contra hle
    rw [min_eq_left (not_lt.1 hle), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hJ'
    obtain ⟨d, hd, hd0⟩ := h.upper hJ'
    rcases le_total d s with hsd | hsd
    · exact hle (by simpa [expand, hd0 s hsd] using hs.2)
    · refine hle (lt_of_le_of_lt ?_ hd)
      have := (h.strictMono_expand e).monotone hsd
      simpa [expand, hd0 d le_rfl] using this

/-- Near the levels outside `(-1, 1)` an expansion and its contraction move nothing. -/
theorem eventually_eq_zero_of_notMem_Ioo {J J' : Set ℝ} {a : ℝ} {μ : ℝ → ℝ}
    (h : IsExpansion J J' a μ) {s : ℝ} (hs : s ∈ levelExtension J') (hs' : s ∉ Ioo (-1 : ℝ) 1) :
    ∀ᶠ t in 𝓝 s, μ t = 0 := by
  have hJ' : max (-1) (min 1 s) ∈ J' := hs
  rcases le_or_gt s (-1) with hle | hgt
  · rw [max_eq_left ((min_le_right _ _).trans hle)] at hJ'
    obtain ⟨d, hd, hd0⟩ := h.lower hJ'
    filter_upwards [Iio_mem_nhds (lt_of_le_of_lt hle hd)] with t ht
    exact hd0 t (le_of_lt ht)
  · have hge : 1 ≤ s := not_lt.1 fun hlt => hs' ⟨hgt, hlt⟩
    rw [min_eq_left hge, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)] at hJ'
    obtain ⟨d, hd, hd0⟩ := h.upper hJ'
    filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le hd hge)] with t ht
    exact hd0 t (le_of_lt ht)

/-- **Isotopies of levels.**  Along an isotopy equivalence `U ⊆ U'` of disc-like subsets of
`[-1, 1]` there is a smooth isotopy of `U'` in itself from the identity to a map into `U` that
keeps `U`, extended near the levels outside `(-1, 1)` by the identity, with smooth inverse. -/
theorem exists_levelIsotopy {U U' : Set ℝ}
    (h : IntervalOp.IsIsotopyEquivalence (Icc (-1 : ℝ) 1) U U') :
    ∃ (O : Set ℝ) (L L' : ℝ × ℝ → ℝ) (D' : Set (ℝ × ℝ)),
      IsOpen O ∧ O ∩ Icc (-1 : ℝ) 1 = U' ∧ IsLevelMap L {z | z.2 ∈ O} ∧ IsLevelMap L' D' ∧
      (∀ e, ∀ s ∈ U', L (e, s) ∈ U' ∧ (e, L (e, s)) ∈ D' ∧ L' (e, L (e, s)) = s) ∧
      (∀ e s, (e, s) ∈ D' → s ∈ Icc (-1 : ℝ) 1 → L' (e, s) ∈ U' ∧ L (e, L' (e, s)) = s) ∧
      (∀ e, ∀ s ∈ U, L (e, s) ∈ U) ∧ (∀ s ∈ U', L (1, s) ∈ U) ∧ ∀ s ∈ U', L (0, s) = s := by
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  choose c κ hκ using fun i =>
    IntervalOp.exists_isExpansion (hI i).1 (hI i).2.1 (hI i).2.2.1 (hI i).2.2.2
  have hopen : ∀ i, IsOpen (levelExtension (I' i)) := fun i => by
    obtain ⟨-, -, -, ⟨O, hO, hIO⟩, -⟩ := (hI i).2.1
    exact isOpen_levelExtension hO hIO
  have hsub : ∀ i, I' i ⊆ Icc (-1 : ℝ) 1 := fun i => (hI i).2.1.1
  have hext : ∀ i s, s ∈ I' i → s ∈ levelExtension (I' i) := fun i s hs =>
    ((levelExtension_inter_Icc (hsub i)).symm.subset hs).1
  have hcJ : ∀ i, c i ∈ levelExtension (I' i) := fun i =>
    hext i _ ((hI i).2.2.1 (hκ i).center_mem)
  have hctr : ∀ i e s, s ∈ levelExtension (I' i) → contraction (κ i) (e, s) ∈
      levelExtension (I' i) := fun i e s hs =>
    (hκ i).contraction_mem (ordConnected_levelExtension (hI i).2.1.2.2.1) (hcJ i) e hs
  let L := intervalwise I' fun i => contraction (κ i)
  let L' := intervalwise I' fun i => expand (κ i)
  let D' : Set (ℝ × ℝ) :=
    {z | ∃ i, z.2 ∈ levelExtension (I' i) ∧ expand (κ i) z ∈ levelExtension (I' i)}
  have hL : ∀ {z : ℝ × ℝ} {i}, z.2 ∈ levelExtension (I' i) → L z = contraction (κ i) z :=
    fun hi => intervalwise_eq I' hd _ hi
  have hL' : ∀ {z : ℝ × ℝ} {i}, z.2 ∈ levelExtension (I' i) → L' z = expand (κ i) z :=
    fun hi => intervalwise_eq I' hd _ hi
  have hO : (⋃ i, levelExtension (I' i)) ∩ Icc (-1 : ℝ) 1 = ⋃ i, I' i := by
    rw [iUnion_inter]
    exact iUnion_congr fun i => levelExtension_inter_Icc (hsub i)
  refine ⟨⋃ i, levelExtension (I' i), L, L', D', isOpen_iUnion hopen, hO,
    ⟨(isOpen_iUnion hopen).preimage continuous_snd, fun z hz => ?_, fun z hz hz' => ?_,
      fun z hz hz' => ?_⟩,
    ⟨?_, fun z hz => ?_, fun z hz hz' => ?_, fun z hz hz' => ?_⟩,
    fun e s hs => ?_, fun e s hz hs => ?_, fun e s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact ((hκ i).contDiff_contraction.contDiffAt.congr_of_eventuallyEq
      (intervalwise_eventuallyEq I' hd _ (hopen i) hi)).contDiffWithinAt
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [hL hi]
    exact ordConnected_Ioo.uIcc_subset (hκ i).center_mem_Ioo hz' ((hκ i).contraction_mem_uIcc _ _)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    refine (intervalwise_eventuallyEq I' hd _ (hopen i) hi).trans ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_eq_zero_of_notMem_Ioo (hκ i) hi hz')] with w hw
    exact (hκ i).contraction_eq_self hw w.1
  · have : D' = ⋃ i, (Prod.snd ⁻¹' levelExtension (I' i)) ∩
        expand (κ i) ⁻¹' levelExtension (I' i) := by
      ext z
      simp [D']
    rw [this]
    exact isOpen_iUnion fun i => ((hopen i).preimage continuous_snd).inter
      ((hopen i).preimage (hκ i).contDiff_expand.continuous)
  · obtain ⟨i, hi, -⟩ := hz
    exact ((hκ i).contDiff_expand.contDiffAt.congr_of_eventuallyEq
      (intervalwise_eventuallyEq I' hd _ (hopen i) hi)).contDiffWithinAt
  · obtain ⟨i, hi, hi'⟩ := hz
    rw [hL' hi]
    exact expand_mem_Ioo (hκ i) hz' hi'
  · obtain ⟨i, hi, -⟩ := hz
    refine (intervalwise_eventuallyEq I' hd _ (hopen i) hi).trans ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_eq_zero_of_notMem_Ioo (hκ i) hi hz')] with w hw
    simp [expand, hw]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    have hc : contraction (κ i) (e, s) ∈ I' i := (hκ i).contraction_mem (hI i).2.1.2.2.1
      ((hI i).2.2.1 (hκ i).center_mem) e hi
    rw [hL (z := (e, s)) (hext i s hi)]
    refine ⟨mem_iUnion.2 ⟨i, hc⟩, ⟨i, hext i _ hc, ?_⟩, ?_⟩
    · rw [(hκ i).expand_contraction]
      exact hext i s hi
    · rw [hL' (z := (e, contraction (κ i) (e, s))) (hext i _ hc), (hκ i).expand_contraction]
  · obtain ⟨i, hi, hi'⟩ := hz
    have hmem : expand (κ i) (e, s) ∈ Icc (-1 : ℝ) 1 := by
      by_cases hs' : s ∈ Ioo (-1 : ℝ) 1
      · exact Ioo_subset_Icc_self (expand_mem_Ioo (hκ i) hs' hi')
      · have := (eventually_eq_zero_of_notMem_Ioo (hκ i) hi hs').self_of_nhds
        simpa [expand, this] using hs
    rw [hL' (z := (e, s)) hi]
    refine ⟨mem_iUnion.2 ⟨i, (levelExtension_inter_Icc (hsub i)).subset ⟨hi', hmem⟩⟩, ?_⟩
    rw [hL (z := (e, expand (κ i) (e, s))) hi', (hκ i).contraction_expand]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    rw [hL (z := (e, s)) (hext i s ((hI i).2.2.1 hi))]
    exact mem_iUnion.2 ⟨i, (hκ i).contraction_mem (hI i).1.2.2.1 (hκ i).center_mem e hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    rw [hL (z := (1, s)) (hext i s hi)]
    exact mem_iUnion.2 ⟨i, (hκ i).contraction_one_mem hi⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    rw [hL (z := (0, s)) (hext i s hi), (hκ i).contraction_zero]

end Topology
