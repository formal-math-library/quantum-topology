/-
Almost all points of a transverse segment of a flat structure lie on complete leaves.
-/
import Canon.Lemmas.Surface.FlatCover.Continuation
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.Lindelof

/-!
# Complete leaves

Countably many segments start at the special points, and each meets a transverse segment in a
discrete set of pairs of parameters; so all but countably many points of a vertical segment lie
on complete horizontal leaves, and the other way round. A segment through a point of a complete
leaf is a piece of it.

* `Surface.FlatCover.IsVSeg.countable_not_complete`, `IsHSeg.countable_not_complete`.
* `Surface.FlatCover.IsHSeg.exists_reparam`, `IsHSeg.range_eq`: two leaves with a common point.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {g m : ℝ → X} {s : Set ℝ}

namespace FlatCover

/-- A vertical and a horizontal segment meet at a discrete set of pairs of parameters. -/
theorem IsVSeg.countable_meet {s' : Set ℝ} (hg : D.IsVSeg g s) (hm : D.IsHSeg m s') :
    {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ s' ∧ m p.2 = g p.1}.Countable := by
  set A := {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ s' ∧ m p.2 = g p.1}
  suffices DiscreteTopology A from (countable_of_Lindelof_of_discrete (X := A)).to_set
  rw [discreteTopology_subtype_iff']
  rintro ⟨t, τ⟩ ⟨ht, hτ, hmg⟩
  obtain ⟨e, he, σ, c, hs, hev⟩ := isVSeg_iff.1 hg t ht
  obtain ⟨σ', d, hev'⟩ := D.exists_reading hm (mem_image_of_mem ofReal hτ) he (by
    show m ((τ : ℂ)).re ∈ e.source
    simpa [show m τ = g t from hmg] using hs)
  rw [nhdsWithin_real, eventually_map] at hev'
  simp only [ofReal_re] at hev'
  have h1 : Tendsto Prod.fst (𝓝[A] (t, τ)) (𝓝[s] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_fst.tendsto (t, τ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hp => hp.1)
  have h2 : Tendsto Prod.snd (𝓝[A] (t, τ)) (𝓝[s'] τ) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_snd.tendsto (t, τ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ hp => hp.2.1)
  have hfix : ∀ᶠ p in 𝓝[A] (t, τ), p = (t, τ) := by
    filter_upwards [h1.eventually hev, h2.eventually hev', self_mem_nhdsWithin]
      with ⟨u, v⟩ ⟨_, hu⟩ ⟨_, hv⟩ hp
    have hm0 : ((σ : ℤ) : ℂ) * ((t : ℂ) * I) + c = ((σ' : ℤ) : ℂ) * τ + d := by
      rw [← (hev.self_of_nhdsWithin ht).2, ← (hev'.self_of_nhdsWithin hτ).2, hmg]
    rw [show m v = g u from hp.2.2] at hv
    rw [hu] at hv
    have key : ((σ : ℤ) : ℂ) * (((u - t : ℝ) : ℂ) * I) = ((σ' : ℤ) : ℂ) * ((v - τ : ℝ) : ℂ) := by
      push_cast
      linear_combination hv - hm0
    have hre := congrArg re key
    have him := congrArg im key
    simp at hre him
    rw [Prod.mk.injEq]
    constructor <;> linarith
  rw [eventually_iff, mem_nhdsWithin] at hfix
  obtain ⟨U, hUo, hUm, hU⟩ := hfix
  exact ⟨U, hUo, Subset.antisymm (fun p hp => hU hp)
    (singleton_subset_iff.2 ⟨hUm, ht, hτ, hmg⟩)⟩

/-- Two segments starting at the same edge of a quarter agree. -/
theorem IsHSeg.eqOn_of_germ [T2Space X] {m' : ℝ → X} {b : ℝ} (hm : D.IsHSeg m (Ioo 0 b))
    (hm' : D.IsHSeg m' (Ioo 0 b)) {q : D.Special} {k : ℤ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), m t = D.quarter q k t)
    (h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), m' t = D.quarter q k t) : EqOn m m' (Ioo 0 b) := fun u hu => by
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h.and h').mono fun t ht => ht.1.trans ht.2.symm)
  have hb : 0 < b := hu.1.trans hu.2
  have hmin : 0 < min ε b := lt_min hε hb
  refine hm.eqOn hm' isPreconnected_Ioo (t := min ε b / 2)
    ⟨half_pos hmin, (half_lt_self hmin).trans_le (min_le_right _ _)⟩ ?_ hu
  exact mem_of_superset (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (half_pos hmin) ((half_lt_self hmin).trans_le (min_le_left _ _)))) hsub

/-- **Complete leaves are generic.** All but countably many points of a vertical segment lie on
complete horizontal leaves. -/
theorem IsVSeg.countable_not_complete [T2Space X] (hg : D.IsVSeg g s) :
    {t ∈ s | ¬ ∃ l, D.IsHSeg l univ ∧ l 0 = g t}.Countable := by
  have := D.countable_special
  let B : D.Special × ℤ × ℚ → Set ℝ := fun i => {t ∈ s | ∃ m τ, τ ∈ Ioo 0 (i.2.2 : ℝ) ∧
    D.IsHSeg m (Ioo 0 (i.2.2 : ℝ)) ∧ (∀ᶠ u in 𝓝[>] (0 : ℝ), m u = D.quarter i.1 i.2.1 u) ∧
      m τ = g t}
  refine (countable_iUnion (t := B) fun i => ?_).mono fun t ht => ?_
  · rcases (B i).eq_empty_or_nonempty with h | ⟨_, -, m₀, _, -, hm₀, hgerm₀, -⟩
    · simp [h]
    refine ((hg.countable_meet hm₀).image Prod.fst).mono ?_
    rintro t ⟨ht, m, τ, hτ, hm, hgerm, hmt⟩
    exact ⟨(t, τ), ⟨ht, hτ, (hm₀.eqOn_of_germ hm hgerm₀ hgerm hτ).trans hmt⟩, rfl⟩
  · obtain ⟨hts, hno⟩ := ht
    obtain ⟨e, he, -, -, hx, -⟩ := isVSeg_iff.1 hg t hts
    rcases exists_leaf_or_segment_of_mem_source he hx with
      hl | ⟨q, k, m, τ, b, h0, hτb, hm, hqk, e'⟩
    · exact absurd hl hno
    obtain ⟨r, hτr, hrb⟩ := exists_rat_btwn hτb
    exact mem_iUnion.2 ⟨(q, k, r), hts, m, τ, ⟨h0, hτr⟩,
      hm.mono (Ioo_subset_Ioo_right hrb.le), hqk, e'⟩

/-- All but countably many points of a horizontal segment lie on complete vertical leaves. -/
theorem IsHSeg.countable_not_complete [T2Space X] (hg : D.IsHSeg g s) :
    {t ∈ s | ¬ ∃ m, D.IsVSeg m univ ∧ m 0 = g t}.Countable := by
  have := IsVSeg.countable_not_complete (D := D.rotate) (isVSeg_rotate.2 hg)
  simpa only [isHSeg_rotate_univ] using this

/-- A horizontal segment through a point of a complete leaf is a piece of it. -/
theorem IsHSeg.exists_reparam [T2Space X] {l : ℝ → X} (hl : D.IsHSeg l univ) (hg : D.IsHSeg g s)
    (hs : IsPreconnected s) {t₀ u₀ : ℝ} (ht : t₀ ∈ s) (he : g t₀ = l u₀) :
    ∃ σ : ℤˣ, EqOn g (fun u => l (((σ : ℤ) : ℝ) * (u - t₀) + u₀)) s := by
  obtain ⟨σ, hσ⟩ := hg.exists_line_eq ht hl (z := (u₀ : ℂ)) (mem_image_of_mem _ (mem_univ u₀))
    (Eventually.of_forall fun r => ⟨u₀ + r, mem_univ _, by push_cast; rfl⟩) (by simpa using he)
  refine ⟨σ, hg.eqOn ((hl.comp_affine σ (u₀ - ((σ : ℤ) : ℝ) * t₀) (mapsTo_univ _ _)).congr
    fun u _ => by ring_nf) hs ht (hσ.mono fun u hu => ?_)⟩
  rw [hu]
  simp only [add_re, mul_re, sub_re, intCast_re, intCast_im, ofReal_re, ofReal_im]
  ring_nf

/-- A horizontal segment through a point of a complete leaf lies in it. -/
theorem IsHSeg.image_subset_range [T2Space X] {l : ℝ → X} (hl : D.IsHSeg l univ)
    (hg : D.IsHSeg g s) (hs : IsPreconnected s) {t₀ : ℝ} (ht : t₀ ∈ s) (he : g t₀ ∈ range l) :
    g '' s ⊆ range l := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨σ, hσ⟩ := hl.exists_reparam hg hs ht hu.symm
  exact image_subset_iff.2 fun v hv => ⟨_, (hσ hv).symm⟩

/-- **Complete leaves with a common point have the same range.** -/
theorem IsHSeg.range_eq [T2Space X] {l l' : ℝ → X} (hl : D.IsHSeg l univ)
    (hl' : D.IsHSeg l' univ)
    (h : (range l ∩ range l').Nonempty) : range l = range l' := by
  obtain ⟨_, ⟨a, rfl⟩, b, hb⟩ := h
  exact Subset.antisymm
    (image_univ (f := l) ▸ hl'.image_subset_range hl isPreconnected_univ (mem_univ a) ⟨b, hb⟩)
    (image_univ (f := l') ▸
      hl.image_subset_range hl' isPreconnected_univ (mem_univ b) ⟨a, hb.symm⟩)

/-- A vertical segment through a point of a complete leaf lies in it. -/
theorem IsVSeg.image_subset_range [T2Space X] {l : ℝ → X} (hl : D.IsVSeg l univ)
    (hg : D.IsVSeg g s) (hs : IsPreconnected s) {t₀ : ℝ} (ht : t₀ ∈ s) (he : g t₀ ∈ range l) :
    g '' s ⊆ range l := by
  have hg' : D.rotate.IsHSeg (fun t => g (-t)) (Neg.neg '' s) :=
    isHSeg_rotate.2 (by simpa [Set.image_neg_eq_neg] using hg)
  have := (isHSeg_rotate_univ.2 hl).image_subset_range hg' (hs.image _ continuous_neg.continuousOn)
    (mem_image_of_mem _ ht) (by simpa using he)
  rintro _ ⟨t, ht, rfl⟩
  simpa using this (mem_image_of_mem _ (mem_image_of_mem Neg.neg ht))

/-- **Complete vertical leaves with a common point have the same range.** -/
theorem IsVSeg.range_eq [T2Space X] {l l' : ℝ → X} (hl : D.IsVSeg l univ)
    (hl' : D.IsVSeg l' univ) (h : (range l ∩ range l').Nonempty) : range l = range l' :=
  (isHSeg_rotate_univ.2 hl).range_eq (isHSeg_rotate_univ.2 hl') h

end FlatCover

end Surface
