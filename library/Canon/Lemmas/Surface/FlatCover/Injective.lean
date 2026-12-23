/-
Segments of a flat structure without invariant leaves do not meet themselves.
-/
import Canon.Lemmas.Surface.FlatCover.Segments
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Segments are injective

A horizontal segment which returns to a point in its own direction closes up to a periodic leaf,
and it cannot return against its direction; so without invariant leaves all segments are
injective. Two segments with a common start overlap or glue to one segment.

* `Surface.FlatCover.IsHSeg.exists_sign_eq`, `IsHSeg.injOn`, `IsVSeg.injOn`.
* `Surface.FlatCover.IsHSeg.eqOn_or_glue`.
-/

open Complex Filter Topology Set
open scoped Pointwise

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {g h : ℝ → X} {s : Set ℝ}

namespace FlatCover

/-- A horizontal segment reads as `u ↦ ± u + c` in each chart around one of its points. -/
theorem IsHSeg.exists_sign_eq (hg : D.IsHSeg g s) {t : ℝ} (ht : t ∈ s)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hs : g t ∈ e.source) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ u in 𝓝[s] t, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * u + c := by
  obtain ⟨σ, c, hev⟩ := D.exists_reading hg (mem_image_of_mem ofReal ht) he (by simpa using hs)
  rw [nhdsWithin_real, eventually_map] at hev
  exact ⟨σ, c, by simpa only [ofReal_re] using hev⟩

/-- A segment closed up periodically is a complete leaf. -/
theorem IsHSeg.periodicExtension {a b : ℝ} (hab : 0 < b - a) (hg : D.IsHSeg g (Icc a b))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) {σ : ℤˣ} {c d : ℂ} (heq : g a = g b)
    (ha : ∀ᶠ u in 𝓝[Icc a b] a, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * u + c)
    (hb : ∀ᶠ u in 𝓝[Icc a b] b, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * u + d) :
    D.IsHSeg (fun u => g (toIcoMod hab a u)) univ := by
  rw [isHSeg_iff]
  intro t _
  rw [nhdsWithin_univ]
  set t' := toIcoMod hab a t
  have ht' : t' ∈ Ico a (a + (b - a)) := toIcoMod_mem_Ico hab a t
  rw [add_sub_cancel] at ht'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, t = t' + n • (b - a) := ((toIcoMod_eq_iff hab).1 rfl).2
  have hmod : ∀ w, w + (t' - t) ∈ Ico a b → toIcoMod hab a w = w + (t' - t) := fun w hw => by
    rw [toIcoMod_eq_iff]
    exact ⟨by rwa [add_sub_cancel], n, by linarith⟩
  have hmod' : ∀ w, w + (t' - t) + (b - a) ∈ Ico a b →
      toIcoMod hab a w = w + (t' - t) + (b - a) := fun w hw => by
    rw [toIcoMod_eq_iff]
    refine ⟨by rwa [add_sub_cancel], n - 1, ?_⟩
    rw [sub_zsmul, one_zsmul]
    linarith
  rcases ht'.1.eq_or_lt with h0 | hpos
  · -- the seam: both ends of the segment read alike
    have hab' : a < b := by linarith
    refine ⟨e, he, σ, ((σ : ℤ) : ℂ) * (t' - t : ℂ) + c,
      by rw [show g t' = g a by rw [← h0]]; exact (ha.self_of_nhdsWithin ⟨le_rfl, hab'.le⟩).1, ?_⟩
    have e0 : ((σ : ℤ) : ℂ) * a + c = ((σ : ℤ) : ℂ) * b + d := by
      rw [← (ha.self_of_nhdsWithin ⟨le_rfl, hab'.le⟩).2,
        ← (hb.self_of_nhdsWithin ⟨hab'.le, le_rfl⟩).2, heq]
    have hright : Tendsto (fun w => w + (t' - t)) (𝓝[≥] t) (𝓝[Icc a b] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) t a (by linarith)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < t + (b - a) by linarith))]
        with w (hw : t ≤ w) (hw' : w < t + (b - a))
      exact ⟨by linarith, by linarith⟩
    have hleft : Tendsto (fun w => w + (t' - t) + (b - a)) (𝓝[<] t) (𝓝[Icc a b] b) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) t b (by linarith)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show t - (b - a) < t by linarith))]
        with w (hw : w < t) (hw' : t - (b - a) < w)
      exact ⟨by linarith, by linarith⟩
    rw [← nhdsLT_sup_nhdsGE, eventually_sup]
    refine ⟨?_, ?_⟩
    · filter_upwards [hleft.eventually hb, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show t - (b - a) < t by linarith))]
        with w hw (h1 : w < t) (h2 : t - (b - a) < w)
      rw [hmod' w ⟨by linarith, by linarith⟩]
      refine ⟨hw.1, ?_⟩
      rw [hw.2]
      push_cast
      linear_combination -e0
    · filter_upwards [hright.eventually ha, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show t < t + (b - a) by linarith))]
        with w hw (h1 : t ≤ w) (h2 : w < t + (b - a))
      rw [hmod w ⟨by linarith, by linarith⟩]
      refine ⟨hw.1, ?_⟩
      rw [hw.2]
      push_cast
      ring
  · obtain ⟨e', he', τ, c', hs', hev⟩ := isHSeg_iff.1 hg t' ⟨ht'.1, ht'.2.le⟩
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds hpos ht'.2)] at hev
    refine ⟨e', he', τ, ((τ : ℤ) : ℂ) * (t' - t : ℂ) + c', hs', ?_⟩
    have hlim : Tendsto (fun w => w + (t' - t)) (𝓝 t) (𝓝 t') :=
      Continuous.tendsto' (by fun_prop) t t' (by ring)
    filter_upwards [hlim.eventually hev, hlim.eventually (Ico_mem_nhds hpos ht'.2)] with w hw hw'
    rw [hmod w hw']
    refine ⟨hw.1, ?_⟩
    rw [hw.2]
    push_cast
    ring

/-- **Segments are injective.** -/
theorem IsHSeg.injOn [T2Space X] (hn : D.NoInvariantLeaf) (hg : D.IsHSeg g s)
    (hs : s.OrdConnected) : InjOn g s := by
  suffices key : ∀ a ∈ s, ∀ b ∈ s, a < b → g a ≠ g b by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hlt
    exacts [absurd hab (key a ha b hb hlt), rfl, absurd hab.symm (key b hb a ha hlt)]
  intro a ha b hb hab heq
  have hg' := hg.mono (hs.out ha hb)
  obtain ⟨e, he, σ, c, hsrc, hev⟩ := isHSeg_iff.1 hg' a ⟨le_rfl, hab.le⟩
  obtain ⟨τ, d, hev'⟩ := hg'.exists_sign_eq (⟨hab.le, le_rfl⟩ : b ∈ Icc a b) he (heq ▸ hsrc)
  have hp : 0 < b - a := sub_pos.2 hab
  rcases eq_or_ne τ σ with rfl | hne
  · -- a periodic leaf is not injective
    have hl := hg'.periodicExtension hp he heq hev hev'
    have h2 : toIcoMod hp a (a + (b - a)) = toIcoMod hp a a := toIcoMod_add_right hp a a
    have := (hn _ hl).1 (congrArg g h2)
    linarith
  · -- a segment cannot turn round at its midpoint
    have hτ : τ = -σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
        simp_all
    subst hτ
    have e0 : ((σ : ℤ) : ℂ) * a + c = (((-σ : ℤˣ) : ℤ) : ℂ) * b + d := by
      rw [← (hev.self_of_nhdsWithin ⟨le_rfl, hab.le⟩).2,
        ← (hev'.self_of_nhdsWithin ⟨hab.le, le_rfl⟩).2, heq]
    have h1 : D.IsHSeg (fun u => g (a + b - u)) (Icc a b) :=
      hg'.comp_const_sub (a + b) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hlim : Tendsto (fun u => a + b - u) (𝓝[Icc a b] a) (𝓝[Icc a b] b) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) a b (by ring)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    have heqOn : EqOn g (fun u => g (a + b - u)) (Icc a b) := by
      refine hg'.eqOn h1 isPreconnected_Icc ⟨le_rfl, hab.le⟩ ?_
      filter_upwards [hev, hlim.eventually hev'] with u hu hu'
      refine e.injOn hu.1 hu'.1 ?_
      rw [hu.2, hu'.2]
      push_cast at e0 ⊢
      linear_combination e0
    set m := (a + b) / 2 with hm
    have hmI : m ∈ Icc a b := ⟨by linarith, by linarith⟩
    obtain ⟨e', he', ρ, c', hsrc', hevm⟩ := isHSeg_iff.1 hg' m hmI
    rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds (show a < m by linarith) (show m < b by linarith))]
      at hevm
    have hrev : Tendsto (fun u => a + b - u) (𝓝 m) (𝓝 m) :=
      Continuous.tendsto' (by fun_prop) m m (by linarith)
    obtain ⟨u, ⟨⟨hu, hu'⟩, hu1⟩, hum⟩ :=
      ((((hevm.and (hrev.eventually hevm)).and
        (Icc_mem_nhds (show a < m by linarith) (show m < b by linarith))).filter_mono
          (nhdsWithin_le_nhds (s := {m}ᶜ))).and eventually_mem_nhdsWithin).exists
    have := hu.2.symm.trans ((congrArg e' (heqOn hu1)).trans hu'.2)
    refine hum ?_
    rw [Set.mem_singleton_iff, hm]
    rcases Int.units_eq_one_or ρ with rfl | rfl <;> simp [Complex.ext_iff] at this <;> linarith

/-- Vertical segments are injective. -/
theorem IsVSeg.injOn [T2Space X] (hn : D.rotate.NoInvariantLeaf) (hg : D.IsVSeg g s)
    (hs : s.OrdConnected) : InjOn g s := by
  have h := IsHSeg.injOn (g := fun t => g (-t)) (s := -s) hn (isHSeg_rotate.2 (by simpa using hg))
    ⟨fun x hx y hy z hz => hs.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  intro a ha b hb hab
  simpa using h (show -a ∈ -s by simpa using ha) (show -b ∈ -s by simpa using hb)
    (show g (- -a) = g (- -b) by simpa using hab)

/-- Two segments with a common start overlap or glue to one segment. -/
theorem IsHSeg.eqOn_or_glue [T2Space X] {a T : ℝ} (hg : D.IsHSeg g (Icc 0 a))
    (hh : D.IsHSeg h (Icc 0 T)) (ha : 0 < a) (hT : 0 < T) (h0 : g 0 = h 0) :
    EqOn g h (Icc 0 (min a T)) ∨
      D.IsHSeg (fun u => if 0 ≤ u then h u else g (-u)) (Icc (-a) T) := by
  obtain ⟨e, he, σ, c, hsrc, hev⟩ := isHSeg_iff.1 hg 0 ⟨le_rfl, ha.le⟩
  obtain ⟨τ, d, hev'⟩ := hh.exists_sign_eq (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T) he (h0 ▸ hsrc)
  have e0 : c = d := by
    have := (hev.self_of_nhdsWithin ⟨le_rfl, ha.le⟩).2.symm.trans
      ((congrArg e h0).trans (hev'.self_of_nhdsWithin ⟨le_rfl, hT.le⟩).2)
    simpa using this
  subst e0
  rcases eq_or_ne τ σ with rfl | hne
  · refine Or.inl ((hg.mono (Icc_subset_Icc_right (min_le_left _ _))).eqOn
      (hh.mono (Icc_subset_Icc_right (min_le_right _ _))) isPreconnected_Icc
      (t := 0) ⟨le_rfl, le_min ha.le hT.le⟩ ?_)
    filter_upwards [hev.filter_mono (nhdsWithin_mono _ (Icc_subset_Icc_right (min_le_left _ _))),
      hev'.filter_mono (nhdsWithin_mono _ (Icc_subset_Icc_right (min_le_right _ _)))]
      with u hu hu'
    exact e.injOn hu.1 hu'.1 (hu.2.trans hu'.2.symm)
  · refine Or.inr (isHSeg_iff.2 fun t ht => ?_)
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0
    · obtain ⟨e', he', ρ, c', hs', hev''⟩ := isHSeg_iff.1
        (hg.comp_const_sub 0 (s' := Icc (-a) 0) fun u hu =>
          ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        t ⟨ht.1, ht0.le⟩
      refine ⟨e', he', ρ, c', by simpa [ht0.not_ge] using hs', ?_⟩
      have hmem : Icc (-a) 0 ∈ 𝓝[Icc (-a) T] t :=
        mem_nhdsWithin.2 ⟨Iio 0, isOpen_Iio, ht0, fun u hu => ⟨hu.2.1, le_of_lt hu.1⟩⟩
      filter_upwards [hev''.filter_mono (nhdsWithin_le_iff.2 hmem),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0)] with u hu (hu0 : u < 0)
      simpa [hu0.not_ge] using hu
    · refine ⟨e, he, τ, c, by simpa [← h0] using hsrc, ?_⟩
      have hsub : Icc (-a) T ⊆ Icc (-a) 0 ∪ Icc 0 T := fun u hu =>
        (le_total u 0).imp (fun h => ⟨hu.1, h⟩) fun h => ⟨h, hu.2⟩
      refine Eventually.filter_mono (nhdsWithin_mono _ hsub) ?_
      rw [nhdsWithin_union, eventually_sup]
      refine ⟨?_, ?_⟩
      · have hneg : Tendsto (fun u : ℝ => -u) (𝓝[Icc (-a) 0] 0) (𝓝[Icc 0 a] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
        have hst : ((σ : ℤ) : ℂ) = -((τ : ℤ) : ℂ) := by
          rcases Int.units_eq_one_or σ with rfl | rfl <;>
            rcases Int.units_eq_one_or τ with rfl | rfl <;> simp_all
        filter_upwards [hneg.eventually hev, self_mem_nhdsWithin] with u hu hmem
        rcases hmem.2.lt_or_eq with hu0 | hu0
        · rw [if_neg hu0.not_ge]
          refine ⟨hu.1, ?_⟩
          rw [hu.2, hst]
          push_cast
          ring
        · subst hu0
          simp only [le_refl, if_true]
          simpa [← h0] using hu
      · filter_upwards [hev', self_mem_nhdsWithin] with u hu hmem
        rwa [if_pos hmem.1]
    · obtain ⟨e', he', ρ, c', hs', hev''⟩ := isHSeg_iff.1 hh t ⟨ht0.le, ht.2⟩
      refine ⟨e', he', ρ, c', by simpa [ht0.le] using hs', ?_⟩
      have hmem : Icc 0 T ∈ 𝓝[Icc (-a) T] t :=
        mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, ht0, fun u hu => ⟨le_of_lt hu.1, hu.2.2⟩⟩
      filter_upwards [hev''.filter_mono (nhdsWithin_le_iff.2 hmem),
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht0)] with u hu (hu0 : 0 < u)
      simpa [hu0.le] using hu

end FlatCover

end Surface
