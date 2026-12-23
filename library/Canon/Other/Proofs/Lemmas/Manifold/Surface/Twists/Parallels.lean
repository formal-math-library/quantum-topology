import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Surgery

/-!
# Crossings, arcs and parallels of curves

Transverse curves cross finitely often. A curve has parallels in any open set about it, twist
equivalent to it, and those near it are crossed as often as the curve itself. An arc between
crossings is crossed by a suitable near parallel no more often than the curve crosses it, the
first end not counted.

## Main results

* `Canon.exists_annularBand_subset`, `Canon.isTwistEquivalentIn_parallel`
* `Canon.IsAnnularBand.exists_parallel_arc`
* `Canon.exists_surgery_inter`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace SimpleClosedCurve

/-- A curve is determined by its parametrisation. -/
lemma ext_toFun {γ δ : SimpleClosedCurve I F} (h : γ.toFun = δ.toFun) : γ = δ := by
  cases γ
  cases δ
  cases h
  rfl

/-- Transversality is symmetric. -/
lemma IsTransverse.symm {γ δ : SimpleClosedCurve I F} (h : γ.IsTransverse δ) :
    δ.IsTransverse γ := fun s t hst => by
  rw [pair_comm]
  exact h t s hst.symm

/-- Disjoint curves are transverse. -/
lemma isTransverse_of_disjoint {γ δ : SimpleClosedCurve I F} (h : Disjoint γ.range δ.range) :
    γ.IsTransverse δ := fun s t hst =>
  (disjoint_left.1 h ⟨s, rfl⟩ ⟨t, hst.symm⟩).elim

/-- A curve is injective on every half-open interval of length one. -/
lemma injOn_Ico (γ : SimpleClosedCurve I F) (c : ℝ) : InjOn γ.toFun (Ico c (c + 1)) :=
  fun s hs t ht h => by
    obtain ⟨m, hm⟩ := γ.injective_mod s t h
    rw [int_eq_zero_of_abs_lt (m := m)
      (abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩),
      Int.cast_zero, add_zero] at hm
    exact hm.symm

/-- The points of a curve in a set are the values at their parameters in one period. -/
lemma image_Ico_inter_preimage (γ : SimpleClosedCurve I F) (S : Set F) (c : ℝ) :
    γ.toFun '' (Ico c (c + 1) ∩ γ.toFun ⁻¹' S) = S ∩ γ.range := by
  refine subset_antisymm ?_ ?_
  · rintro - ⟨t, ⟨-, ht⟩, rfl⟩
    exact ⟨ht, t, rfl⟩
  · rintro - ⟨hS, t, rfl⟩
    obtain ⟨s, hs, hts⟩ := γ.periodic.exists_mem_Ico one_pos t c
    exact ⟨s, ⟨hs, show γ s ∈ S from hts ▸ hS⟩, hts.symm⟩

/-- The number of points of a curve in a set is the number of their parameters in one period. -/
lemma ncard_inter_range (γ : SimpleClosedCurve I F) (S : Set F) (c : ℝ) :
    (S ∩ γ.range).ncard = (Ico c (c + 1) ∩ γ.toFun ⁻¹' S).ncard := by
  rw [← γ.image_Ico_inter_preimage S c,
    ((γ.injOn_Ico c).mono inter_subset_left).ncard_image]

/-- Through a third point of a curve runs an arc between two given ones. -/
lemma exists_arc (γ : SimpleClosedCurve I F) {p q w : F} (hp : p ∈ γ.range) (hq : q ∈ γ.range)
    (hw : w ∈ γ.range) (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q) :
    ∃ x₀ x x₁, x₀ < x ∧ x < x₁ ∧ x₁ < x₀ + 1 ∧ γ x = w ∧
      (γ x₀ = p ∧ γ x₁ = q ∨ γ x₀ = q ∧ γ x₁ = p) := by
  obtain ⟨x, rfl⟩ := hw
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := hq
  obtain ⟨u, hu, hsu⟩ := γ.periodic.exists_mem_Ioc one_pos s (x - 1)
  obtain ⟨v, hv, htv⟩ := γ.periodic.exists_mem_Ioc one_pos t (x - 1)
  have hux : u < x := lt_of_le_of_ne (by linarith [hu.2]) fun h => hwp (h ▸ hsu.symm)
  have hvx : v < x := lt_of_le_of_ne (by linarith [hv.2]) fun h => hwq (h ▸ htv.symm)
  rcases lt_trichotomy u v with h | h | h
  · exact ⟨v, x, u + 1, hvx, by linarith [hu.1], by linarith, rfl,
      .inr ⟨htv.symm, (γ.periodic u).trans hsu.symm⟩⟩
  · exact absurd (hsu.trans (h ▸ htv.symm)) hpq
  · exact ⟨u, x, v + 1, hux, by linarith [hv.1], by linarith, rfl,
      .inl ⟨hsu.symm, (γ.periodic v).trans htv.symm⟩⟩

/-- The two open arcs between two parameters have no point in common. -/
lemma notMem_image_arc (γ : SimpleClosedCurve I F) {x₀ x x₁ : ℝ} (h₀ : x₀ < x) (h₁ : x < x₁)
    (h : x₁ < x₀ + 1) : γ x ∉ γ.toFun '' Ioo x₁ (x₀ + 1) := by
  rintro ⟨y, hy, hyx⟩
  have := γ.injOn_Ico x₀ ⟨by linarith [hy.1], hy.2⟩ ⟨h₀.le, by linarith⟩ hyx
  linarith [hy.1]

end SimpleClosedCurve

variable {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- Every curve in an open set is the core of a band inside it. -/
theorem exists_annularBand_subset (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : γ.range ⊆ U) :
    ∃ (e : ℝ × ℝ → F) (he : IsAnnularBand (𝓡 2) e), he.parallel 0 = γ ∧ range e ⊆ U := by
  obtain ⟨e, he, hcore, heU⟩ := γ.exists_band_subset o hU hγ
  exact ⟨e, he, SimpleClosedCurve.ext_toFun (funext hcore), heU⟩

/-- Parallels in a band inside an open set are carried to one another, parameter by parameter, by
isotopies inside it. -/
theorem exists_isIsotopicToIdIn_parallel (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (heU : range e ⊆ U) (r s : ℝ) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ ∀ t, h (he.parallel r t) = he.parallel s t := by
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_of_family o
    (H := fun z : ℝ × ℝ => e (z.2, r + z.1 * (s - r)))
    (he.contMDiff.comp
      (contDiff_snd.prodMk (contDiff_const.add (contDiff_fst.mul contDiff_const))).contMDiff)
    (fun u _ => ⟨he.parallel (r + u * (s - r)), fun t => rfl⟩) (fun u t => he.periodic t _) hU
    fun u _ t => heU (mem_range_self _)
  exact ⟨h, hh, fun t => by simpa [IsAnnularBand.parallel] using hmove t⟩

/-- Parallels in a band inside an open set are twist equivalent inside it. -/
theorem isTwistEquivalentIn_parallel (o : ManifoldOrientation (𝓡 2) F) {U : Set F}
    (hU : IsOpen U) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (heU : range e ⊆ U) (r s : ℝ) :
    IsTwistEquivalentIn U (he.parallel r) (he.parallel s) := by
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU he heU r s
  refine .of_isIsotopicToIdIn hh ?_
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg range (funext hmove)

/-- Transverse curves cross at finitely many parameters of a bounded interval. -/
theorem finite_crossings (o : ManifoldOrientation (𝓡 2) F) {γ g : SimpleClosedCurve (𝓡 2) F}
    (ht : γ.IsTransverse g) (c d : ℝ) : (Icc c d ∩ g.toFun ⁻¹' γ.range).Finite := by
  refine (isCompact_Icc.inter_right
    (γ.isCompact_range.isClosed.preimage g.contMDiff_toFun.continuous)).finite
    ⟨discreteTopology_subtype_iff.2 fun t htt => ?_⟩
  obtain ⟨u, hu⟩ := htt.2
  obtain ⟨κ, ρ, hρ, -, -, hκ, hball⟩ := exists_cornerChart o ht hu isOpen_univ trivial
  rw [← disjoint_iff, disjoint_principal_right]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hρ), self_mem_nhdsWithin]
    with v hv hne hvZ
  obtain ⟨w, hw⟩ := hvZ.2
  have hvt : |v - t| < ρ := by simpa [Real.dist_eq] using hv
  have := (hball (0, v - t) (by simpa [Prod.norm_def] using hvt)).2.2.2.1 w (by
    rw [hκ _ hvt, add_sub_cancel]; exact hw)
  exact hne (show v = t by linarith [show v - t = 0 from this])

/-- Transverse curves have finitely many common points. -/
theorem finite_inter_range (o : ManifoldOrientation (𝓡 2) F) {γ g : SimpleClosedCurve (𝓡 2) F}
    (ht : γ.IsTransverse g) : (γ.range ∩ g.range).Finite := by
  rw [← g.image_Ico_inter_preimage γ.range 0]
  exact ((finite_crossings o ht 0 (0 + 1)).subset
    (inter_subset_inter_left _ Ico_subset_Icc_self)).image _

/-- About a parameter which is no crossing, of at least two crossings two consecutive ones lie. -/
theorem exists_consecutive (o : ManifoldOrientation (𝓡 2) F) {γ g : SimpleClosedCurve (𝓡 2) F}
    (ht : γ.IsTransverse g) (h2 : 2 ≤ (γ.range ∩ g.range).ncard) {φ : ℝ} (hφ : g φ ∉ γ.range) :
    ∃ φ₀ φ₁, φ₀ < φ ∧ φ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ g φ₀ ∈ γ.range ∧ g φ₁ ∈ γ.range ∧
      ∀ t ∈ Ioo φ₀ φ₁, g t ∉ γ.range := by
  set Z := g.toFun ⁻¹' γ.range
  have hne : ∀ c, (Icc c (c + 1) ∩ Z).Nonempty := fun c => by
    rw [g.ncard_inter_range γ.range c] at h2
    obtain ⟨t, htI, htZ⟩ : (Ico c (c + 1) ∩ Z).Nonempty :=
      nonempty_of_ncard_ne_zero (show (Ico c (c + 1) ∩ g.toFun ⁻¹' γ.range).ncard ≠ 0 by omega)
    exact ⟨t, Ico_subset_Icc_self htI, htZ⟩
  obtain ⟨φ₀, h₀, hmax⟩ := (finite_crossings o ht (φ - 1) (φ - 1 + 1)).exists_maximalFor id _
    (hne _)
  obtain ⟨φ₁, h₁, hmin⟩ := (finite_crossings o ht φ (φ + 1)).exists_minimalFor id _ (hne _)
  have hlt₀ : φ₀ < φ := lt_of_le_of_ne (by linarith [h₀.1.2]) fun h => hφ (h ▸ h₀.2)
  have hlt₁ : φ < φ₁ := lt_of_le_of_ne h₁.1.1 fun h => hφ (h ▸ h₁.2)
  have hfree : ∀ t ∈ Ioo φ₀ φ₁, g t ∉ γ.range := fun t htI htZ => by
    rcases le_total t φ with h | h
    · exact not_le.2 htI.1 (hmax ⟨⟨by linarith [h₀.1.1, htI.1], by linarith⟩, htZ⟩ htI.1.le)
    · exact not_le.2 htI.2 (hmin ⟨⟨h, by linarith [h₁.1.2, htI.2]⟩, htZ⟩ htI.2.le)
  refine ⟨φ₀, φ₁, hlt₀, hlt₁, not_le.1 fun hle => ?_, h₀.2, h₁.2, hfree⟩
  have hsub : Ico φ₀ (φ₀ + 1) ∩ Z ⊆ {φ₀} := fun t ⟨htI, htZ⟩ => by
    rcases htI.1.eq_or_lt with h | h
    · exact h.symm
    · exact absurd htZ (hfree t ⟨h, by linarith [htI.2]⟩)
  have := ncard_le_ncard hsub (finite_singleton _)
  rw [ncard_singleton, ← g.ncard_inter_range] at this
  omega

/-- The crossings near an interval and outside it keep a distance from it. -/
theorem exists_crossing_gap_Icc (o : ManifoldOrientation (𝓡 2) F) {γ g : SimpleClosedCurve (𝓡 2) F}
    (ht : γ.IsTransverse g) (t₀ t₁ : ℝ) :
    ∃ η > 0, η ≤ 1 ∧ ∀ z ∈ Icc (t₀ - 1) (t₁ + 1) ∩ g.toFun ⁻¹' γ.range,
      (z < t₀ → η < t₀ - z) ∧ (t₁ < z → η < z - t₁) := by
  have hfin := finite_crossings o ht (t₀ - 1) (t₁ + 1)
  have hev : ∀ᶠ η in 𝓝 (0 : ℝ), η < 1 ∧ ∀ z ∈ Icc (t₀ - 1) (t₁ + 1) ∩ g.toFun ⁻¹' γ.range,
      (z < t₀ → η < t₀ - z) ∧ (t₁ < z → η < z - t₁) :=
    (gt_mem_nhds one_pos).and ((eventually_all_finite hfin).2 fun z _ =>
      (eventually_imp_distrib_left.2 fun h => gt_mem_nhds (sub_pos.2 h)).and
        (eventually_imp_distrib_left.2 fun h => gt_mem_nhds (sub_pos.2 h)))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨h₁, h₂⟩ := @hb (ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  exact ⟨ε / 2, by positivity, h₁.le, h₂⟩

namespace IsAnnularBand

variable {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
include he

/-- The parallels near the core are transverse to a curve transverse to the core, and meet it
equally often. -/
theorem eventually_ncard_eq (o : ManifoldOrientation (𝓡 2) F) {g : SimpleClosedCurve (𝓡 2) F}
    (hg : (he.parallel 0).IsTransverse g) :
    ∀ᶠ s in 𝓝 0, (he.parallel s).IsTransverse g ∧
      ((he.parallel s).range ∩ g.range).ncard = ((he.parallel 0).range ∩ g.range).ncard := by
  set Z := g.toFun ⁻¹' (he.parallel 0).range with hZ
  obtain ⟨c, hcI, hc'⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
    ((finite_crossings o hg 0 1))
  have hcZ : c ∉ Z := fun h => hc' ⟨Ioo_subset_Icc_self hcI, h⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (((he.parallel 0).isCompact_range.isClosed.preimage
    g.contMDiff_toFun.continuous).isOpen_compl) c hcZ
  have hfar : ∀ t ∈ Z, ∀ m : ℤ, η ≤ |t - c - m| := fun t ht m => not_lt.1 fun h => by
    have hmem : t - m ∈ Metric.ball c η := by
      rw [Metric.mem_ball, Real.dist_eq]
      rwa [show t - (m : ℝ) - c = t - c - m by ring]
    exact hball hmem (show g (t - m) ∈ (he.parallel 0).range by
      rw [show t - (m : ℝ) = t - m * 1 by ring, g.periodic.sub_int_mul_eq]; exact ht)
  obtain ⟨δ, hδ, hcont⟩ := he.exists_continuation hg hη
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
  obtain ⟨htr, τ, hτ, hsurj⟩ := hcont s (by simpa [Real.dist_eq] using hs)
  refine ⟨htr, ?_⟩
  rw [g.ncard_inter_range _ c, g.ncard_inter_range _ c]
  have hin : ∀ t₀ ∈ Z, (t₀ ∈ Ico c (c + 1) ↔ t₀ + τ t₀ ∈ Ico c (c + 1)) := fun t₀ ht₀ => by
    obtain ⟨hτ₁, hτ₂⟩ := abs_lt.1 (hτ t₀ ht₀).2.1
    have h0 := hfar t₀ ht₀ 0
    have h1 := hfar t₀ ht₀ 1
    push_cast at h0 h1
    rw [sub_zero] at h0
    constructor <;> rintro ⟨h₁, h₂⟩ <;>
      rcases le_abs.1 h0 with a | a <;> rcases le_abs.1 h1 with b | b <;> constructor <;> linarith
  symm
  refine Set.BijOn.ncard_eq (f := fun t₀ => t₀ + τ t₀) ⟨fun t₀ ⟨hI, ht₀⟩ =>
    ⟨(hin t₀ ht₀).1 hI, (hτ t₀ ht₀).1⟩, fun t₀ ⟨_, ht₀⟩ t₁ ⟨_, ht₁⟩ h => (hτ t₀ ht₀).2.2.2 t₁ ht₁ h,
    fun t ⟨hI, ht⟩ => ?_⟩
  obtain ⟨t₀, ht₀, rfl⟩ := hsurj t ht
  exact ⟨t₀, ⟨(hin t₀ ht₀).2 hI, ht₀⟩, rfl⟩

/-- Some parallel as near as desired meets an arc which starts at the core no more often than
the core meets the arc without its start. -/
theorem exists_parallel_arc (o : ManifoldOrientation (𝓡 2) F) {g : SimpleClosedCurve (𝓡 2) F}
    (hg : (he.parallel 0).IsTransverse g) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (ht' : t₁ < t₀ + 1)
    (h₀ : g t₀ ∈ (he.parallel 0).range) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s, s ≠ 0 ∧ |s| < δ ∧ (he.parallel s).IsTransverse g ∧
      ((he.parallel s).range ∩ g.toFun '' Ioo t₀ t₁).ncard ≤
        ((he.parallel 0).range ∩ g.toFun '' Ioc t₀ t₁).ncard := by
  set Z := g.toFun ⁻¹' (he.parallel 0).range with hZ
  obtain ⟨η, hη, hη1, hgap⟩ := exists_crossing_gap_Icc o hg t₀ t₁
  obtain ⟨δ', hδ', hcont⟩ := he.exists_continuation hg hη
  have hd : deriv (fun u => bandHeight e (g u)) t₀ ≠ 0 :=
    (he.isTransverse_parallel_iff g 0).1 hg t₀ (he.mem_range_parallel_iff.1 h₀).1
      (he.mem_range_parallel_iff.1 h₀).2
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  obtain ⟨s, hs0, hsd, hssign⟩ : ∃ s, s ≠ 0 ∧ |s| < min δ δ' ∧
      s * deriv (fun u => bandHeight e (g u)) t₀ < 0 := by
    rcases hd.lt_or_gt with h | h
    · exact ⟨min δ δ' / 2, by positivity, by rw [abs_of_pos (by positivity)]; linarith,
        mul_neg_of_pos_of_neg (by positivity) h⟩
    · exact ⟨-(min δ δ' / 2), by simp [hmin.ne'],
        by rw [abs_neg, abs_of_pos (by positivity)]; linarith,
        mul_neg_of_neg_of_pos (by linarith) h⟩
  obtain ⟨htr, τ, hτ, hsurj⟩ := hcont s (hsd.trans_le (min_le_right _ _))
  refine ⟨s, hs0, hsd.trans_le (min_le_left _ _), htr, ?_⟩
  have hsub : (he.parallel s).range ∩ g.toFun '' Ioo t₀ t₁ ⊆
      (fun z => g (z + τ z)) '' (Ioc t₀ t₁ ∩ Z) := by
    rintro - ⟨hmem, t, htI, rfl⟩
    obtain ⟨z, hzZ, rfl⟩ := hsurj t hmem
    obtain ⟨hτ₁, hτ₂⟩ := abs_lt.1 (hτ z hzZ).2.1
    have hzI : z ∈ Icc (t₀ - 1) (t₁ + 1) := ⟨by linarith [htI.1], by linarith [htI.2]⟩
    obtain ⟨hg₁, hg₂⟩ := hgap z ⟨hzI, hzZ⟩
    refine ⟨z, ⟨⟨lt_of_le_of_ne (not_lt.1 fun h => by linarith [hg₁ h, htI.1]) fun h => ?_,
      not_lt.1 fun h => by linarith [hg₂ h, htI.2]⟩, hzZ⟩, rfl⟩
    have hpos := (hτ z hzZ).2.2.1 hs0
    rw [← h] at hpos
    have ht₀ : 0 < τ t₀ := by
      have h' := htI.1
      rw [← h] at h'
      linarith only [h']
    nlinarith [mul_neg_of_neg_of_pos hssign ht₀]
  have hfin' : (Ioc t₀ t₁ ∩ Z).Finite := (finite_crossings o hg t₀ t₁).subset
    (inter_subset_inter_left _ Ioc_subset_Icc_self)
  refine (ncard_le_ncard hsub (hfin'.image _)).trans ((ncard_image_le hfin').trans (le_of_eq ?_))
  have hinj : InjOn g.toFun (Ioc t₀ t₁) := fun a ha b hb h =>
    g.injOn_Ico (min a b) ⟨min_le_left _ _, by
      rcases min_choice a b with e | e <;> rw [e] <;> linarith [ha.2, hb.1, ha.1]⟩
      ⟨min_le_right _ _, by
      rcases min_choice a b with e | e <;> rw [e] <;> linarith [hb.2, ha.1, hb.1]⟩ h
  rw [inter_comm (he.parallel 0).range, ← image_inter_preimage,
    (hinj.mono inter_subset_left).ncard_image]

end IsAnnularBand

/-- The surgery of two curves at two crossings, seen on a closed set which avoids the crossings. -/
theorem exists_surgery_inter (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (ht : a.IsTransverse b) {x₀ x₁ φ₀ φ₁ : ℝ} (hx : x₀ < x₁) (hx' : x₁ < x₀ + 1) (hφ : φ₀ < φ₁)
    (hφ' : φ₁ < φ₀ + 1) (hends : a x₀ = b φ₀ ∧ a x₁ = b φ₁ ∨ a x₀ = b φ₁ ∧ a x₁ = b φ₀)
    (hfree : ∀ t ∈ Ioo φ₀ φ₁, b t ∉ a.range) {K : Set F} (hK : IsClosed K) (h₀ : a x₀ ∉ K)
    (h₁ : a x₁ ∉ K) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ K = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ K ∧
      ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g := by
  have hkey : ∀ ψ₀ ψ₁, uIoo ψ₀ ψ₁ = Ioo φ₀ φ₁ → ψ₀ ≠ ψ₁ → |ψ₁ - ψ₀| < 1 → a x₀ = b ψ₀ →
      a x₁ = b ψ₁ → ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      γ.range ∩ K = (a.toFun '' Ioo x₀ x₁ ∪ b.toFun '' Ioo φ₀ φ₁) ∩ K ∧
      ∀ g : SimpleClosedCurve (𝓡 2) F, g.range ⊆ K → a.IsTransverse g → b.IsTransverse g →
        γ.IsTransverse g := fun ψ₀ ψ₁ hu hne hlt e₀ e₁ => by
    obtain ⟨γ, hγU, hγK, hγt⟩ := exists_surgery o hU ha hb ht hx hx' hne hlt e₀ e₁
      (hu ▸ hfree) hK.isOpen_compl h₀ h₁
    rw [sdiff_compl, sdiff_compl, hu] at hγK
    exact ⟨γ, hγU, hγK, fun g hg => hγt g (disjoint_left.2 fun x hx hx' => hx' (hg hx))⟩
  rcases hends with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩
  · exact hkey φ₀ φ₁ (uIoo_of_lt hφ) hφ.ne (by rw [abs_of_pos] <;> linarith) e₀ e₁
  · exact hkey φ₁ φ₀ (uIoo_of_gt hφ) hφ.ne' (by rw [abs_of_neg] <;> linarith) e₀ e₁

end Canon
