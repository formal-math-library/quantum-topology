/-
The defect of the scalar curvature along the history of a bubbling-off solution.
-/
import Canon.Lemmas.Riemannian.Geometrisation.DefectLimit
import Canon.Lemmas.Riemannian.Geometrisation.NormalisedHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow

/-!
# The defect along a history

Let the caps of a bubbling-off solution have non-negative scalar curvature and let it start with
`R ≥ -3/(2d)`.  Through an immersion into points that are unscathed back to a time `s` the
space-time integral of the defect `R + 3/(2(t+d))` from `s` to `t` is at most the drop of the
normalised volume from `s` to `t`, surgeries included.

## Main results

* `Riemannian.Surgery.History.volumeAt`: the volume of a history at a time.
* `Riemannian.Surgery.History.antitoneOn_normalised_volumeAt`: its normalisation does not
  increase.
* `Riemannian.Surgery.History.IsBubblingOff.setIntegral_defect_le`: the bound.
* `Riemannian.Surgery.History.scal_limit_eq`: if the normalised volume drops less and less
  between the times `T i a` and `T i b`, limits of the families rescaled by `T i` have scalar
  curvature `-3/(2t)`.
-/

open Bundle Set Function MeasureTheory Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 5

noncomputable section

namespace Riemannian

open Coord (Space)

/-- The density `√G (R + n/(2(t+d))) (t+d)^(-n/2)` of the drop of the normalised volume for a
family of metrics in coordinates. -/
def Coord.normalisedDefect {n : ℕ} (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (d : ℝ)
    (p : ℝ × Space n) : ℝ :=
  (gramDensity (G p.1 p.2)).toReal * (Coord.scal (G p.1) p.2 + n / (2 * (p.1 + d))) *
    (p.1 + d) ^ (-(n : ℝ) / 2)

/-- The scalar curvature of a pullback by an immersion. -/
theorem Surgery.scal_pullback_of_contMDiffOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {U : Set (Space n)} (hU : IsOpen U) {φ : Space n → M}
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hinj : ∀ y ∈ U, Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) {y : Space n} (hy : y ∈ U) :
    Coord.scal (pullback g φ) y = Global.scal g (φ y) := by
  have he := chart_mem_atlas (Space n) (φ y)
  have hs := mem_chart_source (Space n) (φ y)
  obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hy he hs
  rw [Global.scal_eq g he hs]
  exact Coord.scal_pullback (τ := chartAt (Space n) (φ y) ∘ φ)
    (isMetricOn_pullback_of_injective_mfderiv g hU hφ hinj) (isMetricOn_chartMetric g he) hy
    ((chartAt (Space n) (φ y)).map_source hs) (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp

namespace Surgery

universe u

variable {P : SurgeryParams} {S : Stage.{u}} {d : ℝ}

/-- On a stage the space-time integral of the defect over a parametrised piece is at most the
drop of the normalised volume. -/
theorem Stage.setIntegral_defect_le (S : Stage.{u}) (hd : 0 < S.start + d)
    (h0 : S.HasScalBound d S.start) {U K : Set (Space 3)} (hU : IsOpen U)
    {φ : Space 3 → S.space.carrier} (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hKinj : InjOn φ K) {p q : ℝ} (hp : S.start ≤ p) (hpq : p ≤ q) (hq : q ≤ S.finish) :
    ∫ z in Icc p q ×ˢ K, Coord.normalisedDefect (fun t => pullback (S.metric t) φ) d z ≤
      S.volume p * (p + d) ^ (-(3 : ℝ) / 2) - S.volume q * (q + d) ^ (-(3 : ℝ) / 2) := by
  rcases hpq.eq_or_lt with rfl | hlt
  · rw [setIntegral_measure_zero _ (by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Icc_self, Real.volume_singleton, zero_mul])]
    simp
  borelize S.space.carrier
  have hc : ((3 : ℕ) : ℝ) = 3 := Nat.cast_ofNat
  have hsub : Icc p q ⊆ Icc S.start S.finish := Icc_subset_Icc hp hq
  have hp0 : ∀ x, -((3 : ℕ) : ℝ) / (2 * (p + d)) ≤ Global.scal (S.metric p) x := fun x => by
    rw [hc]; exact Stage.hasScalBound hd h0 (hsub (left_mem_Icc.2 hpq)) x
  have hflow := S.flow.mono hsub ordConnected_Icc
    ⟨p, left_mem_Icc.2 hpq, q, right_mem_Icc.2 hpq, hlt.ne⟩
  have hfam := hflow.isFlowOn_pullback hU hφ hinj
  have h := hflow.setIntegral_defect_le (G := fun t => pullback (S.metric t) φ) (d := d)
    (by norm_num : 0 < 3) hpq (by linarith) hp0 hU hφ (fun t _ y _ u v => rfl) hK hKU hKinj
    (hfam.contDiffOn.continuousOn.mono (prod_mono subset_rfl hKU))
  rw [← Stage.volume_eq, ← Stage.volume_eq, hc] at h
  refine le_trans (le_of_eq ?_) h
  refine setIntegral_congr_fun (isCompact_Icc.prod hK).measurableSet fun z hz => ?_
  simp only [Coord.normalisedDefect, scal_pullback_of_contMDiffOn _ hU hφ hinj (hKU hz.2), hc]

namespace History

/-- The volume of a history at a time: that of the last stage that has started by then. -/
def volumeAt : {S : Stage.{u}} → History S → ℝ → ℝ
  | _, .start S, t => S.volume t
  | _, .surgery H B _, t => if B.start ≤ t then B.volume t else H.volumeAt t

/-- During the last stage the volume is that of the stage. -/
theorem volumeAt_of_start_le {H : History S} {t : ℝ} (ht : S.start ≤ t) :
    H.volumeAt t = S.volume t := by
  cases H with
  | start S => rfl
  | surgery H B old => exact if_pos ht

/-- The normalised volume of a history does not increase, surgeries included. -/
theorem antitoneOn_normalised_volumeAt {d : ℝ} (hd : 0 < d) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CapsNonneg →
      H.first.HasScalBound d 0 →
      AntitoneOn (fun t => H.volumeAt t * (t + d) ^ (-(3 : ℝ) / 2)) (Icc 0 S.finish) := by
  intro S H
  induction H with
  | start S =>
    intro hbo _ h0
    obtain ⟨hs, -, -⟩ := hbo
    have := Stage.antitoneOn_volume (S := S) (d := d) (by linarith) (hs.symm ▸ h0)
    rwa [hs] at this
  | @surgery A H B old ih =>
    intro hbo hcaps h0
    obtain ⟨hA, hsurg, hB⟩ := hbo
    have hR := (normalised_bounds hd hA hcaps.1 h0 A.finish
      (right_mem_Icc.2 A.start_lt_finish.le)).1
    have hAf : 0 ≤ A.finish := hA.isValid.start_nonneg.trans A.start_lt_finish.le
    obtain ⟨hR', hV'⟩ := hsurg.bounds_start (by linarith) hcaps.2 hR
    have hanti := Stage.antitoneOn_volume (S := B) (d := d) (by linarith [hB.start_nonneg]) hR'
    intro s hs u hu hsu
    simp only [volumeAt]
    by_cases hsB : B.start ≤ s
    · rw [if_pos hsB, if_pos (hsB.trans hsu)]
      exact hanti ⟨hsB, hs.2⟩ ⟨hsB.trans hsu, hu.2⟩ hsu
    rw [if_neg hsB]
    rw [not_le, hsurg.time_eq] at hsB
    by_cases huB : B.start ≤ u
    · rw [if_pos huB]
      refine (hanti (left_mem_Icc.2 B.start_lt_finish.le) ⟨huB, hu.2⟩ huB).trans ?_
      simp only
      rw [hsurg.time_eq] at hV' ⊢
      refine le_trans ?_ (ih hA hcaps.1 h0 ⟨hs.1, hsB.le⟩ (right_mem_Icc.2 hAf) hsB.le)
      simp only
      rw [volumeAt_of_start_le A.start_lt_finish.le]
      exact mul_le_mul_of_nonneg_right hV' (Real.rpow_nonneg (by linarith) _)
    · rw [if_neg huB]
      rw [not_le, hsurg.time_eq] at huB
      exact ih hA hcaps.1 h0 ⟨hs.1, hsB.le⟩ ⟨hu.1, huB.le⟩ hsu

/-- The identification at a surgery keeps an immersion one. -/
theorem _root_.Riemannian.Surgery.IsSurgery.injective_mfderiv_comp {A B : Stage.{u}}
    {old : OpenPartialHomeomorph B.space.carrier A.space.carrier} (h : IsSurgery P A B old)
    {U : Set (Space 3)} (hU : IsOpen U) {φ : Space 3 → B.space.carrier}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y))
    (hmem : ∀ y ∈ U, φ y ∈ old.source) {y : Space 3} (hy : y ∈ U) :
    Injective (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y) := by
  rw [mfderiv_comp y ((h.contMDiffOn_old.contMDiffAt
    (old.open_source.mem_nhds (hmem y hy))).mdifferentiableAt (by simp))
    ((hφ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  refine fun v w hvw => hinj y hy ?_
  by_contra hne
  set a := mfderiv (𝓡 3) (𝓡 3) φ y v
  set b := mfderiv (𝓡 3) (𝓡 3) φ y w
  have hd : mfderiv (𝓡 3) (𝓡 3) old (φ y) (a - b) = 0 :=
    (map_sub (mfderiv (𝓡 3) (𝓡 3) old (φ y)) a b).trans (sub_eq_zero.2 hvw)
  have h0 := h.isometry (φ y) (hmem y hy) (a - b) (a - b)
  rw [hd] at h0
  exact ((B.metric B.start).pos (φ y) (a - b) (sub_ne_zero.2 hne)).ne' (h0.symm.trans (by simp))

/-- Along a history the scalar curvature at unscathed points keeps the bound `-3/(2(t+d))`. -/
theorem IsBubblingOff.neg_div_le_scal_family (hd : 0 < d) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CapsNonneg →
      H.first.HasScalBound d 0 → ∀ {φ : Space 3 → S.space.carrier} {U : Set (Space 3)}, IsOpen U →
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U →
      (∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) →
      ∀ {s τ : ℝ}, 0 ≤ s → s ≤ τ → τ ≤ S.finish → (∀ y ∈ U, H.IsUnscathed s (φ y)) →
      ∀ y ∈ U, -3 / (2 * (τ + d)) ≤ Coord.scal (H.family φ τ) y := by
  intro S H
  induction H with
  | start S =>
    intro hbo hcaps h0 φ U hU hφ hinj s τ hs hsτ hτ _ y hy
    have hτ' : τ ∈ Icc S.start S.finish := ⟨hbo.1.trans_le (hs.trans hsτ), hτ⟩
    rw [family_eq_of_start_le hτ'.1, scal_pullback_of_contMDiffOn _ hU hφ hinj hy]
    exact (normalised_bounds hd hbo hcaps h0 τ hτ').1 (φ y)
  | @surgery A H B old ih =>
    intro hbo hcaps h0 φ U hU hφ hinj s τ hs hsτ hτ hun y hy
    by_cases hBτ : B.start ≤ τ
    · rw [family_eq_of_start_le hBτ, scal_pullback_of_contMDiffOn _ hU hφ hinj hy]
      exact (normalised_bounds hd hbo hcaps h0 τ ⟨hBτ, hτ⟩).1 (φ y)
    · have hBs : ¬B.start ≤ s := fun h => hBτ (h.trans hsτ)
      have hmem : ∀ z ∈ U, φ z ∈ old.source ∧ H.IsUnscathed s (old (φ z)) := fun z hz =>
        (hun z hz).resolve_left hBs
      obtain ⟨hA, hsurg, -⟩ := hbo
      rw [show (History.surgery H B old).family φ τ = H.family (old ∘ φ) τ from if_neg hBτ]
      exact ih hA hcaps.1 h0 hU
        (hsurg.contMDiffOn_old.comp hφ fun z hz => (hmem z hz).1)
        (fun z hz => hsurg.injective_mfderiv_comp hU hφ hinj (fun z hz => (hmem z hz).1) hz) hs hsτ
        ((not_le.1 hBτ).le.trans hsurg.time_eq.le) (fun z hz => (hmem z hz).2) y hy

/-- The defect of the family is continuous in time and space where it is unscathed. -/
theorem IsBubblingOff.continuousOn_family {H : History S} (h : H.IsBubblingOff P)
    {φ : Space 3 → S.space.carrier} {U : Set (Space 3)} (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) {s : ℝ}
    (hun : ∀ y ∈ U, H.IsUnscathed s (φ y)) (hs : s < S.finish) :
    ContinuousOn (fun p : ℝ × Space 3 => H.family φ p.1 p.2) (Icc s S.finish ×ˢ U) ∧
      ContinuousOn (fun p : ℝ × Space 3 => Coord.scal (H.family φ p.1) p.2)
        (Icc s S.finish ×ˢ U) := by
  have hG := h.isFlowOn_family hU hφ hinj hun
  exact ⟨hG.contDiffOn.continuousOn.congr fun p hp => by simp only [max_eq_right hp.1.1],
    (hG.isMetricFamilyOn ordConnected_Icc
      ⟨s, left_mem_Icc.2 hs.le, _, right_mem_Icc.2 hs.le, hs.ne⟩).contDiffOn_scal.continuousOn.congr
      fun p hp => by simp only [max_eq_right hp.1.1]⟩

/-- The defect density of the family is integrable on compact pieces. -/
theorem IsBubblingOff.integrableOn_defect (hd : 0 < d) {H : History S} (h : H.IsBubblingOff P)
    {φ : Space 3 → S.space.carrier} {U K : Set (Space 3)} (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) {s t : ℝ}
    (hun : ∀ y ∈ U, H.IsUnscathed s (φ y)) (hK : IsCompact K) (hKU : K ⊆ U) (hs0 : 0 ≤ s)
    (ht : t ≤ S.finish) :
    IntegrableOn (Coord.normalisedDefect (H.family φ) d) (Icc s t ×ˢ K) := by
  rcases le_or_gt t s with hts | hst
  · refine IntegrableOn.of_measure_zero ?_
    refine measure_mono_null (prod_mono (Icc_subset_Icc_right hts) subset_rfl) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Icc_self, Real.volume_singleton, zero_mul]
  obtain ⟨h1, h2⟩ := h.continuousOn_family hU hφ hinj hun (hst.trans_le ht)
  have hsub : Icc s t ×ˢ K ⊆ Icc s S.finish ×ˢ U := prod_mono (Icc_subset_Icc_right ht) hKU
  have hne : ∀ p ∈ Icc s t ×ˢ K, p.1 + d ≠ 0 := fun p hp => by linarith [hp.1.1]
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hK) ?_
  exact ((continuous_gramDensity_toReal.comp_continuousOn (h1.mono hsub)).mul
    ((h2.mono hsub).add (continuousOn_const.div (by fun_prop)
      fun p hp => mul_ne_zero two_ne_zero (hne p hp)))).mul
    (((continuous_fst.add continuous_const).continuousOn).rpow_const
      fun p hp => Or.inl (hne p hp))

/-- **The defect along a history.** Through an immersion into points that are unscathed back to
the time `s` the space-time integral of the defect from `s` to `t` is at most the drop of the
normalised volume. -/
theorem IsBubblingOff.setIntegral_defect_le (hd : 0 < d) :
    ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → H.CapsNonneg →
      H.first.HasScalBound d 0 → ∀ {φ : Space 3 → S.space.carrier} {U K : Set (Space 3)},
      IsOpen U → ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U →
      (∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) → IsCompact K → K ⊆ U → InjOn φ K →
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ∈ Icc S.start S.finish →
      (∀ y ∈ U, H.IsUnscathed s (φ y)) →
      ∫ z in Icc s t ×ˢ K, Coord.normalisedDefect (H.family φ) d z ≤
        H.volumeAt s * (s + d) ^ (-(3 : ℝ) / 2) - S.volume t * (t + d) ^ (-(3 : ℝ) / 2) := by
  intro S H
  induction H with
  | start S =>
    intro hbo hcaps h0 φ U K hU hφ hinj hK hKU hKinj s t hs hst ht _
    obtain ⟨hz, -, -⟩ := hbo
    refine le_trans (le_of_eq (setIntegral_congr_fun (isCompact_Icc.prod hK).measurableSet
      fun z _ => rfl)) (Stage.setIntegral_defect_le S (by linarith) (hz.symm ▸ h0) hU hφ hinj hK
        hKU hKinj (hz.trans_le hs) hst ht.2)
  | @surgery A H B old ih =>
    intro hbo hcaps h0 φ U K hU hφ hinj hK hKU hKinj s t hs hst ht hun
    have hbo' := hbo
    obtain ⟨hA, hsurg, hB⟩ := hbo
    have hdB : 0 < B.start + d := by linarith [hB.start_nonneg]
    have hBb := (normalised_bounds hd hbo' hcaps h0 B.start
      (left_mem_Icc.2 B.start_lt_finish.le)).1
    have hlast : ∀ p q, B.start ≤ p → p ≤ q → q ≤ B.finish →
        ∫ z in Icc p q ×ˢ K, Coord.normalisedDefect ((History.surgery H B old).family φ) d z ≤
          B.volume p * (p + d) ^ (-(3 : ℝ) / 2) - B.volume q * (q + d) ^ (-(3 : ℝ) / 2) :=
      fun p q hp hpq hq => le_trans (le_of_eq (setIntegral_congr_fun
        (isCompact_Icc.prod hK).measurableSet fun z hz => by
          simp only [Coord.normalisedDefect, family_eq_of_start_le (hp.trans hz.1.1)]))
        (B.setIntegral_defect_le hdB hBb hU hφ hinj hK hKU hKinj hp hpq hq)
    rcases le_or_gt B.start s with hBs | hsB
    · rw [volumeAt_of_start_le hBs]
      exact hlast s t hBs hst ht.2
    have hmem : ∀ z ∈ U, φ z ∈ old.source ∧ H.IsUnscathed s (old (φ z)) := fun z hz =>
      (hun z hz).resolve_left hsB.not_ge
    have hdA : 0 < A.finish + d := by rw [← hsurg.time_eq]; exact hdB
    obtain ⟨hR, -⟩ := normalised_bounds hd hA hcaps.1 h0 A.finish
      (right_mem_Icc.2 A.start_lt_finish.le)
    have hVB := mul_le_mul_of_nonneg_right (hsurg.bounds_start hdA hcaps.2 hR).2
      (Real.rpow_nonneg hdA.le (-(3 : ℝ) / 2))
    have hIH := ih hA hcaps.1 h0 hU (hsurg.contMDiffOn_old.comp hφ fun z hz => (hmem z hz).1)
      (fun z hz => hsurg.injective_mfderiv_comp hU hφ hinj (fun z hz => (hmem z hz).1) hz) hK hKU
      (old.injOn.comp hKinj fun z hz => (hmem z (hKU hz)).1) hs
      (hsB.le.trans hsurg.time_eq.le) (right_mem_Icc.2 A.start_lt_finish.le)
      fun z hz => (hmem z hz).2
    rw [← hsurg.time_eq] at hIH hVB
    have hint := hbo'.integrableOn_defect hd hU hφ hinj hun hK hKU hs ht.2
    have hae : (Ico s B.start ×ˢ K : Set (ℝ × Space 3)) =ᵐ[volume] Icc s B.start ×ˢ K := by
      rw [Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ico_ae_eq_Icc (ae_eq_refl K)
    have hfirst : ∫ z in Ico s B.start ×ˢ K,
        Coord.normalisedDefect ((History.surgery H B old).family φ) d z =
          ∫ z in Icc s B.start ×ˢ K, Coord.normalisedDefect (H.family (old ∘ φ)) d z :=
      (setIntegral_congr_fun (measurableSet_Ico.prod hK.measurableSet) fun z hz => by
        simp only [Coord.normalisedDefect, History.family, if_neg hz.1.2.not_ge]).trans
        (setIntegral_congr_set hae)
    have hunion : Icc s t ×ˢ K = Ico s B.start ×ˢ K ∪ Icc B.start t ×ˢ K := by
      rw [← union_prod, Ico_union_Icc_eq_Icc hsB.le ht.1]
    rw [hunion, setIntegral_union (disjoint_left.2 fun z h1 h2 => h1.1.2.not_ge h2.1.1)
      (isCompact_Icc.prod hK).measurableSet
      (hint.mono_set (hunion.symm ▸ subset_union_left))
      (hint.mono_set (hunion.symm ▸ subset_union_right)), hfirst,
      show (History.surgery H B old).volumeAt s = H.volumeAt s from if_neg hsB.not_ge]
    linarith [hlast B.start t le_rfl ht.1 ht.2]

/-- The space-time integral of the defect of a family rescaled by `T` is at most the drop of the
normalised volume from `T a` to `T b`. -/
theorem setIntegral_rescaled_defect_le {P : SurgeryParams} {S : Stage.{u}} {H : History S}
    {d : ℝ} (hd0 : 0 < d) (hbo : H.IsBubblingOff P) (hcaps : H.CapsNonneg)
    (h0 : H.first.HasScalBound d 0) {φ : Space 3 → S.space.carrier} {U K : Set (Space 3)}
    (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) (hK : IsCompact K) (hKU : K ⊆ U)
    (hKinj : InjOn φ K) {a b T : ℝ} (ha : 0 < a) (hab : a < b) (hT : 0 < T)
    (htb : T * b ∈ Icc S.start S.finish) (hun : ∀ y ∈ U, H.IsUnscathed (T * a) (φ y)) :
    ∫ p in Icc a b ×ˢ K, (gramDensity (T⁻¹ • H.family φ (T * p.1) p.2)).toReal *
        (Coord.scal (fun z => T⁻¹ • H.family φ (T * p.1) z) p.2 +
          ((3 : ℕ) : ℝ) / (2 * (p.1 + d / T))) * (p.1 + d / T) ^ (-((3 : ℕ) : ℝ) / 2) ≤
      H.volumeAt (T * a) * (T * a + d) ^ (-(3 : ℝ) / 2) -
        S.volume (T * b) * (T * b + d) ^ (-(3 : ℝ) / 2) := by
  have hscal : ∀ p ∈ Icc a b ×ˢ K, Coord.scal (fun z => T⁻¹ • H.family φ (T * p.1) z) p.2 =
      T * Coord.scal (H.family φ (T * p.1)) p.2 := fun p hp => by
    have hm := (hbo.isFlowOn_family hU hφ hinj hun).isMetricOn (T * p.1)
    simp only [max_eq_right (mul_le_mul_of_nonneg_left hp.1.1 hT.le)] at hm
    rw [hm.scal_const_smul (hKU hp.2) (inv_pos.2 hT), inv_inv]
  have hTab : T * a ≤ T * b := mul_le_mul_of_nonneg_left hab.le hT.le
  refine le_trans (le_of_eq ?_) (hbo.setIntegral_defect_le hd0 hcaps h0 hU hφ hinj hK hKU
    hKinj (by positivity) hTab htb hun)
  set F := Coord.normalisedDefect (H.family φ) d
  have hint : IntegrableOn F (Icc (T * a) (T * b) ×ˢ K) :=
    hbo.integrableOn_defect hd0 hU hφ hinj hun hK hKU (by positivity) htb.2
  have hkey : ∀ p ∈ Icc a b ×ˢ K,
      (gramDensity (T⁻¹ • H.family φ (T * p.1) p.2)).toReal *
        (Coord.scal (fun z => T⁻¹ • H.family φ (T * p.1) z) p.2 +
          ((3 : ℕ) : ℝ) / (2 * (p.1 + d / T))) *
        (p.1 + d / T) ^ (-((3 : ℕ) : ℝ) / 2) = T * F (T * p.1, p.2) := by
    intro p hp
    rw [hscal p hp]
    have hp0 : 0 < T * p.1 + d := by
      have := mul_pos hT (ha.trans_le hp.1.1)
      linarith
    have e : p.1 + d / T = T⁻¹ * (T * p.1 + d) := by field_simp
    have hg : ∀ B : Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ, (gramDensity (T⁻¹ • B)).toReal =
        T⁻¹ ^ ((3 : ℝ) / 2) * (gramDensity B).toReal := by
      intro B
      simp only [gramDensity, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      rw [show (Matrix.of fun j k : Fin 3 => (T⁻¹ • B) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1)) = T⁻¹ • Matrix.of (fun j k : Fin 3 =>
          B (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)) from by ext j k; simp,
        Matrix.det_smul, Real.sqrt_mul (by positivity), Fintype.card_fin]
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    simp only [F, Coord.normalisedDefect, e, hg]
    rw [Real.mul_rpow (by positivity) hp0.le]
    have hw : (T⁻¹) ^ ((3 : ℝ) / 2) * (T⁻¹) ^ (-((3 : ℕ) : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    calc _ = ((T⁻¹) ^ ((3 : ℝ) / 2) * (T⁻¹) ^ (-((3 : ℕ) : ℝ) / 2)) * (T *
          ((gramDensity (H.family φ (T * p.1) p.2)).toReal *
          (Coord.scal (H.family φ (T * p.1)) p.2 +
            ((3 : ℕ) : ℝ) / (2 * (T * p.1 + d))) *
          (T * p.1 + d) ^ (-((3 : ℕ) : ℝ) / 2))) := by field_simp
      _ = _ := by rw [hw, one_mul]
  rw [setIntegral_congr_fun (isCompact_Icc.prod hK).measurableSet hkey]
  have hcomp : IntegrableOn (fun p : ℝ × Space 3 => T * F (T * p.1, p.2)) (Icc a b ×ˢ K) := by
    obtain ⟨hGc, hrc, -⟩ : ContinuousOn
          (fun p : ℝ × Space 3 => H.family φ (T * p.1) p.2) (Icc a b ×ˢ K) ∧
        ContinuousOn (fun p : ℝ × Space 3 =>
          Coord.scal (H.family φ (T * p.1)) p.2) (Icc a b ×ˢ K) ∧ True := by
      obtain ⟨h1, h2⟩ := hbo.continuousOn_family hU hφ hinj hun
        ((mul_lt_mul_of_pos_left hab hT).trans_le htb.2)
      have hmaps : MapsTo (fun p : ℝ × Space 3 => (T * p.1, p.2)) (Icc a b ×ˢ K)
          (Icc (T * a) S.finish ×ˢ U) := fun p hp =>
        ⟨⟨mul_le_mul_of_nonneg_left hp.1.1 hT.le,
          (mul_le_mul_of_nonneg_left hp.1.2 hT.le).trans htb.2⟩, hKU hp.2⟩
      exact ⟨h1.comp (Continuous.continuousOn (by fun_prop)) hmaps,
        ContinuousOn.comp (g := fun q : ℝ × Space 3 => Coord.scal (H.family φ q.1) q.2)
          (f := fun p : ℝ × Space 3 => (T * p.1, p.2)) (t := Icc (T * a) S.finish ×ˢ U)
          h2 (Continuous.continuousOn (by fun_prop)) hmaps, trivial⟩
    have hne : ∀ p ∈ Icc a b ×ˢ K, T * p.1 + d ≠ 0 := fun p hp => by
      linarith [mul_pos hT (ha.trans_le hp.1.1)]
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hK) (continuousOn_const.mul ?_)
    exact ((continuous_gramDensity_toReal.comp_continuousOn hGc).mul
      (hrc.add (continuousOn_const.div (by fun_prop)
        fun p hp => mul_ne_zero two_ne_zero (hne p hp)))).mul
      ((Continuous.continuousOn (by fun_prop)).rpow_const fun p hp => Or.inl (hne p hp))
  rw [Measure.volume_eq_prod, setIntegral_prod _ hcomp, setIntegral_prod _ hint]
  simp only [integral_const_mul, integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hTab,
    intervalIntegral.integral_comp_mul_left (f := fun τ => ∫ y in K, F (τ, y)) hT.ne',
    smul_eq_mul, mul_inv_cancel_left₀ hT.ne']

/-- **Limits of rescaled histories.** Let histories be seen through parametrisations of points
unscathed back to `T i a`, and let their normalised volume drop less and less up to `T i b`. If
the families rescaled by `T i` converge on `[a, b] × K`, with their scalar curvatures, to a
nondegenerate limit, its scalar curvature is `-3/(2t)`. -/
theorem scal_limit_eq {ι : Type*} {l : Filter ι} [l.NeBot] {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {P : ι → SurgeryParams} {S : ι → Stage.{u}} (H : ∀ i, History (S i)) {d T : ι → ℝ}
    {φ : ∀ i, Space 3 → (S i).space.carrier} {U K : Set (Space 3)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hH : ∀ᶠ i in l, 0 < d i ∧ 0 < T i ∧ (H i).IsBubblingOff (P i) ∧
      (H i).CapsNonneg ∧ (H i).first.HasScalBound (d i) 0 ∧
      T i * b ∈ Icc (S i).start (S i).finish ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ (φ i) U ∧
      (∀ y ∈ U, Injective (mfderiv (𝓡 3) (𝓡 3) (φ i) y)) ∧ InjOn (φ i) K ∧
      ∀ y ∈ U, (H i).IsUnscathed (T i * a) (φ i y))
    (hd : Tendsto (fun i => d i / T i) l (𝓝 0))
    (hdrop : Tendsto (fun i => (H i).volumeAt (T i * a) * (T i * a + d i) ^ (-(3 : ℝ) / 2) -
      (S i).volume (T i * b) * (T i * b + d i) ^ (-(3 : ℝ) / 2)) l (𝓝 0))
    {G₀ : ℝ × Space 3 → Space 3 →L[ℝ] Space 3 →L[ℝ] ℝ} {R : ℝ × Space 3 → ℝ}
    (hG₀ : ContinuousOn G₀ (Icc a b ×ˢ K)) (hR : ContinuousOn R (Icc a b ×ˢ K))
    (hGlim : ∀ p ∈ Icc a b ×ˢ K, Tendsto (fun q : ι × ℝ × Space 3 =>
        (T q.1)⁻¹ • (H q.1).family (φ q.1) (T q.1 * q.2.1) q.2.2)
      (l ×ˢ 𝓝[Icc a b ×ˢ K] p) (𝓝 (G₀ p)))
    (hRlim : ∀ p ∈ Icc a b ×ˢ K, Tendsto (fun q : ι × ℝ × Space 3 =>
        T q.1 * Coord.scal ((H q.1).family (φ q.1) (T q.1 * q.2.1)) q.2.2)
      (l ×ˢ 𝓝[Icc a b ×ˢ K] p) (𝓝 (R p)))
    (hpos : ∀ p ∈ Icc a b ×ˢ K, gramDensity (G₀ p) ≠ 0)
    {t : ℝ} (ht : t ∈ Ioo a b) {y : Space 3} (hy : y ∈ interior K) :
    R (t, y) = -3 / (2 * t) := by
  have hev : ∀ᶠ i in l, ContinuousOn
        (fun p : ℝ × Space 3 => (T i)⁻¹ • (H i).family (φ i) (T i * p.1) p.2) (Icc a b ×ˢ K) ∧
      ContinuousOn
        (fun p : ℝ × Space 3 => T i * Coord.scal ((H i).family (φ i) (T i * p.1)) p.2)
        (Icc a b ×ˢ K) ∧
      ∀ p ∈ Icc a b ×ˢ K, -((3 : ℕ) : ℝ) / (2 * (p.1 + d i / T i)) ≤
        T i * Coord.scal ((H i).family (φ i) (T i * p.1)) p.2 := by
    filter_upwards [hH] with i ⟨hd0, hT, hbo, hcaps, h0, htb, hφ, hinj, _, hun⟩
    have hlt : T i * a < (S i).finish := (mul_lt_mul_of_pos_left hab hT).trans_le htb.2
    obtain ⟨h1, h2⟩ := hbo.continuousOn_family hU hφ hinj hun hlt
    have hmaps : MapsTo (fun p : ℝ × Space 3 => (T i * p.1, p.2)) (Icc a b ×ˢ K)
        (Icc (T i * a) (S i).finish ×ˢ U) := fun p hp =>
      ⟨⟨mul_le_mul_of_nonneg_left hp.1.1 hT.le,
        (mul_le_mul_of_nonneg_left hp.1.2 hT.le).trans htb.2⟩, hKU hp.2⟩
    have h2' : ContinuousOn (fun p : ℝ × Space 3 =>
        Coord.scal ((H i).family (φ i) (T i * p.1)) p.2) (Icc a b ×ˢ K) :=
      ContinuousOn.comp (g := fun q : ℝ × Space 3 => Coord.scal ((H i).family (φ i) q.1) q.2)
        (f := fun p : ℝ × Space 3 => (T i * p.1, p.2)) (t := Icc (T i * a) (S i).finish ×ˢ U)
        h2 (Continuous.continuousOn (by fun_prop)) hmaps
    have h1' : ContinuousOn (fun p : ℝ × Space 3 => (H i).family (φ i) (T i * p.1) p.2)
        (Icc a b ×ˢ K) :=
      ContinuousOn.comp (g := fun q : ℝ × Space 3 => (H i).family (φ i) q.1 q.2)
        (f := fun p : ℝ × Space 3 => (T i * p.1, p.2)) (t := Icc (T i * a) (S i).finish ×ˢ U)
        h1 (Continuous.continuousOn (by fun_prop)) hmaps
    refine ⟨h1'.fun_const_smul ((T i)⁻¹),
      continuousOn_const.mul h2', ?_⟩
    intro p hp
    have hb := hbo.neg_div_le_scal_family hd0 hcaps h0 hU hφ hinj (by positivity)
      (hmaps hp).1.1 (hmaps hp).1.2 hun p.2 (hKU hp.2)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb hT.le)
    have hp0 : 0 < p.1 := ha.trans_le hp.1.1
    field_simp
    norm_num
  refine (scal_limit_eq_of_tendsto_setIntegral (n := 3) ha
    (G := fun i p => (T i)⁻¹ • (H i).family (φ i) (T i * p.1) p.2)
    (r := fun i p => T i * Coord.scal ((H i).family (φ i) (T i * p.1)) p.2) hK hev hd ?_ hG₀ hR
    hGlim hRlim hpos ht hy).trans (by norm_num)
  refine squeeze_zero' ?_ ?_ hdrop
  · filter_upwards [hev, hH] with i ⟨_, _, hb⟩ ⟨hd0, hT, _⟩
    refine setIntegral_nonneg (isCompact_Icc.prod hK).measurableSet fun p hp => ?_
    have h1 := hb p hp
    rw [neg_div] at h1
    have hp0 : 0 < p.1 + d i / T i := by linarith [ha.trans_le hp.1.1, div_pos hd0 hT]
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (by linarith)) (Real.rpow_nonneg hp0.le _)
  · filter_upwards [hH] with i ⟨hd0, hT, hbo, hcaps, h0, htb, hφ, hinj, hKinj, hun⟩
    refine le_trans (le_of_eq ?_) (setIntegral_rescaled_defect_le hd0 hbo hcaps h0 hU hφ hinj hK
      hKU hKinj ha hab hT htb hun)
    refine setIntegral_congr_fun (isCompact_Icc.prod hK).measurableSet fun p hp => ?_
    have hm := (hbo.isFlowOn_family hU hφ hinj hun).isMetricOn (T i * p.1)
    simp only [max_eq_right (mul_le_mul_of_nonneg_left hp.1.1 hT.le)] at hm
    simp only [hm.scal_const_smul (hKU hp.2) (inv_pos.2 hT), inv_inv]

end History

end Surgery

end Riemannian

end
