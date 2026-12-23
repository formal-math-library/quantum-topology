/-
The flow seen through a parametrisation of unscathed points of a history.
-/
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.PositiveRicci.Setting
import Canon.Lemmas.Riemannian.Surgery.Compactness.FlowGluing
import Canon.Lemmas.Riemannian.Surgery.Existence.History
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Pullback

/-!
# The flow on unscathed points

An immersion of an open set of coordinates pulls a Ricci flow back to a flow in coordinates. At a
surgery the part that was already there is isometric to where it came from, so through an
immersion into points that no surgery touched back to a time `s` the flows of the stages agree at
the surgery times and glue to one flow from `s` on.

* `Riemannian.IsRicciFlowOn.isFlowOn_pullback`: the pullback of a flow by an immersion.
* `Riemannian.Surgery.History.IsBubblingOff.isFlowOn_family`: the flow of a history.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space vec)

variable {n : ℕ}

/-- A flow whose metrics are held constant before a time is a flow from that time on. -/
theorem Coord.IsFlowOn.comp_max {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    {U : Set (Space n)} {s b : ℝ} (hG : Coord.IsFlowOn G I U)
    (hsub : ∀ y ∈ U, Icc s b ⊆ I) : Coord.IsFlowOn (fun t => G (max s t)) (Icc s b) U where
  isMetricOn t := hG.isMetricOn _
  contDiffOn q hq := ((hG.contDiffOn q ⟨hsub q.2 hq.2 hq.1, hq.2⟩).mono
    (prod_mono (hsub q.2 hq.2) subset_rfl)).congr
    (fun r hr => by simp only [max_eq_right hr.1.1]) (by simp only [max_eq_right hq.1.1])
  hasDerivWithinAt t ht y hy i j := by
    rw [max_eq_right ht.1]
    exact ((hG.hasDerivWithinAt t (hsub y hy ht) y hy i j).mono (hsub y hy)).congr
      (fun r hr => by simp only [max_eq_right hr.1]) (by simp only [max_eq_right ht.1])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M] {φ : Space n → M} {U : Set (Space n)}

namespace Surgery

/-- Read in a chart a smooth map of an open set pulls the metric in the chart back to the
pullback. -/
theorem pullsBackNear_pullback_of_contMDiffOn (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)) (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U) {y : Space n} (hy : y ∈ U)
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ atlas (Space n) M) (hye : φ y ∈ e.source) :
    ContDiffAt ℝ ∞ (e ∘ φ) y ∧
      PullsBackNear (pullback g φ) (chartMetric g.inner e) (e ∘ φ) y := by
  have hr : OpenPartialHomeomorph.refl (Space n) ∈ atlas (Space n) (Space n) := by simp
  obtain ⟨h1, h2⟩ := pullsBackNear_chartMetric_comap (E := Space n) (N := Space n)
    (G := pullback g φ) (G' := g.inner) (f := φ) hr he (y := y) (mem_univ y) hye hU hy hφ
    fun z _ v w => rfl
  rw [chartMetric_refl] at h2
  exact ⟨h1, h2⟩

/-- An immersion of an open set pulls a metric back to a metric in coordinates. -/
theorem isMetricOn_pullback_of_injective_mfderiv (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n)
    (fun x : M => TangentSpace (𝓡 n) x)) (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) :
    IsMetricOn (pullback g φ) U where
  isOpen := hU
  symm y u v := g.symm (φ y) _ _
  pos y hy u hu := g.pos (φ y) _ fun h0 => hu (hinj y hy (h0.trans (map_zero _).symm))
  contDiffOn := fun y hy => by
    obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn g hU hφ hy
      (chart_mem_atlas _ (φ y)) (mem_chart_source _ _)
    exact (contDiffAt_of_pullsBackNear hτ ((contDiffOn_chartMetric g
      (chart_mem_atlas _ _)).contDiffAt ((chartAt _ (φ y)).open_target.mem_nhds
        ((chartAt _ (φ y)).map_source (mem_chart_source _ _)))) hp).contDiffWithinAt

end Surgery

open Surgery in
/-- **The pullback of a flow.** An immersion of an open set pulls a Ricci flow back to a flow in
coordinates. -/
theorem IsRicciFlowOn.isFlowOn_pullback
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {I : Set ℝ} (h : IsRicciFlowOn g I) (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 n) (𝓡 n) φ y)) :
    Coord.IsFlowOn (fun t => pullback (g t) φ) I U where
  isMetricOn t := isMetricOn_pullback_of_injective_mfderiv (g t) hU hφ hinj
  contDiffOn := by
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    set e := chartAt (Space n) (φ p.2)
    set W := U ∩ φ ⁻¹' e.source
    have hWo : IsOpen W := hφ.continuousOn.isOpen_inter_preimage hU e.open_source
    have hτ : ContDiffOn ℝ ∞ (e ∘ φ) W := fun z hz =>
      (pullsBackNear_pullback_of_contMDiffOn (g p.1) hU hφ hz.1
        (chart_mem_atlas _ _) hz.2).1.contDiffWithinAt
    have hdτ : ∀ u, ContDiffOn ℝ ∞ (fun q : ℝ × Space n => fderiv ℝ (e ∘ φ) q.2 u) (I ×ˢ W) :=
      fun u => ((hτ.fderiv_of_isOpen hWo (by simp)).comp contDiff_snd.contDiffOn
        fun q hq => hq.2).clm_apply contDiffOn_const
    have hG : ContDiffOn ℝ ∞
        (fun q : ℝ × Space n => chartMetric (g q.1).inner e (e (φ q.2))) (I ×ˢ W) :=
      (h.contDiffOn_chartMetric e (chart_mem_atlas _ _)).comp
        (f := fun q : ℝ × Space n => (q.1, e (φ q.2)))
        (contDiff_fst.contDiffOn.prodMk (hτ.comp contDiff_snd.contDiffOn fun q hq => hq.2))
        fun q hq => ⟨hq.1, e.map_source hq.2.2⟩
    refine ⟨univ ×ˢ W, isOpen_univ.prod hWo,
      ⟨mem_univ _, hp.2, mem_chart_source _ (φ p.2)⟩, ?_⟩
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    exact ((hG.clm_apply (hdτ u)).clm_apply (hdτ v)).congr_mono
      (fun q hq => (pullsBackNear_pullback_of_contMDiffOn (g q.1) hU hφ hq.1.2
        (chart_mem_atlas _ _) hq.2.2.2).2.self_of_nhds u v)
      fun q hq => ⟨hq.1.1, hq.2.2⟩
  hasDerivWithinAt t ht y hy i j := by
    set e := chartAt (Space n) (φ y)
    have he : e ∈ atlas (Space n) M := chart_mem_atlas _ _
    have hye : φ y ∈ e.source := mem_chart_source _ _
    let A : Space n →L[ℝ] Space n := mfderiv (𝓡 n) (𝓡 n) φ y
    obtain ⟨hτ, hp⟩ := pullsBackNear_pullback_of_contMDiffOn (g t) hU hφ hy he hye
    have hm := isMetricOn_pullback_of_injective_mfderiv (g t) hU hφ hinj
    have hd := h.hasDerivWithinAt_inner t ht (φ y) (A (vec i)) (A (vec j))
    have hA : ∀ u, fderiv ℝ (e ∘ φ) y u = mfderiv (𝓡 n) (𝓡 n) e (φ y) (A u) := fun u => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp y (mdifferentiableAt_atlas he hye)
        ((hφ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
      rfl
    have hr : ricciTensor (g t) (φ y) (A (vec i)) (A (vec j)) =
        Coord.ric (pullback (g t) φ) i j y := by
      refine (ricciTensor_eq_ricci (g t) he hye _ _).trans ?_
      rw [← hA, ← hA]
      exact ricci_pullback hm (isMetricOn_chartMetric (g t) he) hy (e.map_source hye)
        (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp _ _
    rw [hr] at hd
    exact hd

namespace Surgery

universe u

variable {P : SurgeryParams} {S : Stage.{u}}

/-- **The flow of a history.** Through an immersion into points of the last stage that are
unscathed back to the time `s` the metrics of a bubbling-off solution are a flow in coordinates
from `s` to the end of the last stage. Their values before `s` are held constant. -/
theorem History.IsBubblingOff.isFlowOn_family {H : History S} (h : H.IsBubblingOff P)
    {φ : Space 3 → S.space.carrier} {U : Set (Space 3)} (hU : IsOpen U)
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) {s : ℝ}
    (hs : ∀ y ∈ U, H.IsUnscathed s (φ y)) :
    Coord.IsFlowOn (fun t => H.family φ (max s t)) (Icc s S.finish) U := by
  induction H with
  | start S =>
    exact (S.flow.isFlowOn_pullback hU hφ hinj).comp_max fun y hy => Icc_subset_Icc_left (hs y hy)
  | @surgery A H B old ih =>
    obtain ⟨hH, hsurg, -⟩ := h
    have hp := B.flow.isFlowOn_pullback hU hφ hinj
    rcases le_or_gt B.start s with hBs | hBs
    · have heq : (fun t => (History.surgery H B old).family φ (max s t)) =
          fun t => pullback (B.metric (max s t)) φ :=
        funext fun t => History.family_eq_of_start_le (hBs.trans (le_max_left _ _)) φ
      rw [heq]
      exact hp.comp_max fun _ _ => Icc_subset_Icc_left hBs
    · have hmem : ∀ y ∈ U, φ y ∈ old.source ∧ H.IsUnscathed s (old (φ y)) := fun y hy =>
        (hs y hy).resolve_left hBs.not_ge
      have hcomp : ∀ y ∈ U, mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y =
          (mfderiv (𝓡 3) (𝓡 3) old (φ y)).comp (mfderiv (𝓡 3) (𝓡 3) φ y) := fun y hy =>
        mfderiv_comp y ((hsurg.contMDiffOn_old.contMDiffAt
          (old.open_source.mem_nhds (hmem y hy).1)).mdifferentiableAt (by simp))
          ((hφ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      have hold : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) old (φ y)) := by
        intro y hy v w hvw
        by_contra hne
        have hd : mfderiv (𝓡 3) (𝓡 3) old (φ y) (v - w) = 0 :=
          (map_sub (mfderiv (𝓡 3) (𝓡 3) old (φ y)) v w).trans (sub_eq_zero.2 hvw)
        have h0 := hsurg.isometry (φ y) (hmem y hy).1 (v - w) (v - w)
        rw [hd] at h0
        have := (B.metric B.start).pos (φ y) (v - w) (sub_ne_zero.2 hne)
        exact this.ne' (h0.symm.trans (by simp))
      have hflow := ih hH (hsurg.contMDiffOn_old.comp hφ fun y hy => (hmem y hy).1)
        (fun y hy => by
          rw [hcomp y hy]
          exact fun v w hvw => hinj y hy (hold y hy hvw))
        fun y hy => (hmem y hy).2
      have hBlt : B.start < B.finish := by
        obtain ⟨t, ht, t', ht', hlt⟩ := B.flow.nontrivial.exists_lt
        exact (ht.1.trans_lt hlt).trans_le ht'.2
      have hAs : A.start ≤ A.finish := by
        obtain ⟨t, ht, -⟩ := A.flow.nontrivial
        exact ht.1.trans ht.2
      have hg := Coord.IsFlowOn.glue hBs hBlt
        (G₁ := fun t => H.family (old ∘ φ) (max s t)) (by rw [hsurg.time_eq]; exact hflow) hp
        fun y hy => by
          show H.family (old ∘ φ) (max s B.start) y = pullback (B.metric B.start) φ y
          rw [max_eq_right hBs.le, hsurg.time_eq, History.family_eq_of_start_le hAs]
          ext u v
          show (A.metric A.finish).inner (old (φ y)) (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y u)
            (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) y v) = (B.metric A.finish).inner (φ y) _ _
          rw [hcomp y hy]
          have hiso := hsurg.isometry (φ y) (hmem y hy).1
          rw [hsurg.time_eq] at hiso
          exact hiso _ _
      have heq : (fun t => (History.surgery H B old).family φ (max s t)) = fun t =>
          if B.start ≤ t then pullback (B.metric t) φ else H.family (old ∘ φ) (max s t) := by
        funext t
        show (if B.start ≤ max s t then pullback (B.metric (max s t)) φ
          else H.family (old ∘ φ) (max s t)) = _
        by_cases ht : B.start ≤ t
        · rw [if_pos ht, max_eq_right (hBs.le.trans ht), if_pos ht]
        · rw [if_neg ht, if_neg (max_lt hBs (not_le.1 ht)).not_ge]
      rw [heq]
      exact hg

end Surgery

end Riemannian
