/-
Blow-up limits of bubbling-off solutions are non-negatively curved.
-/
import Canon.Lemmas.Riemannian.Geometrisation.ApproximateEmbedding
import Canon.Lemmas.Riemannian.Geometrisation.LimitMetric
import Canon.Lemmas.Riemannian.HamiltonIvey.BlowUp
import Canon.Lemmas.Riemannian.Surgery.Existence.FamilyFlow
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.Basic

/-!
# Limits of rescaled bubbling-off solutions

A bubbling-off solution is pinched at every time, so it is pinched in every parametrisation of
unscathed points, at the earlier times too. When the scales times the time that has passed tend
to infinity, a smooth limit of rescaled pinched metrics whose scalar curvature is controlled by
the scales has non-negative sectional curvature.

* `Riemannian.HamiltonIvey.IsPinchedIn.of_pullsBackNear`: pinching is natural.
* `Riemannian.Surgery.History.IsBubblingOff.isPinchedIn_family`: pinching along a history.
* `Riemannian.Surgery.hasNonnegSectionalCurvature_of_tendstoNear`: the limit.
-/

open scoped Manifold ContDiff Topology
open Bundle Filter Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open SmoothConvergence (TendstoNear)

noncomputable section

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

/-- A map that pulls one metric back to another has an injective differential, so it keeps pairs
independent. -/
theorem IsMetricOn.linearIndependent_fderiv {n : ℕ} {m m' : Space n → Form n} {U : Set (Space n)}
    {τ : Space n → Space n} {y : Space n} (hm : IsMetricOn m U) (hy : y ∈ U)
    (hp : PullsBackNear m m' τ y) {u v : Space n} (huv : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![fderiv ℝ τ y u, fderiv ℝ τ y v] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 huv a b
    (injective_fderiv_of_pullsBack hm hy hp ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

namespace HamiltonIvey

/-- **Pinching is natural:** a map that pulls a metric pinched at the image point back to another
makes that one pinched at the point. -/
theorem IsPinchedIn.of_pullsBackNear {m m' : Space 3 → Form 3} {U U' : Set (Space 3)}
    {τ : Space 3 → Space 3} {y : Space 3} {t : ℝ} (h : IsPinchedIn m' (τ y) t) (ht : 0 ≤ t)
    (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ 3 τ y) (hp : PullsBackNear m m' τ y) : IsPinchedIn m y t := by
  refine h.of_sectionalCurvature ht hm' hy' hm hy (Coord.scal_pullback hm hm' hy hy' hτ hp).ge
    fun ν hν u v huv => ?_
  rw [← sectionalCurvature_pullback hm hm' hy hy' hτ hp]
  exact hν _ _ (hm.linearIndependent_fderiv hy hp huv)

/-- In an immersion of an open set a pinched metric is pinched at every point. -/
theorem IsPinched.isPinchedIn_pullback {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {φ : Space 3 → M} {U : Set (Space 3)} {y : Space 3} {t : ℝ} (h : IsPinched g t) (ht : 0 ≤ t)
    (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ z ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ z)) (hy : y ∈ U) :
    IsPinchedIn (Surgery.pullback g φ) y t := by
  set e := chartAt (Space 3) (φ y)
  have he : e ∈ atlas (Space 3) M := chart_mem_atlas _ _
  have hye : φ y ∈ e.source := mem_chart_source _ _
  obtain ⟨hτ, hp⟩ := Surgery.pullsBackNear_pullback_of_contMDiffOn g hU hφ hy he hye
  have h' : IsPinchedIn (chartMetric g.inner e) ((e ∘ φ) y) t := h.isPinchedIn he hye
  have hm := Surgery.isMetricOn_pullback_of_injective_mfderiv g hU hφ hinj
  exact IsPinchedIn.of_pullsBackNear (τ := e ∘ φ) (U' := e.target) h' ht hm
    (isMetricOn_chartMetric g he) hy (e.map_source hye)
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp

end HamiltonIvey

namespace Surgery

universe u

/-- **Pinching along a history:** through an immersion into points unscathed back to the time `s`
a bubbling-off solution is pinched at every time from `s` on. -/
theorem History.IsBubblingOff.isPinchedIn_family {P : SurgeryParams} {S : Stage.{u}}
    {H : History S} (h : H.IsBubblingOff P) {φ : Space 3 → S.space.carrier} {U : Set (Space 3)}
    (hU : IsOpen U) (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) φ y)) {s t : ℝ}
    (hs : ∀ y ∈ U, H.IsUnscathed s (φ y)) (ht : t ∈ Icc s S.finish) {y : Space 3} (hy : y ∈ U) :
    HamiltonIvey.IsPinchedIn (H.family φ t) y t := by
  induction H with
  | start S =>
    have htS : t ∈ Icc S.start S.finish := ⟨(hs y hy).trans ht.1, ht.2⟩
    exact (h.2.1.pinched t htS).isPinchedIn_pullback (h.2.1.start_nonneg.trans htS.1) hU hφ hinj hy
  | @surgery A H B old ih =>
    obtain ⟨hH, hsurg, hB⟩ := h
    rcases le_or_gt B.start t with hBt | hBt
    · rw [History.family_eq_of_start_le hBt]
      exact (hB.pinched t ⟨hBt, ht.2⟩).isPinchedIn_pullback (hB.start_nonneg.trans hBt) hU hφ
        hinj hy
    · have hmem : ∀ z ∈ U, φ z ∈ old.source ∧ H.IsUnscathed s (old (φ z)) := fun z hz =>
        (hs z hz).resolve_left (ht.1.trans_lt hBt).not_ge
      have hold : ∀ z ∈ U, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (old ∘ φ) z) := by
        intro z hz v w hvw
        rw [mfderiv_comp z ((hsurg.contMDiffOn_old.contMDiffAt
          (old.open_source.mem_nhds (hmem z hz).1)).mdifferentiableAt (by simp))
          ((hφ.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp))] at hvw
        refine hinj z hz (by_contra fun hne => ?_)
        have h0 := hsurg.isometry (φ z) (hmem z hz).1 (mfderiv (𝓡 3) (𝓡 3) φ z v -
          mfderiv (𝓡 3) (𝓡 3) φ z w) (mfderiv (𝓡 3) (𝓡 3) φ z v - mfderiv (𝓡 3) (𝓡 3) φ z w)
        rw [show mfderiv (𝓡 3) (𝓡 3) old (φ z) (mfderiv (𝓡 3) (𝓡 3) φ z v -
          mfderiv (𝓡 3) (𝓡 3) φ z w) = 0 from (map_sub _ _ _).trans (sub_eq_zero.2 hvw)] at h0
        exact ((B.metric B.start).pos (φ z) _ (sub_ne_zero.2 hne)).ne' (h0.symm.trans (by simp))
      rw [show (History.surgery H B old).family φ t = H.family (old ∘ φ) t from
        if_neg hBt.not_ge]
      exact ih hH (hsurg.contMDiffOn_old.comp hφ fun z hz => (hmem z hz).1) hold
        (fun z hz => (hmem z hz).2) ⟨ht.1, hsurg.time_eq ▸ hBt.le⟩

variable {H : Type*} [TopologicalSpace H] [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
  {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
  {κ : Type*} {P : κ → OpenPartialHomeomorph (Space 3) H} {ι : Type*} {l : Filter ι} [l.NeBot]
  {G : ι → κ → Space 3 → Form 3} {Q τ : ι → ℝ}

/-- **Limits of rescaled pinched metrics are non-negatively curved.** Let the coordinate metrics
`G i a` converge smoothly to those of `h`, and let each be, near every point, a metric pinched
there at a time after `τ i` multiplied by `Q i`, with `R ≤ C Q i`, where `Q i (1 + τ i) → ∞`.
Then `h` has non-negative sectional curvature. -/
theorem hasNonnegSectionalCurvature_of_tendstoNear
    (hatlas : ∀ a, (P a).symm ∈ atlas (Space 3) H) (hcov : (⋃ a, (P a).target) = univ)
    (hlim : ∀ a, ∀ y ∈ (P a).source,
      TendstoNear l (fun i => G i a) (chartMetric h.inner (P a).symm) y)
    (hQ : ∀ᶠ i in l, 0 < Q i) (hQτ : Tendsto (fun i => Q i * (1 + τ i)) l atTop)
    (hpinch : ∀ a, ∀ y ∈ (P a).source, ∃ C, ∀ᶠ i in l, ∃ (g : Space 3 → Form 3)
      (V : Set (Space 3)) (s : ℝ), IsMetricOn g V ∧ y ∈ V ∧ (0 ≤ s ∧ τ i ≤ s) ∧
        HamiltonIvey.IsPinchedIn g y s ∧
        Coord.scal g y ≤ C * Q i ∧ G i a =ᶠ[𝓝 y] fun z => Q i • g z) :
    KappaSolutions.HasNonnegSectionalCurvature h := by
  intro x u v huv
  obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ x : x ∈ ⋃ a, (P a).target)
  set e := (P a).symm
  have hxe : x ∈ e.source := ha
  have hy : e x ∈ (P a).source := e.map_source hxe
  obtain ⟨C, hpinch⟩ := hpinch a _ hy
  have hex : ∀ i, ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ),
      (∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ), IsMetricOn g V ∧ e x ∈ V ∧ (0 ≤ s ∧ τ i ≤ s) ∧
        HamiltonIvey.IsPinchedIn g (e x) s ∧ Coord.scal g (e x) ≤ C * Q i ∧
        G i a =ᶠ[𝓝 (e x)] fun z => Q i • g z) →
      IsMetricOn g V ∧ e x ∈ V ∧ (0 ≤ s ∧ τ i ≤ s) ∧
      HamiltonIvey.IsPinchedIn g (e x) s ∧
        Coord.scal g (e x) ≤ C * Q i ∧ G i a =ᶠ[𝓝 (e x)] fun z => Q i • g z := fun i => by
    by_cases hi : ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ), IsMetricOn g V ∧ e x ∈ V ∧
        (0 ≤ s ∧ τ i ≤ s) ∧ HamiltonIvey.IsPinchedIn g (e x) s ∧ Coord.scal g (e x) ≤ C * Q i ∧
        G i a =ᶠ[𝓝 (e x)] fun z => Q i • g z
    · obtain ⟨g, V, s, hg⟩ := hi
      exact ⟨g, V, s, fun _ => hg⟩
    · exact ⟨0, ∅, 0, fun h => absurd h hi⟩
  choose gs V s hgs using hex
  have hev := hpinch.mono hgs
  have hT := hlim a _ hy
  have he : e ∈ atlas (Space 3) H := hatlas a
  have h0 : Tendsto (fun i => Q i • gs i (e x)) l (𝓝 (chartMetric h.inner e (e x))) :=
    hT.tendsto_apply.congr' (hev.mono fun i hi => hi.2.2.2.2.2.self_of_nhds)
  have h1 : Tendsto (fun i => fderiv ℝ (fun z => Q i • gs i z) (e x)) l
      (𝓝 (fderiv ℝ (chartMetric h.inner e) (e x))) :=
    hT.fderiv.tendsto_apply.congr' (hev.mono fun i hi => hi.2.2.2.2.2.fderiv_eq)
  have h2 : Tendsto (fun i => fderiv ℝ (fderiv ℝ fun z => Q i • gs i z) (e x)) l
      (𝓝 (fderiv ℝ (fderiv ℝ (chartMetric h.inner e)) (e x))) :=
    hT.fderiv.fderiv.tendsto_apply.congr' (hev.mono fun i hi => hi.2.2.2.2.2.fderiv.fderiv_eq)
  set c := chartAt (Space 3) x
  have hc : c ∈ atlas (Space 3) H := chart_mem_atlas _ x
  have hl : c.symm (Global.chartPt x) = x := c.left_inv (mem_chart_source _ x)
  have hle : c.symm (Global.chartPt x) ∈ e.source := hl.symm ▸ hxe
  have hp := pullsBackNear_chartMetric h hc he (Global.chartPt_mem x) hle
  have hm : IsMetricOn (Global.chartG h x) c.target := isMetricOn_chartMetric h hc
  have heq : (e ∘ c.symm) (Global.chartPt x) = e x := congrArg e hl
  rw [← sectionalCurvature_pullback hm (isMetricOn_chartMetric h he) (Global.chartPt_mem x)
    (by rw [heq]; exact e.map_source hxe) ((contDiffAt_transition hc he (Global.chartPt_mem x)
      hle).of_le (WithTop.coe_le_coe.2 le_top)) hp, heq]
  exact HamiltonIvey.sectionalCurvature_nonneg_of_tendsto
    (hev.mono fun i hi => ⟨hi.1, hi.2.1⟩) (hev.mono fun i hi => ⟨hi.2.2.1.1, hi.2.2.2.1⟩) hQ
    (tendsto_atTop_mono' l ((hev.and hQ).mono fun i hi =>
      mul_le_mul_of_nonneg_left (by linarith [hi.1.2.2.1.2]) hi.2.le) hQτ)
    (hev.mono fun i hi => hi.2.2.2.2.1) (isMetricOn_chartMetric h he) (e.map_source hxe) h0 h1 h2
    (hm.linearIndependent_fderiv (Global.chartPt_mem x) hp huv)

end Surgery

end Riemannian
