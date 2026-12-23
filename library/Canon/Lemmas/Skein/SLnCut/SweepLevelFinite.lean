import Canon.Lemmas.Skein.SLnCut.SweepFinite
import Canon.Lemmas.Skein.SLnCut.SweepLocal

/-!
# Finitely many events and generic heights near a level

A web generic for the sweep of the levels `|x| ≤ δ` has finitely many events and finitely many
crossings on each level.  For all but finitely many `ε` the crossings on all levels near a given
one have different heights.

## Main results

* `Skein.SLnCut.IsSweepWindow.finite_sweepEvents_of_isSweepGeneric`: finitely many events.
* `Skein.SLnCut.IsSweepWindow.finite_levelPoints`: finitely many crossings on a level.
* `Skein.SLnCut.IsSweepWindow.eventually_injOn_levelHeight`: generic heights near a level.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.SLnCut.IsSweepWindow

open KRel Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n nC nE : ℕ}
  {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {K : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  (hw : IsSweepWindow o A ch ψ χ U K) (hp : IsWebParam n c e)
  (hK : Sigma.fst '' webFrames c e ⊆ K) {δ : ℝ}
  (hmargin : ∀ q ∈ tsupport χ, ψ q ∈ K → |q 0| ≤ δ → q ∈ U)
  (hg : IsSweepGeneric ψ U δ c e)
include hw hp hK hmargin hg

/-- A generic web has finitely many events. -/
theorem finite_sweepEvents_of_isSweepGeneric : (sweepEvents ψ U δ c e).Finite := by
  refine hw.finite_sweepEvents hp hK hmargin ?_
    ⟨fun i t h => hg.circle i t h.1 h.2, fun j t ht h => hg.edge j t ht h.1 h.2⟩
  rintro ⟨j, _ | _⟩ hy
  · simpa [endSign, endTime] using hg.tail j hy.1 hy.2
  · have h := hg.head j hy.1 hy.2
    simp only [endSign, endTime]
    linarith

/-- **Finitely many crossings on a level.** -/
theorem finite_levelPoints {w : ℝ} (hwδ : |w| ≤ δ) :
    (levelPoints ψ U (webFrames c e) w).Finite := by
  obtain ⟨T, hTX, hT⟩ := ((hw.isCompact_windowPoints hp δ).inter_right
      (isClosed_eq
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).add (continuous_const (y := w)))
        continuous_const)).elim_nhds_subcover
    (fun q => {q' | ψ q' ∈ Sigma.fst '' webFrames c e → q' 0 = q 0 → q' = q})
    fun q hq => (hw.eventually_isolated hp hg
      (hmargin q hq.1.1 (hK hq.1.2.1) hq.1.2.2) hq.1.2.2).mono fun q' h => h.2
  refine T.finite_toSet.subset fun q hq => ?_
  obtain ⟨z, hz, hqz⟩ := mem_iUnion₂.1 (hT ⟨hw.levelPoints_subset hwδ _ hq, hq.2.2⟩)
  have hz0 : z 0 + w = 0 := (hTX z hz).2
  exact (hqz hq.2.1 (by linarith [hq.2.2])).symm ▸ hz

/-- **Generic heights near a level.**  For all but finitely many `ε` the crossings on each level
near the level of `w` have different heights. -/
theorem eventually_injOn_levelHeight {w : ℝ} (hwδ : |w| < δ) :
    ∀ᶠ ε in (cofinite : Filter ℝ), ∀ᶠ w' in 𝓝 w,
      InjOn (levelHeight ε) (levelPoints ψ U (webFrames c e) w') := by
  set L := levelPoints ψ U (webFrames c e) w with hL
  have hLfin : L.Finite := hw.finite_levelPoints hp hK hmargin hg hwδ.le
  have h1 : ∀ᶠ ε in (cofinite : Filter ℝ), ∀ p ∈ L, ∀ q ∈ L, p ≠ q →
      levelMap ε p ≠ levelMap ε q :=
    hLfin.eventually_all.2 fun p _ => hLfin.eventually_all.2 fun q _ =>
      eventually_imp_distrib_left.2 fun hne =>
        (eventually_levelMap_ne_zero (sub_ne_zero.2 hne)).mono
        fun ε h heq => h (by rw [map_sub, heq, sub_self])
  have h2 : ∀ᶠ ε in (cofinite : Filter ℝ), ∀ p ∈ L, ∀ᶠ z in 𝓝 (p, p),
      ψ z.1 ∈ Sigma.fst '' webFrames c e → ψ z.2 ∈ Sigma.fst '' webFrames c e →
        levelMap ε z.1 = levelMap ε z.2 → z.1 = z.2 :=
    hLfin.eventually_all.2 fun p hp' => hw.eventually_levelMap_injective hp hg hp'.1
      (by rw [show p 0 = -w by linarith [hp'.2.2], abs_neg]; exact hwδ.le)
  filter_upwards [h1, h2] with ε hε₁ hε₂
  set X := windowPoints ψ χ δ (webFrames c e)
  have hXU : ∀ q ∈ X, q ∈ U := fun q hq => hmargin q hq.1 (hK hq.2.1) hq.2.2
  have key : ∀ z ∈ X ×ˢ X, ∀ᶠ y : ℝ × Coords × Coords in 𝓝 (w, z),
      y.2 ∈ X ×ˢ X → y.2.1 0 + y.1 = 0 → y.2.2 0 + y.1 = 0 →
        levelHeight ε y.2.1 = levelHeight ε y.2.2 → y.2.1 = y.2.2 := by
    rintro ⟨p, q⟩ ⟨hpX, hqX⟩
    by_cases hp0 : p 0 + w = 0
    swap
    · filter_upwards [((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        (continuous_fst.comp continuous_snd)).add continuous_fst).continuousAt
        (x := ((w, p, q) : ℝ × Coords × Coords))).eventually_ne hp0] with y hy _ h
      exact absurd h hy
    by_cases hq0 : q 0 + w = 0
    swap
    · filter_upwards [((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
        (continuous_snd.comp continuous_snd)).add continuous_fst).continuousAt
        (x := ((w, p, q) : ℝ × Coords × Coords))).eventually_ne hq0] with y hy _ _ h
      exact absurd h hy
    have hpL : p ∈ L := ⟨hXU p hpX, hpX.2.1, hp0⟩
    have hqL : q ∈ L := ⟨hXU q hqX, hqX.2.1, hq0⟩
    by_cases hpq : p = q
    · subst hpq
      filter_upwards [continuous_snd.continuousAt.eventually (hε₂ p hpL)] with y hy hyX hy1 hy2 hh
      refine hy hyX.1.2.1 hyX.2.2.1 ?_
      rw [levelMap_apply, levelMap_apply, hh, show y.2.1 0 = y.2.2 0 by linarith]
    · have hc : ∀ ε : ℝ, Continuous (levelHeight ε) := fun ε =>
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).add
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1))
      have hne : levelHeight ε p - levelHeight ε q ≠ 0 := fun h => hε₁ p hpL q hqL hpq (by
        rw [levelMap_apply, levelMap_apply, sub_eq_zero.1 h, show p 0 = q 0 by linarith])
      filter_upwards [((((hc ε).comp (continuous_fst.comp continuous_snd)).sub
        ((hc ε).comp (continuous_snd.comp continuous_snd))).continuousAt
        (x := ((w, p, q) : ℝ × Coords × Coords))).eventually_ne hne] with y hy _ _ _ hh
      exact absurd (sub_eq_zero.2 hh) hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((hw.isCompact_windowPoints hp δ).prod (hw.isCompact_windowPoints hp δ)
      ).eventually_forall_of_forall_eventually (x₀ := w)
      (P := fun w' z => z ∈ X ×ˢ X → z.1 0 + w' = 0 → z.2 0 + w' = 0 →
        levelHeight ε z.1 = levelHeight ε z.2 → z.1 = z.2) key)
  filter_upwards [Metric.ball_mem_nhds w (lt_min hr (sub_pos.2 hwδ))] with w' hw'
  rw [Metric.mem_ball, lt_min_iff] at hw'
  have hw'δ : |w'| ≤ δ := by
    have h1 := abs_sub_abs_le_abs_sub w' w
    rw [← Real.dist_eq] at h1
    linarith [hw'.2]
  intro p hp' q hq' hh
  exact hball hw'.1 (p, q) ⟨hw.levelPoints_subset hw'δ _ hp', hw.levelPoints_subset hw'δ _ hq'⟩
    ⟨hw.levelPoints_subset hw'δ _ hp', hw.levelPoints_subset hw'δ _ hq'⟩ hp'.2.2 hq'.2.2 hh

end Skein.SLnCut.IsSweepWindow
