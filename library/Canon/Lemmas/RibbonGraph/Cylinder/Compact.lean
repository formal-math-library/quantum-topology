/-
A compact connected 1-manifold, such as a circle, has no component that is an interval.
-/
import Canon.RibbonGraph.Cylinder
import Canon.Lemmas.RibbonGraph.Cylinder.CircleChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Compact components are not intervals

A map that parametrises a component of a 1-manifold by the open unit interval in the sense of
`RibbonGraphB.IsIntervalComponent` is open on that interval: read in a chart its derivative is
positive, so it is a local homeomorphism. A compact connected 1-manifold is therefore not
parametrised by the open unit interval: the images of the intervals `(1 / n, 1 - 1 / n)` would be
an increasing open cover without a largest member. So the components of such a manifold are
not intervals. The circle `ℝ/ℤ` is one, although the map `t ↦ 2 * t mod 1` has every property
of a parametrisation but injectivity (`RibbonGraphB.not_hasIntervalComponents_circle`).
-/

open Set Filter TopologicalSpace

open scoped ContDiff Manifold Topology

namespace RibbonGraphB

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℝ N]

/-- A map that parametrises a component by the open unit interval carries the neighbourhoods of
each point of the interval onto the neighbourhoods of its image. -/
theorem IsIntervalComponent.map_nhds_eq {J : Opens N} {γ : ℝ → N} (h : IsIntervalComponent J γ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : map γ (𝓝 t) = 𝓝 (γ t) := by
  obtain ⟨hsm, -, hpos, -⟩ := h
  have hat : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ γ t := (hsm t ht).contMDiffAt (Ioo_mem_nhds ht.1 ht.2)
  have hcont : ContinuousAt γ t := hat.continuousAt
  have hf : ContDiffAt ℝ ∞ (chartAt ℝ (γ t) ∘ γ) t := by
    have h1 := (contMDiffAt_iff.1 hat).2
    simpa [Function.comp_def, chartAt_self_eq, contDiffWithinAt_univ] using h1
  have hmd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) γ t := hat.mdifferentiableAt (by simp)
  have hder : mfderiv 𝓘(ℝ) 𝓘(ℝ) γ t = fderiv ℝ (chartAt ℝ (γ t) ∘ γ) t := by
    rw [hmd.mfderiv]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  have hpos' : 0 < deriv (chartAt ℝ (γ t) ∘ γ) t := by
    have h1 := hpos t ht
    rw [hder] at h1
    exact h1
  have hmap : map (chartAt ℝ (γ t) ∘ γ) (𝓝 t) = 𝓝 (chartAt ℝ (γ t) (γ t)) :=
    (hf.hasStrictDerivAt (by simp)).map_nhds_eq hpos'.ne'
  have hev : γ =ᶠ[𝓝 t] (chartAt ℝ (γ t)).symm ∘ (chartAt ℝ (γ t) ∘ γ) := by
    filter_upwards [hcont ((chartAt ℝ (γ t)).open_source.mem_nhds (mem_chart_source ℝ (γ t)))]
      with s hs
    exact ((chartAt ℝ (γ t)).left_inv hs).symm
  rw [Filter.map_congr hev, ← Filter.map_map, hmap,
    (chartAt ℝ (γ t)).symm.map_nhds_eq (mem_chart_target ℝ (γ t)),
    (chartAt ℝ (γ t)).left_inv (mem_chart_source ℝ (γ t))]

/-- A compact connected 1-manifold has no component that is an interval. -/
theorem not_hasIntervalComponents_of_compactSpace [CompactSpace N] [ConnectedSpace N] :
    ¬ HasIntervalComponents (⊤ : Opens N) := by
  intro h
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  obtain ⟨γ, hγ, -⟩ := h x (by trivial)
  have hopen : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → IsOpen (γ '' Ioo a b) := by
    intro a b ha hb
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    rw [← hγ.map_nhds_eq ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩]
    exact image_mem_map (Ioo_mem_nhds ht.1 ht.2)
  have huniv : γ '' Ioo 0 1 = univ := by
    obtain ⟨x₀, hx₀⟩ := hγ.2.2.2
    have h1 : connectedComponentIn ((⊤ : Opens N) : Set N) x₀ = univ := by
      rw [Opens.coe_top, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]
    exact (hx₀.symm.trans h1)
  have hmono : Monotone fun n : ℕ => γ '' Ioo (1 / (n + 2 : ℝ)) (1 - 1 / (n + 2 : ℝ)) := by
    intro n m hnm
    have h1 : (1 : ℝ) / (m + 2) ≤ 1 / (n + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 2)
    exact image_mono (Ioo_subset_Ioo h1 (by linarith))
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover
    (fun n : ℕ => γ '' Ioo (1 / (n + 2 : ℝ)) (1 - 1 / (n + 2 : ℝ)))
    (fun n => hopen _ _ (by positivity)
      (by have : (0 : ℝ) < 1 / (n + 2) := by positivity
          linarith))
    (by
      rw [← huniv]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min ht.1 (sub_pos.2 ht.2))
      have h1 : (1 : ℝ) / (n + 2) < 1 / (n + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have h2 := lt_min_iff.1 hn
      exact mem_iUnion.2 ⟨n, t, ⟨by linarith [h2.1], by linarith [h2.2]⟩, rfl⟩)
    hmono.directed_le
  have hs0 : (0 : ℝ) < 1 / (n + 2) := by positivity
  have hs1 : (1 : ℝ) / (n + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨s, hs, hss⟩ := hn (mem_univ (γ (1 / (n + 2) / 2)))
  have hinj := hγ.2.1 ⟨hs0.trans hs.1, by linarith [hs.2]⟩
    (show 1 / ((n : ℝ) + 2) / 2 ∈ Ioo (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) hss
  linarith [hs.1]

attribute [local instance] circleChartedSpace in
/-- The circle `ℝ/ℤ` has no component that is an interval, although the map `t ↦ 2 * t mod 1` is
smooth on the open unit interval and increasing in the charts, and its image is the component
of the circle. -/
theorem not_hasIntervalComponents_circle :
    ¬ HasIntervalComponents (⊤ : Opens UnitAddCircle) ∧
      ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, (0 : ℝ) <
        mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle)) t (1 : ℝ)) ∧
      ∃ x, connectedComponentIn ((⊤ : Opens UnitAddCircle) : Set UnitAddCircle) x =
        stripBase fun t : ℝ => ((2 * t : ℝ) : UnitAddCircle) :=
  ⟨not_hasIntervalComponents_of_compactSpace, circle_twice.1.contMDiffOn,
    fun t _ => by rw [circle_twice.2.1 t]; exact two_pos, 0, by
      rw [Opens.coe_top, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact circle_twice.2.2.symm⟩

end RibbonGraphB
