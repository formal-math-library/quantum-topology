/-
Maps which are natural for a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Topology.Perfect

/-!
# Natural maps

A map is natural on a set when it reads as `z ↦ ± z + c` in the charts near each of its points.
Natural maps restrict, translate and glue; two of them on a preconnected set which agree near one
point agree, and on a set in which a point is not isolated an agreement nearby fixes both the sign
and the constant.

* `Surface.IsNatural.mono`, `congr`, `comp_affine`, `of_nhdsWithin`, `continuousWithinAt`.
* `Surface.IsNatural.exists_reading`, `eventuallyEq_of_frequently`, `eqOn_of_eventuallyEq`, for
  any compatible charts, and the same names in `Surface.FlatCover`.
* `Surface.FlatCover.exists_natural_nhds`, `map_nhds_eq`.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {C : Set (OpenPartialHomeomorph X ℂ)} {f g : ℂ → X}
  {U V : Set ℂ}

/-- The two possible signs are their own inverses. -/
theorem sign_mul_self (σ : ℤˣ) : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp

namespace IsNatural

/-- A natural map is natural on a smaller set. -/
theorem mono (h : IsNatural C f U) (hVU : V ⊆ U) : IsNatural C f V := fun z hz => by
  obtain ⟨e, he, σ, c, hs, hev⟩ := h z (hVU hz)
  exact ⟨e, he, σ, c, hs, hev.filter_mono (nhdsWithin_mono _ hVU)⟩

/-- A map equal to a natural map on the set is natural. -/
theorem congr (h : IsNatural C f U) (he : EqOn f g U) : IsNatural C g U := fun z hz => by
  obtain ⟨e, hec, σ, c, hs, hev⟩ := h z hz
  refine ⟨e, hec, σ, c, he hz ▸ hs, ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with w hw hwU
  rwa [← he hwU]

/-- A map which is natural near each point of a set is natural on it. -/
theorem of_nhdsWithin (h : ∀ z ∈ U, ∃ V, z ∈ V ∧ V ∈ 𝓝[U] z ∧ IsNatural C f V) :
    IsNatural C f U := fun z hz => by
  obtain ⟨V, hzV, hV, hf⟩ := h z hz
  obtain ⟨e, he, σ, c, hs, hev⟩ := hf z hzV
  exact ⟨e, he, σ, c, hs, hev.filter_mono (nhdsWithin_le_iff.2 hV)⟩

/-- A map natural on an open set is natural near each of its points. -/
theorem eventually_nhds (h : IsNatural C f U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ e ∈ C, ∃ (σ : ℤˣ) (c : ℂ), f z ∈ e.source ∧
      ∀ᶠ w in 𝓝 z, f w ∈ e.source ∧ e (f w) = ((σ : ℤ) : ℂ) * w + c := by
  obtain ⟨e, he, σ, c, hs, hev⟩ := h z hz
  exact ⟨e, he, σ, c, hs, by rwa [hU.nhdsWithin_eq hz] at hev⟩

/-- A sign and a translation of the parameter keep a map natural. -/
theorem comp_affine (h : IsNatural C f V) (σ : ℤˣ) (c : ℂ)
    (hm : MapsTo (fun w => ((σ : ℤ) : ℂ) * w + c) U V) :
    IsNatural C (fun w => f (((σ : ℤ) : ℂ) * w + c)) U := fun z hz => by
  obtain ⟨e, he, τ, d, hs, hev⟩ := h _ (hm hz)
  have ht : Tendsto (fun w => ((σ : ℤ) : ℂ) * w + c) (𝓝[U] z)
      (𝓝[V] (((σ : ℤ) : ℂ) * z + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) z).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall hm)
  refine ⟨e, he, τ * σ, ((τ : ℤ) : ℂ) * c + d, hs, (ht.eventually hev).mono fun w hw => ⟨hw.1, ?_⟩⟩
  rw [hw.2]
  push_cast
  ring

/-- A natural map is continuous within its set at each of its points. -/
theorem continuousWithinAt (h : IsNatural C f U) {z : ℂ} (hz : z ∈ U) :
    ContinuousWithinAt f U z := by
  obtain ⟨e, -, σ, c, hs, hev⟩ := h z hz
  have he : ∀ᶠ w in 𝓝[U] z, f w = e.symm (((σ : ℤ) : ℂ) * w + c) := by
    filter_upwards [hev] with w hw
    rw [← hw.2, e.left_inv hw.1]
  have hzc : ((σ : ℤ) : ℂ) * z + c = e (f z) := ((hev.self_of_nhdsWithin hz).2).symm
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ he (he.self_of_nhdsWithin hz)
  refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := e.symm) ?_ (by fun_prop))
  rw [hzc]
  exact e.continuousAt_symm (e.map_source hs)

/-- A natural map is continuous on its set. -/
theorem continuousOn (h : IsNatural C f U) : ContinuousOn f U := fun _ => h.continuousWithinAt

/-- A natural map reads as `z ↦ ± z + c` in every chart around a value. -/
theorem exists_reading (h : IsNatural C f U)
    (hC : ∀ e ∈ C, ∀ e' ∈ C, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c) {z : ℂ} (hz : z ∈ U)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ C) (hs : f z ∈ e.source) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝[U] z, f w ∈ e.source ∧ e (f w) = ((σ : ℤ) : ℂ) * w + c := by
  obtain ⟨e', he', σ, c, hs', hev⟩ := h z hz
  obtain ⟨τ, d, hτ⟩ := hC e' he' e he _ ⟨hs', hs⟩
  refine ⟨τ * σ, ((τ : ℤ) : ℂ) * c + d, ?_⟩
  have ht : Tendsto f (𝓝[U] z) (𝓝 (f z)) := h.continuousWithinAt hz
  filter_upwards [hev, ht.eventually hτ, ht.eventually (e.open_source.mem_nhds hs)]
    with w hw hw' hw''
  refine ⟨hw'', ?_⟩
  rw [hw', hw.2]
  push_cast
  ring

/-- Two natural maps which agree often near a point agree near it. -/
theorem eventuallyEq_of_frequently [T2Space X] (hf : IsNatural C f U)
    (hC : ∀ e ∈ C, ∀ e' ∈ C, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    (hg : IsNatural C g U) {z : ℂ} (hz : z ∈ U)
    (h : ∃ᶠ w in 𝓝[U \ {z}] z, f w = g w) : f =ᶠ[𝓝[U] z] g := by
  have hfz : f z = g z := by
    have hle : 𝓝[U \ {z}] z ≤ 𝓝[U] z := nhdsWithin_mono _ sdiff_subset
    have : (𝓝[U \ {z}] z ⊓ 𝓟 {w | f w = g w}).NeBot := frequently_mem_iff_neBot.1 h
    have hl : (𝓝[U \ {z}] z ⊓ 𝓟 {w | f w = g w}) ≤ 𝓝[U] z := inf_le_left.trans hle
    refine tendsto_nhds_unique_of_eventuallyEq ((hf.continuousWithinAt hz).mono_left hl)
      ((hg.continuousWithinAt hz).mono_left hl) ?_
    exact eventually_inf_principal.2 (Eventually.of_forall fun w hw => hw)
  obtain ⟨e, he, σ, c, hs, hev⟩ := hf z hz
  obtain ⟨τ, d, hev'⟩ := hg.exists_reading hC hz he (hfz ▸ hs)
  have h0 : ((σ : ℤ) : ℂ) * z + c = ((τ : ℤ) : ℂ) * z + d := by
    rw [← (hev.self_of_nhdsWithin hz).2, ← (hev'.self_of_nhdsWithin hz).2, hfz]
  have hU' : ∀ᶠ w in 𝓝[U \ {z}] z, w ∈ U \ {z} := self_mem_nhdsWithin
  obtain ⟨w, hw, hwU, ⟨-, hw1⟩, ⟨-, hw2⟩⟩ := (h.and_eventually (hU'.and
    ((hev.and hev').filter_mono (nhdsWithin_mono _ sdiff_subset)))).exists
  rw [hw, hw2] at hw1
  have hσ : ((σ : ℤ) : ℂ) = ((τ : ℤ) : ℂ) := by
    have e1 : (((σ : ℤ) : ℂ) - ((τ : ℤ) : ℂ)) * (w - z) = 0 := by linear_combination -hw1 - h0
    rcases mul_eq_zero.1 e1 with e1 | e1
    · exact sub_eq_zero.1 e1
    · exact absurd (sub_eq_zero.1 e1) hwU.2
  have hc : c = d := by rw [hσ] at h0; exact add_left_cancel h0
  filter_upwards [hev, hev'] with x ⟨hx, hx'⟩ ⟨hy, hy'⟩
  exact e.injOn hx hy (by rw [hx', hy', hσ, hc])

/-- **Uniqueness.** Two natural maps on a preconnected set which agree near one point agree. -/
theorem eqOn_of_eventuallyEq [T2Space X] (hf : IsNatural C f U)
    (hC : ∀ e ∈ C, ∀ e' ∈ C, ∀ x ∈ e.source ∩ e'.source, ∃ (σ : ℤˣ) (c : ℂ),
      ∀ᶠ w in 𝓝 x, e' w = ((σ : ℤ) : ℂ) * e w + c)
    (hg : IsNatural C g U) (hU : IsPreconnected U) {z : ℂ} (hz : z ∈ U)
    (h : f =ᶠ[𝓝[U] z] g) : EqOn f g U := by
  rcases U.subsingleton_or_nontrivial with hsub | hnt
  · intro w hw
    rw [hsub hw hz]
    exact h.self_of_nhdsWithin hz
  have hne : ∀ w ∈ U, (𝓝[U \ {w}] w).NeBot := fun w hw => by
    have hp : Preperfect U := IsPreconnected.preperfect_of_nontrivial hnt hU
    have := hp w hw
    rw [accPt_iff_nhds] at this
    rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_nhds]
    exact fun t ht => let ⟨y, hy, hyw⟩ := this t ht; ⟨y, hy.1, hy.2, hyw⟩
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  have key : IsClopen {w : U | f =ᶠ[𝓝[U] (w : ℂ)] g} := by
    refine ⟨isClosed_iff_clusterPt.2 fun w hw => ?_, ?_⟩
    · show f =ᶠ[𝓝[U] (w : ℂ)] g
      refine hf.eventuallyEq_of_frequently hC hg w.2 (Filter.frequently_iff.2 fun {s} hs => ?_)
      rw [mem_nhdsWithin] at hs
      obtain ⟨o, ho, hwo, hos⟩ := hs
      obtain ⟨w', hw'o, hw'⟩ := clusterPt_principal_iff.1 hw (((↑) : U → ℂ) ⁻¹' o)
        ((ho.preimage continuous_subtype_val).mem_nhds hwo)
      have hw'' : f =ᶠ[𝓝[U] (w' : ℂ)] g := hw'
      have := hne w' w'.2
      have hev : ∀ᶠ y in 𝓝[U \ {(w' : ℂ)}] (w' : ℂ), f y = g y ∧ y ∈ o ∧ y ∈ U ∧ y ≠ (w : ℂ) := by
        have h1 := hw''.filter_mono (nhdsWithin_mono _ (sdiff_subset (t := {(w' : ℂ)})))
        have h2 : ∀ᶠ y in 𝓝[U \ {(w' : ℂ)}] (w' : ℂ), y ∈ o :=
          mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw'o)
        have h3 : ∀ᶠ y in 𝓝[U \ {(w' : ℂ)}] (w' : ℂ), y ∈ U ∧ y ≠ (w : ℂ) := by
          by_cases e : (w' : ℂ) = w
          · filter_upwards [self_mem_nhdsWithin] with y hy
            exact ⟨hy.1, e ▸ hy.2⟩
          · filter_upwards [self_mem_nhdsWithin,
              mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds e)] with y hy hy'
            exact ⟨hy.1, hy'⟩
        filter_upwards [h1, h2, h3] with y a b c using ⟨a, b, c⟩
      obtain ⟨y, hy1, hy2, hy3, hy4⟩ := hev.exists
      exact ⟨y, hos ⟨hy2, hy3, hy4⟩, hy1⟩
    · rw [isOpen_iff_mem_nhds]
      intro w hw
      have hw' : ∀ᶠ y in 𝓝[U] (w : ℂ), f =ᶠ[𝓝[U] y] g := eventually_eventually_nhdsWithin.2 hw
      rw [nhdsWithin_eq_map_subtype_coe w.2, eventually_map] at hw'
      exact hw'
  intro w hw
  have : (⟨w, hw⟩ : U) ∈ {w : U | f =ᶠ[𝓝[U] (w : ℂ)] g} := by
    rw [key.eq_univ ⟨⟨z, hz⟩, h⟩]
    trivial
  exact EventuallyEq.eq_of_nhdsWithin this hw

end IsNatural

namespace FlatCover

variable {G : Type*} [Group G] [MulAction G X] (D : FlatCover G X)

/-- A natural map reads as `z ↦ ± z + c` in every chart around a value. -/
theorem exists_reading (h : IsNatural D.charts f U) {z : ℂ} (hz : z ∈ U)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hs : f z ∈ e.source) :
    ∃ (σ : ℤˣ) (c : ℂ), ∀ᶠ w in 𝓝[U] z, f w ∈ e.source ∧ e (f w) = ((σ : ℤ) : ℂ) * w + c :=
  h.exists_reading D.compatible hz he hs

/-- A translate of a natural map is natural. -/
theorem natural_smul (h : IsNatural D.charts f U) (γ : G) :
    IsNatural D.charts (fun z => γ • f z) U :=
  D.smul_natural γ f U h

/-- The inverse of a chart is natural. -/
theorem isNatural_symm {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) :
    IsNatural D.charts e.symm e.target := fun z hz =>
  ⟨e, he, 1, 0, e.map_target hz, by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ⟨e.map_target hw, by simp [e.right_inv hw]⟩⟩

/-- Two natural maps which agree often near a point agree near it. -/
theorem eventuallyEq_of_frequently [T2Space X] (hf : IsNatural D.charts f U)
    (hg : IsNatural D.charts g U) {z : ℂ} (hz : z ∈ U)
    (h : ∃ᶠ w in 𝓝[U \ {z}] z, f w = g w) : f =ᶠ[𝓝[U] z] g :=
  hf.eventuallyEq_of_frequently D.compatible hg hz h

/-- **Uniqueness.** Two natural maps on a preconnected set which agree near one point agree. -/
theorem eqOn_of_eventuallyEq [T2Space X] (hf : IsNatural D.charts f U)
    (hg : IsNatural D.charts g U) (hU : IsPreconnected U) {z : ℂ} (hz : z ∈ U)
    (h : f =ᶠ[𝓝[U] z] g) : EqOn f g U :=
  hf.eqOn_of_eventuallyEq D.compatible hg hU hz h

/-- A natural map extends to a neighbourhood of each point. -/
theorem exists_natural_nhds (hf : IsNatural D.charts f U) {z : ℂ} (hz : z ∈ U) :
    ∃ F : ℂ → X, ∃ r > 0, IsNatural D.charts F (Metric.ball z r) ∧
      ∀ w ∈ U ∩ Metric.ball z r, F w = f w := by
  obtain ⟨e, he, σ, c, hs, hev⟩ := hf z hz
  have hzc : ((σ : ℤ) : ℂ) * z + c = e (f z) := ((hev.self_of_nhdsWithin hz).2).symm
  obtain ⟨r₁, hr₁, h1⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨r₂, hr₂, h2⟩ := Metric.mem_nhds_iff.1
    ((Continuous.continuousAt (f := fun w => ((σ : ℤ) : ℂ) * w + c) (x := z)
      (by fun_prop)).preimage_mem_nhds
      (show e.target ∈ 𝓝 (((σ : ℤ) : ℂ) * z + c) from
        hzc ▸ e.open_target.mem_nhds (e.map_source hs)))
  refine ⟨fun w => e.symm (((σ : ℤ) : ℂ) * w + c), min r₁ r₂, lt_min hr₁ hr₂,
    (D.isNatural_symm he).comp_affine σ c
      fun w hw => h2 (Metric.ball_subset_ball (min_le_right _ _) hw), fun w hw => ?_⟩
  obtain ⟨hw1, hw2⟩ := h1 ⟨Metric.ball_subset_ball (min_le_left _ _) hw.2, hw.1⟩
  simp only [← hw2, e.left_inv hw1]

/-- A natural map on an open set is a local homeomorphism. -/
theorem map_nhds_eq (hf : IsNatural D.charts f U) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    map f (𝓝 z) = 𝓝 (f z) := by
  obtain ⟨e, -, σ, c, hs, hev⟩ := hf.eventually_nhds hU hz
  have hzc : ((σ : ℤ) : ℂ) * z + c = e (f z) := (hev.self_of_nhds.2).symm
  have he : f =ᶠ[𝓝 z] fun w => e.symm (((σ : ℤ) : ℂ) * w + c) := by
    filter_upwards [hev] with w hw
    rw [← hw.2, e.left_inv hw.1]
  have hσ : ((σ : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 σ.ne_zero
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ _ hσ).trans (Homeomorph.addRight c)
  have hA : map (fun w => ((σ : ℤ) : ℂ) * w + c) (𝓝 z) = 𝓝 (((σ : ℤ) : ℂ) * z + c) :=
    A.map_nhds_eq z
  rw [map_congr he, show (fun w => e.symm (((σ : ℤ) : ℂ) * w + c)) =
    e.symm ∘ fun w => ((σ : ℤ) : ℂ) * w + c from rfl, ← map_map, hA, hzc,
    e.symm.map_nhds_eq (e.map_source hs), e.left_inv hs]

end FlatCover

end Surface
