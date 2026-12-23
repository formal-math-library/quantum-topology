/-
Holomorphic lifts to an orbifold chart.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Basic.OrbifoldChart
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Lifts to an orbifold chart

A map into the target of an orbifold chart may lift holomorphically to the chart.  On a connected
open set two lifts differ by an element of the group.  So local lifts on a convex open set fit
together to one lift on the whole set.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.IsLiftOn`: the lifts on an open set.

## Main results

* `OrbifoldChart.IsLiftOn.exists_eqOn_act`: lifts differ by the group.
* `OrbifoldChart.exists_isLiftOn_of_convex`: lifts on convex open sets.
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

namespace OrbifoldChart

variable {d : ℕ} {X : Type*} [TopologicalSpace X] {c : OrbifoldChart d X} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → X} {U V : Set E} {φ ψ : E → Fin d → ℂ}

variable (c) in
/-- The map `φ` is a **holomorphic lift** of `f` to the chart on the set `U`. -/
structure IsLiftOn (f : E → X) (U : Set E) (φ : E → Fin d → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ φ U
  mapsTo : MapsTo φ U c.source
  eqOn : EqOn (c.toFun ∘ φ) f U

namespace IsLiftOn

theorem mono (h : c.IsLiftOn f U φ) (hV : V ⊆ U) : c.IsLiftOn f V φ :=
  ⟨h.differentiableOn.mono hV, h.mapsTo.mono_left hV, h.eqOn.mono hV⟩

theorem congr (h : c.IsLiftOn f U φ) (hψ : EqOn ψ φ U) : c.IsLiftOn f U ψ :=
  ⟨h.differentiableOn.congr hψ, h.mapsTo.congr hψ.symm,
    fun _ hu => (congrArg c.toFun (hψ hu)).trans (h.eqOn hu)⟩

/-- A lift along a holomorphic map. -/
theorem comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {u : E' → E} {W : Set E'}
    (h : c.IsLiftOn f U φ) (hu : DifferentiableOn ℂ u W) (hW : MapsTo u W U) :
    c.IsLiftOn (f ∘ u) W (φ ∘ u) :=
  ⟨h.differentiableOn.comp hu hW, h.mapsTo.comp hW, h.eqOn.comp_right hW⟩

/-- The group moves lifts to lifts. -/
theorem act (h : c.IsLiftOn f U φ) (γ : c.G) : c.IsLiftOn f U (c.act γ ∘ φ) :=
  ⟨(c.act γ).differentiable.comp_differentiableOn h.differentiableOn,
    fun _ hu => c.act_mem γ _ (h.mapsTo hu), fun _ hu =>
      (((c.eq_iff _ (h.mapsTo hu) _ (c.act_mem γ _ (h.mapsTo hu))).2 ⟨γ, rfl⟩).symm.trans
        (h.eqOn hu))⟩

/-- Lifts on two open sets that agree on the intersection are one lift on the union. -/
theorem union [DecidablePred (· ∈ U)] (h : c.IsLiftOn f U φ) (hU : IsOpen U) (h' : c.IsLiftOn f V ψ)
    (hV : IsOpen V) (heq : EqOn φ ψ (U ∩ V)) : c.IsLiftOn f (U ∪ V) (U.piecewise φ ψ) := by
  have h₁ : EqOn (U.piecewise φ ψ) φ U := U.piecewise_eqOn φ ψ
  have h₂ : EqOn (U.piecewise φ ψ) ψ V := fun u hu => by
    by_cases hu' : u ∈ U
    · rw [h₁ hu', heq ⟨hu', hu⟩]
    · rw [piecewise_eq_of_notMem _ _ _ hu']
  exact ⟨(h.congr h₁).differentiableOn.union_of_isOpen (h'.congr h₂).differentiableOn hU hV,
    (h.congr h₁).mapsTo.union (h'.congr h₂).mapsTo, (h.congr h₁).eqOn.union (h'.congr h₂).eqOn⟩

variable [FiniteDimensional ℂ E]

/-- Lifts that agree near a point of a connected open set agree on it. -/
theorem eqOn_of_eventuallyEq (h : c.IsLiftOn f U φ) (h' : c.IsLiftOn f U ψ) (hU : IsOpen U)
    (hc : IsPreconnected U) {x : E} (hx : x ∈ U) (heq : φ =ᶠ[𝓝 x] ψ) : EqOn φ ψ U :=
  (analyticOnNhd_of_differentiableOn hU h.differentiableOn).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_of_differentiableOn hU h'.differentiableOn) hc hx heq

/-- **Two lifts** on a connected open set differ by an element of the group. -/
theorem exists_eqOn_act (h : c.IsLiftOn f U φ) (h' : c.IsLiftOn f U ψ) (hU : IsOpen U)
    (hc : IsPreconnected U) : ∃ γ, EqOn ψ (c.act γ ∘ φ) U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, eqOn_empty _ _⟩
  have : Nonempty U := ⟨x, hx⟩
  have := FiniteDimensional.complete ℂ E
  have := hU.baireSpace
  have hcl (γ : c.G) : IsClosed {u : U | ψ u = c.act γ (φ u)} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.1 h'.differentiableOn.continuousOn)
      (continuousOn_iff_continuous_domRestrict.1 (h.act γ).differentiableOn.continuousOn)
  obtain ⟨γ, u, hu⟩ := nonempty_interior_of_iUnion_of_closed hcl (eq_univ_of_forall fun u =>
    mem_iUnion.2 (((c.eq_iff _ (h.mapsTo u.2) _ (h'.mapsTo u.2)).1
      ((h.eqOn u.2).trans (h'.eqOn u.2).symm)).imp fun γ hγ => hγ.symm))
  refine ⟨γ, h'.eqOn_of_eventuallyEq (h.act γ) hU hc u.2 ?_⟩
  have := mem_interior_iff_mem_nhds.1 hu
  rw [← map_nhds_subtype_coe_eq_nhds u.2 (hU.mem_nhds u.2)]
  exact this

end IsLiftOn

variable [FiniteDimensional ℂ E]

/-- **Lifts on convex open sets.**  If a map lifts near every point of a convex open set, then it
lifts on this set, and the lift can be prescribed near one point. -/
theorem exists_isLiftOn_of_convex (hU : IsOpen U) (hc : Convex ℝ U)
    (hloc : ∀ x ∈ U, ∃ V ∈ 𝓝 x, ∃ φ, c.IsLiftOn f V φ) {x₀ : E} (hx₀ : x₀ ∈ U) (hV : V ∈ 𝓝 x₀)
    (hφ : c.IsLiftOn f V φ) : ∃ ψ, c.IsLiftOn f U ψ ∧ ψ =ᶠ[𝓝 x₀] φ := by
  classical
  -- lifts on convex neighbourhoods of segments
  let P (x : E) : Prop := ∃ W, IsOpen W ∧ Convex ℝ W ∧ x₀ ∈ W ∧ x ∈ W ∧
    ∃ ψ, c.IsLiftOn f W ψ ∧ ψ =ᶠ[𝓝 x₀] φ
  have hP : ∀ x ∈ U, P x := by
    intro x hx
    let γ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x₀ x
    have hγ : Continuous γ := AffineMap.lineMap_continuous
    have h0 : γ 0 = x₀ := AffineMap.lineMap_apply_zero _ _
    have hmem {W : Set E} (hW : Convex ℝ W) {s t : ℝ} (hs : γ s ∈ W) (ht : γ t ∈ W) :
        γ '' uIcc s t ⊆ W :=
      image_subset_iff.2 ((hW.affine_preimage γ).ordConnected.uIcc_subset hs ht)
    suffices Icc (0 : ℝ) 1 ⊆ {t | P (γ t)} by
      simpa [γ] using this (right_mem_Icc.2 zero_le_one)
    refine isPreconnected_Icc.subset_of_closure_inter_subset ?_ ?_ ?_
    · refine isOpen_iff_mem_nhds.2 fun t ⟨W, hW, hWc, h0, ht, hW'⟩ => ?_
      exact mem_of_superset ((hW.preimage hγ).mem_nhds ht) fun s hs => ⟨W, hW, hWc, h0, hs, hW'⟩
    · obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
      exact ⟨0, left_mem_Icc.2 zero_le_one, ball x₀ r, isOpen_ball, convex_ball _ _,
        mem_ball_self hr, h0 ▸ mem_ball_self hr, φ, hφ.mono hrV, .rfl⟩
    · rintro t ⟨ht, ht01⟩
      obtain ⟨V', hV', χ, hχ⟩ := hloc _ (hc.lineMap_mem hx₀ hx ht01)
      obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV'
      obtain ⟨s, hs, W, hW, hWc, h0W, hsW, ψ, hψ, hψφ⟩ := mem_closure_iff_nhds.1 ht _
        (hγ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr))
      -- thin neighbourhoods of the two segments
      have hcomp (s t : ℝ) : IsCompact (γ '' uIcc s t) := isCompact_uIcc.image hγ
      obtain ⟨ε, hε, hεW⟩ := (hcomp 0 s).exists_thickening_subset_open hW
        (hmem hWc (h0.symm ▸ h0W) hsW)
      obtain ⟨δ, hδ, hδr⟩ := (hcomp s t).exists_thickening_subset_open isOpen_ball
        (hmem (convex_ball _ _) hs (mem_ball_self hr))
      set η := min ε δ
      have hη : 0 < η := lt_min hε hδ
      have hconv (s t : ℝ) : Convex ℝ (thickening η (γ '' uIcc s t)) :=
        ((convex_uIcc s t).affine_image γ).thickening η
      replace hψ := hψ.mono ((thickening_mono (min_le_left ε δ) _).trans hεW)
      replace hχ := hχ.mono (((thickening_mono (min_le_right ε δ) _).trans hδr).trans hrV)
      obtain ⟨g, hg⟩ := (hχ.mono inter_subset_right).exists_eqOn_act (hψ.mono inter_subset_left)
        (isOpen_thickening.inter isOpen_thickening)
        ((hconv 0 s).inter (hconv s t)).isPreconnected
      have hsub : thickening η (γ '' uIcc 0 t) ⊆
          thickening η (γ '' uIcc 0 s) ∪ thickening η (γ '' uIcc s t) := by
        rw [← thickening_union, ← image_union]
        exact thickening_subset_of_subset _ (image_mono uIcc_subset_uIcc_union_uIcc)
      have hin {s t u : ℝ} (hu : u ∈ uIcc s t) : γ u ∈ thickening η (γ '' uIcc s t) :=
        self_subset_thickening hη _ (mem_image_of_mem _ hu)
      refine ⟨_, isOpen_thickening, hconv 0 t, h0 ▸ hin left_mem_uIcc, hin right_mem_uIcc, _,
        (hψ.union isOpen_thickening (hχ.act g) isOpen_thickening hg).mono hsub, ?_⟩
      exact ((piecewise_eqOn _ _ _).eventuallyEq_of_mem (isOpen_thickening.mem_nhds
        (h0 ▸ hin left_mem_uIcc))).trans hψφ
  choose! W hW hWc h0W hxW Ψ hΨ hΨφ using hP
  have key {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hxy : y ∈ W x) : Ψ y y = Ψ x y :=
    ((hΨ y hy).mono inter_subset_left).eqOn_of_eventuallyEq ((hΨ x hx).mono inter_subset_right)
      ((hW y hy).inter (hW x hx)) ((hWc y hy).inter (hWc x hx)).isPreconnected
      ⟨h0W y hy, h0W x hx⟩ ((hΨφ y hy).trans (hΨφ x hx).symm) ⟨hxW y hy, hxy⟩
  have hev {x : E} (hx : x ∈ U) : (fun y => Ψ y y) =ᶠ[𝓝 x] Ψ x := by
    filter_upwards [hU.mem_nhds hx, (hW x hx).mem_nhds (hxW x hx)] with y hy hxy
    exact key hx hy hxy
  refine ⟨fun y => Ψ y y, ⟨fun x hx => ?_, fun x hx => (hΨ x hx).mapsTo (hxW x hx),
    fun x hx => (hΨ x hx).eqOn (hxW x hx)⟩, ?_⟩
  · exact (((hΨ x hx).differentiableOn.differentiableAt ((hW x hx).mem_nhds
      (hxW x hx))).congr_of_eventuallyEq (hev hx)).differentiableWithinAt
  · exact (hev hx₀).trans (hΨφ x₀ hx₀)

end OrbifoldChart

end StableMappingClass.Moduli
