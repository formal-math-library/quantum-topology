/-
Star charts with a disc of radius three at the points of a simple diagram.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedHalfPlanar
import Canon.Lemmas.MarkedSurface.SphereDiagrams

/-!
# Vertex charts of a simple diagram

A point `v` of a simple diagram `L` has, inside any given open set, a star chart whose image
contains the closed disc of radius `3`: a planar chart, or at a marked point of the boundary a
half-planar chart whose image contains the closed half disc of radius `3`.  At a point which is
not marked the star is the real axis.  The chart is a chart of the diagram at `v`, restricted to
the preimage of a small round disc over the given open set and followed by a homothety, which
maps a star to itself.

* `MarkedSurface.exists_planar_chart_closedBall_three`,
  `MarkedSurface.exists_halfPlanar_chart_closedBall_three`: the rescaled charts, for a set which
  is a cone in a planar or in a half-planar chart.
* `MarkedSurface.IsSimpleDiagram.exists_vertexChart`: the vertex chart.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

/-- Let the set `L` be a cone `A` in a planar chart at `v`.  Inside any given open set round `v`
there is a planar chart at `v` in which `L` is the same cone and whose image contains the closed
disc of radius `3`. -/
theorem exists_planar_chart_closedBall_three {v : S} {A : Set ℂ}
    (hA : ∀ c : ℝ, 0 < c → ∀ z : ℂ, c • z ∈ A ↔ z ∈ A) (e₀ : OpenPartialHomeomorph S ℂ)
    (hv : v ∈ e₀.source) (hv0 : e₀ v = 0) (hL : ∀ x ∈ e₀.source, (x ∈ L ↔ e₀ x ∈ A))
    {O : Set S} (hO : IsOpen O) (hvO : v ∈ O) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.source ⊆ O ∧ v ∈ e.source ∧ e v = 0 ∧
      L ∩ e.source = e.source ∩ e ⁻¹' A ∧ closedBall 0 3 ⊆ e.target := by
  -- a round disc in the image of the part of the chart over `O`
  have h0 : (0 : ℂ) ∈ e₀.target ∩ e₀.symm ⁻¹' O := by
    refine ⟨hv0 ▸ e₀.map_source hv, ?_⟩
    rw [mem_preimage, ← hv0, e₀.left_inv hv]
    exact hvO
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (e₀.isOpen_inter_preimage_symm hO) 0 h0
  have hc : 0 < 4 / ρ := div_pos four_pos hρ
  set e : OpenPartialHomeomorph S ℂ :=
    (e₀.trans (OpenPartialHomeomorph.ofSet (ball 0 ρ) isOpen_ball)).transHomeomorph
      (Homeomorph.smulOfNeZero (4 / ρ) hc.ne') with he
  have hsrc : ∀ x, x ∈ e.source ↔ x ∈ e₀.source ∧ e₀ x ∈ ball (0 : ℂ) ρ := fun x => Iff.rfl
  have hval : ∀ x, e x = (4 / ρ) • e₀ x := fun x => rfl
  refine ⟨e, fun x hx => ?_, (hsrc v).2 ⟨hv, by rw [hv0]; exact mem_ball_self hρ⟩, ?_, ?_,
    fun z hz => ?_⟩
  · have h1 := (hball ((hsrc x).1 hx).2).2
    rwa [mem_preimage, e₀.left_inv ((hsrc x).1 hx).1] at h1
  · rw [hval, hv0, smul_zero]
  · ext x
    constructor
    · rintro ⟨hxL, hxs⟩
      refine ⟨hxs, ?_⟩
      rw [mem_preimage, hval, hA _ hc]
      exact (hL x ((hsrc x).1 hxs).1).1 hxL
    · rintro ⟨hxs, hxA⟩
      rw [mem_preimage, hval, hA _ hc] at hxA
      exact ⟨(hL x ((hsrc x).1 hxs).1).2 hxA, hxs⟩
  · have hz' : (4 / ρ)⁻¹ • z ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_div]
      calc ρ / 4 * ‖z‖ ≤ ρ / 4 * 3 :=
            mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (by positivity)
        _ < ρ := by linarith
    exact ⟨hz', (hball hz').1⟩

/-- Let the set `L` be a cone `A` in a half-planar chart at `v`.  Inside any given open set
round `v` there is a half-planar chart at `v` in which `L` is the same cone and whose image
contains the closed half disc of radius `3`. -/
theorem exists_halfPlanar_chart_closedBall_three {v : S} {A : Set ℂ}
    (hA : ∀ c : ℝ, 0 < c → ∀ z : ℂ, c • z ∈ A ↔ z ∈ A) (e₀ : OpenPartialHomeomorph S halfPlane)
    (hv : v ∈ e₀.source) (hv0 : (e₀ v : ℂ) = 0)
    (hL : ∀ x ∈ e₀.source, (x ∈ L ↔ (e₀ x : ℂ) ∈ A)) {O : Set S} (hO : IsOpen O)
    (hvO : v ∈ O) :
    ∃ e : OpenPartialHomeomorph S halfPlane, e.source ⊆ O ∧ v ∈ e.source ∧ (e v : ℂ) = 0 ∧
      L ∩ e.source = e.source ∩ (fun y => (e y : ℂ)) ⁻¹' A ∧
      {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target := by
  obtain ⟨ρ, hρ, hball⟩ := exists_pos_forall_symm_mem e₀ hv hv0 (hO.mem_nhds hvO)
  have hc : 0 < 4 / ρ := div_pos four_pos hρ
  have hU : IsOpen {z : halfPlane | ‖(z : ℂ)‖ < ρ} :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  set e : OpenPartialHomeomorph S halfPlane :=
    (e₀.trans (OpenPartialHomeomorph.ofSet _ hU)).transHomeomorph (halfPlaneScale (4 / ρ) hc)
    with he
  have hsrc : ∀ x, x ∈ e.source ↔ x ∈ e₀.source ∧ ‖(e₀ x : ℂ)‖ < ρ := fun x => Iff.rfl
  have hval : ∀ x, (e x : ℂ) = (4 / ρ) • (e₀ x : ℂ) := fun x => rfl
  refine ⟨e, fun x hx => ?_, (hsrc v).2 ⟨hv, by rw [hv0, norm_zero]; exact hρ⟩, ?_, ?_,
    fun z hz => ?_⟩
  · have h1 := (hball (e₀ x) ((hsrc x).1 hx).2).2.1
    rwa [e₀.left_inv ((hsrc x).1 hx).1] at h1
  · rw [hval, hv0, smul_zero]
  · ext x
    constructor
    · rintro ⟨hxL, hxs⟩
      refine ⟨hxs, ?_⟩
      rw [mem_preimage, hval, hA _ hc]
      exact (hL x ((hsrc x).1 hxs).1).1 hxL
    · rintro ⟨hxs, hxA⟩
      rw [mem_preimage, hval, hA _ hc] at hxA
      exact ⟨(hL x ((hsrc x).1 hxs).1).2 hxA, hxs⟩
  · have hz' : ‖(((halfPlaneScale (4 / ρ) hc).symm z : halfPlane) : ℂ)‖ < ρ := by
      rw [coe_halfPlaneScale_symm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_div]
      calc ρ / 4 * ‖(z : ℂ)‖ ≤ ρ / 4 * 3 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ < ρ := by linarith
    exact ⟨hz', (hball _ hz').1⟩

/-- **Vertex charts.**  A point `v` of a simple diagram has, inside any given open set `O`
round `v`, a star chart whose image contains the closed disc of radius `3` (the closed half
disc, for a half-planar chart at a marked point of the boundary); at a point which is not marked
the star is the real axis, the star on the directions `1` and `-1`. -/
theorem IsSimpleDiagram.exists_vertexChart (hL : IsSimpleDiagram M L) {v : S} (hv : v ∈ L)
    {O : Set S} (hO : IsOpen O) (hvO : v ∈ O) :
    ∃ (Ω : Set S) (c : S → ℂ) (dirs : Finset ℂ), Ω ⊆ O ∧ v ∈ Ω ∧ c v = 0 ∧
      (∀ w ∈ dirs, ‖w‖ = 1) ∧ (v ∉ M → dirs = {1, -1}) ∧ L ∩ Ω = Ω ∩ c ⁻¹' star dirs ∧
      ((∃ e : OpenPartialHomeomorph S ℂ, e.source = Ω ∧ (∀ y ∈ Ω, e y = c y) ∧
          closedBall 0 3 ⊆ e.target) ∨
        (v ∈ M ∧ (∀ w ∈ dirs, 0 < w.im) ∧ ∃ e : OpenPartialHomeomorph S halfPlane,
          e.source = Ω ∧ (∀ y ∈ Ω, (e y : ℂ) = c y) ∧
          {z : halfPlane | ‖(z : ℂ)‖ ≤ 3} ⊆ e.target)) := by
  have hcone : ∀ dirs : Finset ℂ, ∀ c : ℝ, 0 < c → ∀ z : ℂ, c • z ∈ star dirs ↔ z ∈ star dirs :=
    fun _ _ hc _ => smul_mem_star_iff hc
  by_cases hvM : v ∈ M
  · obtain ⟨dirs, -, hdirs, h⟩ := hL.1.marked v hv hvM
    rcases h with ⟨e₀, hve, hv0, hLe⟩ | ⟨him, e₀, hve, hv0, hLe⟩
    · rw [image_inter_source_eq_iff] at hLe
      obtain ⟨e, hsub, hvs, hev, hLs, hball⟩ :=
        exists_planar_chart_closedBall_three (hcone dirs) e₀ hve hv0 hLe hO hvO
      exact ⟨e.source, e, dirs, hsub, hvs, hev, hdirs, fun h => absurd hvM h, hLs,
        Or.inl ⟨e, rfl, fun _ _ => rfl, hball⟩⟩
    · rw [image_inter_source_eq_iff] at hLe
      obtain ⟨e, hsub, hvs, hev, hLs, hball⟩ :=
        exists_halfPlanar_chart_closedBall_three (hcone dirs) e₀ hve hv0 hLe hO hvO
      exact ⟨e.source, fun y => (e y : ℂ), dirs, hsub, hvs, hev, hdirs, fun h => absurd hvM h,
        hLs, Or.inr ⟨hvM, him, e, rfl, fun _ _ => rfl, hball⟩⟩
  · have hline : PlanarAt L v {z | z.im = 0} :=
      (hL.1.unmarked v hv hvM).resolve_right fun hc => hL.2 v ⟨hv, hvM, hc⟩
    obtain ⟨e₀, hve, hv0, hLe⟩ := hline
    rw [← star_pair_eq_line, image_inter_source_eq_iff] at hLe
    obtain ⟨e, hsub, hvs, hev, hLs, hball⟩ :=
      exists_planar_chart_closedBall_three (hcone {1, -1}) e₀ hve hv0 hLe hO hvO
    refine ⟨e.source, e, {1, -1}, hsub, hvs, hev, fun w hw => ?_, fun _ => rfl, hLs,
      Or.inl ⟨e, rfl, fun _ _ => rfl, hball⟩⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact norm_one
    · rw [Finset.mem_singleton.1 hw, norm_neg, norm_one]

end MarkedSurface
