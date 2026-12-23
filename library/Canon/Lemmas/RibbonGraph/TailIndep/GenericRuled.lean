/-
Small translations of the core of a ruled tail keep its band over the open square.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSeparated

/-!
# Small translations of ruled tails

The lower parts of the continuations of the legs of a ruled tail are the graphs
`z ↦ (K z + ξ • w z, z)` over the height, for the core `K`, the rows `w` and the offsets `ξ` of
the columns of the legs from the middle column. Translating the core by `ρ • v`, for a function
`ρ` of the height and a vector `v` of the plane, translates all these graphs horizontally.

## Main results

* `RibbonGraphB.Diagram.Tail.IsRuled.exists_forall_add_smul_mem_openSquare`: small translations
  keep the band over the open square.
* `RibbonGraphB.TailIndep.exists_pos_forall_le_dist`, `exists_pos_forall_le_of_finite`: the
  positive margins used with it.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace TailIndep

/-- Two disjoint sets of a metric space, one compact and one closed, keep a positive
distance. -/
theorem exists_pos_forall_le_dist {α : Type*} [PseudoMetricSpace α] {s t : Set α}
    (hs : IsCompact s) (ht : IsClosed t) (hst : Disjoint s t) :
    ∃ d > 0, ∀ x ∈ s, ∀ y ∈ t, d ≤ dist x y := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hs ht hst
  refine ⟨r, NNReal.coe_pos.2 hr, fun x hx y hy => ?_⟩
  have h1 := h x hx y hy
  rw [edist_dist, ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at h1
  exact h1.le

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ ε > 0, ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

end TailIndep

/-- A horizontal vector of space is as long as the vector of the plane under it. -/
theorem norm_atHeight_zero (u : ℝ × ℝ) : ‖atHeight u 0‖ = ‖u‖ := by
  simp [atHeight, Prod.norm_def]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace Tail

variable {c : Fin D.graph.coupons} {T : D.Tail c} {t₁ : ℝ} {K w : ℝ → ℝ × ℝ}

/-- Small translations keep the band of a ruled tail over the open square: if `ρ` vanishes
below a positive height, then for every small vector `v` the band with the core `K + ρ • v`
and the rows `w` lies over the open square up to the height `z₁` of the ruled part. -/
theorem IsRuled.exists_forall_add_smul_mem_openSquare (h : T.IsRuled t₁ K w) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) {z₁ m : ℝ} (hz₁ : z₁ ≤ t₁ + T.depth) (hm : 0 < m)
    (hfoot : ∀ z, z < m → ρ z = 0) :
    ∃ ε > 0, ∀ v : ℝ × ℝ, ‖v‖ < ε → ∀ z ∈ Ioc 0 z₁, ∀ ξ ∈ Icc (-T.halfWidth) T.halfWidth,
      K z + ρ z • v + ξ • w z ∈ openSquare := by
  -- the compact part of the band on which the translation acts
  have hcomp : IsCompact ((fun q : ℝ × ℝ => K q.1 + q.2 • w q.1) ''
      (Icc m z₁ ×ˢ Icc (-T.halfWidth) T.halfWidth)) :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((h.contDiff_core.continuous.comp continuous_fst).add
        (continuous_snd.smul (h.contDiff_row.continuous.comp continuous_fst)))
  have hopen : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  have hsub : (fun q : ℝ × ℝ => K q.1 + q.2 • w q.1) ''
      (Icc m z₁ ×ˢ Icc (-T.halfWidth) T.halfWidth) ⊆ openSquare := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact h.add_smul_mem_openSquare (lt_of_lt_of_le hm hq1.1) (hq1.2.trans hz₁) hq2
  obtain ⟨δ, hδ, hthick⟩ := hcomp.exists_thickening_subset_open hopen hsub
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := m) (b := z₁)).exists_bound_of_continuousOn
    hρ.continuousOn
  have hR0 : 0 ≤ |R| + 1 := by positivity
  refine ⟨δ / (|R| + 1), by positivity, fun v hv z hz ξ hξ => ?_⟩
  rcases lt_or_ge z m with hlt | hge
  · rw [hfoot z hlt, zero_smul, add_zero]
    exact h.add_smul_mem_openSquare hz.1 (hz.2.trans hz₁) hξ
  · refine hthick (Metric.mem_thickening_iff.2
      ⟨K z + ξ • w z, ⟨(z, ξ), ⟨⟨hge, hz.2⟩, hξ⟩, rfl⟩, ?_⟩)
    have e : K z + ρ z • v + ξ • w z - (K z + ξ • w z) = ρ z • v := by abel
    rw [dist_eq_norm, e, norm_smul]
    have h1 : ‖ρ z‖ ≤ |R| := (hR z ⟨hge, hz.2⟩).trans (le_abs_self R)
    calc ‖ρ z‖ * ‖v‖ ≤ (|R| + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
      _ < (|R| + 1) * (δ / (|R| + 1)) := by
          apply mul_lt_mul_of_pos_left hv
          positivity
      _ = δ := by field_simp

end Tail

end Diagram

end RibbonGraphB

end
