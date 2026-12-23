/-
Paths that run into a puncture lift to paths that run into a cusp.
-/
import Canon.Lemmas.Teichmuller.Penner.Cusp

/-!
# Paths into a puncture

A path in the upper half-plane whose image tends to the puncture `v` tends, in one translate of a
cusp coordinate at `v`, to infinity; hence it tends to one cusp.

* `Teichmuller.IsCuspChart.exists_eventually_mem_horoball`: the lift stays in the horoballs
  of one translate.
* `Teichmuller.tendsto_atImInfty_of_mem_horoball`: in the coordinate it tends to infinity.
-/

open UpperHalfPlane Topology MeasureTheory Set Filter
open scoped MatrixGroups

namespace Teichmuller

variable {Sbar : Type*} [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)} {q : ℍ → Sbar} {v : Sbar}
  {c : SL(2, ℝ)}

/-- A map whose image tends to the point, along a filter with connected images, stays in the
horoballs of one translate of the coordinate. -/
theorem IsCuspChart.exists_eventually_mem_horoball (hc : IsCuspChart Δ q v c)
    (hv : ∀ u, q u ≠ v) (hfib : ∀ u u', q u = q u' → ∃ γ ∈ Δ, γ • u = u') {T : Type*}
    {l : Filter T} [l.NeBot] {β : T → ℍ}
    (hl : ∀ s ∈ l, ∃ s' ∈ l, s' ⊆ s ∧ IsPreconnected (β '' s'))
    (hβ : Tendsto (q ∘ β) l (𝓝 v)) :
    ∃ γ ∈ Δ, ∀ Y : ℝ, ∀ᶠ t in l, β t ∈ cuspHoroball (γ * c) Y := by
  obtain ⟨Y₀, hY₀, h⟩ := hc.exists_subset_horoball
  have hev : ∀ Y, ∀ᶠ t in l, ∃ δ ∈ Δ, β t ∈ cuspHoroball (δ * c) Y := fun Y =>
    (hβ.eventually (hc.exists_forall_mem_translate hv hfib Y)).mono fun t ht => ht (β t) rfl
  obtain ⟨s, hs, hsub, hconn⟩ := hl _ (hev Y₀)
  obtain ⟨t₀, ht₀⟩ := l.nonempty_of_mem hs
  obtain ⟨γ, hγ, hγt⟩ := hsub ht₀
  refine ⟨γ, hγ, fun Y => ?_⟩
  obtain ⟨s', hs', hsub', -⟩ := hl _ (inter_mem hs (hev (max Y Y₀)))
  refine mem_of_superset hs' fun t ht => cuspHoroball_anti _ (le_max_left Y Y₀) ?_
  obtain ⟨hts, δ, hδ, htδ⟩ := hsub' ht
  have h₀ : β t ∈ cuspHoroball (γ * c) Y₀ :=
    h Y₀ le_rfl _ hconn (by rintro _ ⟨x, hx, rfl⟩; exact hsub hx) γ hγ
      ⟨_, ⟨t₀, ht₀, rfl⟩, hγt⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hsub hx) ⟨t, hts, rfl⟩
  exact h (max Y Y₀) (le_max_right _ _) {β t} isPreconnected_singleton
    (by rintro u rfl; exact ⟨γ, hγ, h₀⟩) γ hγ ⟨_, rfl, h₀⟩
    (by rintro u rfl; exact ⟨δ, hδ, htδ⟩) rfl

/-- A map that rises in every horoball of `c` goes to infinity in this coordinate. -/
theorem tendsto_atImInfty_of_mem_horoball {T : Type*} {l : Filter T} {β : T → ℍ}
    (h : ∀ Y : ℝ, ∀ᶠ t in l, β t ∈ cuspHoroball c Y) :
    Tendsto (fun t => c⁻¹ • β t) l atImInfty :=
  atImInfty_basis.tendsto_right_iff.2 fun A _ => (h A).mono fun _ ht => show A ≤ _ from le_of_lt ht

end Teichmuller
