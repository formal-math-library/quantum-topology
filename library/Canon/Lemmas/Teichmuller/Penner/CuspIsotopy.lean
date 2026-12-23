/-
An isotopy that fixes the punctures lifts to one that fixes the cusps.
-/
import Canon.Lemmas.Teichmuller.Penner.Cusp
import Canon.MarkedSurface.TaggedArc.MappingClass

/-!
# Isotopies and cusps

The lift of an isotopy that starts at the identity and fixes a puncture carries, uniformly in
time, high points of a cusp coordinate at the puncture to high points of the same coordinate.

* `Teichmuller.IsCuspChart.exists_forall_lift_mem_horoball`: the estimate.
-/

open UpperHalfPlane Topology MeasureTheory Set Filter unitInterval
open scoped MatrixGroups

namespace Teichmuller

variable {Sbar : Type*} [TopologicalSpace Sbar] {Δ : Subgroup SL(2, ℝ)} {q : ℍ → Sbar} {v : Sbar}
  {c : SL(2, ℝ)}

/-- The lift of a compact connected family of maps that fix the point and contain the identity
carries high points to high points, uniformly. -/
theorem IsCuspChart.exists_forall_lift_mem_horoball (hc : IsCuspChart Δ q v c)
    (hv : ∀ u, q u ≠ v) (hfib : ∀ u u', q u = q u' → ∃ γ ∈ Δ, γ • u = u') {T : Type*}
    [TopologicalSpace T] [CompactSpace T] [PreconnectedSpace T] {H : T × ℍ → ℍ}
    (hH : Continuous H)
    (hnear : ∀ N ∈ 𝓝 v, ∃ V ∈ 𝓝 v, ∀ t u, q u ∈ V → q (H (t, u)) ∈ N)
    {t₀ : T} (h₀ : ∀ u, H (t₀, u) = u) (Y : ℝ) :
    ∃ Y' : ℝ, ∀ (t : T), ∀ u ∈ cuspHoroball c Y', H (t, u) ∈ cuspHoroball c Y := by
  obtain ⟨Y₀, hY₀, hsub⟩ := hc.exists_subset_horoball
  set Z := max Y Y₀
  set N := {x | ∀ u : ℍ, q u = x → ∃ γ ∈ Δ, u ∈ cuspHoroball (γ * c) Z}
  obtain ⟨V, hV, hVN⟩ := hnear N (hc.exists_forall_mem_translate hv hfib Z)
  obtain ⟨A, hA⟩ := hc.exists_image_subset hV
  refine ⟨max A Z, fun t u hu => cuspHoroball_anti _ (le_max_left Y Y₀) ?_⟩
  set C := H '' (univ ×ˢ cuspHoroball c (max A Z))
  have hZ : (0 : ℝ) ≤ max A Z := hY₀.le.trans ((le_max_right Y Y₀).trans (le_max_right A Z))
  have hconn : IsPreconnected C :=
    (isPreconnected_univ.prod (isPreconnected_cuspHoroball c hZ)).image _ hH.continuousOn
  have hcov : ∀ x ∈ C, ∃ γ ∈ Δ, x ∈ cuspHoroball (γ * c) Z := by
    rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩
    exact hVN s w (hA (mem_image_of_mem q (cuspHoroball_anti _ (le_max_left A Z) hw))) _ rfl
  have hcov₀ : ∀ x ∈ C, ∃ γ ∈ Δ, x ∈ cuspHoroball (γ * c) Y₀ := fun x hx => by
    obtain ⟨γ, hγ, hxγ⟩ := hcov x hx
    exact ⟨γ, hγ, cuspHoroball_anti _ (le_max_right Y Y₀) hxγ⟩
  have hne : (C ∩ cuspHoroball (1 * c) Y₀).Nonempty := by
    refine ⟨u, ⟨(t₀, u), ⟨mem_univ _, hu⟩, h₀ u⟩, ?_⟩
    rw [one_mul]
    exact cuspHoroball_anti _ ((le_max_right Y Y₀).trans (le_max_right A Z)) hu
  have := hsub Z (le_max_right Y Y₀) C hconn hcov₀ 1 Δ.one_mem hne hcov
    ⟨(t, u), ⟨mem_univ _, hu⟩, rfl⟩
  rwa [one_mul] at this

end Teichmuller
