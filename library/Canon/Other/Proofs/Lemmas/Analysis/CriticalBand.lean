import Canon.Other.Proofs.Lemmas.Analysis.PeriodicPeaks
import Mathlib.Algebra.Field.Periodic

/-!
# A minimum directly below a maximum

A periodic function with simple critical points has a local minimum and a local maximum above it
with no critical value between.

## Main results

* `Canon.HasSimpleCriticalPoints.exists_minimum_below_maximum`
-/

noncomputable section

open scoped ContDiff
open Set Filter Function Topology

namespace Canon

/-- A periodic function with simple critical points has a minimum and a maximum of greater value
with no critical value between. -/
theorem HasSimpleCriticalPoints.exists_minimum_below_maximum {g : ℝ → ℝ}
    (hM : HasSimpleCriticalPoints g) (hg : ContDiff ℝ ∞ g) {c : ℝ} (hc : 0 < c)
    (hper : Periodic g c) :
    ∃ s t, deriv g s = 0 ∧ 0 < deriv (deriv g) s ∧ deriv g t = 0 ∧ deriv (deriv g) t < 0 ∧
      g s < g t ∧ ∀ u, deriv g u = 0 → g u ∉ Ioo (g s) (g t) := by
  classical
  have hd : Periodic (deriv g) c := fun x => by rw [← deriv_comp_add_const g c x, funext hper]
  set C := (hM.finite_critical hg 0 c).toFinset
  have hrep : ∀ u, deriv g u = 0 → ∃ v ∈ C, deriv g v = 0 ∧ g v = g u := fun u hu => by
    obtain ⟨v, hv, e⟩ := Periodic.exists_mem_Ico₀ (f := fun x => (g x, deriv g x))
      (fun x => Prod.ext (hper x) (hd x)) hc u
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact ⟨v, by simpa [C] using ⟨⟨hv.1, hv.2.le⟩, e₂.symm.trans hu⟩, e₂.symm.trans hu, e₁.symm⟩
  obtain ⟨x, -, hx⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hc.le) hg.continuous.continuousOn
  obtain ⟨y, -, hy⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hc.le) hg.continuous.continuousOn
  have hxall : ∀ u, g x ≤ g u := fun u => by
    obtain ⟨v, hv, e⟩ := hper.exists_mem_Ico₀ hc u
    exact e ▸ hx ⟨hv.1, hv.2.le⟩
  have hyall : ∀ u, g u ≤ g y := fun u => by
    obtain ⟨v, hv, e⟩ := hper.exists_mem_Ico₀ hc u
    exact e ▸ hy ⟨hv.1, hv.2.le⟩
  have hx0 : deriv g x = 0 := IsLocalMin.deriv_eq_zero (Eventually.of_forall hxall)
  have hy0 : deriv g y = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall hyall)
  have hxy : g x < g y := by
    refine (hxall y).lt_of_ne fun e => hM x hx0 ?_
    have : g = fun _ => g x := funext fun u => le_antisymm ((hyall u).trans_eq e.symm) (hxall u)
    rw [this]
    simp
  set D := C.filter fun v => 0 < deriv (deriv g) v
  set E := C.filter fun v => deriv (deriv g) v < 0
  have hmem : ∀ v ∈ C, deriv g v = 0 := fun v hv => by
    simp only [C, Finite.mem_toFinset] at hv
    exact hv.2
  -- the pairs of a minimum below a maximum
  set P := (D ×ˢ E).filter fun q => g q.1 < g q.2
  have hP : P.Nonempty := by
    obtain ⟨v, hv, hv0, hve⟩ := hrep x hx0
    obtain ⟨w, hw, hw0, hwe⟩ := hrep y hy0
    have hv2 : 0 < deriv (deriv g) v := (hM v hv0).lt_or_gt.resolve_left fun h => by
      have h' : IsLocalMin g v := Eventually.of_forall fun u => hve ▸ hxall u
      have he : g =ᶠ[𝓝 v] fun _ => g v := by
        filter_upwards [(hM.isLocalMax_iff hg.continuous).2 ⟨hv0, h⟩, h'] with u h₁ h₂
          using le_antisymm h₁ h₂
      rw [he.deriv.deriv_eq] at h
      simp at h
    have hw2 : deriv (deriv g) w < 0 :=
      ((hM.isLocalMax_iff hg.continuous).1 (Eventually.of_forall fun u => hwe ▸ hyall u)).2
    exact ⟨(v, w), by simp [P, D, E, hv, hw, hv2, hw2, hve, hwe, hxy]⟩
  obtain ⟨⟨s, t⟩, hst, hmin⟩ := P.exists_min_image (fun q => g q.2 - g q.1) hP
  simp only [P, D, E, Finset.mem_filter, Finset.mem_product] at hst
  obtain ⟨⟨⟨hs, hs2⟩, ht, ht2⟩, hlt⟩ := hst
  refine ⟨s, t, hmem s hs, hs2, hmem t ht, ht2, hlt, fun u hu hI => ?_⟩
  obtain ⟨v, hv, hv0, hve⟩ := hrep u hu
  rw [← hve] at hI
  rcases (hM v hv0).lt_or_gt with h | h
  · have := hmin (s, v) (by simp [P, D, E, hs, hs2, hv, h, hI.1])
    simp only at this
    linarith [hI.2]
  · have := hmin (v, t) (by simp [P, D, E, ht, ht2, hv, h, hI.2])
    simp only at this
    linarith [hI.1]

end Canon

end
