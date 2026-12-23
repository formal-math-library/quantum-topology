/-
Logarithms on spaces that shrink into a part with one.
-/
import Canon.Lemmas.Topology.ContinuousLog
import Canon.Lemmas.Topology.LogPieces

/-!
# Logarithms by shrinking

When a set moves continuously within itself into a part on which a function without zeros has a
logarithm, it has one on the whole set, which is the given one at the points that move inside
the part only.

## Main results

* `Complex.exists_continuousOn_log_of_shrink`: the logarithm.
-/

open Set Topology

noncomputable section

namespace Complex

variable {A : Type*} [TopologicalSpace A]

/-- A logarithm on the part into which a set shrinks extends to the whole set. -/
theorem exists_continuousOn_log_of_shrink {Ω U : Set A} {H : ℝ × A → A}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ Ω)) (h1 : ∀ a ∈ Ω, H (1, a) = a)
    (hm : MapsTo H (Icc 0 1 ×ˢ Ω) Ω) (h0 : ∀ a ∈ Ω, H (0, a) ∈ U) {F l : A → ℂ}
    (hF : ContinuousOn F Ω) (hne : ∀ a ∈ Ω, F a ≠ 0) (hl : ContinuousOn l U)
    (he : ∀ u ∈ U, exp (l u) = F u) :
    ∃ L : A → ℂ, ContinuousOn L Ω ∧ (∀ a ∈ Ω, exp (L a) = F a) ∧
      ∀ a ∈ Ω, (∀ s ∈ Icc (0 : ℝ) 1, H (s, a) ∈ U) → L a = l a := by
  classical
  let G : unitInterval × Ω → ℂ := fun q => F (H (q.1, q.2))
  have hGc : Continuous G := hF.comp_continuous
    (hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, q.2.2⟩) fun q => hm ⟨q.1.2, q.2.2⟩
  have huc : Continuous fun a : Ω => l (H (0, a)) := hl.comp_continuous
    (hH.comp_continuous (by fun_prop) fun a => ⟨left_mem_Icc.2 zero_le_one, a.2⟩) fun a => h0 a a.2
  obtain ⟨V, hV, hexp, hV0⟩ := exists_continuous_log_homotopy hGc
    (fun q => hne _ (hm ⟨q.1.2, q.2.2⟩)) huc fun a => by
      simp [G, he _ (h0 a a.2)]
  refine ⟨fun a => if h : a ∈ Ω then V (1, ⟨a, h⟩) else 0, ?_, fun a ha => ?_, fun a ha hin => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (hV.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id)).congr fun a => by
      simp [Set.domRestrict, a.2]
  · simp only [dif_pos ha, hexp, G]
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, h1 a ha]
  · simp only [dif_pos ha]
    have hc : Continuous fun s : unitInterval => H (s, a) :=
      hH.comp_continuous (by fun_prop) fun s => ⟨s.2, ha⟩
    have := log_sub_log_eq_of_isPreconnected (A := (univ : Set unitInterval))
      isPreconnected_univ (ℓ₁ := fun s => V (s, ⟨a, ha⟩)) (ℓ₂ := fun s => l (H (s, a)))
      (hV.comp (continuous_id.prodMk continuous_const)).continuousOn
      (hl.comp_continuous hc fun s => hin s s.2).continuousOn
      (fun s _ => by rw [hexp, he _ (hin s s.2)]) (mem_univ 0) (mem_univ 1)
    rw [hV0, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      show ((1 : unitInterval) : ℝ) = 1 from rfl, h1 a ha] at this
    linear_combination this

end Complex
