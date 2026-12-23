/-
The base point of an annulus moved along it.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.InsertCouponPieces

/-!
# The base point of an annulus

The parameter of one annulus of a ribbon diagram is shifted; the figure does not change.

## Main results

* `RibbonGraphB.Diagram.shiftAnnulus`, `RibbonGraphB.Diagram.figure_shiftAnnulus`.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped ContDiff

noncomputable section

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The diagram with the parameter of the annulus `r` shifted by `σ`. -/
def shiftAnnulus (D : Diagram A B) (r : Fin D.graph.ribbons) (hr : D.graph.annular r = true)
    (σ : ℝ) : Diagram A B := by
  classical
  exact
  { graph := D.graph
    colouring := D.colouring
    strand := fun r' s => D.strand r' (if r' = r then s + σ else s)
    framing := fun r' s => D.framing r' (if r' = r then s + σ else s)
    plaque := D.plaque
    boundary_covered := fun top a ha => by
      obtain ⟨b, hb, hb'⟩ := D.boundary_covered top a ha
      have h : b.1 ≠ r := fun h => by simpa [h, hr] using hb.1
      exact ⟨b, hb, by simp only [if_neg h, hb']⟩
    plaque_upward := D.plaque_upward
    strand_contDiff := fun r' => by
      by_cases h : r' = r
      · simp only [if_pos h]
        exact (D.strand_contDiff r').comp (contDiff_id.add contDiff_const)
      · simp only [if_neg h]
        exact D.strand_contDiff r'
    framing_contDiff := fun r' => by
      by_cases h : r' = r
      · simp only [if_pos h]
        exact (D.framing_contDiff r').comp (contDiff_id.add contDiff_const)
      · simp only [if_neg h]
        exact D.framing_contDiff r'
    plaque_contDiff := D.plaque_contDiff
    framing_independent := fun r' s hs => by
      by_cases h : r' = r
      · simp only [if_pos h, deriv_comp_add_const]
        exact D.framing_independent' fun h' => by simp [h, hr] at h'
      · simp only [if_neg h]
        exact D.framing_independent r' s hs
    plaque_immersion := D.plaque_immersion
    annular_periodic := fun r' hr' => by
      by_cases h : r' = r
      · simp only [if_pos h]
        refine ⟨fun s => ?_, fun s => ?_⟩
        · simp only [add_right_comm s 1 σ, (D.annular_periodic r' hr').1 (s + σ)]
        · simp only [add_right_comm s 1 σ, (D.annular_periodic r' hr').2 (s + σ)]
      · simp only [if_neg h]
        exact D.annular_periodic r' hr'
    strand_injective := fun r₁ r₂ s s' hs hs' he => by
      have hin : ∀ r' u, u ∈ Icc (0 : ℝ) 1 → D.graph.annular r' = false →
          (if r' = r then u + σ else u) ∈ Icc (0 : ℝ) 1 := fun r' u hu h' => by
        rwa [if_neg fun h => by simp [h, hr] at h']
      obtain ⟨rfl, hna, han⟩ := D.eq_of_strand_eq_strand (hin r₁ s hs) (hin r₂ s' hs') he
      refine ⟨rfl, ?_⟩
      cases ha : D.graph.annular r₁
      · refine Or.inl ?_
        have := hna ha
        rwa [if_neg fun h => by simp [h, hr] at ha, if_neg fun h => by simp [h, hr] at ha] at this
      · obtain ⟨n, hn⟩ := han ha
        have hn' : s' = s + n := by
          by_cases h : r₁ = r
          · rw [if_pos h, if_pos h] at hn
            linarith
          · rwa [if_neg h, if_neg h] at hn
        have h1 : (-1 : ℤ) ≤ n := by
          have : (-1 : ℝ) ≤ n := by linarith [hs.2, hs'.1]
          exact_mod_cast this
        have h2 : n ≤ 1 := by
          have : (n : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
          exact_mod_cast this
        obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
        · exact Or.inr ⟨rfl, by rw [hn']; simp⟩
        · exact Or.inl (by rw [hn']; simp)
        · exact Or.inr ⟨rfl, by rw [hn']; simp⟩
    plaque_injective := D.plaque_injective
    strand_plaque := fun r' c s q hs hq he => by
      by_cases h : r' = r
      · exact absurd he (D.strand_ne_plaque_of_annular (h ▸ hr) _ c hq)
      · rw [if_neg h] at he
        exact D.strand_plaque r' c s q hs hq he
    legs_attached := fun c top => by
      obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
      refine ⟨xs, h1, h2, List.forall₂_iff_get.2 ⟨h3.length_eq, fun i hi hi' => ?_⟩⟩
      have h : ((D.graph.legs c top).get ⟨i, hi⟩).1 ≠ r := fun h =>
        D.graph.annular_not_leg _ _ c top (h ▸ hr) (List.get_mem _ _)
      simpa only [if_neg h] using h3.get hi hi'
    strand_mem_openCube := fun r' s hs h' => by
      by_cases h : r' = r
      · exact D.strand_mem_openCube_of_annular (h ▸ hr) _
      · rw [if_neg h]
        exact D.strand_mem_openCube r' s hs h'
    plaque_mem_openCube := D.plaque_mem_openCube
    free_end := fun b hb => by
      have h : b.1 ≠ r := fun h => by simpa [h, hr] using hb.1
      simpa only [if_neg h] using D.free_end b hb }

/-- The shift does not change the figure. -/
theorem figure_shiftAnnulus (D : Diagram A B) (r : Fin D.graph.ribbons)
    (hr : D.graph.annular r = true) (σ : ℝ) : (D.shiftAnnulus r hr σ).figure = D.figure := by
  classical
  have hst : ∀ r' : Fin D.graph.ribbons, (D.shiftAnnulus r hr σ).strand r' =
      fun s => D.strand r' (if r' = r then s + σ else s) := fun _ => rfl
  have hfr : ∀ r' : Fin D.graph.ribbons, (D.shiftAnnulus r hr σ).framing r' =
      fun s => D.framing r' (if r' = r then s + σ else s) := fun _ => rfl
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨(r' : Fin D.graph.ribbons), s, hs, a, ha, b, hb, c, rfl⟩
    by_cases h : r' = r
    · obtain ⟨n, hn⟩ := exists_fract_eq (s + σ)
      refine ⟨r', s + σ + n, ⟨hn.1, hn.2.le⟩, a, ha, b, hb, c, ?_⟩
      erw [hst, hfr]
      simp only [if_pos h, deriv_comp_add_const]
      rw [D.strand_add_intCast (h ▸ hr), D.deriv_strand_add_intCast (h ▸ hr),
        D.framing_add_intCast (h ▸ hr)]
      rfl
    · exact ⟨r', s, hs, a, ha, b, hb, c, by erw [hst, hfr]; simp only [if_neg h]; rfl⟩
  · rintro ⟨r', s, hs, a, ha, b, hb, c, rfl⟩
    by_cases h : r' = r
    · obtain ⟨n, hn⟩ := exists_fract_eq (s - σ)
      refine ⟨r', s - σ + n, ⟨hn.1, hn.2.le⟩, a, ha, b, hb, c, ?_⟩
      erw [hst, hfr]
      simp only [if_pos h, deriv_comp_add_const]
      rw [show s - σ + n + σ = s + n by ring, D.strand_add_intCast (h ▸ hr),
        D.deriv_strand_add_intCast (h ▸ hr), D.framing_add_intCast (h ▸ hr)]
      rfl
    · exact ⟨r', s, hs, a, ha, b, hb, c, by erw [hst, hfr]; simp only [if_neg h]; rfl⟩

end RibbonGraphB.Diagram

end
