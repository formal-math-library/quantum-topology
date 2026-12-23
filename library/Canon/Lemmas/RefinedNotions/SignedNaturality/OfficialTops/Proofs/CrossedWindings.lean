/-
Windings round the circles of two families that cross once apart from lenses.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.SubordinateValue
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTable
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns

/-!
# Windings of two families that cross once

Let one circle of a first family cross its partner once, and let the other circles be the cores of
bands in which their partners are waves.  These other circles have the windings of their partners.
A winding that belongs to both families is a combination of theirs.

## Main results

* `RefinedNotions.SignedNaturality.circleSum_single_mem_windingSpan`: the circles with a band.
* `RefinedNotions.SignedNaturality.exists_circleSum_eq_of_mem_inf`: the common windings.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy Bruschlinsky
open FloerTheory.AbsoluteGrading FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {B : PointedDiagram} {n : ℕ} {σ : Equiv.Perm (Fin B.d)} {l : Fin B.d}
  {em : Fin n → Fin B.d} {H : Fin n → ℝ × ℝ → B.Surface} (h : IsOnceCrossed B σ l em H)
include h

/-- The bands are lens bands of the two families. -/
theorem isLensFamily_of_isOnceCrossed :
    IsLensFamily (curveUnion (range ∘ B.lower)) (curveUnion (range ∘ B.upper)) H :=
  isLensFamily_of_pairing σ (W := range B.w) (ext fun i => h.exists_iff i) h.bands h.positive h.core
    h.wave

/-- **The circles with a band** have the windings of their partners. -/
theorem circleSum_single_mem_windingSpan (k : Fin n) :
    circleSum B.lower B.isCurveFamily_lower.continuous (Pi.single (em k) 1) ∈
      windingSpan (range (range ∘ B.upper)) := by
  have he : circleSum B.lower B.isCurveFamily_lower.continuous (Pi.single (em k) 1) =
      degree ⟨B.lower (em k), B.isCurveFamily_lower.continuous _⟩ := by
    rw [circleSum, Finset.sum_eq_single (em k)
      (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (by simp), Pi.single_eq_same,
      one_smul]
  rw [he]
  refine windingSpan_mono ?_ (FloerTheory.TriangleEdges.windingSpan_le_of_isotopy
    (h.bands.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (1 / 4, 0)) (by simp) (by norm_num))
    (degree_mem_windingSpan (γ := ⟨B.lower (em k), B.isCurveFamily_lower.continuous _⟩)
      (B.lower_isSmoothEmbedding _).isEmbedding ⟨k, ?_⟩))
  · rintro _ ⟨i, rfl⟩
    refine ⟨σ (em i), ?_⟩
    simp only [comp_apply]
    rw [h.wave, h.bands.range_bandCurve]
    simp only [wave_quarter_eq_lensHeight]
  · exact (h.bands.range_bandCurve_zero k).trans (h.core k).symm

/-- **The common windings** are combinations of those of the circles with bands. -/
theorem exists_circleSum_eq_of_mem_inf {L : H1 B.Surface →ₗ[ℤ] ℤ}
    (hL : L ∈ windingSpan (range (range ∘ B.lower)) ⊓ windingSpan (range (range ∘ B.upper))) :
    ∃ p, p l = 0 ∧ circleSum B.lower B.isCurveFamily_lower.continuous p = L := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  obtain ⟨p, rfl⟩ := exists_circleSum_eq (fun k => (B.lower_isSmoothEmbedding k).isEmbedding) hL.1
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (B.upper_isSmoothEmbedding k).isEmbedding) hL.2
  refine ⟨p, ?_, rfl⟩
  -- the intersections with the partner of the meridian
  obtain ⟨u, hu, hself⟩ := exists_isDualClass (B.upper_isSmoothEmbedding (σ l))
  have htr : ∀ k s t, B.upper (σ l) s = B.lower k t →
      crossingSign (B.upper (σ l)) (B.lower k) s t ≠ 0 := fun k s t e => by
    rw [Reflection.crossingSign_swap, neg_ne_zero]
    exact crossingSign_ne_zero_iff.2 (B.transverse k (σ l) t s e.symm)
  have hup : ∀ k, degree ⟨B.upper k, B.isCurveFamily_upper.continuous k⟩ u = 0 := fun k => by
    rcases eq_or_ne k (σ l) with rfl | hk
    · exact hself
    · have hd := B.upper_disjoint hk.symm
      exact (hu _ (B.upper_isSmoothEmbedding k) fun s t e =>
        (disjoint_left.1 hd ⟨s, rfl⟩ ⟨t, e.symm⟩).elim).trans
          (algebraicIntersection_eq_zero_of_disjoint hd)
  have hlow := fun k => hu _ (B.lower_isSmoothEmbedding k) (htr k)
  have key := LinearMap.congr_fun hq u
  simp only [circleSum, LinearMap.sum_apply, LinearMap.smul_apply] at key
  rw [Finset.sum_eq_zero fun k _ => by rw [hup, smul_zero], Finset.sum_eq_single l
    (fun k _ hk => by
      rw [hlow, algebraicIntersection_eq_zero_of_disjoint
        (h.disjoint k (σ l) (σ.injective.ne hk.symm)).symm, smul_zero]) (by simp), hlow] at key
  obtain ⟨x, hx⟩ := ncard_eq_one.1 h.once
  have h1 := algebraicIntersection_mul_self_of_meet_once (B.isCurveFamily_upper.injective (σ l))
    (B.isCurveFamily_lower.injective l) (inter_comm _ _ ▸ hx) (htr l)
  exact (smul_eq_zero.1 key.symm).resolve_right fun h0 => by simp [h0] at h1

end RefinedNotions.SignedNaturality
