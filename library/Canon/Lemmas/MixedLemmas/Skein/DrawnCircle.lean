/-
The link drawn by a small circle.
-/
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.MixedLemmas.Skein.FlatDrawing
import Canon.Skein.MarkedLinkMonoid

/-!
# The link drawn by a small circle

On a surface without marked points the circle in an oriented coordinate disc draws a trivial framed
knot.

## Main results

* `MixedLemmas.Skein.exists_isFlatlyDrawnBy_circle`: the circle in a disc draws a trivial framed
  knot.
-/

open scoped Manifold ContDiff
open Set _root_.Skein

namespace MixedLemmas.Skein

/-- The centre line of the standard flat annulus is the circle of radius `3 / 2`. -/
theorem exists_tiltedBand_eq_iff {q : EuclideanSpace ℝ (Fin 2)} :
    (∃ t, tiltedBand 0 (t, 0) = !₂[q 0, q 1, 0]) ↔ q 0 ^ 2 + q 1 ^ 2 = 9 / 4 := by
  have h : ∀ s t, tiltedBand 0 (s, t) 0 ^ 2 + tiltedBand 0 (s, t) 1 ^ 2 = (3 / 2 + t / 2) ^ 2 :=
    fun s t => by
      simp only [tiltedBand, Real.cos_zero, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (3 / 2 + t / 2) ^ 2 * Real.cos_sq_add_sin_sq (2 * Real.pi * s)
  constructor
  · rintro ⟨t, ht⟩
    have h1 := h t 0
    rw [ht] at h1
    refine Eq.trans ?_ (h1.trans (by norm_num))
    rfl
  · intro hq
    have h1 : (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardAnnulus := by
      refine ⟨rfl, ?_, ?_⟩ <;> show _ ≤ _ <;> simp <;> nlinarith
    rw [← bandSet_tiltedBand_zero] at h1
    obtain ⟨i, s, t, ht, (e : tiltedBand 0 (s, t) = _)⟩ := h1
    have h2 := h s t
    rw [e] at h2
    have h3 : (3 / 2 + t / 2) ^ 2 = 9 / 4 := h2.symm.trans hq
    have h4 : t = 0 := by nlinarith [abs_le.1 ht]
    exact ⟨s, h4 ▸ e⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {ψ : EuclideanSpace ℝ (Fin 2) → F}

/-- **The circle in a disc draws a trivial framed knot**, on a surface without marked points. -/
theorem exists_isFlatlyDrawnBy_circle (hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ ψ)
    (ho : (Manifold.Orientation.euclidean 2).Preserves o ψ)
    (hinj : InjOn ψ {q | ∀ k, |q k| ≤ 3}) :
    ∃ L : MarkedLink (𝓡∂ 2) (∅ : Set F), IsFlatlyDrawnBy o L
      (ψ '' {q | q 0 ^ 2 + q 1 ^ 2 = 9 / 4}) ∧
      MarkedLink.IsTrivialUnion o (MarkedLink.empty (𝓡∂ 2) ∅) L := by
  have hball := isOrientedBall_surfaceChart hψ ho hinj
  set g : EuclideanSpace ℝ (Fin 3) → F × ℝ := fun p => (ψ !₂[p 0, p 1], p 2)
  let c : Fin 1 → ℝ × ℝ → F × ℝ := fun _ => g ∘ tiltedBand 0
  have hb : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c := SkeinModule.isBandFamily_comp_tiltedBand hball 0
  have hset : g '' standardAnnulus = bandSystemSet c Fin.elim0 := by
    rw [HalfPlaneBand.bandSystemSet_elim0_right, ← bandSet_tiltedBand_zero]
    exact (bandSet_comp g fun _ : Fin 1 => tiltedBand 0).symm
  refine ⟨⟨_, hball.isMarkedLink_image_standardAnnulus⟩,
    ⟨fun _ x => x, fun _ => 0, 1, 0, c, Fin.elim0, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
      fun b => b.2.elim, fun b => b.2.elim, fun b => b.2.elim, fun _ _ _ => rfl, fun b => b.2.elim⟩,
      contMDiff_const, hb.isMarkedLinkParam, hset, fun j => j.elim0, ?_, ?_⟩,
    g, hball, disjoint_empty _, (empty_union _).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨t, ht⟩ := exists_tiltedBand_eq_iff.2 hq
      refine ⟨_, Or.inl ⟨0, t, rfl⟩, congrArg ψ ?_⟩
      rw [ht]
      ext k
      fin_cases k <;> rfl
    · rintro ⟨_, ⟨i, t, rfl⟩ | ⟨j, -⟩, rfl⟩
      · refine ⟨!₂[tiltedBand 0 (t, 0) 0, tiltedBand 0 (t, 0) 1],
          exists_tiltedBand_eq_iff.1 ⟨t, ?_⟩, rfl⟩
        ext k
        fin_cases k <;> simp [tiltedBand]
      · exact j.elim0

end MixedLemmas.Skein
