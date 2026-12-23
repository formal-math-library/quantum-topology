/-
Maps of discs given on an arc of the rim.
-/
import Canon.Lemmas.NormalSurfaces.BallCells.DiscJoins
import Canon.Lemmas.NormalSurfaces.BallCells.Extension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Maps of discs given on an arc of the rim

A bijection of an arc in the rim of one disc with an arc in the rim of another extends to the
discs, rim to rim: first over the complementary arcs, then over the discs.

## Main results

* `NormalSurfaces.exists_extend_disc_of_arc`: the extension.

This file contains lemmas and auxiliary definitions only.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X]

/-- The range of an embedded closed interval is an arc bounded by the images of the ends. -/
theorem isBallPair_range_arc {f : closedBall (0 : ℝ) 1 → X} (hf : IsEmbedding f) :
    IsBallPair ℝ (range f) (f '' {t | ‖(t : ℝ)‖ = 1}) := by
  refine ⟨hf.toHomeomorph.symm, ?_⟩
  rintro ⟨_, t, rfl⟩
  rw [hf.toHomeomorph_symm_apply, hf.injective.mem_set_image]
  rfl

/-- A disc read in the complex plane. -/
private theorem isBallPair_complex {A T : Set X}
    (h : IsBallPair (EuclideanSpace ℝ (Fin 2)) A T) : IsBallPair ℂ A T := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨l⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ) :=
    ⟨Complex.orthonormalBasisOneI.repr.symm⟩
  refine ⟨a.trans (l.toHomeomorph.subtype fun v => ?_), fun x => (ha x).trans ?_⟩
  · simp
  · simp

variable [T2Space X] {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- **A bijection of arcs in two rims extends over the discs.** -/
theorem exists_extend_disc_of_arc {D C : Set X} {D' C' : Set Y}
    (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
    (hD' : IsBallPair (EuclideanSpace ℝ (Fin 2)) D' C') {f : closedBall (0 : ℝ) 1 → X}
    (hf : IsEmbedding f) (hfD : range f ⊆ D ∩ C) {φ : X → Y} (hφ : ContinuousOn φ (range f))
    (hinj : InjOn φ (range f)) (hmap : φ '' range f ⊆ D' ∩ C') :
    ∃ Φ : X → Y, ContinuousOn Φ D ∧ BijOn Φ D D' ∧ EqOn Φ φ (range f) ∧
      Φ '' (D ∩ C) = D' ∩ C' := by
  have hc : Continuous fun t => φ (f t) :=
    continuousOn_univ.1 (hφ.comp hf.continuous.continuousOn fun t _ => mem_range_self t) |>.congr
      fun _ => rfl
  have : CompactSpace (closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hf' : IsEmbedding fun t => φ (f t) :=
    (hc.isClosedEmbedding fun s t h =>
      hf.injective (hinj (mem_range_self s) (mem_range_self t) h)).isEmbedding
  have hr : range (fun t => φ (f t)) = φ '' range f := range_comp' φ f
  obtain ⟨k, hk, hke, hfk, hun⟩ := exists_complementary_arc (isBallPair_complex hD) hf hfD
  obtain ⟨k', hk', hke', hfk', hun'⟩ := exists_complementary_arc (isBallPair_complex hD')
      hf' (hr ▸ hmap)
  have hends : k '' {t | ‖(t : ℝ)‖ = 1} = f '' {t | ‖(t : ℝ)‖ = 1} := image_congr hke
  have hends' : k' '' {t | ‖(t : ℝ)‖ = 1} = φ '' (f '' {t | ‖(t : ℝ)‖ = 1}) := by
    rw [image_image]
    exact image_congr hke'
  have hcap : range k ∩ range f = range k ∩ k '' {t | ‖(t : ℝ)‖ = 1} := by
    refine subset_antisymm (fun z hz => ⟨hz.1, ?_⟩) fun z ⟨hz, t, ht, e⟩ =>
      ⟨hz, t, (hke t ht).symm.trans e⟩
    rw [hends]
    exact hfk ⟨hz.2, hz.1⟩
  have hcap' : range k' ∩ range (fun t => φ (f t)) =
      range k' ∩ k' '' {t | ‖(t : ℝ)‖ = 1} := by
    refine subset_antisymm (fun z hz => ⟨hz.1, ?_⟩) fun z ⟨hz, t, ht, e⟩ =>
      ⟨hz, t, (hke' t ht).symm.trans e⟩
    rw [hends', image_image]
    exact hfk' ⟨hz.2, hz.1⟩
  obtain ⟨F, hFc, hFb, hF0, -⟩ := exists_extend_cells (ι := Unit) (E := ℝ)
    (isCompact_range hf.continuous).isClosed (fun _ => isBallPair_range_arc hk)
    (fun _ => isBallPair_range_arc hk') (fun _ => hcap)
    (A' := φ '' range f) (fun _ => by rw [← hr]; exact hcap')
    (fun i j h => absurd rfl h) (fun i j h => absurd rfl h) hφ hinj.bijOn_image (fun _ => by
      rw [inter_eq_right.2 (image_subset_range k _), inter_eq_right.2 (image_subset_range k' _),
        hends, hends'])
  rw [iUnion_const, iUnion_const, ← hr, hun] at hFb
  rw [iUnion_const, hun] at hFc
  rw [hun'] at hFb
  obtain ⟨Φ, hΦc, hΦb, hΦ0⟩ := exists_extend_ball hD hD' hFc hFb
  exact ⟨Φ, hΦc, hΦb, fun x hx => (hΦ0 (hfD hx)).trans (hF0 hx), hΦ0.image_eq.trans hFb.image_eq⟩

end NormalSurfaces
