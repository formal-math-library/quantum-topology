import Canon.Lemmas.Skein.FlatUnknot
import Canon.Lemmas.Skein.Kink.Mirror
import Canon.Lemmas.Skein.StackLinking

/-!
# The kink beside a flat unknot

A framed link of space with two different components: the kink and, far above it, the flat unknot.
Taking one component once and the other not at all gives the kink or an unknot, which have
different classes in the skein module.

## Main definition

* `Skein.kinkBesideUnknot h`: the bands of the kink and of the flat unknot at the height `h`.
-/

open scoped Manifold ContDiff

namespace Skein

open Kink

/-- The band of the kink and that of the flat unknot, moved up by `h`. -/
noncomputable def kinkBesideUnknot (h : ℝ) : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![kinkBands 0, fun p => flatUnknotBand 0 p + EuclideanSpace.single 2 h]

/-- When the unknot is high enough the two bands are disjoint. -/
theorem exists_isBandFamily_kinkBesideUnknot :
    ∃ h, IsBandFamily (𝓡 3) (kinkBesideUnknot h) := by
  have hc : IsCompact (bandSet kinkBands) := coe_kink_eq_bandSet ▸ kink.isCompact_coe
  obtain ⟨m, hm⟩ := hc.bddAbove_image (f := fun x : EuclideanSpace ℝ (Fin 3) => x 2)
    (by fun_prop)
  refine ⟨m + 2, ?_⟩
  have h := isBandFamily_kinkBands.append_add_vertical_of_le isBandFamily_flatUnknotBand
    (M := m + 1) (h := m + 2) (fun x hx y hy => ?_) (by linarith)
  · refine (congrArg (IsBandFamily (𝓡 3)) (funext fun i => ?_)).mp h
    fin_cases i <;> rfl
  · rw [bandSet_flatUnknotBand] at hy
    linarith [hm ⟨x, hx, rfl⟩, (abs_le.1 hy.2).1]

variable {h : ℝ} (hb : IsBandFamily (𝓡 3) (kinkBesideUnknot h)) (R : Type*) [CommRing R] (A : Rˣ)
include hb

/-- The kink once and the unknot not at all give the kink. -/
theorem mk_cable_kinkBesideUnknot_left :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (cable (𝓡 3) (kinkBesideUnknot h) ![1, 0]) =
      ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  rw [← mk_kink]
  refine congrArg _ (FramedLink.ext ?_)
  rw [coe_cable hb, coe_kink_eq_bandSet]
  ext x
  simp [Fin.exists_fin_two, parallelStrip_zero, parallelStrip_one, kinkBesideUnknot, bandSet]

/-- The unknot once and the kink not at all give an unknot. -/
theorem mk_cable_kinkBesideUnknot_right :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (cable (𝓡 3) (kinkBesideUnknot h) ![0, 1]) =
      (-((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
        SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  let j : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
    x + EuclideanSpace.single 2 h
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j := contMDiff_id.add contMDiff_const
  have ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) j := by
    intro x
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [fderiv_add_const, fderiv_fun_id]
    simp [ContinuousLinearMap.det]
  have e := congrArg (SkeinModule.map (Manifold.Orientation.euclidean 3)
    (Manifold.Orientation.euclidean 3) R A j) (mk_cable_flatUnknotBand R A fun _ => 1)
  rw [SkeinModule.map_mk_cable hj (add_left_injective _) ho isBandFamily_flatUnknotBand, map_smul,
    SkeinModule.map_mk hj (add_left_injective _) ho, FramedLink.map_empty, pow_one] at e
  refine (congrArg _ (FramedLink.ext ?_)).trans e
  rw [coe_cable hb, coe_cable (isBandFamily_flatUnknotBand.add_const _)]
  ext x
  simp [Fin.exists_fin_two, parallelStrip_zero, kinkBesideUnknot]

end Skein
