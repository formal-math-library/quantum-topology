/-
The values of the two curls on a strand of a tangle in a thickened surface.
-/
import Canon.Lemmas.FurtherTheory.CrossingCurl.StrandLoop
import Canon.Lemmas.RefinedNotions.CrossingCurl.CubeInCube
import Canon.Lemmas.RefinedNotions.CrossingCurl.Strips

/-!
# The curls on a strand

In a cube in which a tangle is a straight strand this strand may get a curl. In the skein of the
crossing and curl relations the tangle with the positive curl is `x v⁻¹` times the tangle, and with
the negative curl it is `x⁻¹ v` times the tangle. The crossing relation then gives the value of the
smoothed curl, which is the strand with a loop beside it.

## Main results

* `RefinedNotions.CrossingCurl.IsAxisCube.cls_curlStrip`: the values of the two curls.
* `RefinedNotions.CrossingCurl.IsAxisCube.smul_mk_layLoop`: `z` times the tangle with a loop beside its
  strand is `v⁻¹ - v` times the tangle.
-/

noncomputable section

namespace RefinedNotions.CrossingCurl

open FurtherTheory.CrossingCurl (agreeOff_curl agreeOff_smoothing agreeOff_turn isStripOn_curlStrip
  showsPicture_curl_neg showsPicture_curl_pos showsPicture_smoothing showsPicture_turn
  showsPicture_turnSucc)
open Homfly Set
open Skein.Curl Skein.StripSurgery

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F Qin Qout : Set ℂ} {L : FramedCurves}
  {J ψ : R3 → R3}

namespace IsAxisCube

variable (hA : IsAxisCube F Qin Qout L J ψ)

/-- The class of the tangle with its strand in the cube laid along a strip. -/
abbrev cls {m : ℕ} {S : ℝ × ℝ → R3} {ℓ : Fin m → ℝ × ℝ → R3} (h : IsStripOn 0 S ℓ) :
    CrossingCurlSkein F x v z Qin Qout :=
  CrossingCurlSkein.mk x v z ⟨_, hA.isSurfaceTangle_layStrip h⟩

/-- Isotopic strips have one class in the skein. -/
theorem cls_eq {m : ℕ} {S₀ S₁ : ℝ × ℝ → R3} {ℓ₀ ℓ₁ : Fin m → ℝ × ℝ → R3}
    (h : StripIsotopic S₀ ℓ₀ S₁ ℓ₁) (h₀ : IsStripOn 0 S₀ ℓ₀) (h₁ : IsStripOn 0 S₁ ℓ₁) :
    hA.cls x v z h₀ = hA.cls x v z h₁ :=
  congrArg (fun c => Submodule.Quotient.mk (Finsupp.single c (1 : R)))
    (hA.mk_layStrip_eq h (hA.isSurfaceTangle_layStrip h₀) (hA.isSurfaceTangle_layStrip h₁))

/-- One more turn of the parallel is the curl relation in a cube inside the cube. -/
theorem cls_turnAngleSucc (k : ℤ) :
    hA.cls x v z ((isStripOn_turnAngleSucc k Fin.elim0).mono zero_le_one) =
      ((x * v⁻¹ : Rˣ) : R) • hA.cls x v z ((isStripOn_turnAngle k Fin.elim0).mono zero_le_one) := by
  have h := (isStripOn_turnAngleSucc k (Fin.elim0 : Fin 0 → ℝ × ℝ → R3)).mono zero_le_one
  have h' := (isStripOn_turnAngle k (Fin.elim0 : Fin 0 → ℝ × ℝ → R3)).mono zero_le_one
  have hψ := hA.isChartIn.1
  have hχ := isOrientedBall_turnChart
  have hsub := turnChart_image_subset
  rw [← sub_eq_zero, Units.val_mul]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Or.inr ⟨ψ ∘ turnChart, ⟨_, hA.isSurfaceTangle_layStrip h⟩,
    ⟨_, hA.isSurfaceTangle_layStrip h'⟩, isChartIn_comp hA.isChartIn hχ hsub,
    showsPicture_comp hψ hχ hsub (hA.showsPicture_ofStrips h) (showsPicture_turnSucc k),
    showsPicture_comp hψ hχ hsub (hA.showsPicture_ofStrips h') (showsPicture_turn k),
    agreeOff_comp (hA.showsPicture_ofStrips h) (hA.showsPicture_ofStrips h')
      ((hA.agreeOff_layStrip h).symm.trans (hA.agreeOff_layStrip h')) (agreeOff_turn k), rfl⟩

/-- The strand without a turn is that of the tangle. -/
theorem cls_turnAngle_zero :
    hA.cls x v z ((isStripOn_turnAngle 0 Fin.elim0).mono zero_le_one) =
      CrossingCurlSkein.mk x v z ⟨L, hA.isSurfaceTangle⟩ := by
  have h : angleStrip (turnAngle 0) = fun q => !₂[q.1, q.2 / 4, 0] := by
    funext q
    simp [angleStrip, turnAngle]
  simp only [cls, h, layStrip_flat]

/-- **The two curls** on a strand of a tangle multiply its class by `x v⁻¹` and by `x⁻¹ v`. -/
theorem cls_curlStrip :
    hA.cls x v z (isStripOn_curlStrip 1 (Or.inl rfl)) =
        ((x * v⁻¹ : Rˣ) : R) • CrossingCurlSkein.mk x v z ⟨L, hA.isSurfaceTangle⟩ ∧
      hA.cls x v z (isStripOn_curlStrip (-1) (Or.inr rfl)) =
        (((x * v⁻¹)⁻¹ : Rˣ) : R) • CrossingCurlSkein.mk x v z ⟨L, hA.isSurfaceTangle⟩ := by
  rw [← hA.cls_turnAngle_zero]
  exact curl_values_of_turn (f := fun h => hA.cls x v z h)
    (fun h h₀ h₁ => hA.cls_eq x v z h h₀ h₁) (hA.cls_turnAngleSucc x v z)

/-- **The loop beside the strand**, which smooths the crossing of the curl: `z` times the tangle
with the loop is `v⁻¹ - v` times the tangle. -/
theorem smul_mk_layLoop :
    z • CrossingCurlSkein.mk x v z ⟨layLoop J ψ bump (squareLoop 1 0 0) L,
        hA.isSurfaceTangle_layLoop (isStripOn_bump_squareLoop_first.mono zero_le_one)⟩ =
      ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z ⟨L, hA.isSurfaceTangle⟩ := by
  have h := isStripOn_curlStrip 1 (Or.inl rfl)
  have h' := isStripOn_curlStrip (-1) (Or.inr rfl)
  have h'' := isStripOn_bump_squareLoop_first.mono zero_le_one
  have hψ := hA.isChartIn.1
  have hχ := isOrientedBall_crossChart
  have hsub := crossChart_image_subset
  have key : (↑x⁻¹ : R) • hA.cls x v z h - (x : R) • hA.cls x v z h' =
      z • CrossingCurlSkein.mk x v z ⟨_, hA.isSurfaceTangle_layLoop h''⟩ := by
    rw [← sub_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ?_)
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Or.inl ⟨ψ ∘ crossChart, ⟨_, hA.isSurfaceTangle_layStrip h⟩,
      ⟨_, hA.isSurfaceTangle_layStrip h'⟩, ⟨_, hA.isSurfaceTangle_layLoop h''⟩,
      isChartIn_comp hA.isChartIn hχ hsub,
      showsPicture_comp hψ hχ hsub (hA.showsPicture_ofStrips h) showsPicture_curl_pos,
      showsPicture_comp hψ hχ hsub (hA.showsPicture_ofStrips h') showsPicture_curl_neg,
      showsPicture_comp hψ hχ hsub (hA.showsPicture_ofStrips_loop h'') showsPicture_smoothing,
      agreeOff_comp (hA.showsPicture_ofStrips h) (hA.showsPicture_ofStrips h')
        ((hA.agreeOff_layStrip h).symm.trans (hA.agreeOff_layStrip h')) agreeOff_curl,
      agreeOff_comp (hA.showsPicture_ofStrips h) (hA.showsPicture_ofStrips_loop h'')
        ((hA.agreeOff_layStrip h).symm.trans (hA.agreeOff_layLoop h'')) agreeOff_smoothing, rfl⟩
  obtain ⟨h1, h2⟩ := hA.cls_curlStrip x v z
  rw [← key, h1, h2, smul_smul, smul_smul, ← sub_smul, ← Units.val_mul, ← Units.val_mul,
    inv_mul_cancel_left, mul_inv, inv_inv, mul_inv_cancel_left]

end IsAxisCube

end RefinedNotions.CrossingCurl
