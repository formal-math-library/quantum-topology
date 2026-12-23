import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Thickening
import Canon.Other.Proofs.Lemmas.Manifold.Link.DiscTheorem
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# A component framed `±1` that bounds a disc is a blow-up

By the disc theorem an embedded disc that misses the other components is carried to the flat unit
disc by an ambient isotopy which pushes the other components out of the ball of radius two. So a
component with framing number `±1` which bounds such a disc is removed by a blow-down.

## Main results

* `Canon.exists_ambientIsotopy_flatDisc`
* `Canon.SpatialFramedLink.isBlowUp_of_disc`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A motion of space is an ambient isotopy. -/
def LinkMotion.toAmbientIsotopy (T : LinkMotion (𝓡 3) E3) : AmbientIsotopy where
  toFun := T.toFun
  invFun := T.invFun
  smooth := by
    have h := T.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  smooth_inv := by
    have h := T.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  left_inv := T.left_inv
  right_inv := T.right_inv
  map_zero := T.zero

/-- A disc that misses a closed set is carried to the flat unit disc, edge to edge, by an ambient
isotopy that pushes the closed set out of the ball of radius two. -/
theorem exists_ambientIsotopy_flatDisc {C : Set E3} (hC : IsClosed C) {d : ℂ → E3}
    (hd : ContDiff ℝ ∞ d) (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z))
    (hinj : InjOn d (closedBall 0 1)) (hdC : ∀ z, ‖z‖ ≤ 1 → d z ∉ C) :
    ∃ Θ : AmbientIsotopy, Θ.toFun 1 '' (d '' sphere 0 1) = horizontalUnitCircle ∧
      ∀ y ∈ C, 2 < ‖Θ.toFun 1 y‖ := by
  let L : E2 ≃L[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  have hLn : ∀ w, ‖L w‖ = ‖w‖ := Complex.orthonormalBasisOneI.repr.symm.norm_map
  set f₀ : E2 → E3 := d ∘ L
  have hf₀ : ContDiff ℝ ∞ f₀ := hd.comp L.contDiff
  let U : TopologicalSpace.Opens E3 := ⟨Cᶜ, hC.isOpen_compl⟩
  -- the map extends injectively and immersively to a slightly larger disc
  obtain ⟨O, hO, hCO, hinjO, hbij, hOU⟩ := DiscThickening.exists_isOpen_injOn_thicken hf₀
    (isCompact_closedBall (0 : E2) 1)
    (fun a ha b hb h => L.injective (hinj (by simpa [hLn] using ha) (by simpa [hLn] using hb) h))
    (fun w hw => by
      rw [fderiv_comp w (hd.differentiable (by simp) _) L.differentiableAt, L.fderiv]
      exact (himm _ (by simpa [hLn] using hw)).comp L.injective)
    U.isOpen fun w hw => hdC _ (by simpa [hLn] using hw)
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : E2) 1).exists_cthickening_subset_open
    (t := {w | (w, (0 : ℝ)) ∈ O}) (hO.preimage (Continuous.prodMk_left 0)) fun w hw =>
      hCO ⟨hw, rfl⟩
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  set ρ := δ + 1
  have hρ : 1 < ρ := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have hmem : ∀ w ∈ closedBall (0 : E2) 1, (ρ • w, (0 : ℝ)) ∈ O := fun w hw => hδO (by
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    exact mul_le_of_le_one_right hρ0.le hw)
  have hth : ∀ w, DiscThickening.thicken f₀ (w, 0) = f₀ w := fun w => by
    simp [DiscThickening.thicken]
  set f : E2 → E3 := fun w => f₀ (ρ • w)
  obtain ⟨φ₀, hφ₀, hφflat⟩ := DiscThickening.exists_isPositiveEmbedding (f := f) (U := U)
    (hf₀.comp (contDiff_id.const_smul ρ))
    (fun a ha b hb h => smul_right_injective E2 hρ0.ne' (congrArg Prod.fst
      (hinjO (hmem a ha) (hmem b hb) ((hth _).trans (h.trans (hth _).symm)))))
    (fun w hw => by
      rw [show f = f₀ ∘ fun v => ρ • v from rfl,
        fderiv_comp (f := fun v : E2 => ρ • v) w (hf₀.differentiable (by simp) _)
          (differentiableAt_id.const_smul ρ)]
      intro a b h
      have e : fderiv ℝ (fun v : E2 => ρ • v) w = ρ • ContinuousLinearMap.id ℝ E2 :=
        ((hasFDerivAt_id w).const_smul ρ).fderiv
      rw [e] at h
      refine smul_right_injective E2 hρ0.ne' (congrArg Prod.fst ((hbij _ (hmem w hw)).1
        (show fderiv ℝ (DiscThickening.thicken f₀) (ρ • w, 0) (ρ • a, 0) =
          fderiv ℝ (DiscThickening.thicken f₀) (ρ • w, 0) (ρ • b, 0) by
          simpa [DiscThickening.fderiv_thicken hf₀] using h))))
    fun w hw => by rw [show f w = f₀ (ρ • w) from rfl, ← hth]; exact hOU (hmem w hw)
  set φ : E3 → E3 := fun x => (φ₀ x : E3)
  have hφ : Skein.IsPositiveEmbedding (standardOrientation 3) φ :=
    hφ₀.comp contMDiff_subtype_val Subtype.val_injective
      ((standardOrientation 3).isOrientationPreserving_restrict U)
  -- the edge of the disc in these coordinates
  set s := (√(ρ ^ 2 - 1))⁻¹
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 (by nlinarith))
  have hρs : √(1 + s ^ 2) = ρ * s := by
    have h1 : s ^ 2 * (ρ ^ 2 - 1) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by nlinarith), inv_mul_cancel₀ (by nlinarith)]
    rw [show 1 + s ^ 2 = (ρ * s) ^ 2 by nlinarith, Real.sqrt_sq (by positivity)]
  have hnorm : ∀ p ∈ horizontalUnitCircle, ‖p‖ = 1 ∧ ‖(!₂[p 0, p 1] : E2)‖ = 1 := fun p hp => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [hp.2, hp.1, sq_abs]
  have hedge : ∀ p ∈ horizontalUnitCircle, φ (s • p) = d (L !₂[p 0, p 1]) := fun p hp => by
    show (φ₀ (s • p) : E3) = _
    rw [hφflat _ (by simp [hp.2])]
    show d (L (ρ • OpenPartialHomeomorph.univUnitBall _)) = _
    congr 2
    have hv : (!₂[(s • p) 0, (s • p) 1] : E2) = s • !₂[p 0, p 1] := by
      ext i; fin_cases i <;> simp
    rw [hv, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, Real.norm_of_nonneg hs.le,
      (hnorm p hp).2, mul_one, hρs, smul_smul, smul_smul]
    rw [show ρ * (ρ * s)⁻¹ * s = 1 by field_simp, one_smul]
  have hrim : d '' sphere 0 1 = (fun p => φ (s • p)) '' horizontalUnitCircle := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w, rfl⟩ := L.surjective z
      have hw : ‖w‖ = 1 := by simpa [hLn] using hz
      have hp : !₂[w 0, w 1, (0 : ℝ)] ∈ horizontalUnitCircle := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hw
        exact ⟨by simpa [sq_abs] using hw, by simp⟩
      refine ⟨_, hp, (hedge _ hp).trans ?_⟩
      congr 2
      ext i; fin_cases i <;> simp
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, by simpa [hLn] using (hnorm p hp).2, (hedge p hp).symm⟩
  -- shrink, move to the origin, and expand
  obtain ⟨T, r, hr, -, hT⟩ := exists_motion_germ hφ Skein.Closure.isPositiveEmbedding_identity
    isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ _) (mem_univ _)
  set l := r / 4
  have hl : 0 < l := by positivity
  set c := l / s
  have hc : 0 < c := by positivity
  obtain ⟨G, hG, hGs⟩ := LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := c • ContinuousLinearMap.id ℝ E3) (by
      rw [show (c • ContinuousLinearMap.id ℝ E3).toLinearMap = c • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity) s
  obtain ⟨T₁, hT₁, K, hK, -, hfix⟩ := exists_motion_of_isSupportedDiffeotopic hφ.2.1 hφ.1
    hφ.bijective_mfderiv hG
  let D : AmbientIsotopy := .ofFlow (fun u x => Real.exp (u * Real.log l⁻¹) • x)
    (((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const))).smul contDiff_snd)
    (fun x => by simp) fun u v x => by rw [smul_smul, ← Real.exp_add, add_mul]
  let Θ : AmbientIsotopy := (T₁.toAmbientIsotopy.trans T.toAmbientIsotopy).trans D
  have hΘ : ∀ y, Θ.toFun 1 y = l⁻¹ • T.toFun 1 (T₁.toFun 1 y) := fun y => by
    show Real.exp (1 * Real.log l⁻¹) • T.toFun 1 (T₁.toFun 1 y) = _
    rw [one_mul, Real.exp_log (inv_pos.2 hl)]
  refine ⟨Θ, ?_, fun y hy => ?_⟩
  · rw [hrim, image_image]
    refine (image_congr fun p hp => ?_).trans (image_id _)
    have hsp : s • p ∈ closedBall (0 : E3) s := by
      simp [norm_smul, (hnorm p hp).1, abs_of_pos hs]
    rw [hΘ, hT₁, hGs _ hsp]
    show l⁻¹ • T.toFun 1 (φ (c • s • p)) = p
    rw [smul_smul, show c * s = l by simp only [c]; field_simp,
      hT _ (by simp [norm_smul, (hnorm p hp).1, l, abs_of_pos hr]; linarith), id_eq, smul_smul,
      inv_mul_cancel₀ hl.ne', one_smul]
  · have hout : ∀ z, φ z ≠ y := fun z hz => (φ₀ z).2
      (show (φ₀ z : E3) ∈ C by rw [show (φ₀ z : E3) = y from hz]; exact hy)
    have hy₁ : T₁.toFun 1 y = y := hfix 1 y fun hm => by
      obtain ⟨z, hz⟩ := hK hm
      exact hout z hz
    have hfar : r ≤ ‖T.toFun 1 y‖ := le_of_not_gt fun hlt =>
      hout (T.toFun 1 y) ((LeftInverse.injective (T.left_inv 1))
        (hT _ (mem_ball_zero_iff.2 hlt)))
    rw [hΘ, hy₁, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), ← div_eq_inv_mul,
      lt_div_iff₀ hl]
    simp only [l]
    linarith

namespace SpatialFramedLink

/-- A component with framing number `±1` which bounds an embedded disc missing the others comes
from a blow-up of the rest of the link. -/
theorem isBlowUp_of_disc {A B : SpatialFramedLink}
    (e : Option (Fin A.numComponents) ≃ Fin B.numComponents)
    (hA : ∀ k, B.curve (e (some k)) = A.curve k ∧ B.framing (e (some k)) = A.framing k)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hd : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : range (B.curve (e none)) = d '' sphere 0 1)
    (hmiss : ∀ z, ‖z‖ ≤ 1 → ∀ k t, A.curve k t ≠ d z)
    (hf : B.framingNumber (e none) = 1 ∨ B.framingNumber (e none) = -1) : A.IsBlowUp B := by
  obtain ⟨Θ, hcircle, hout⟩ := exists_ambientIsotopy_flatDisc A.toLink.isCompact_image.isClosed
    hd himm hinj fun z hz hm => by
      obtain ⟨k, t, ht⟩ := mem_iUnion.1 hm
      exact hmiss z hz k t ht
  have hvia : ∀ F : SpatialFramedLink, F.IsIsotopicVia (F.stage Θ 1) (Equiv.refl _) := fun F =>
    ⟨Θ, fun _ => .id, fun _ _ => rfl, fun k => ((F.stage Θ 1).isFraming k).homotopic_refl⟩
  have hnum : (B.stage Θ 1).framingNumber (e none) = B.framingNumber (e none) :=
    (hvia B).framingNumber_eq (e none)
  refine ⟨A.stage Θ 1, B.stage Θ 1, (hvia A).isIsotopic.isIsotopicUnoriented,
    ⟨e, ?_, hnum ▸ hf, fun k => ⟨?_, ?_, fun t => hout _ (mem_iUnion.2 ⟨k, t, rfl⟩)⟩⟩,
    (hvia B).isIsotopic.isIsotopicUnoriented.symm⟩
  · show range (Θ.toFun 1 ∘ B.curve (e none)) = _
    rw [range_comp, hrim, hcircle]
  · exact funext fun t => congrArg (Θ.toFun 1) (congrFun (hA k).1 t)
  · funext t
    show fderiv ℝ (Θ.toFun 1) (B.curve (e (some k)) t) (B.framing (e (some k)) t) = _
    rw [(hA k).1, (hA k).2]
    rfl

end SpatialFramedLink

end Canon
