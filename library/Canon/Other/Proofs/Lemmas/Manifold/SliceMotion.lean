import Canon.Other.Proofs.Lemmas.Analysis.TimeFieldMotion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Motions of space that keep a region and its vertical slice

A motion of a closed region of space moves nothing in the lower half space or on the frontier of
the region; a slice motion also keeps the plane `y = 0` and its orientation by `x + iz`. Fields
give motions: a field on the plane is spread over a thin slab about it.

## Main definitions

* `Canon.slicePoint`, `Canon.sliceCoord`: the coordinates of the plane `y = 0`;
* `Canon.IsHalfSpaceMotion`, `Canon.IsSliceMotion`.

## Main results

* `Canon.exists_halfSpaceMotion_of_field`, `Canon.exists_sliceMotion_of_field`,
  `Canon.exists_sliceMotion_of_planeField`.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point of the plane `y = 0` with coordinates `q`. -/
def slicePoint : ℂ →L[ℝ] E3 :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 2 1)

/-- The coordinates `x + iz` of a point of space. -/
def sliceCoord : E3 →L[ℝ] ℂ :=
  (EuclideanSpace.proj 0).smulRight (1 : ℂ) + (EuclideanSpace.proj 2).smulRight Complex.I

/-- A map of space read in the coordinates of the plane `y = 0`. -/
def sliceMap (h : E3 → E3) (q : ℂ) : ℂ := sliceCoord (h (slicePoint q))

@[simp] theorem slicePoint_zero (q : ℂ) : slicePoint q 0 = q.re := by simp [slicePoint]

@[simp] theorem slicePoint_one (q : ℂ) : slicePoint q 1 = 0 := by simp [slicePoint]

@[simp] theorem slicePoint_two (q : ℂ) : slicePoint q 2 = q.im := by simp [slicePoint]

@[simp] theorem sliceCoord_re (p : E3) : (sliceCoord p).re = p 0 := by simp [sliceCoord]

@[simp] theorem sliceCoord_im (p : E3) : (sliceCoord p).im = p 2 := by simp [sliceCoord]

@[simp] theorem sliceCoord_slicePoint (q : ℂ) : sliceCoord (slicePoint q) = q :=
  Complex.ext (by simp) (by simp)

theorem slicePoint_sliceCoord {p : E3} (hp : p 1 = 0) : slicePoint (sliceCoord p) = p := by
  ext i
  fin_cases i <;> simp [hp]

theorem slicePoint_injective : Injective slicePoint :=
  LeftInverse.injective sliceCoord_slicePoint

@[simp] theorem norm_slicePoint (q : ℂ) : ‖slicePoint q‖ = ‖q‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- `h` ends an isotopy to the identity with compact support in the upper half space and keeps
`D`, moving no point of its frontier. -/
def IsHalfSpaceMotion (D : Set E3) (h : E3 → E3) : Prop :=
  IsIsotopicToIdIn 𝓘(ℝ, E3) {p | 0 < p 2} h ∧ h '' D = D ∧ ∀ x ∈ frontier D, h x = x

/-- A motion of `D` that keeps the plane `y = 0` and its orientation. -/
def IsSliceMotion (D : Set E3) (h : E3 → E3) : Prop :=
  IsHalfSpaceMotion D h ∧ (∀ q, h (slicePoint q) 1 = 0) ∧
    ∀ q, 0 < (fderiv ℝ (sliceMap h) q).det

namespace IsHalfSpaceMotion

variable {D : Set E3} {g h : E3 → E3}

/-- A motion is smooth. -/
theorem contDiff (hh : IsHalfSpaceMotion D h) : ContDiff ℝ ∞ h :=
  hh.1.contMDiff.contDiff

/-- A motion keeps the lower half space pointwise. -/
theorem apply_of_nonpos (hh : IsHalfSpaceMotion D h) {p : E3} (hp : p 2 ≤ 0) : h p = p :=
  hh.1.apply_of_notMem (not_lt.2 hp)

theorem comp (hg : IsHalfSpaceMotion D g) (hh : IsHalfSpaceMotion D h) :
    IsHalfSpaceMotion D (g ∘ h) :=
  ⟨hg.1.comp hh.1, by rw [image_comp, hh.2.1, hg.2.1],
    fun x hx ↦ by rw [comp_apply, hh.2.2 x hx, hg.2.2 x hx]⟩

/-- A motion has an inverse motion. -/
theorem exists_inverse (hh : IsHalfSpaceMotion D h) :
    ∃ g, IsHalfSpaceMotion D g ∧ LeftInverse g h ∧ RightInverse g h := by
  obtain ⟨g, hg, hl, hr⟩ := hh.1.exists_inverse
  exact ⟨g, ⟨hg, by conv_lhs => rw [← hh.2.1, ← image_comp, hl.comp_eq_id, image_id],
    fun x hx ↦ by conv_lhs => rw [← hh.2.2 x hx, hl x]⟩, hl, hr⟩

end IsHalfSpaceMotion

namespace IsSliceMotion

variable {D : Set E3} {g h : E3 → E3}

theorem slicePoint_sliceMap (hh : IsSliceMotion D h) (q : ℂ) :
    slicePoint (sliceMap h q) = h (slicePoint q) :=
  slicePoint_sliceCoord (hh.2.1 q)

theorem contDiff_sliceMap (hh : IsSliceMotion D h) : ContDiff ℝ ∞ (sliceMap h) :=
  sliceCoord.contDiff.comp (hh.1.contDiff.comp slicePoint.contDiff)

theorem comp (hg : IsSliceMotion D g) (hh : IsSliceMotion D h) : IsSliceMotion D (g ∘ h) := by
  have e : sliceMap (g ∘ h) = sliceMap g ∘ sliceMap h := funext fun q ↦ by
    show sliceCoord (g (h _)) = sliceCoord (g (slicePoint (sliceMap h q)))
    rw [hh.slicePoint_sliceMap]
  refine ⟨hg.1.comp hh.1, fun q ↦ ?_, fun q ↦ ?_⟩
  · rw [comp_apply, ← hh.slicePoint_sliceMap]
    exact hg.2.1 _
  · rw [e, fderiv_comp q (hg.contDiff_sliceMap.differentiable (by simp) _)
      (hh.contDiff_sliceMap.differentiable (by simp) q)]
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hg.2.2 _) (hh.2.2 q)

end IsSliceMotion

/-- A field of compact support in the upper half space that vanishes on the frontier of a closed
set gives a motion of the set along its trajectories. -/
theorem exists_halfSpaceMotion_of_field {D : Set E3} (hD : IsClosed D) {X : ℝ × E3 → E3}
    (hX : ContDiff ℝ ∞ X) {K : Set E3} (hK : IsCompact K) (hKpos : K ⊆ {p | 0 < p 2}) {a b : ℝ}
    (hsupp : ∀ p, p ∉ Icc a b ×ˢ K → X p = 0) (hfr : ∀ s, ∀ x ∈ frontier D, X (s, x) = 0) :
    ∃ h : E3 → E3, IsHalfSpaceMotion D h ∧ (∀ x, (∀ s, X (s, x) = 0) → h x = x) ∧
      ∀ c : ℝ → E3, (∀ s, HasDerivAt c (X (s, c s)) s) → h (c 0) = c 1 := by
  obtain ⟨h, hiso, hfix, htr, hD'⟩ := exists_timeField_isotopy hX hK hsupp hKpos
  exact ⟨h, ⟨hiso, hD' D hD hfr, fun x hx ↦ hfix x fun s ↦ hfr s x hx⟩, hfix, htr⟩

/-- A field of compact support in the upper half space that is tangent to the plane `y = 0` and
vanishes on the frontier of a closed set gives a slice motion of the set. -/
theorem exists_sliceMotion_of_field {D : Set E3} (hD : IsClosed D) {X : ℝ × E3 → E3}
    (hX : ContDiff ℝ ∞ X) {K : Set E3} (hK : IsCompact K) (hKpos : K ⊆ {p | 0 < p 2}) {a b : ℝ}
    (hsupp : ∀ p, p ∉ Icc a b ×ˢ K → X p = 0) (hfr : ∀ s, ∀ x ∈ frontier D, X (s, x) = 0)
    (hplane : ∀ s q, X (s, slicePoint q) 1 = 0) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧ (∀ x, (∀ s, X (s, x) = 0) → h x = x) ∧
      (∀ c : ℝ → E3, (∀ s, HasDerivAt c (X (s, c s)) s) → h (c 0) = c 1) ∧
      ∀ c : ℝ → ℂ, (∀ s, HasDerivAt c (sliceCoord (X (s, slicePoint (c s)))) s) →
        h (slicePoint (c 0)) = slicePoint (c 1) := by
  obtain ⟨h, hh, hfix, htr⟩ := exists_halfSpaceMotion_of_field hD hX hK hKpos hsupp hfr
  -- the planar trajectories
  let Y : ℝ × ℂ → ℂ := fun p ↦ sliceCoord (X (p.1, slicePoint p.2))
  have hY : ContDiff ℝ ∞ Y :=
    sliceCoord.contDiff.comp (hX.comp (contDiff_fst.prodMk (slicePoint.contDiff.comp contDiff_snd)))
  have hYs : ∀ p : ℝ × ℂ, p ∉ Icc a b ×ˢ (sliceCoord '' K) → Y p = 0 := fun p hp ↦ by
    show sliceCoord (X (p.1, slicePoint p.2)) = 0
    rw [hsupp _ fun hm ↦ hp ⟨hm.1, slicePoint p.2, hm.2, sliceCoord_slicePoint _⟩, map_zero]
  obtain ⟨φ, hφ, -, hφ0, -, hφd, hφtr⟩ :=
    exists_timeField_motion hY (hK.image sliceCoord.continuous) hYs
  have hlift : ∀ c : ℝ → ℂ, (∀ s, HasDerivAt c (Y (s, c s)) s) →
      h (slicePoint (c 0)) = slicePoint (c 1) := fun c hc ↦
    htr (fun s ↦ slicePoint (c s)) fun s ↦ by
      refine (slicePoint.hasFDerivAt.comp_hasDerivAt s (hc s)).congr_deriv ?_
      exact slicePoint_sliceCoord (hplane s (c s))
  have hval : ∀ q, h (slicePoint q) = slicePoint (φ 1 q) := fun q ↦ by
    simpa [hφ0] using hlift (fun u ↦ φ u q) (hφd q)
  refine ⟨h, ⟨hh, fun q ↦ by rw [hval, slicePoint_one], fun q ↦ ?_⟩, hfix, htr, hlift⟩
  rw [show sliceMap h = φ 1 from funext fun q ↦ by rw [sliceMap, hval, sliceCoord_slicePoint]]
  -- the determinant cannot vanish along the isotopy
  have hne : ∀ t, (fderiv ℝ (φ t) q).det ≠ 0 := fun t ↦ by
    have hb := ((φ t).mfderivToContinuousLinearEquiv (by simp) q).bijective
    refine LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ (φ t) q).toLinearMap ?_)
      |>.ne_zero
    have hb' : Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ t) q) := hb
    rwa [mfderiv_eq_fderiv] at hb'
  have hcont : Continuous fun t ↦ (fderiv ℝ (φ t) q).det := by
    have e : ∀ t, fderiv ℝ (φ t) q =
        (fderiv ℝ (fun p : ℝ × ℂ ↦ φ p.1 p.2) (t, q)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
      fun t ↦ ((hφ.differentiable (by simp) (t, q)).hasFDerivAt.comp q
        (hasFDerivAt_prodMk_right t q)).fderiv
    simp_rw [e]
    exact ContinuousLinearMap.continuous_det.comp
      (((hφ.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_comp continuous_const)
  by_contra hle
  have h1 : 0 < (fderiv ℝ (φ 0) q).det := by
    rw [show ((φ 0) : ℂ → ℂ) = id from funext hφ0, fderiv_id]
    simp [ContinuousLinearMap.det]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    ⟨not_lt.1 hle, h1.le⟩
  exact hne t ht

/-- A field of compact support in an open plane set whose points lie inside a closed region, in
the upper half space, gives a slice motion of the region along its trajectories. -/
theorem exists_sliceMotion_of_planeField {D : Set E3} (hD : IsClosed D) {U : Set ℂ}
    (hUD : ∀ q ∈ U, slicePoint q ∈ interior D ∧ 0 < q.im) {X : ℝ × ℂ → ℂ}
    (hX : ContDiff ℝ ∞ X) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) {a b : ℝ}
    (hsupp : ∀ p, p ∉ Icc a b ×ˢ K → X p = 0) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧
      (∀ q, (∀ s, X (s, q) = 0) → h (slicePoint q) = slicePoint q) ∧
      ∀ c : ℝ → ℂ, (∀ s, HasDerivAt c (X (s, c s)) s) →
        h (slicePoint (c 0)) = slicePoint (c 1) := by
  -- a slab about the part of the plane over `K`, inside the region and above the floor
  set W : Set E3 := interior D ∩ {p | 0 < p 2}
  have hW : IsOpen W := isOpen_interior.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous)
  obtain ⟨η, hη, hηW⟩ := (hK.image slicePoint.continuous).exists_cthickening_subset_open hW
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨(hUD q (hKU hq)).1, by simpa using (hUD q (hKU hq)).2⟩)
  let χ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by linarith, by linarith⟩
  let Z : ℝ × E3 → E3 := fun p ↦ χ (p.2 1) • slicePoint (X (p.1, sliceCoord p.2))
  have hZ : ContDiff ℝ ∞ Z :=
    (χ.contDiff.comp ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd (E := ℝ) (F := E3)))).smul
      (slicePoint.contDiff.comp
        (hX.comp (contDiff_fst.prodMk (sliceCoord.contDiff.comp contDiff_snd))))
  have hZs : ∀ p : ℝ × E3, p ∉ Icc a b ×ˢ cthickening η (slicePoint '' K) → Z p = 0 :=
    fun p hp ↦ by
    show χ (p.2 1) • _ = (0 : E3)
    by_cases hy : η ≤ dist (p.2 1) 0
    · rw [χ.zero_of_le_dist hy, zero_smul]
    rw [hsupp, map_zero, smul_zero]
    refine fun hm ↦ hp ⟨hm.1, mem_cthickening_of_dist_le _ (slicePoint (sliceCoord p.2)) η _
      ⟨_, hm.2, rfl⟩ ?_⟩
    rw [not_le, Real.dist_eq, sub_zero] at hy
    refine le_of_eq_of_le ?_ hy.le
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs]
  have hcomp : IsCompact (cthickening η (slicePoint '' K)) :=
    (hK.image slicePoint.continuous).isBounded.cthickening.isCompact_closure.of_isClosed_subset
      isClosed_cthickening subset_closure
  obtain ⟨h, hh, hfix, -, hlift⟩ := exists_sliceMotion_of_field hD hZ hcomp
    (hηW.trans inter_subset_right) hZs
    (fun s x hx ↦ hZs _ fun hm ↦ hx.2 (hηW hm.2).1) (fun s q ↦ by simp [Z])
  have hχ : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
  refine ⟨h, hh, fun q hq ↦ hfix _ fun s ↦ ?_, fun c hc ↦ hlift c fun s ↦ ?_⟩
  · simp [Z, hq s]
  · refine (hc s).congr_deriv ?_
    simp [Z, hχ]

end Canon

end
