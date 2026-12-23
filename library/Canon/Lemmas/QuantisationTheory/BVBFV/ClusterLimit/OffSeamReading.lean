/-
Pairs of points of one place off the seam, read in coordinates at a seam.
-/
import Canon.Lemmas.Manifold.Integral.ChartChange
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.FlatParts
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.OffSeamPart
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamFamily
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamStrata

/-!
# Pairs of one place off the seam

At a configuration two points of one place, neither on the seam, may meet, also at the boundary.
A form which does not see the width, smooth on the two-point space and zero on the diagonal, read
at them in the coordinates is a base part: the stratum does not move the two points.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.offSeamValue`: the form at the stratum.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_offSeamReading`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Function BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Fst

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {k : ℕ}

/-- A form which does not see the second factor, read in a product chart. -/
theorem formInChartB_pullback_fst (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (x₀ : M)
    (y₀ : N) {z : E} (hz : z ∈ (extChartAt I x₀).target) {y : F}
    (hy : y ∈ (extChartAt J y₀).target) :
    Manifold.formInChartB (I.prod J) (x₀, y₀) (Manifold.pullback (I.prod J) I Prod.fst η) (z, y) =
      (Manifold.formInChartB I x₀ η z).compContinuousLinearMap
        (ContinuousLinearMap.fst ℝ E F) := by
  set p : M := (extChartAt I x₀).symm z
  set r : N := (extChartAt J y₀).symm y
  have hsymm : (extChartAt (I.prod J) (x₀, y₀)).symm (z, y) = (p, r) := by
    rw [extChartAt_prod]
    rfl
  have hp : p ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have hr : r ∈ (chartAt H' y₀).source := by
    rw [← extChartAt_source (I := J)]
    exact (extChartAt J y₀).map_target hy
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, Manifold.formInChart_apply,
    Manifold.formInChart_apply, hsymm]
  refine (Manifold.pullback_apply Prod.fst η (p, r) _).trans
    (congrArg (fun w : Fin k → TangentSpace I p => η p w) (funext fun i => ?_))
  have ht := congrArg (fun T : E × F →L[ℝ] E × F => T (v i))
    (tangentCoordChange_prod (I := I) (J := J) (p := (x₀, y₀)) (q := (p, r)) (z := (p, r))
      ⟨by rw [extChartAt_source]; exact hp, mem_extChartAt_source p⟩
      ⟨by rw [extChartAt_source]; exact hr, mem_extChartAt_source r⟩)
  rw [mfderiv_fst]
  exact congrArg Prod.fst ht

end Fst

/-- Changing the radius keeps the point of the stratum. -/
theorem sub_radiusScale {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {R : Z →L[ℝ] Z}
    (hR : ∀ w, R (R w) = R w) (c : ℝ) (w : Z) :
    radiusScale R c w - R (radiusScale R c w) = w - R w := by
  simp [radiusScale_apply, hR]

variable {n k m q N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  (K : SeamCentring P seam W t c e s) (η₀ : P.PairForm q) (p p' : Fin k ⊕ Fin m)
  {z : ConfigurationVector (n + 1) k m}

open Classical in
/-- The form at the positions of two points of one place, on the image of the coordinates and
zero where they agree. -/
def SeamCentring.offSeamValue (x : ConfigurationVector (n + 1) k m) :
    ConfigurationVector (n + 1) k m [⋀^Fin q]→L[ℝ] ℝ :=
  if patchPosition p x ≠ patchPosition p' x ∧ x ∈ K.coords '' s then
    (Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p) η₀
      ((K.patch p).symm (patchPosition p x),
        (K.patch p).symm (patchPosition p' x))).compContinuousLinearMap
      (((fderiv ℝ (K.patch p).symm (patchPosition p x)).comp (patchPosition p)).prod
        ((fderiv ℝ (K.patch p).symm (patchPosition p' x)).comp (patchPosition p')))
  else 0

variable {K η₀ p p'}

/-- The positions on the image lie in the patch. -/
theorem SeamCentring.patchPosition_mem_target {x : ConfigurationVector (n + 1) k m}
    (hx : x ∈ K.coords '' s) (p : Fin k ⊕ Fin m) : patchPosition p x ∈ (K.patch p).target := by
  obtain ⟨u, hu, rfl⟩ := hx
  rw [SeamCentring.patchPosition_coords hu]
  exact (K.patch p).map_source (K.mem_patch u hu p)

/-- A point off the seam does not move with the relative coordinates. -/
theorem patchPosition_stratumRel {Q : Type*} (cls : Fin k → Q) {p : Fin k ⊕ Fin m}
    (hp : ∀ v, p = Sum.inl v → v ∉ seamSet (coordsHeight n) z)
    (w : ConfigurationVector (n + 1) k m) :
    patchPosition p (stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z w) = 0 := by
  rcases p with v | b
  · simp [patchPosition, configurationPosition_inl, stratumRel, hp v rfl]
  · simp [patchPosition, configurationPosition_inr, stratumRel]

/-- The inverse of a shift. -/
theorem shiftPatch_symm_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    (shiftPatch c).symm x = -(c • EuclideanSpace.single 1 1) + axisSwap n x := by
  have h : shiftPatch c (-(c • EuclideanSpace.single 1 1) + axisSwap n x) = x := by
    rw [shiftPatch_apply]
    ext i
    simp only [map_add, map_neg, map_smul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      axisSwap_apply, Equiv.swap_apply_self]
    rcases eq_or_ne i 0 with rfl | h0
    · simp
    · rcases eq_or_ne i 1 with rfl | h1
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne h0 h1, h0, h1]
  have h' := (shiftPatch c).left_inv (x := -(c • EuclideanSpace.single 1 1) + axisSwap n x)
    (by trivial)
  rwa [h] at h'

/-- Exchanging the axes keeps the largest coordinate. -/
theorem coordinateNorm_axisSwap (x : EuclideanSpace ℝ (Fin (n + 2))) :
    coordinateNorm (axisSwap n x) = coordinateNorm x := by
  refine le_antisymm (coordinateNorm_le fun i => ?_) (coordinateNorm_le fun i => ?_)
  · rw [axisSwap_apply]
    exact abs_apply_le_coordinateNorm _ _
  · have h := abs_apply_le_coordinateNorm (axisSwap n x) (Equiv.swap 0 1 i)
    rwa [axisSwap_apply, Equiv.swap_apply_self] at h

/-- The differential of the inverse of a shift. -/
theorem fderiv_shiftPatch_symm (c : ℝ) (x : EuclideanSpace ℝ (Fin (n + 2))) :
    fderiv ℝ (shiftPatch c).symm x = ((axisSwap n).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2))) := by
  have h := ((((axisSwap n).toContinuousLinearEquiv : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin (n + 2))).hasFDerivAt (x := x)).const_add
      (-(c • EuclideanSpace.single 1 1))).congr_of_eventuallyEq
      (f₁ := (shiftPatch c).symm) (Eventually.of_forall fun y => shiftPatch_symm_apply c y)
  exact h.fderiv

/-- **The form at the stratum is measurable.** -/
theorem SeamCentring.measurable_offSeamValue (hs : IsCompact s) (hη : IsSmoothOnTwoPoints P η₀)
    (hb : K.base p = K.base p') (v : Fin q → ConfigurationVector (n + 1) k m) :
    Measurable fun x => K.offSeamValue η₀ p p' x v := by
  classical
  obtain ⟨hcen, hpat⟩ := K.patch_congr p p' hb
  set T := {x | patchPosition p x ≠ patchPosition p' x} ∩ K.coords '' s
  have hT : MeasurableSet T :=
    (isOpen_ne_fun (patchPosition p).continuous (patchPosition p').continuous).measurableSet.inter
      (hs.image_of_continuousOn K.continuousOn_coords).isClosed.measurableSet
  have heq : (fun x => K.offSeamValue η₀ p p' x v) = T.piecewise (fun x =>
      Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p) η₀
        ((K.patch p).symm (patchPosition p x), (K.patch p).symm (patchPosition p' x))
        fun i => (fderiv ℝ (K.patch p).symm (patchPosition p x) (patchPosition p (v i)),
          fderiv ℝ (K.patch p).symm (patchPosition p' x) (patchPosition p' (v i)))) 0 :=
    funext fun x => by
      by_cases h : x ∈ T
      · rw [piecewise_eq_of_mem _ _ _ h, offSeamValue,
          if_pos (show patchPosition p x ≠ patchPosition p' x ∧ x ∈ K.coords '' s from h)]
        rfl
      · rw [piecewise_eq_of_notMem _ _ _ h, offSeamValue,
          if_neg (show ¬(patchPosition p x ≠ patchPosition p' x ∧ x ∈ K.coords '' s) from h)]
        rfl
  rw [heq]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hT
  have hmem : ∀ x ∈ T, patchPosition p x ∈ (K.patch p).target ∧
      patchPosition p' x ∈ (K.patch p).target := fun x hx =>
    ⟨K.patchPosition_mem_target hx.2 p, hpat ▸ K.patchPosition_mem_target hx.2 p'⟩
  have hpos : ∀ p₁ : Fin k ⊕ Fin m, (∀ x ∈ T, patchPosition p₁ x ∈ (K.patch p).target) →
      ContinuousOn (fun x => (K.patch p).symm (patchPosition p₁ x)) T ∧
      ContinuousOn (fun x => fderiv ℝ (K.patch p).symm (patchPosition p₁ x)) T := fun p₁ h =>
    ⟨(K.patch p).continuousOn_symm.comp (patchPosition p₁).continuous.continuousOn h,
      ((K.isPatch p).contDiffOn_symm.continuousOn_fderiv_of_isOpen (K.patch p).open_target
        (by simp)).comp (patchPosition p₁).continuous.continuousOn h⟩
  obtain ⟨hc1, hd1⟩ := hpos p fun x hx => (hmem x hx).1
  obtain ⟨hc2, hd2⟩ := hpos p' fun x hx => (hmem x hx).2
  refine continuous_eval.comp_continuousOn
    (((hη.1 (K.centre p, K.centre p)).continuousOn.comp (hc1.prodMk hc2) fun x hx => ?_).prodMk
      (continuousOn_pi.2 fun i => (hd1.clm_apply continuousOn_const).prodMk
        (hd2.clm_apply continuousOn_const)))
  have h1 := K.symm_patchPosition_mem hx.2 p
  have h2 := K.symm_patchPosition_mem hx.2 p'
  rw [← hpat, ← hcen] at h2
  rw [extChartAt_prod]
  refine ⟨⟨h1, h2⟩, fun h => hx.1 ?_⟩
  exact (K.patch p).symm.injOn (hmem x hx).1 (hmem x hx).2
    ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm.injOn h1 h2 h)

/-- **Velocities respecting the scales lift to bounded velocities of nearby pairs**, at pairs of
one place off the seam. -/
theorem SeamCentring.exists_offSeam_lift (hs : IsCompact s)
    {Q : Type*} (cls : Fin k → Q) (hb : K.base p = K.base p') (hne : p' ≠ p)
    (hp : ∀ v, p = Sum.inl v → v ∉ seamSet (coordsHeight n) z)
    (hp' : ∀ v, p' = Sum.inl v → v ∉ seamSet (coordsHeight n) z) (C : ℝ) :
    ∃ C' : ℝ, ∀ w, ∀ σ (u : ConfigurationVector (n + 1) k m × ℝ),
      IsSeamTame seamHeights pointSeparations C w σ u →
      w - stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z w ∈ K.coords '' s →
      patchPosition p w ≠ patchPosition p' w →
      ∃ u' : NearbyPair (n + 1), ‖u'‖ ≤ C' ∧
        fderiv ℝ nearbyPairMap (pairCoordinates ((K.patch p).symm (patchPosition p w))
          ((K.patch p).symm (patchPosition p' w))) u' =
          (fderiv ℝ (K.patch p).symm (patchPosition p w) (patchPosition p u.1),
            fderiv ℝ (K.patch p).symm (patchPosition p' w) (patchPosition p' u.1)) := by
  obtain ⟨hcen, hpat⟩ := K.patch_congr p p' hb
  set T := K.coords '' s
  have hT : IsCompact T := hs.image_of_continuousOn K.continuousOn_coords
  have hpos : ∀ p₁ : Fin k ⊕ Fin m, (∀ v, p₁ = Sum.inl v → v ∉ seamSet (coordsHeight n) z) →
      ∀ w, patchPosition p₁ (w - stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z w) =
        patchPosition p₁ w := fun p₁ h w => by
    rw [map_sub, patchPosition_stratumRel cls h, sub_zero]
  by_cases hseam : K.base p ∈ seam
  · set S := (patchPosition p '' T) ∪ (patchPosition p' '' T)
    have hStar : S ⊆ (K.patch p).target := by
      rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact K.patchPosition_mem_target hx p
      · exact hpat ▸ K.patchPosition_mem_target hx p'
    have hposS : ∀ y ∈ S, 0 < (K.patch p).symm y 0 := fun y hy => by
      have h := interior_mono (extChartAt_target_subset_range (I := 𝓡∂ (n + 2)) (K.centre p))
        (K.seam_patch p hseam _ ((K.patch p).map_target (hStar hy))).1
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at h
    obtain ⟨C₁, -, hdir⟩ := exists_isDirectTame (H := seamHeights (n := n) (k := k) (m := m))
      (D := pointSeparations) (a := ⟨(p', p), hne⟩) (patchPosition p) (patchPosition p')
      (patchPosition p) rfl C
    obtain ⟨C', hC'⟩ := exists_lift_of_patch
      ((K.isPatch p).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
      ((K.isPatch p).contDiffOn_symm.of_le (WithTop.coe_le_coe.2 le_top))
      ((hT.image (patchPosition p).continuous).union (hT.image (patchPosition p').continuous))
      hStar hposS C₁
    exact ⟨C', fun w σ u hu hw hne' => hC' _ (Or.inl ⟨_, hw, hpos p hp w⟩) _
      (Or.inr ⟨_, hw, hpos p' hp' w⟩) hne' _ (hdir w σ u hu)⟩
  · obtain ⟨hshift, -⟩ := K.shift_patch p hseam
    rw [hshift]
    simp only [fderiv_shiftPatch_symm, shiftPatch_symm_apply]
    set A : EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
      ((axisSwap n).toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin (n + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    set b : EuclideanSpace ℝ (Fin (n + 2)) :=
      -(K.shift p • EuclideanSpace.single 1 1) with hbdef
    have hH : (∀ w, A (patchPosition p w) 0 = 0) ∨
        ∃ j, ∀ w : ConfigurationVector (n + 1) k m, seamHeights j w = A (patchPosition p w) 0 := by
      rcases p with v | b
      · refine Or.inr ⟨Sum.inr v, fun w => ?_⟩
        simp [A, seamHeights, axisSwap_apply]
      · refine Or.inl fun w => ?_
        simp [A, axisSwap_apply, patchPosition, configurationPosition_inr,
          horizontalLift_apply_zero]
    obtain ⟨C₁, hC₁⟩ := exists_isPairTame_of_isSeamTame (n := n + 1) (A := A) (b := b)
      (D := pointSeparations) (a := ⟨(p', p), hne⟩) (pu := patchPosition p)
      (pv := patchPosition p') coordinateNorm_axisSwap rfl (by simp [hbdef]) hH C
    obtain ⟨C', -, hC'⟩ := exists_lift_of_isPairTame (n := n + 1) C₁
    refine ⟨C', fun w σ u hu hw hne' => ?_⟩
    have h0 := extChartAt_target_subset_range (I := 𝓡∂ (n + 2)) (K.centre p)
      (K.symm_patchPosition_mem hw p)
    rw [range_modelWithCornersEuclideanHalfSpace, hpos p hp, hshift, shiftPatch_symm_apply] at h0
    exact hC' _ _ (fun h => hne' ((axisSwap n).injective (add_left_cancel h))) h0 _
      (hC₁ w h0 σ u hu)

/-- **The reading of a form not seeing the width** at a pair of one place which does not move with
`R`: the form at the stratum. -/
theorem SeamCentring.pairReading_offSeam {R : ConfigurationVector (n + 1) k m →L[ℝ]
      ConfigurationVector (n + 1) k m}
    {τ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hτ : ∀ x, x.1.1 ≠ x.1.2 → τ x = Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst η₀ x)
    (hτ₀ : ∀ x, x.1.1 = x.1.2 → τ x = 0) (hb : K.base p = K.base p')
    (hu : ∀ w, patchPosition p (R w) = 0) (hv : ∀ w, patchPosition p' (R w) = 0) (r h σ : ℝ)
    {w : ConfigurationVector (n + 1) k m} (hw : w - R w ∈ K.coords '' s)
    (u : Fin q → ConfigurationVector (n + 1) k m × ℝ) :
    (K.pairReading τ p p' h (radiusScale R r w)).compContinuousLinearMap (scaleVelocity R r) u =
      baseFamily R (K.offSeamValue η₀ p p') σ w u := by
  classical
  obtain ⟨hcen, hpat⟩ := K.patch_congr p p' hb
  have hpr : ∀ x, patchPosition p (radiusScale R r x) = patchPosition p x ∧
      patchPosition p' (radiusScale R r x) = patchPosition p' x := fun x => by
    simp [radiusScale_apply, hu, hv]
  have h1 := K.symm_patchPosition_mem hw p
  have h2 := K.symm_patchPosition_mem hw p'
  have ht1 := K.patchPosition_mem_target hw p
  have ht2 := K.patchPosition_mem_target hw p'
  rw [map_sub, hu, sub_zero] at h1 ht1
  rw [map_sub, hv, sub_zero, ← hpat] at h2 ht2
  rw [← hcen] at h2
  rw [baseFamily_apply, offSeamValue]
  simp only [pairReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hpat,
    ← hcen, (hpr w).1, (hpr w).2]
  have hsymm : (extChartAt (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((K.centre p, K.centre p), (0 : ℝ))).symm (((K.patch p).symm (patchPosition p w),
        (K.patch p).symm (patchPosition p' w)), h) =
      (((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p w)),
        (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p' w))),
          h) := by
    rw [extChartAt_prod, extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe_symm]
    simp [chartAt_self_eq]
  by_cases heq : patchPosition p w = patchPosition p' w
  · rw [if_neg fun h' => h'.1 (by simp [hu, hv, heq])]
    simp only [Manifold.formInChart_apply, hsymm]
    rw [hτ₀ _ (by rw [extChartAt_prod, extChartAt_prod]; simp [heq])]
    rfl
  · rw [if_pos ⟨by simpa [hu, hv] using heq, hw⟩]
    have hne : (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p w)) ≠
        (extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm ((K.patch p).symm (patchPosition p' w)) :=
      fun h' => heq ((K.patch p).symm.injOn ht1 ht2
        ((extChartAt (𝓡∂ (n + 2)) (K.centre p)).symm.injOn h1 h2 h'))
    have hval : Manifold.formInChartB (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
        ((K.centre p, K.centre p), (0 : ℝ)) τ (((K.patch p).symm (patchPosition p w),
          (K.patch p).symm (patchPosition p' w)), h) =
        (Manifold.formInChartB ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) (K.centre p, K.centre p) η₀
          ((K.patch p).symm (patchPosition p w),
            (K.patch p).symm (patchPosition p' w))).compContinuousLinearMap
              (ContinuousLinearMap.fst ℝ _ ℝ) := by
      rw [← formInChartB_pullback_fst η₀ (K.centre p, K.centre p) (0 : ℝ)
        (z := ((K.patch p).symm (patchPosition p w), (K.patch p).symm (patchPosition p' w)))
        (by rw [extChartAt_prod]; exact ⟨h1, h2⟩) (J := 𝓘(ℝ)) (y := h) (by simp [chartAt_self_eq])]
      unfold Manifold.formInChartB
      rw [hsymm, hτ _ (show ((_, _), h).1.1 ≠ ((_, _), h).1.2 from hne)]
    rw [hval]
    simp [Function.comp_def, scaleVelocity, hu, hv, radiusScale_apply]

/-- **A pair of one place off the seam has base parts.** -/
theorem SeamCentring.hasFlatParts_offSeamReading (hs : IsCompact s)
    (hη : IsSmoothOnTwoPoints P η₀)
    {σ : (x : (P.M × P.M) × ℝ) →
      TangentSpace (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ)) x [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : ∀ x, x.1.1 ≠ x.1.2 → σ x = Manifold.pullback (((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))).prod 𝓘(ℝ))
      ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) Prod.fst η₀ x)
    (hσ₀ : ∀ x, x.1.1 = x.1.2 → σ x = 0) (hb : K.base p = K.base p')
    (hp : ∀ v, p = Sum.inl v → v ∉ seamSet (coordsHeight n) z)
    (hp' : ∀ v, p' = Sum.inl v → v ∉ seamSet (coordsHeight n) z) {Q : Type*} (cls : Fin k → Q)
    (A : ConfigurationVector (n + 1) k m → Fin k → Coord (n + 2) →L[ℝ] Coord N)
    (M : ConfigurationVector (n + 1) k m → Fin k →
      ConfigurationVector (n + 1) k m →L[ℝ] NormalMotions n N)
    (Sh : ConfigurationVector (n + 1) k m → Fin k →
      Coord (n + 2) →L[ℝ] ConfigurationVector (n + 1) k m →L[ℝ] Coord (n + 2))
    (ends : Fin k × Fin k) :
    ∃ S ∈ 𝓝 z, HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) cls z seamHeights
      pointSeparations (S ∩ K.coords '' s) A M Sh ends (K.pairReading σ p p') := by
  classical
  refine ⟨univ, univ_mem, ?_⟩
  rw [univ_inter]
  obtain ⟨hcen, hpat⟩ := K.patch_congr p p' hb
  set R := stratumRel (coordsHeight n) (EuclideanSpace.single 0 1) cls z
  have hR : ∀ w, R (R w) = R w := stratumRel_stratumRel (coordsHeight_single n)
  have hu : ∀ w, patchPosition p (R w) = 0 := patchPosition_stratumRel cls hp
  have hv : ∀ w, patchPosition p' (R w) = 0 := patchPosition_stratumRel cls hp'
  set T := K.coords '' s
  refine hasFlatParts_of_base (flat := baseFamily R (K.offSeamValue η₀ p p')) ⟨fun C => ?_,
    fun c _ w _ σ' _ => ContinuousAlternatingMap.ext fun u => by
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, baseFamily_apply,
        Function.comp_def]
      exact congrArg₂ (fun x y => K.offSeamValue η₀ p p' x y) (sub_radiusScale hR c w)
        (funext fun i => sub_radiusScale hR c (u i).1),
    fun u => (K.measurable_offSeamValue hs hη hb fun i => (u i).1 - R (u i).1).comp
      (continuous_id.sub R.continuous).measurable⟩
    (fun C => ⟨1, one_pos, 0, tendsto_const_nhds, fun w hw _ σ' _ u _ r _ => ?_⟩)
    fun x _ hx => isBasePart_baseFamily hR _ hx
  · by_cases hne : p' = p
    · refine ⟨0, le_rfl, fun w _ _ σ' _ u _ => ?_⟩
      simp [baseFamily_apply, offSeamValue, hne]
    obtain ⟨C', hC'⟩ := K.exists_offSeam_lift hs cls hb hne hp hp' C
    have hTc : IsCompact T := hs.image_of_continuousOn K.continuousOn_coords
    have hsym : ∀ p₁, ContinuousOn (fun x => (K.patch p₁).symm (patchPosition p₁ x)) T := fun p₁ =>
      (K.patch p₁).continuousOn_symm.comp (patchPosition p₁).continuous.continuousOn
        fun x hx => K.patchPosition_mem_target hx p₁
    obtain ⟨B, hB0, hB⟩ := exists_nearbyPair_lift_bound hη (K.centre p)
      (K := (fun x => (K.patch p).symm (patchPosition p x)) '' T ∪
        (fun x => (K.patch p').symm (patchPosition p' x)) '' T)
      ((hTc.image_of_continuousOn (hsym p)).union (hTc.image_of_continuousOn (hsym p')))
      (union_subset (image_subset_iff.2 fun x hx => K.symm_patchPosition_mem hx p)
        (image_subset_iff.2 fun x hx => hcen ▸ K.symm_patchPosition_mem hx p')) C'
    refine ⟨B, hB0, fun w _ _ σ' _ u hu' => ?_⟩
    rw [baseFamily_apply, offSeamValue]
    split_ifs with h
    · obtain ⟨hne', hwT⟩ := h
      rw [map_sub, map_sub, hu, hv, sub_zero, sub_zero] at hne'
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, map_sub, hu, hv, sub_zero,
        map_zero, Prod.mk_sub_mk]
      refine hB _ (Or.inl ⟨_, hwT, by simp [hu]⟩) _ (Or.inr ⟨_, hwT, by simp [hv, hpat]⟩)
        (fun h => hne' ((K.patch p).symm.injOn ?_ ?_ h)) _
        fun i => hC' w σ' (u i) (hu' i) hwT hne'
      · simpa [hu] using K.patchPosition_mem_target hwT p
      · simpa [hv, hpat] using K.patchPosition_mem_target hwT p'
    · simpa using hB0
  · rw [K.pairReading_offSeam hσ hσ₀ hb hu hv r (r * σ') σ' hw u, sub_self, abs_zero]
    rfl

end QuantisationTheory.BVBFV.ClusterLimit

end
