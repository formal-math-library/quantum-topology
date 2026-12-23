import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationShell
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationWindow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SphereCoordinates
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding

/-!
# The window shifted along the dilation

The window of the shell scaled by a positive number is read in the complement of the unit circle
as the window itself after the rotation of the sphere about that circle. So a compact part of the
scaled window, off the places that reach the pole, is carried beside the circle by an isotopy of
space with compact end, compatibly with zero surgery and the projection of the shell.

## Main definitions

* `Canon.CircleSurgery.circleRotation`: the rotation of the sphere about the unit circle.

## Main results

* `Canon.CircleSurgery.exists_ambientIsotopy_shiftedWindow`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Real Canon.SphereThree

namespace Canon.CircleSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The rotation of the sphere that multiplies the second coordinate by a number of the circle. -/
def circleRotation (u : Circle) : SphereThree → SphereThree :=
  ofCoordMap fun p => (p.1, (u : ℂ) * p.2)

lemma coords_circleRotation (u : Circle) (q : SphereThree) :
    (circleRotation u q).zCoord = q.zCoord ∧ (circleRotation u q).wCoord = (u : ℂ) * q.wCoord := by
  refine Prod.ext_iff.1 (coords_ofCoordMap (F := fun p => (p.1, (u : ℂ) * p.2)) ?_)
  simp [normSq_coords]

lemma contMDiff_circleRotation (u : Circle) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (circleRotation u) := by
  refine contMDiffOn_univ.1 ?_
  exact contMDiffOn_ofCoordMap isOpen_univ
    (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn fun p _ h => by simpa using h

lemma circleRotation_injective (u : Circle) : Injective (circleRotation u) := fun p q h => by
  obtain ⟨h1, h2⟩ := coords_circleRotation u p
  obtain ⟨h1', h2'⟩ := coords_circleRotation u q
  rw [h] at h1 h2
  refine Subtype.ext ?_
  rw [← ofPair_coords p, ← ofPair_coords q, h1.symm.trans h1',
    mul_left_cancel₀ (Circle.coe_ne_zero u) (h2.symm.trans h2')]

/-- Zero surgery carries the rotation to the rotation of the circle factor. -/
lemma flatExterior_circleRotation (u : Circle) {q : SphereThree} (hq : q.wCoord ≠ 0) :
    flatExterior (circleRotation u q) = (u * (flatExterior q).1, (flatExterior q).2) := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective u
  obtain ⟨hz, hw⟩ := coords_circleRotation (Circle.exp a) q
  have hn : 0 < ‖q.wCoord‖ := norm_pos_iff.2 hq
  set t := q.wCoord.arg / (2 * π) with ht
  have hqw : q.wCoord = ‖q.wCoord‖ * Circle.exp (2 * π * t) := by
    rw [ht, mul_div_cancel₀ _ two_pi_pos.ne', Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hs : 2 * π * ((a + 2 * π * t) / (2 * π)) = a + 2 * π * t :=
    mul_div_cancel₀ _ two_pi_pos.ne'
  rw [flatExterior_of_coords (t := (a + 2 * π * t) / (2 * π)) hn hz (by
      rw [hw, hs, Circle.exp_add, Circle.coe_mul]
      nth_rw 1 [hqw]
      ring),
    flatExterior_of_coords hn rfl hqw, hs, Circle.exp_add]

/-- The projection carries a scaling to the rotation of the circle factor. -/
lemma shellProj_smul {c : ℝ} (hc : 0 < c) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    shellProj (c • v) = (Circle.exp (log c) * (shellProj v).1, (shellProj v).2) := by
  have hw : shellEquiv v ≠ 0 := (map_ne_zero_iff _ shellEquiv.injective).2 hv
  simp only [shellProj, map_smul, CircleProdSphere.quotientMap]
  refine Prod.ext ?_ ?_
  · show Circle.exp _ = _ * Circle.exp _
    rw [← Circle.exp_add, norm_smul, Real.norm_of_nonneg hc.le,
      log_mul hc.ne' (norm_ne_zero_iff.2 hw)]
  · show dite _ _ _ = dite _ _ _
    rw [dif_neg (smul_ne_zero hc.ne' hw), dif_neg hw]
    refine Subtype.ext ?_
    show ‖c • shellEquiv v‖⁻¹ • c • shellEquiv v = ‖shellEquiv v‖⁻¹ • shellEquiv v
    rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    field_simp

/-- The scaled window is positively embedded in space. -/
lemma isPositiveEmbedding_smul_boxShell {c : ℝ} (hc : 0 < c) :
    Skein.IsPositiveEmbedding (standardOrientation 3) fun x => c • boxShell x := by
  have hsm : ContDiff ℝ ∞ fun x => c • boxShell x := contDiff_boxShell.const_smul c
  have hd : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x => c • boxShell x) x := fun x =>
    (isLocalDiffeomorphAt_boxShell x).comp
      (hg := (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
        (Units.mk0 c hc.ne')).toDiffeomorph.isLocalDiffeomorph _)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hsm.contMDiff
    ((smul_right_injective E3 hc.ne').comp boxShell_injective) fun x => ?_
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => hsm.contMDiff.contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential (hd y) (by simp)) (mem_univ 0) ?_ (mem_univ x)
  have hsp : PreservesOrientationAt (standardOrientation 3) (ManifoldOrientation.sphere 3)
      toSphereThree (boxSpace 0) := preservesOrientationAt_toSphereThree _
  have hbox : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      boxSpace 0 := by
    show PreservesOrientation _ _ _
    rw [differential, mfderiv_eq_fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    convert det_fderiv_boxSpace using 2
    ext i j
    simp [LinearMap.toMatrix_apply]
  have hw := (flatExterior_boxSpace 0).1
  have hF := isLocalDiffeomorphAt_flatExterior hw
  have hT := isLocalDiffeomorphAt_toSphereThree (boxSpace 0)
  have hshell : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      boxShell 0 := by
    refine PreservesOrientationAt.of_comp_left
      (preservesOrientationAt_shellProj (boxShell_ne_zero 0)) ?_
      ((isLocalDiffeomorphAt_shellProj (boxShell_ne_zero 0)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_boxShell 0).mdifferentiableAt (by simp))
    refine PreservesOrientationAt.congr ?_ (f := (flatExterior ∘ toSphereThree) ∘ boxSpace)
      (.of_forall fun y => (flatExterior_boxSpace y).2.symm)
    exact ((preservesOrientationAt_flatExterior hw).comp hsp (hF.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp))).comp hbox ((hT.comp (hg := hF)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_boxSpace 0).mdifferentiableAt (by simp))
  refine PreservesOrientationAt.comp (f := boxShell) (g := fun v : E3 => c • v) ?_ hshell
    ((contDiff_id.const_smul c).contMDiff.mdifferentiableAt (n := ∞) (by simp))
    ((isLocalDiffeomorphAt_boxShell 0).mdifferentiableAt (by simp))
  show PreservesOrientation _ _ _
  rw [differential, mfderiv_eq_fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [show fderiv ℝ (fun v : E3 => c • v) (boxShell 0) = c • ContinuousLinearMap.id ℝ E3 from
    ((hasFDerivAt_id _).const_smul c).fderiv,
    show (c • ContinuousLinearMap.id ℝ E3).toLinearMap = c • LinearMap.id from rfl,
    LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hc _

/-- A point of the scaled window that the rotation beside the circle sends to the pole lies on the
upper axis, at a radius that is twice a power of the period. -/
private lemma eq_axis_of_eq_northPole {c : ℝ} (hc : 0 < c) {x : EuclideanSpace ℝ (Fin 3)}
    (h : circleRotation (Circle.exp (log c)) (toSphereThree (boxSpace x)) = SphereThree.northPole) :
    x 0 = 0 ∧ x 1 = 0 ∧ ∃ k : ℤ, ‖c • boxShell x‖ = 2 * exp (k * (2 * π)) := by
  have hflat := congrArg flatExterior h
  rw [flatExterior_circleRotation _ (flatExterior_boxSpace x).1, (flatExterior_boxSpace x).2,
    ← shellProj_smul hc (boxShell_ne_zero x), flatExterior_northPole] at hflat
  have h2 : (!₂[(0 : ℝ), 0, 2] : E3) ≠ 0 := fun h0 => by
    simpa using congrArg (fun q : E3 => q 2) h0
  obtain ⟨k, hk⟩ := (shellProj_eq_iff h2 (smul_ne_zero hc.ne' (boxShell_ne_zero x))).1 hflat.symm
  have e0 := congrArg (fun q : E3 => q 0) hk
  have e1 := congrArg (fun q : E3 => q 1) hk
  simp [boxShell, polarVec, sphereVec, windowPoint, hc.ne', exp_ne_zero] at e0 e1
  have hd : (1 + Complex.normSq ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) ≠ 0 := by
    linarith [Complex.normSq_nonneg ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)]
  refine ⟨e0.resolve_left hd, e1.resolve_left hd, k, ?_⟩
  rw [hk, norm_smul, Real.norm_of_nonneg (exp_pos _).le, mul_comm]
  congr 1
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Space is carried into itself by a positive embedding that fixes a neighbourhood of the compact
set and misses the point over the pole. -/
private lemma exists_avoiding {c : ℝ} (hc : 0 < c) {K : Set E3} (hK : IsCompact K)
    (hmer : ∀ x ∈ K, x 0 = 0 → 0 ≤ x 1 → ∀ k : ℤ, ‖c • boxShell x‖ ≠ 2 * exp (k * (2 * π))) :
    ∃ h : E3 → E3, Skein.IsPositiveEmbedding (standardOrientation 3) h ∧
      (∀ x ∈ K, h =ᶠ[𝓝 x] id) ∧
      ∀ y, circleRotation (Circle.exp (log c)) (toSphereThree (boxSpace (h y))) ≠
        SphereThree.northPole := by
  set u : Circle := Circle.exp (log c)
  set ρ : E3 → SphereThree := fun x => circleRotation u (toSphereThree (boxSpace x))
  -- a point of the compact set where the straightening is the identity
  set Kp := insert (!₂[1, 0, 0] : E3) K
  have hKp : IsCompact Kp := hK.insert _
  obtain ⟨R, hR, hKR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Kp, ∀ i, |x i| < R := by
    obtain ⟨R, hR⟩ := hKp.isBounded.exists_norm_le
    exact ⟨|R| + 1, by positivity, fun x hx i =>
      (PiLp.norm_apply_le x i).trans_lt (by linarith [hR x hx, le_abs_self R])⟩
  set S : E3 → E3 := fun y => Skein.boxMap R R (R⁻¹ • y)
  have hS : ∀ y : E3, (∀ i, |y i| < R) → S y = y := fun y hy => by
    simp only [S]
    rw [Skein.boxMap_of_mem fun i => by
      simpa [abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_lt_iff₀ hR] using hy i]
    ext i
    fin_cases i <;> simp [hR.ne']
  -- the point over the pole is carried out of sight
  obtain ⟨D, hDK, hD⟩ : ∃ D : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3,
      (∀ x ∈ Kp, D =ᶠ[𝓝 x] id) ∧ ∀ y, ρ (D (S y)) ≠ SphereThree.northPole := by
    by_cases hex : ∃ x₀, ρ x₀ = SphereThree.northPole
    swap
    · exact ⟨Diffeomorph.refl _ _ _, fun x _ => .rfl, fun y h => hex ⟨_, h⟩⟩
    obtain ⟨x₀, hx₀⟩ := hex
    obtain ⟨h00, h01, k, hk⟩ := eq_axis_of_eq_northPole hc hx₀
    set x₁ : E3 := !₂[0, 3 * R, x₀ 2]
    have hseg : ∀ z ∈ segment ℝ x₀ x₁, z 0 = 0 ∧ 0 ≤ z 1 ∧ z 2 = x₀ 2 := by
      rintro z ⟨a, b, -, hb, hab, rfl⟩
      refine ⟨by simp [x₁, h00], by simp [x₁, h01]; positivity, ?_⟩
      simp [x₁, ← add_mul, hab]
    have hdis : Disjoint (segment ℝ x₀ x₁) Kp := disjoint_left.2 fun z hz hm => by
      obtain ⟨e0, e1, e2⟩ := hseg z hz
      rcases hm with rfl | hm
      · simp at e0
      refine hmer z hm e0 e1 k ?_
      rw [← hk, norm_smul, norm_smul, norm_boxShell, norm_boxShell, e2]
    obtain ⟨δ, hδ, hdδ⟩ := hdis.exists_thickenings
      (by rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)) hKp.isClosed
    obtain ⟨g, ⟨Φ, -, -, -, hΦ, C, hC, hCU, hfix⟩, hgx⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
      isOpen_thickening ((convex_segment x₀ x₁).thickening δ).isPreconnected
      (self_subset_thickening hδ _ (left_mem_segment ℝ x₀ x₁))
      (self_subset_thickening hδ _ (right_mem_segment ℝ x₀ x₁))
    refine ⟨(Φ 1).symm, fun x hx => ?_, fun y h => ?_⟩
    · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hm =>
        disjoint_left.1 hdδ (hCU hm) (self_subset_thickening hδ _ hx)] with z hz
      conv_lhs => rw [← hfix 1 z hz]
      exact (Φ 1).symm_apply_apply z
    · have h0 : (Φ 1).symm (S y) = x₀ := (toSphereThree_injective.comp boxSpace_injective)
        (circleRotation_injective u (h.trans hx₀.symm))
      have h1 : S y = x₁ := by
        rw [← hgx, ← hΦ, ← h0, (Φ 1).apply_symm_apply]
      have hlt := (Skein.abs_boxMap_lt hR.ne' hR.ne' (R⁻¹ • y)).2.1
      rw [show Skein.boxMap R R (R⁻¹ • y) = x₁ from h1, abs_of_pos hR] at hlt
      simp [x₁, abs_of_pos hR] at hlt
  set h : E3 → E3 := D ∘ S
  have hSs : ContDiff ℝ ∞ S := (Skein.contDiff_boxMap R R).comp (contDiff_id.const_smul R⁻¹)
  have hh : ContDiff ℝ ∞ h := D.contDiff.comp hSs
  have hhK : ∀ x ∈ Kp, h =ᶠ[𝓝 x] id := fun x hx => by
    have hev : S =ᶠ[𝓝 x] id := by
      have ho : IsOpen {y : E3 | ∀ i, |y i| < R} := by
        simp only [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds (hKR x hx)] with y hy using hS y hy
    have hD' : ∀ᶠ y in 𝓝 x, D (S y) = S y :=
      hSs.continuous.continuousAt.eventually (by rw [hS x (hKR x hx)]; exact hDK x hx)
    filter_upwards [hev, hD'] with y hy hy'
    show D (S y) = y
    rw [hy', hy]
    rfl
  have hbij : ∀ x, Bijective (fderiv ℝ h x) := fun x => by
    have hSb : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ S x :=
      ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E3)
        (Units.mk0 R⁻¹ (inv_ne_zero hR.ne'))).toDiffeomorph.isLocalDiffeomorph x).comp
        (hg := isLocalDiffeomorphAt_of_injOn isOpen_univ
          (Skein.contDiff_boxMap R R).contMDiff.contMDiffOn
          (Skein.injective_boxMap hR.ne' hR.ne').injOn
          (fun y _ => by
            rw [mfderiv_eq_fderiv]; exact Skein.bijective_fderiv_boxMap hR.ne' hR.ne' y)
          (mem_univ _))
    rw [← mfderiv_eq_fderiv]
    exact bijective_differential (hSb.comp (hg := D.isLocalDiffeomorph _)) (by simp)
  have hp : (!₂[1, 0, 0] : E3) ∈ Kp := mem_insert _ _
  have hh' : Skein.IsPositiveEmbedding (standardOrientation 3) h :=
    Skein.isPositiveEmbedding_of_isOrientationPreserving hh.contMDiff
      (D.injective.comp ((Skein.injective_boxMap hR.ne' hR.ne').comp
        (smul_right_injective E3 (inv_ne_zero hR.ne')))) fun x => by
      refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun y _ => hh.contMDiff.contMDiffAt.of_le (by simp))
        (fun y _ => by rw [differential, mfderiv_eq_fderiv]; exact hbij y)
        (mem_univ (!₂[1, 0, 0] : E3)) ?_
        (mem_univ x)
      exact PreservesOrientationAt.congr (f := id) (isOrientationPreserving_id _ _)
        (hhK _ hp)
  exact ⟨h, hh', fun x hx => hhK x (mem_insert_of_mem _ hx), hD⟩

/-- A smooth injective map that zero surgery carries to the classes of a positively embedded part of
the scaled window is positively embedded. -/
private lemma isPositiveEmbedding_of_flatExterior_eq {c : ℝ} (hc : 0 < c) {h ρ : E3 → E3}
    (hφ : Skein.IsPositiveEmbedding (standardOrientation 3) fun x => c • boxShell (h x))
    (hρ : ContMDiff (𝓡 3) (𝓡 3) ∞ ρ) (hρi : Injective ρ)
    (hw : ∀ x, (toSphereThree (ρ x)).wCoord ≠ 0)
    (he : ∀ x, flatExterior (toSphereThree (ρ x)) = shellProj (c • boxShell (h x))) :
    Skein.IsPositiveEmbedding (standardOrientation 3) ρ := by
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hρ hρi fun x => ?_
  have hF := isLocalDiffeomorphAt_flatExterior (hw x)
  have hT := isLocalDiffeomorphAt_toSphereThree (ρ x)
  have hne := smul_ne_zero hc.ne' (boxShell_ne_zero (h x))
  have hsd : MDifferentiableAt (𝓡 3) (𝓡 3) shellProj (c • boxShell (h x)) :=
    (isLocalDiffeomorphAt_shellProj hne).mdifferentiableAt (by simp)
  have hleft : PreservesOrientationAt (standardOrientation 3) flatOrientation
      (flatExterior ∘ toSphereThree) (ρ x) :=
    (preservesOrientationAt_flatExterior (hw x)).comp (preservesOrientationAt_toSphereThree _)
      (hF.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp))
  have hcomp : PreservesOrientationAt (standardOrientation 3) flatOrientation
      (shellProj ∘ fun y => c • boxShell (h y)) x :=
    (preservesOrientationAt_shellProj hne).comp (f := fun y => c • boxShell (h y))
      (hφ.isOrientationPreserving x) hsd (hφ.2.1.mdifferentiableAt (by simp))
  refine PreservesOrientationAt.of_comp_left (g := flatExterior ∘ toSphereThree) hleft ?_
    ((hT.comp (hg := hF)).mdifferentiableAt (by simp)) (hρ.mdifferentiableAt (by simp))
  exact PreservesOrientationAt.congr hcomp (.of_forall fun y => he y)

/-- **The shifted window.** An isotopy of space with compact end leads a compact part of the
scaled window, off the half meridians of the spheres of radius twice a power of the period, beside
the unit circle to the points that zero surgery carries to the classes of the given ones. -/
theorem exists_ambientIsotopy_shiftedWindow {c : ℝ} (hc : 0 < c)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hmer : ∀ x ∈ K, x 0 = 0 → 0 ≤ x 1 → ∀ k : ℤ, ‖c • boxShell x‖ ≠ 2 * exp (k * (2 * π))) :
    ∃ A : AmbientIsotopy, A.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id ∧
      ∀ x ∈ K, (toSphereThree (A.toFun 1 (c • boxShell x))).wCoord ≠ 0 ∧
        flatExterior (toSphereThree (A.toFun 1 (c • boxShell x))) =
          shellProj (c • boxShell x) := by
  set u : Circle := Circle.exp (log c)
  set ρ : E3 → SphereThree := fun x => circleRotation u (toSphereThree (boxSpace x))
  have hρw : ∀ x, (ρ x).wCoord ≠ 0 := fun x => by
    rw [(coords_circleRotation u _).2]
    exact mul_ne_zero (Circle.coe_ne_zero u) (flatExterior_boxSpace x).1
  have hρe : ∀ x, flatExterior (ρ x) = shellProj (c • boxShell x) := fun x => by
    rw [flatExterior_circleRotation u (flatExterior_boxSpace x).1, (flatExterior_boxSpace x).2,
      shellProj_smul hc (boxShell_ne_zero x)]
  have hs := isPositiveEmbedding_smul_boxShell hc
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ ρ :=
    (contMDiff_circleRotation u).comp
      (contMDiff_toSphereThree.comp contDiff_boxSpace.contMDiff)
  obtain ⟨h, hh', hhK, hD⟩ := exists_avoiding hc hK hmer
  have hφ : Skein.IsPositiveEmbedding (standardOrientation 3)
      fun x => c • boxShell (h x) :=
    hh'.comp hs.2.1 hs.1.injective hs.isOrientationPreserving
  set ρ' : E3 → E3 := fun x => ofSphereThree (ρ (h x))
  have hρ's : ContMDiff (𝓡 3) (𝓡 3) ∞ ρ' :=
    contMDiffOn_ofSphereThree.comp_contMDiff (hsm.comp hh'.2.1) fun x => hD x
  have hρ'e : ∀ x, toSphereThree (ρ' x) = ρ (h x) := fun x => toSphereThree_ofSphereThree (hD x)
  have hρ'i : Injective ρ' := fun a b hab => hh'.1.injective
    (((circleRotation_injective u).comp (toSphereThree_injective.comp boxSpace_injective))
      (by rw [← hρ'e a, ← hρ'e b, hab] : ρ (h a) = ρ (h b)))
  have hρ' : Skein.IsPositiveEmbedding (standardOrientation 3) ρ' :=
    isPositiveEmbedding_of_flatExterior_eq hc hφ hρ's hρ'i (fun x => hρ'e x ▸ hρw (h x))
      fun x => by rw [hρ'e, hρe]
  obtain ⟨α, hα⟩ := exists_ambientIsotopy_eqOn_id hφ hK
  obtain ⟨β, hβ⟩ := exists_ambientIsotopy_eqOn_id hρ' hK
  obtain ⟨A, hA, hAe⟩ := (α.trans β.symm).exists_compactEnd_eqOn
    (hK.image hs.2.1.continuous)
  refine ⟨A, hA, fun x hx => ?_⟩
  have hx' : x ∈ K := hx
  have hhx : h x = x := (hhK x hx').self_of_nhds
  have e1 : α.toFun 1 (c • boxShell x) = x := by
    have := hα x hx'
    rwa [hhx] at this
  have e : A.toFun 1 (c • boxShell x) = ρ' x := by
    rw [hAe.self_of_nhdsSet (mem_image_of_mem _ hx)]
    show β.invFun 1 (α.toFun 1 _) = _
    rw [e1]
    exact (congrArg (β.invFun 1) (hβ x hx').symm).trans (β.left_inv 1 _)
  rw [e, hρ'e, hhx]
  exact ⟨hρw x, hρe x⟩

end Canon.CircleSurgery

end
