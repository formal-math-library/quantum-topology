import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.KnotColour
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.MeridianNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.PointRemoval

/-!
# The pairing of the complement of a knot in the sphere with the colours of the knot

The complement of a knot in space is that of the knot in the sphere without the pole, so its skein
module is the same. The pairing with the coloured core is a peripheral pairing on the shell about
the knot, its value at the empty link is the coloured Jones function, and adding any meridian
multiplies it by the eigenvalue.

## Main results

* `Canon.Knot.image_support_map_coreMeridian`
* `Canon.Knot.IsMeridianExtension.exists_coreMeridian_union`
* `Canon.Knot.sphereExteriorPairing_meridian`
* `Canon.Knot.exists_exteriorPairing`
-/

noncomputable section

open Set Function
open Canon.Skein (thickeningOrientation)
open Canon.Skein.Torus (threaded framedPoint toHeight)
open Canon.Skein.SpaceBracket (spaceBracket evalAt)
open Canon.SolidTorus (coreComplement coreShift isRadialProfile_id isRadialProfile_tubeProfile
  radialShift shell shellRadius tubeProfile cover)
open Canon.KnotPolynomial (exteriorPairing coreSkein coreMeridian meridianFlat collarPairing)
open scoped Manifold ContDiff Topology

namespace Canon

/-- The tangent vector `1` at a height. -/
lemma mfderiv_toHeight {h : ℝ} (hh : h ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ toHeight h ∧ mfderiv 𝓘(ℝ) 𝓘(ℝ) toHeight h (1 : ℝ) = (1 : ℝ) := by
  have he : (Subtype.val ∘ toHeight : ℝ → ℝ) =ᶠ[𝓝 h] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hh] with r hr using Skein.Torus.coe_toHeight hr
  have hs : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ toHeight h :=
    (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (contMDiffAt_id.congr_of_eventuallyEq he)
  refine ⟨hs, ?_⟩
  have hc := mfderiv_comp h (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq, mfderiv_id, Skein.Torus.differential_height] at hc
  exact (DFunLike.congr_fun hc (1 : ℝ)).symm

/-- The framed meridian of the thickened torus is carried by a map through the shell to the ring
of its profile. -/
lemma tangentMap_meridianFlat_support {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {H : Circle × ℂ → N}
    (hH : ∀ p : Circle × ℂ, p.2 ≠ 0 → MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) H p) :
    tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (H ∘ shell) '' meridianFlat.support =
      (fun w : ℂ => tangentMap 𝓘(ℝ, ℂ) (𝓡 3)
        (fun ζ : ℂ => H (1, (shellRadius (‖ζ‖ - 1 / 2) / ‖ζ‖) • ζ)) ⟨w, w⟩) ''
          Metric.sphere 0 1 := by
  have key : ∀ t : ℝ, tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) (H ∘ shell)
      (framedPoint 1 (0, 2 * Real.pi * t) (1 / 2)) =
      tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ : ℂ => H (1, (shellRadius (‖ζ‖ - 1 / 2) / ‖ζ‖) • ζ))
        ⟨(Circle.exp (2 * Real.pi * t) : ℂ), (Circle.exp (2 * Real.pi * t) : ℂ)⟩ := fun t => by
    set z : Torus := ((1 : Circle), Circle.exp (2 * Real.pi * t))
    set w : ℂ := (Circle.exp (2 * Real.pi * t) : ℂ)
    have hw : ‖w‖ = 1 := Circle.norm_coe _
    have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    set c : ℝ → Torus × openUnitInterval := fun r => (z, toHeight r)
    have hcd : HasMFDerivAt 𝓘(ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) c (1 / 2)
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)).prod
          (mfderiv 𝓘(ℝ) 𝓘(ℝ) toHeight (1 / 2))) :=
      (hasMFDerivAt_const z (1 / 2 : ℝ)).prodMk
        (((mfderiv_toHeight hhalf).1.mdifferentiableAt (by simp)).hasMFDerivAt)
    have hfp : framedPoint 1 (0, 2 * Real.pi * t) (1 / 2) =
        tangentMap 𝓘(ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) c ⟨1 / 2, (1 : ℝ)⟩ := by
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · simp [c, z, Skein.Torus.framedPoint_proj, Skein.Torus.angleMap, tangentMap]
      · show ((0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) =
          mfderiv 𝓘(ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) c (1 / 2) (1 : ℝ)
        rw [hcd.mfderiv]
        exact Prod.ext rfl (mfderiv_toHeight hhalf).2.symm
    set L0 : ℝ → Circle × ℂ := fun r => ((1 : Circle), shellRadius r • w)
    have hL0 : MDifferentiableAt 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) L0 (1 / 2) :=
      mdifferentiableAt_const.prodMk
        (((SolidTorus.contDiffAt_shellRadius hhalf).differentiableAt (by simp)).smul_const
          w).mdifferentiableAt
    have hsc : shell ∘ c =ᶠ[𝓝 (1 / 2)] L0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf] with r hr
      simp [shell, c, z, L0, w, Skein.Torus.coe_toHeight hr]
    have e1 : tangentMap (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) shell
        (framedPoint 1 (0, 2 * Real.pi * t) (1 / 2)) =
        tangentMap 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) L0 ⟨1 / 2, (1 : ℝ)⟩ := by
      rw [hfp, ← tangentMap_comp_at _ (SolidTorus.contMDiff_shell.mdifferentiableAt (by simp))
        hcd.mdifferentiableAt]
      simp only [tangentMap, hsc.mfderiv_eq]
      exact Bundle.TotalSpace.ext hsc.self_of_nhds HEq.rfl
    set ψ : ℂ → Circle × ℂ := fun ζ => ((1 : Circle), (shellRadius (‖ζ‖ - 1 / 2) / ‖ζ‖) • ζ)
    have hψ : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ψ w := by
      have hwne : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
      have hn : ContDiffAt ℝ ∞ (fun ζ : ℂ => ‖ζ‖) w := contDiffAt_norm ℝ hwne
      refine mdifferentiableAt_const.prodMk (DifferentiableAt.mdifferentiableAt ?_)
      exact ((((SolidTorus.contDiffAt_shellRadius (h := ‖w‖ - 1 / 2) (by rw [hw]; norm_num)).comp
        (f := fun ζ : ℂ => ‖ζ‖ - 1 / 2) w (hn.sub contDiffAt_const)).div hn
          (norm_ne_zero_iff.2 hwne)).smul contDiffAt_id).differentiableAt (by simp)
    have hray : HasFDerivAt (fun r : ℝ => (r + 1 / 2) • w)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight w) (1 / 2) :=
      ((hasFDerivAt_id (1 / 2 : ℝ)).add_const (1 / 2)).smul_const w
    have hψc : ψ ∘ (fun r : ℝ => (r + 1 / 2) • w) =ᶠ[𝓝 (1 / 2)] L0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hhalf] with r hr
      have hr' : 0 < r + 1 / 2 := by linarith [hr.1]
      simp only [comp_apply, ψ, L0, norm_smul, Real.norm_of_nonneg hr'.le, hw, mul_one,
        add_sub_cancel_right, smul_smul, div_mul_cancel₀ _ hr'.ne']
    have e2 : tangentMap 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ψ ⟨w, w⟩ =
        tangentMap 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) L0 ⟨1 / 2, (1 : ℝ)⟩ := by
      have hv : (⟨w, w⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) =
          tangentMap 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun r : ℝ => (r + 1 / 2) • w) ⟨1 / 2, (1 : ℝ)⟩ := by
        refine Bundle.TotalSpace.ext (by norm_num [tangentMap]) (heq_of_eq ?_)
        show w = mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun r : ℝ => (r + 1 / 2) • w) (1 / 2) (1 : ℝ)
        rw [mfderiv_eq_fderiv, hray.fderiv]
        exact (one_smul ℝ w).symm
      rw [hv, ← tangentMap_comp_at _
        (by rw [show (1 / 2 + 1 / 2 : ℝ) • w = w by norm_num]; exact hψ)
        hray.differentiableAt.mdifferentiableAt]
      simp only [tangentMap, hψc.mfderiv_eq]
      exact Bundle.TotalSpace.ext hψc.self_of_nhds HEq.rfl
    have hψ0 : (ψ w).2 ≠ 0 := by
      simp only [ψ, hw]
      refine smul_ne_zero (div_ne_zero (SolidTorus.shellRadius_pos (by norm_num)).ne' one_ne_zero)
        (norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero))
    rw [tangentMap_comp_at _ (hH _ (SolidTorus.shell_snd_ne_zero _))
        (SolidTorus.contMDiff_shell.mdifferentiableAt (by simp)), e1, ← e2,
      ← tangentMap_comp_at _ (hH _ hψ0) hψ]
    rfl
  have hline : ∀ t : ℝ, (0 : ℝ × ℝ) + t • ((2 * Real.pi * ((0 : ℤ) : ℝ),
      2 * Real.pi * ((1 : ℤ) : ℝ)) : ℝ × ℝ) = (0, 2 * Real.pi * t) := fun t => by
    simp [mul_comm]
  have hsupp : meridianFlat.support =
      range fun t : ℝ => framedPoint 1 (0, 2 * Real.pi * t) (1 / 2) := by
    rw [meridianFlat, Skein.Torus.flatLift_curve, Skein.Torus.support_angleLink,
      Skein.Torus.iUnion_fin_one]
    simp only [hline]
  rw [hsupp, ← range_comp]
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), (key t).symm⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨w.arg / (2 * Real.pi), (key _).trans ?_⟩
    have e : (Circle.exp (2 * Real.pi * (w.arg / (2 * Real.pi))) : ℂ) = w := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I w, hw]
      simp
    rw [e]

namespace Knot

variable {K : Knot} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)

include hτ hi ho hcore in
/-- A tube in space about a knot is a smooth tube in the sphere. -/
lemma isSmoothTube_toSphereThree : K.IsSmoothTube (toSphereThree ∘ τ) := by
  refine ⟨isOpenEmbedding_toSphereThree.comp
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hτ.continuous hi ?_),
    contMDiff_toSphereThree.comp hτ, fun p => ?_, ?_⟩
  · exact IsOpenMap.of_nhds_le fun p => (map_nhds_and_contMDiffAt_invFunOn isOpen_univ
      hτ.contMDiffOn hi.injOn (mem_univ p) (ho p).bijective).1.ge
  · rw [mfderiv_comp p (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (hτ.mdifferentiableAt (by simp))]
    exact (mfderiv_toSphereThree_injective _).comp (ho.injective_mfderiv p)
  · show range (toSphereThree ∘ fun z => τ (z, 0)) = toSphereThree '' K.1.image
    rw [range_comp, hcore]

/-- The complement of a knot in space inside that in the sphere. -/
def complementInclusion (x : coreComplement τ) : K.sphereComplement :=
  ⟨toSphereThree x, fun ⟨y, hy, e⟩ => (SolidTorus.mem_coreComplement hτ.continuous).1 x.2
    (by rw [hcore, ← toSphereThree_injective e]; exact hy)⟩

lemma contMDiff_complementInclusion :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (complementInclusion hτ hcore) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_toSphereThree.comp contMDiff_subtype_val)

lemma complementInclusion_injective : Injective (complementInclusion hτ hcore) := fun _ _ e =>
  Subtype.ext (toSphereThree_injective (congrArg Subtype.val e))

lemma isOrientationPreserving_complementInclusion :
    IsOrientationPreserving ((standardOrientation 3).restrict (coreComplement τ))
      K.complementOrientation (complementInclusion hτ hcore) :=
  IsOrientationPreserving.codRestrict (contMDiff_toSphereThree.comp contMDiff_subtype_val)
    (fun x => (preservesOrientationAt_toSphereThree _).comp
      ((standardOrientation 3).isOrientationPreserving_restrict _ x)
      (contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))) _ _

lemma range_complementInclusion : range (complementInclusion hτ hcore) =
    {(⟨SphereThree.northPole, K.1.northPole_notMem_sphereImage⟩ : K.sphereComplement)}ᶜ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ h
    exact toSphereThree_ne_northPole _ (congrArg Subtype.val (mem_singleton_iff.1 h))
  · intro hx
    have hne : (x : SphereThree) ≠ SphereThree.northPole := fun h => hx (Subtype.ext h)
    refine ⟨⟨ofSphereThree x, (SolidTorus.mem_coreComplement hτ.continuous).2 ?_⟩,
      Subtype.ext (toSphereThree_ofSphereThree hne)⟩
    rw [hcore]
    exact fun h => x.2 ⟨_, h, toSphereThree_ofSphereThree hne⟩

/-- The small meridian of the core, carried into the sphere, is the small meridian ring of the
tube. -/
theorem image_support_map_coreMeridian {ε : ℝ} (hε : 0 < ε) :
    tangentMap (𝓡 3) (𝓡 3) Subtype.val '' ((coreMeridian hτ hi ho hε).map
      (contMDiff_complementInclusion hτ hcore) (complementInclusion_injective hτ hcore)
      (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv).support =
      ringSupport (smallMeridianRing (toSphereThree ∘ τ) ε) := by
  have hp := isRadialProfile_tubeProfile.const_mul hε
  set H : Circle × ℂ → SphereThree :=
    (toSphereThree ∘ τ) ∘ radialShift fun r => ε * tubeProfile r
  have hH : ∀ p : Circle × ℂ, p.2 ≠ 0 →
      MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) H p := fun p hp0 =>
    ((contMDiff_toSphereThree.comp hτ).mdifferentiableAt (by simp)).comp p
      ((SolidTorus.contMDiffAt_radialShift hp hp0).mdifferentiableAt (by simp))
  rw [FramedLink.support_map, show (coreMeridian hτ hi ho hε).support =
      _ from FramedLink.support_map _ _ _ _,
    image_image, image_image]
  refine Eq.trans (image_congr fun v _ => ?_) ((tangentMap_meridianFlat_support hH).trans
    (ringSupport_congr fun ζ hζ => ?_))
  · rw [← tangentMap_comp_at v ((contMDiff_complementInclusion hτ hcore).mdifferentiableAt (by
        simp))
        ((SolidTorus.contMDiff_coreShift hτ hi hp).mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
        (((contMDiff_complementInclusion hτ hcore).comp (SolidTorus.contMDiff_coreShift hτ hi
            hp)).mdifferentiableAt (by simp))]
    rfl
  · have hne := ne_zero_of_mem_ringDomain hζ
    have hs := SolidTorus.shellRadius_pos (mem_Ioo_sub_half hζ.1 hζ.2)
    show (toSphereThree ∘ τ) _ = (toSphereThree ∘ τ) _
    refine congrArg (toSphereThree ∘ τ) (Prod.ext rfl ?_)
    show (_ / ‖(shellRadius (‖ζ‖ - 1 / 2) / ‖ζ‖) • ζ‖) • _ • ζ = _
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs (norm_pos_iff.2 hne)).le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne), smul_smul, meridianProfile]
    congr 1
    exact div_mul_div_cancel₀ hs.ne'

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The skein modules of the complement of a knot in space and in the sphere. -/
def complementSkeinEquiv :
    SkeinModule ((standardOrientation 3).restrict (coreComplement τ)) R A ≃ₗ[R]
      SkeinModule K.complementOrientation R A :=
  LinearEquiv.ofBijective
    (SkeinModule.map R A (contMDiff_complementInclusion hτ hcore)
      (complementInclusion_injective hτ hcore)
      (isOrientationPreserving_complementInclusion hτ hcore))
    (SkeinModule.bijective_map_of_range_eq_compl_singleton finrank_euclideanSpace_fin
      (contMDiff_complementInclusion hτ hcore) (complementInclusion_injective hτ hcore)
      (isOrientationPreserving_complementInclusion hτ hcore)
      (range_complementInclusion hτ hcore))

/-- The pairing of the complement of a knot in the sphere with the colours of the core of a tube
in space. -/
def sphereExteriorPairing : SkeinModule K.complementOrientation R A →ₗ[R] ℤ → R :=
  exteriorPairing hτ hi ho (spaceBracket A) ∘ₗ (complementSkeinEquiv hτ hcore A).symm.toLinearMap

/-- The skein of the shell about a knot in the skein module of its complement in the sphere. -/
def shellSkein :
    SkeinAlgebra Skein.Torus.orientation R A →ₗ[R] SkeinModule K.complementOrientation R A :=
  (complementSkeinEquiv hτ hcore A).toLinearMap ∘ₗ coreSkein hτ hi ho

/-- On the shell the pairing is the collar pairing of the tube. -/
theorem sphereExteriorPairing_shellSkein (y : SkeinAlgebra Skein.Torus.orientation R A) :
    sphereExteriorPairing hτ hi ho hcore A (shellSkein hτ hi ho hcore A y) =
      collarPairing (spaceBracket A ∘ₗ SkeinModule.map R A (hτ.comp SolidTorus.contMDiff_tube)
        (hi.comp SolidTorus.tube_injective)
        (KnotPolynomial.isOrientationPreserving_comp_tube hτ ho)) y := by
  refine Eq.trans ?_ (KnotPolynomial.exteriorPairing_coreSkein hτ hi ho (spaceBracket A) y)
  simp [sphereExteriorPairing, shellSkein]

include hτ hi ho hcore in
/-- In the complement read in space a meridian extension is a link with a nearer meridian of the
core. -/
theorem IsMeridianExtension.exists_coreMeridian_union {L U : FramedLink (𝓡 3) K.sphereComplement}
    (h : K.IsMeridianExtension L U) :
    ∃ (L' V : FramedLink (𝓡 3) (coreComplement τ)) (ε : ℝ) (hε : 0 < ε),
      (∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → τ p ∉ Subtype.val '' L'.image) ∧
      (coreMeridian hτ hi ho hε).IsDisjointUnion L' V ∧
      L.IsIsotopic (L'.map (contMDiff_complementInclusion hτ hcore)
        (complementInclusion_injective hτ hcore)
        (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv) ∧
      U.IsIsotopic (V.map (contMDiff_complementInclusion hτ hcore)
        (complementInclusion_injective hτ hcore)
        (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv) := by
  have hg := isSmoothTube_toSphereThree hτ hi ho hcore
  set j := complementInclusion hτ hcore
  have hjs := contMDiff_complementInclusion hτ hcore
  have hji := complementInclusion_injective hτ hcore
  have hjo := isOrientationPreserving_complementInclusion hτ hcore
  obtain ⟨η, hη, hL, hnormal⟩ := h.exists_isIsotopic_small hg
  -- the link moves off the pole along a compact track
  obtain ⟨L', hL'⟩ := Skein.exists_map_isIsotopic hjs hji hjo
    (range_complementInclusion hτ hcore) finrank_euclideanSpace_fin L
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1⟩ :=
    FramedLink.isIsotopic_iff_isotopyStep.1 (Relation.EqvGen.symm _ _ hL')
  set C : Set K.sphereComplement :=
    ⋃ i, (fun p : ℝ × ℝ => (Φ i p).proj) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hC : IsCompact C := isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
    ((Bundle.contMDiff_proj (IB := 𝓡 3) (n := ∞)
      (TangentSpace (𝓡 3) : K.sphereComplement → Type _)).comp (hΦ i)).continuous
  obtain ⟨η', hη', hC'⟩ := hg.exists_thin_notMem (hC.image continuous_subtype_val).isClosed
    (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  set ε := min η η'
  have hε : 0 < ε := lt_min hη hη'
  have htrack : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i t, (Φ i (s, t)).proj ∈ C := fun s hs i t => by
    obtain ⟨u, hu, e'⟩ := ((hb s).periodic i).exists_mem_Ico₀ one_pos t
    exact mem_iUnion.2 ⟨i, (s, u), ⟨hs, Ico_subset_Icc_self hu⟩,
      (congrArg Bundle.TotalSpace.proj e').symm⟩
  have hmer : ∀ p : Circle × ℂ, ‖p.2‖ ≤ ε → τ p ∉ Subtype.val '' L'.image := by
    rintro p hp ⟨x, hx, e'⟩
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨k, rfl⟩ := e.surjective i
    refine hC' p (hp.trans (min_le_right _ _))
      ⟨j (L'.band (e k) t).proj, ?_, congrArg toSphereThree e'⟩
    have hij := h1 k (if r k then -t else t)
    have htt : (if r k then -(if r k then -t else t) else if r k then -t else t) = t := by
      split_ifs <;> simp
    rw [htt] at hij
    have := congrArg Bundle.TotalSpace.proj hij
    exact Eq.subst (motive := (· ∈ C)) this (htrack 1 ⟨zero_le_one, le_rfl⟩ _ _)
  obtain ⟨U', hU', hiso⟩ := hnormal ε hε (min_le_left _ _)
  -- the small meridian comes from the shell
  set m := coreMeridian hτ hi ho hε
  have hmring : tangentMap (𝓡 3) (𝓡 3) Subtype.val ''
      (m.map hjs hji hjo.injective_mfderiv).support =
      ringSupport (smallMeridianRing (toSphereThree ∘ τ) ε) :=
    image_support_map_coreMeridian hτ hi ho hcore hε
  have hmC : ∀ x ∈ (m.map hjs hji hjo.injective_mfderiv).image, x ∉ C := by
    intro x hx hxC
    rw [FramedLink.image_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [m, coreMeridian, FramedLink.image_map] at hy
    obtain ⟨q, -, rfl⟩ := hy
    refine hC' (radialShift (fun r => ε * tubeProfile r) (shell q)) ?_ ⟨_, hxC, rfl⟩
    obtain ⟨ρ, hρ, e'⟩ := SolidTorus.exists_norm_radialShift_shell
      (isRadialProfile_tubeProfile.const_mul hε) q
    rw [e']
    exact (mul_le_of_le_one_right hε.le (SolidTorus.tubeProfile_lt_one ρ).le).trans (min_le_right _
        _)
  have hm0 : ∀ x ∈ (m.map hjs hji hjo.injective_mfderiv).image, x ∉ L.image := fun x hx hxL => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hxL
    exact hmC _ hx (congrArg Bundle.TotalSpace.proj (h0 i t) ▸ htrack 0 ⟨le_rfl, zero_le_one⟩ i t)
  have hd : Disjoint m.image L'.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨q, -, rfl⟩ := (show x ∈ _ '' _ by
      simpa only [m, coreMeridian, FramedLink.image_map] using hx)
    obtain ⟨ρ, hρ, e'⟩ := SolidTorus.exists_norm_radialShift_shell
      (isRadialProfile_tubeProfile.const_mul hε) q
    exact hmer _ (e' ▸ (mul_le_of_le_one_right hε.le (SolidTorus.tubeProfile_lt_one ρ).le))
      ⟨_, hx', rfl⟩
  -- the isotopy of the link beside the meridian
  set U'' := (m.union L' hd).map hjs hji hjo.injective_mfderiv
  have hfam := FramedLink.isSmoothFamily_const (m.map hjs hji hjo.injective_mfderiv)
  have hfamL : FramedLink.IsSmoothFamily fun i (p : ℝ × ℝ) =>
      Φ i (Real.smoothTransition p.1, p.2) :=
    ⟨fun i => (hΦ i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      contDiff_snd).contMDiff, fun s => hb (Real.smoothTransition s)⟩
  have hdis : ∀ s, Disjoint (hfam.member s).image (hfamL.member s).image := fun s => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx'
    refine hmC _ ?_ (htrack _ ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ i t)
    obtain ⟨a, b, hab⟩ := FramedLink.mem_image.1 hx
    exact FramedLink.mem_image.2 ⟨a, b, hab⟩
  have hmem : ∀ s, ((hfam.append hfamL hdis).member s).support =
      (m.map hjs hji hjo.injective_mfderiv).support ∪
        ⋃ i, range fun t => Φ i (Real.smoothTransition s, t) := fun s => by
    ext v
    simp only [FramedLink.support, mem_iUnion, mem_union, mem_range]
    let u : _ → ℝ × ℝ → _ := fun i p => (m.map hjs hji hjo.injective_mfderiv).band i p.2
    let u' : _ → ℝ × ℝ → _ := fun i p => Φ i (Real.smoothTransition p.1, p.2)
    constructor
    · rintro ⟨i, t, rfl⟩
      change Fin (m.numComponents + L.numComponents) at i
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, t, (congrFun (Fin.append_left u u' i) (s, t)).symm⟩
      | right i => exact .inr ⟨i, t, (congrFun (Fin.append_right u u' i) (s, t)).symm⟩
    · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
      · exact ⟨Fin.castAdd _ i, t, congrFun (Fin.append_left u u' i) (s, t)⟩
      · exact ⟨Fin.natAdd _ i, t, congrFun (Fin.append_right u u' i) (s, t)⟩
  have hUU : U.IsIsotopic U'' := by
    refine hiso.trans _ _ _ (.trans _ ((hfam.append hfamL hdis).member 0) _
      (FramedLink.isIsotopic_of_support_eq ?_) (.trans _ _ _ (hfam.append hfamL hdis).isIsotopic
        (FramedLink.isIsotopic_of_support_eq ?_)))
    · refine K.injective_tangentMap_val.image_injective (hU'.trans ?_)
      rw [hmem, image_union, hmring]
      congr 2
      simp only [FramedLink.support, Real.smoothTransition.zero]
      exact iUnion_congr fun i => congrArg range (funext fun t => (h0 i t).symm)
    · rw [hmem, show U''.support = _ from FramedLink.support_map _ hjs hji hjo.injective_mfderiv,
        FramedLink.support_union, image_union,
        ← FramedLink.support_map m hjs hji hjo.injective_mfderiv,
        ← FramedLink.support_map L' hjs hji hjo.injective_mfderiv]
      congr 1
      simp only [FramedLink.support, Real.smoothTransition.one]
      ext v
      simp only [mem_iUnion, mem_range]
      constructor
      · rintro ⟨i, t, rfl⟩
        exact ⟨e i, if r i then -t else t, (h1 i t).symm⟩
      · rintro ⟨i, t, rfl⟩
        obtain ⟨i, rfl⟩ := e.surjective i
        refine ⟨i, if r i then -t else t, (h1 i _).trans ?_⟩
        congr 1
        split_ifs <;> simp
  exact ⟨L', m.union L' hd, ε, hε, hmer, FramedLink.isDisjointUnion_union m L' hd,
    Relation.EqvGen.symm _ _ hL', hUU⟩

/-- Adding a meridian of the knot multiplies the pairing by its eigenvalue. -/
theorem sphereExteriorPairing_meridian {L U : FramedLink (𝓡 3) K.sphereComplement}
    (h : K.IsMeridianExtension L U) (n : ℤ) :
    sphereExteriorPairing hτ hi ho hcore A (SkeinModule.mk _ R A U) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) *
        sphereExteriorPairing hτ hi ho hcore A (SkeinModule.mk _ R A L) n := by
  obtain ⟨L', W, ε, hε, hmer, hW, hL', hU'⟩ := h.exists_coreMeridian_union hτ hi ho hcore
  have hjs := contMDiff_complementInclusion hτ hcore
  have hji := complementInclusion_injective hτ hcore
  have hjo := isOrientationPreserving_complementInclusion hτ hcore
  have hval : ∀ (V : FramedLink (𝓡 3) (coreComplement τ)),
      sphereExteriorPairing hτ hi ho hcore A
        (SkeinModule.mk _ R A (V.map hjs hji hjo.injective_mfderiv)) =
      exteriorPairing hτ hi ho (spaceBracket A) (SkeinModule.mk _ R A V) := fun V => by
    rw [sphereExteriorPairing, LinearMap.comp_apply]
    refine congrArg (exteriorPairing hτ hi ho (spaceBracket A)) ?_
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    exact (SkeinModule.map_mk (R := R) (A := A) hjs hji hjo V).symm
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hU', SkeinModule.mk_eq_mk_of_isIsotopic hL', hval, hval]
  exact KnotPolynomial.exteriorPairing_meridian hτ hi ho _ hε hmer hW n

omit hcore in
include hτ hi ho in
/-- If the bracket of the coloured core of a tube is a given function of the colour, so is the
collar pairing at the empty link. -/
theorem collarPairing_one_tube {f : ℤ → R}
    (hf : ∀ n, KnotPolynomial.colourSign n * spaceBracket A (SkeinModule.map R A hτ hi ho
      (LensSpace.shellMap R A (KnotPolynomial.coreElement A (n - 1)))) = f n) (n : ℤ) :
    collarPairing (spaceBracket A ∘ₗ SkeinModule.map R A (hτ.comp SolidTorus.contMDiff_tube)
      (hi.comp SolidTorus.tube_injective)
      (KnotPolynomial.isOrientationPreserving_comp_tube hτ ho)) 1 n = f n := by
  rw [KnotPolynomial.collarPairing_one, ← hf n, LinearMap.comp_apply]
  congr 2
  set x := KnotPolynomial.coreElement A (n - 1)
  rw [← SkeinModule.map_map_apply (k := τ ∘ SolidTorus.tube) rfl SolidTorus.contMDiff_tube
    SolidTorus.tube_injective SolidTorus.isOrientationPreserving_tube hτ hi ho]
  refine congrArg (SkeinModule.map R A hτ hi ho) ?_
  conv_rhs => rw [← mul_one x, SolidTorus.shellMap_mul]
  exact (LinearMap.congr_fun (SkeinModule.union₂_flip_mk_empty _ _ _ _ _ _ _) _).symm

/-- A knot has a pairing of the skein module of its complement that restricts to a peripheral
pairing on a shell about it, is the coloured Jones function at the empty link and multiplies by
the eigenvalue when a meridian is added. -/
theorem exists_exteriorPairing (K : Knot) : ∃ (Φ : SkeinAlgebra Skein.Torus.orientation R A
      →ₗ[R] ℤ → R) (θ : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
      SkeinModule K.complementOrientation R A)
    (Ψ : SkeinModule K.complementOrientation R A →ₗ[R] ℤ → R),
    KnotPolynomial.IsPeripheralPairing Φ ∧ (∀ y, Ψ (θ y) = Φ y) ∧
    (∀ L U, K.IsMeridianExtension L U → ∀ n, Ψ (SkeinModule.mk _ R A U) n =
      -(((A ^ (2 * n) : Rˣ) : R) + ((A ^ (-(2 * n)) : Rˣ) : R)) *
        Ψ (SkeinModule.mk _ R A L) n) ∧
    ∀ D : LinkDiagram, D.Represents K.1 → ∀ n, Φ 1 n = evalAt A (D.coloredJones n) := by
  obtain ⟨τ, hτ, hi, ho, hrange, -, hval⟩ := KnotPolynomial.exists_colouredTube A K.2
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  have hcore : range (fun z : Circle => τ (z, 0)) = K.1.image := by
    rw [hrange i₀]
    exact subset_antisymm (subset_iUnion (fun i => range (K.1.curve i)) i₀)
      (iUnion_subset fun i => by rw [Subsingleton.elim i i₀])
  refine ⟨_, shellSkein hτ hi ho hcore A, sphereExteriorPairing hτ hi ho hcore A,
    KnotPolynomial.isPeripheralPairing_collarPairing _,
    sphereExteriorPairing_shellSkein hτ hi ho hcore A,
    fun L U h n => sphereExteriorPairing_meridian hτ hi ho hcore A h n,
    fun D hD => collarPairing_one_tube hτ hi ho A (hval D hD)⟩

end Knot

end Canon

end
