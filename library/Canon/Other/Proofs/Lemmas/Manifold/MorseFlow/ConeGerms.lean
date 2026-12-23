import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeCoordinates
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Diffeomorphisms of punctured space commuting with the dilations and carrying given germs

A germ `P` of a parametrisation of space, with `P (t + z₀, z') = exp t • P (z₀, z')`, is in the
coordinates of `Cone.coneCoord` a germ of a parametrisation of the plane together with a shift of
the height. Finitely many such germs on distinct rays are carried to any others with the same
orientations by one diffeomorphism of punctured space commuting with the dilations.

## Main results

* `Cone.exists_scalingDiffeo_germs`.
-/

noncomputable section

open Set Function Filter Real Module
open scoped Manifold ContDiff Topology

namespace Canon.Cone

/-- Germs of smooth functions at finitely many points extend to one function with compact
support. -/
theorem exists_contDiff_eventuallyEq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {x : ι → E} (hx : Injective x)
    {ℓ : ι → E → ℝ} {U : ι → Set E} (hU : ∀ i, IsOpen (U i)) (hxU : ∀ i, x i ∈ U i)
    (hℓ : ∀ i, ContDiffOn ℝ ∞ (ℓ i) (U i)) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ i, f =ᶠ[𝓝 (x i)] ℓ i := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨V, hV, hdisj⟩ := (finite_univ.image x).t2_separation
  have hball : ∀ i, ∃ ε > 0, Metric.closedBall (x i) ε ⊆ U i ∩ V (x i) := fun i =>
    Metric.nhds_basis_closedBall.mem_iff.1
      (((hU i).inter (hV (x i)).2).mem_nhds ⟨hxU i, (hV (x i)).1⟩)
  choose ε hε hsub using hball
  let χ : ∀ i, ContDiffBump (x i) := fun i => ⟨ε i / 2, ε i, half_pos (hε i), by linarith [hε i]⟩
  have hterm : ∀ i, ContDiff ℝ ∞ fun z => χ i z * ℓ i z := fun i =>
    contDiff_iff_contDiffAt.2 fun z => by
      by_cases hz : z ∈ U i
      · exact (χ i).contDiffAt.mul ((hℓ i).contDiffAt ((hU i).mem_nhds hz))
      · have hz' : z ∉ tsupport (χ i) := fun h => hz (hsub i (by rwa [(χ i).tsupport_eq] at h)).1
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz'] with w hw
        simp [hw]
  have hzero : ∀ i, ∀ z, z ∉ Metric.closedBall (x i) (ε i) → χ i z * ℓ i z = 0 := fun i z hz => by
    have : z ∉ tsupport (χ i) := by rwa [(χ i).tsupport_eq]
    simp [image_eq_zero_of_notMem_tsupport this]
  refine ⟨fun z => ∑ i, χ i z * ℓ i z, ContDiff.sum fun i _ => hterm i, ?_, fun i => ?_⟩
  · refine HasCompactSupport.intro
      (isCompact_iUnion fun i => isCompact_closedBall (x i) (ε i)) fun z hz => ?_
    exact Finset.sum_eq_zero fun i _ => hzero i z fun h => hz (mem_iUnion.2 ⟨i, h⟩)
  · filter_upwards [Metric.closedBall_mem_nhds (x i) (half_pos (hε i))] with z hz
    rw [Finset.sum_eq_single i (fun j _ hji => hzero j z fun h => ?_) (by simp),
      (χ i).one_of_mem_closedBall hz, one_mul]
    exact (hdisj ⟨j, trivial, rfl⟩ ⟨i, trivial, rfl⟩ (fun e => hji (hx e))).le_bot
      ⟨(hsub j h).2, (hsub i (Metric.closedBall_subset_closedBall (by linarith [hε i]) hz)).2⟩

/-- The second coordinate reversed. -/
def reflectPlane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (LinearIsometryEquiv.piLpCongrRight 2
    (![LinearIsometryEquiv.refl ℝ ℝ, LinearIsometryEquiv.neg ℝ] :
      Fin 2 → ℝ ≃ₗᵢ[ℝ] ℝ)).toContinuousLinearEquiv

/-- Reversing a coordinate of the plane has determinant `-1`. -/
theorem det_reflectPlane :
    LinearMap.det (reflectPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, reflectPlane]

/-- On the plane a map preserves an orientation exactly when the determinant of its derivative is
positive. -/
theorem preservesOrientationAt_plane_iff {j : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p)
        (ManifoldOrientation.ofVectorSpace p) j x ↔
      0 < LinearMap.det (fderiv ℝ j x).toLinearMap := by
  unfold PreservesOrientationAt differential
  rw [mfderiv_eq_fderiv]
  exact preservesOrientation_self_iff_det_pos _ _

/-- Two linear maps preserving the same pair of orientations of one space have determinants of one
sign. -/
theorem det_mul_det_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : E →ₗ[ℝ] E} {p q : Orientation ℝ E (Fin (finrank ℝ E))}
    (hA : PreservesOrientation A p q) (hB : PreservesOrientation B p q) :
    0 < LinearMap.det A * LinearMap.det B := by
  rcases Orientation.eq_or_eq_neg q p (Fintype.card_fin _) with rfl | rfl
  · exact mul_pos ((preservesOrientation_self_iff_det_pos _ _).1 hA)
      ((preservesOrientation_self_iff_det_pos _ _).1 hB)
  · have hneg : ∀ {C : E →ₗ[ℝ] E}, PreservesOrientation C p (-p) → LinearMap.det C < 0 :=
      fun {C} hC => by
        refine lt_of_le_of_ne (not_lt.1 fun h => ?_) ?_
        · exact ((preservesOrientation_self_iff_det_pos C p).2 h).not_neg hC
        · exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective C hC.bijective)).ne_zero
    exact mul_pos_of_neg_of_neg (hneg hA) (hneg hB)

/-- The plane germ of a germ of space. -/
def planeGerm (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeProj (coneCoord (P (join (0, w))))

/-- The plane germ at the origin is read off the point. -/
theorem planeGerm_zero (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    planeGerm P 0 = planeProj (coneCoord (P 0)) := by
  rw [planeGerm, Prod.mk_zero_zero, map_zero]

/-- The height along the plane through the origin. -/
def heightGerm (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  coneCoord (P (join (0, w))) 0

/-- A germ of a parametrisation of space off the ray, commuting with translations of the height
and dilations. -/
structure IsConeGerm (P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ P 0
  mem_offRay : P 0 ∈ offRay
  eventually_eq : ∀ᶠ z in 𝓝 0, P z = exp (z 0) • P (join (0, planeProj z))

namespace IsConeGerm

variable {P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsConeGerm P)
include h

/-- In the coordinates the germ is the plane germ with the height shifted. -/
theorem coneCoord_eventuallyEq : (coneCoord ∘ P) =ᶠ[𝓝 0] fun z =>
    join (z 0 + heightGerm P (planeProj z), planeGerm P (planeProj z)) := by
  have hz0 : join ((0 : ℝ), planeProj (0 : EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [map_zero planeProj, Prod.mk_zero_zero, map_zero]
  have hc : ContinuousAt (fun z => P (join (0, planeProj z))) 0 := by
    refine ContinuousAt.comp (g := P) ?_
      (join.continuous.comp (continuous_const.prodMk planeProj.continuous)).continuousAt
    rw [hz0]
    exact h.isLocalDiffeomorphAt.contMDiffAt.continuousAt
  have hmem : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), P (join (0, planeProj z)) ∈ offRay :=
    hc.eventually (isOpen_offRay.mem_nhds (by
      change P (join (0, planeProj 0)) ∈ offRay
      rw [hz0]
      exact h.mem_offRay))
  filter_upwards [h.eventually_eq, hmem] with z hz hz'
  rw [comp_apply, hz, coneCoord_exp_smul _ hz', add_comm]
  rfl

/-- The height and the plane germ are smooth on a neighbourhood of the origin. -/
theorem exists_contDiffOn : ∃ V, IsOpen V ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ V ∧
    ContDiffOn ℝ ∞ (heightGerm P) V ∧ ContDiffOn ℝ ∞ (planeGerm P) V := by
  obtain ⟨Φ, h0, hΦ⟩ := h.isLocalDiffeomorphAt
  have hP : ContDiffOn ℝ ∞ P Φ.source :=
    contMDiffOn_iff_contDiffOn.1 (Φ.contMDiffOn_toFun.congr hΦ)
  set W := Φ.source ∩ P ⁻¹' offRay
  have hW : IsOpen W := hP.continuousOn.isOpen_inter_preimage Φ.open_source isOpen_offRay
  have hc : ContDiffOn ℝ ∞ (coneCoord ∘ P) W := fun z hz =>
    ((contDiffAt_coneCoord hz.2).comp z
      (hP.contDiffAt (Φ.open_source.mem_nhds hz.1))).contDiffWithinAt
  have hj : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => join ((0 : ℝ), w) :=
    join.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcw : ContDiffOn ℝ ∞ (fun w => coneCoord (P (join ((0 : ℝ), w))))
      ((fun w : EuclideanSpace ℝ (Fin 2) => join ((0 : ℝ), w)) ⁻¹' W) :=
    hc.comp hj.contDiffOn fun _ hw => hw
  refine ⟨_, hW.preimage hj.continuous, ?_,
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hcw,
    planeProj.contDiff.comp_contDiffOn hcw⟩
  change join ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ∈ W
  rw [Prod.mk_zero_zero, map_zero]
  exact ⟨h0, h.mem_offRay⟩

/-- The height is smooth about the origin. -/
theorem contDiffAt_heightGerm : ContDiffAt ℝ ∞ (heightGerm P) 0 := by
  obtain ⟨V, hV, h0, hh, -⟩ := h.exists_contDiffOn
  exact hh.contDiffAt (hV.mem_nhds h0)

/-- The plane germ is smooth about the origin. -/
theorem contDiffAt_planeGerm : ContDiffAt ℝ ∞ (planeGerm P) 0 := by
  obtain ⟨V, hV, h0, -, hp⟩ := h.exists_contDiffOn
  exact hp.contDiffAt (hV.mem_nhds h0)

/-- The derivative in the coordinates: the determinant is that of the plane germ, which is
therefore invertible. -/
theorem det_fderiv_planeGerm :
    LinearMap.det (fderiv ℝ (coneCoord ∘ P) 0).toLinearMap =
      LinearMap.det (fderiv ℝ (planeGerm P) 0).toLinearMap ∧
    Bijective (fderiv ℝ (planeGerm P) 0) := by
  set A := fderiv ℝ (heightGerm P) 0
  set J := fderiv ℝ (planeGerm P) 0
  have h0 : planeProj (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero _
  have hA : HasFDerivAt (heightGerm P) A (planeProj 0) := by
    rw [h0]; exact (h.contDiffAt_heightGerm.differentiableAt (by simp)).hasFDerivAt
  have hJ : HasFDerivAt (planeGerm P) J (planeProj 0) := by
    rw [h0]; exact (h.contDiffAt_planeGerm.differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt (coneCoord ∘ P)
      (join.comp (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) + A.comp planeProj).prod
        (J.comp planeProj))) 0 :=
    (join.hasFDerivAt.comp 0 ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt).add
      (hA.comp 0 planeProj.hasFDerivAt)).prodMk
      (hJ.comp 0 planeProj.hasFDerivAt))).congr_of_eventuallyEq
      h.coneCoord_eventuallyEq
  have hdet : LinearMap.det (fderiv ℝ (coneCoord ∘ P) 0).toLinearMap =
      LinearMap.det J.toLinearMap := by
    rw [hD.fderiv,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    have e0 : planeProj (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
      ext l; fin_cases l <;> simp
    have e1 : planeProj (EuclideanSpace.single 1 (1 : ℝ)) = EuclideanSpace.single 0 1 := by
      ext l; fin_cases l <;> simp
    have e2 : planeProj (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 1 1 := by
      ext l; fin_cases l <;> simp
    simp [LinearMap.toMatrix_apply, e0, e1, e2]
  refine ⟨hdet, ?_⟩
  have hb : Bijective (fderiv ℝ (coneCoord ∘ P) 0) := by
    have := bijective_differential (n := ∞)
      (h.isLocalDiffeomorphAt.comp (g := coneCoord)
        (hg := isLocalDiffeomorphAt_coneCoord h.mem_offRay)) (by simp)
    unfold differential at this
    rwa [mfderiv_eq_fderiv] at this
  have hne : LinearMap.det J.toLinearMap ≠ 0 := by
    rw [← hdet]
    exact (LinearEquiv.isUnit_det'
      (LinearEquiv.ofBijective (fderiv ℝ (coneCoord ∘ P) 0).toLinearMap hb)).ne_zero
  have hker : LinearMap.ker J.toLinearMap = ⊥ :=
    not_not.1 fun hk => hne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hk)
  exact ⟨LinearMap.ker_eq_bot.1 hker,
    LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker)⟩

/-- The plane germ is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_planeGerm :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (planeGerm P) 0 := by
  obtain ⟨V, hV, h0, -, hp⟩ := h.exists_contDiffOn
  exact isLocalDiffeomorphAt_of_bijective_mfderiv hV hp.contMDiffOn h0
    (by rw [mfderiv_eq_fderiv]; exact h.det_fderiv_planeGerm.2)

end IsConeGerm

/-- Finitely many germs on distinct rays off the given one are carried to others, with the same
orientations, by a diffeomorphism of punctured space commuting with positive dilations. -/
theorem exists_scalingDiffeo_germs {ι : Type*} [Finite ι]
    {P Q : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hP : ∀ i, IsConeGerm (P i)) (hQ : ∀ i, IsConeGerm (Q i))
    (hPd : Injective fun i => planeProj (coneCoord (P i 0)))
    (hQd : Injective fun i => planeProj (coneCoord (Q i 0)))
    (hor : ∀ i, ∃ o, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o)
        (standardOrientation 3) (P i) 0 ∧
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o)
        (standardOrientation 3) (Q i) 0) :
    ∃ G G' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      LeftInverse G' G ∧ LeftInverse G G' ∧ G 0 = 0 ∧
      (∀ t y, G (exp t • y) = exp t • G y) ∧
      (∀ y, y ≠ 0 → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G y ∧
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G' y ∧
        PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) G y) ∧
      ∀ i, ∀ᶠ z in 𝓝 0, G (P i z) = Q i z := by
  classical
  -- the orientations of the plane germs agree
  have hsign : ∀ i, 0 < LinearMap.det (fderiv ℝ (planeGerm (P i)) 0).toLinearMap *
      LinearMap.det (fderiv ℝ (planeGerm (Q i)) 0).toLinearMap := fun i => by
    obtain ⟨o, hoP, hoQ⟩ := hor i
    have hbij : ∀ z, Bijective (differential (𝓡 3) (𝓡 3) coneMap z) := fun z =>
      bijective_differential (isLocalDiffeomorph_coneMap z) (by simp)
    obtain ⟨κ, hκ⟩ : ∃ κ : Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))), ∀ z, PreservesOrientationAt
          (ManifoldOrientation.ofVectorSpace κ) (standardOrientation 3) coneMap z := by
      have hall : ∀ κ, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace κ)
          (standardOrientation 3) coneMap 0 → ∀ z, PreservesOrientationAt
            (ManifoldOrientation.ofVectorSpace κ) (standardOrientation 3) coneMap z :=
        fun κ hκ z => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
          (fun y _ => ((isLocalDiffeomorph_coneMap y).contMDiffAt).of_le (by simp))
          (fun y _ => hbij y) (mem_univ 0) hκ (mem_univ z)
      rcases preservesOrientationAt_or_neg (o := standardOrientation 3)
        (o' := standardOrientation 3) (hbij 0) with hp | hn
      · exact ⟨euclideanOrientation 3, hall _ hp⟩
      · refine ⟨-euclideanOrientation 3, hall _ ?_⟩
        have : ManifoldOrientation.ofVectorSpace (-euclideanOrientation 3) =
            -standardOrientation 3 := by ext x; rfl
        rw [this]
        exact preservesOrientationAt_neg_left_iff.2 hn
    have key : ∀ {R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, IsConeGerm R →
        PreservesOrientationAt (ManifoldOrientation.ofVectorSpace o) (standardOrientation 3) R 0 →
        PreservesOrientation (fderiv ℝ (coneCoord ∘ R) 0).toLinearMap o κ := fun {R} hR hRo => by
      have hl := hR.isLocalDiffeomorphAt.comp (g := coneCoord)
        (hg := isLocalDiffeomorphAt_coneCoord hR.mem_offRay)
      have he : coneMap ∘ (coneCoord ∘ R) =ᶠ[𝓝 0] R := by
        filter_upwards [hR.isLocalDiffeomorphAt.contMDiffAt.continuousAt.preimage_mem_nhds
          (isOpen_offRay.mem_nhds hR.mem_offRay)] with z hz
        exact coneMap_coneCoord hz
      have := (hκ ((coneCoord ∘ R) 0)).of_comp_left (hRo.congr he)
        ((isLocalDiffeomorph_coneMap _).contMDiffAt.mdifferentiableAt (by simp))
        (hl.contMDiffAt.mdifferentiableAt (by simp))
      unfold PreservesOrientationAt differential at this
      rwa [mfderiv_eq_fderiv] at this
    rw [← (hP i).det_fderiv_planeGerm.1, ← (hQ i).det_fderiv_planeGerm.1]
    exact det_mul_det_pos (key (hP i) hoP) (key (hQ i) hoQ)
  -- positive parametrisations of the plane about the feet
  let c : ι → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun i =>
    if 0 < LinearMap.det (fderiv ℝ (planeGerm (P i)) 0).toLinearMap then
      ContinuousLinearEquiv.refl ℝ _ else reflectPlane
  have hloc : ∀ {R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, IsConeGerm R → ∀ i,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (planeGerm R ∘ c i) 0 ∧
        LinearMap.det (fderiv ℝ (planeGerm R ∘ c i) 0).toLinearMap =
          LinearMap.det (fderiv ℝ (planeGerm R) 0).toLinearMap *
            LinearMap.det (c i : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap := fun {R} hR i => by
    refine ⟨((c i).toDiffeomorph.isLocalDiffeomorph 0).comp (K := 𝓡 2)
      (P := EuclideanSpace ℝ (Fin 2)) (g := planeGerm R) (hg := by
        change IsLocalDiffeomorphAt _ _ _ _ (c i 0)
        rw [map_zero]; exact hR.isLocalDiffeomorphAt_planeGerm), ?_⟩
    rw [ContinuousLinearEquiv.comp_right_fderiv, map_zero, ← LinearMap.det_comp]
    rfl
  have hc : ∀ i, 0 < LinearMap.det (fderiv ℝ (planeGerm (P i)) 0).toLinearMap *
      LinearMap.det (c i : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap := fun i => by
    by_cases hp : 0 < LinearMap.det (fderiv ℝ (planeGerm (P i)) 0).toLinearMap
    · simp only [c, if_pos hp]
      simpa using hp
    · simp only [c, if_neg hp, det_reflectPlane, mul_neg, mul_one, neg_pos]
      refine lt_of_le_of_ne (not_lt.1 hp) fun h0 => ?_
      have := hsign i
      rw [h0, zero_mul] at this
      exact lt_irrefl _ this
  have hcQ : ∀ i, 0 < LinearMap.det (fderiv ℝ (planeGerm (Q i)) 0).toLinearMap *
      LinearMap.det (c i : EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap := fun i => by
    have h1 := hc i
    have h2 := hsign i
    rcases lt_trichotomy (LinearMap.det (fderiv ℝ (planeGerm (P i)) 0).toLinearMap) 0 with h | h | h
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right h2 h.le) (neg_of_mul_pos_right h1 h.le)
    · simp [h] at h1
    · exact mul_pos (pos_of_mul_pos_right h2 h.le) (pos_of_mul_pos_right h1 h.le)
  obtain ⟨g, hg, hgerm⟩ := exists_isCompactlyIsotopicToId_germs (n := 2)
    (o := ManifoldOrientation.ofVectorSpace (euclideanOrientation 2)) le_rfl
    (p := euclideanOrientation 2) (j := fun i => planeGerm (P i) ∘ c i)
    (j' := fun i => planeGerm (Q i) ∘ c i) (fun i => (hloc (hP i) i).1) (fun i => (hloc (hQ i) i).1)
    (fun i => preservesOrientationAt_plane_iff.2 ((hloc (hP i) i).2.symm ▸ hc i))
    (fun i => preservesOrientationAt_plane_iff.2 ((hloc (hQ i) i).2.symm ▸ hcQ i))
    (fun a b e => hPd (by simpa only [comp_apply, map_zero, planeGerm_zero] using e))
    (fun a b e => hQd (by simpa only [comp_apply, map_zero, planeGerm_zero] using e))
  have hgerm' : ∀ i, g ∘ planeGerm (P i) =ᶠ[𝓝 0] planeGerm (Q i) := fun i => by
    have hm : Tendsto (c i).symm (𝓝 0) (𝓝 0) := by
      simpa using ((c i).symm.continuous.tendsto 0)
    filter_upwards [hm.eventually (hgerm i)] with w hw
    simpa using hw
  -- the shift
  have hℓ : ∀ i, ∃ U, IsOpen U ∧ planeGerm (P i) 0 ∈ U ∧ ContDiffOn ℝ ∞
      (fun q => heightGerm (Q i) ((hP i).isLocalDiffeomorphAt_planeGerm.localInverse q) -
        heightGerm (P i) ((hP i).isLocalDiffeomorphAt_planeGerm.localInverse q)) U := fun i => by
    set hl := (hP i).isLocalDiffeomorphAt_planeGerm
    obtain ⟨V₁, hV₁, h₁, hs₁, -⟩ := (hP i).exists_contDiffOn
    obtain ⟨V₂, hV₂, h₂, hs₂, -⟩ := (hQ i).exists_contDiffOn
    set L := hl.localInverse
    have hL : ContDiffOn ℝ ∞ L L.source := contMDiffOn_iff_contDiffOn.1 L.contMDiffOn_toFun
    have hL0 : L (planeGerm (P i) 0) = 0 := hl.localInverse_left_inv hl.localInverse_mem_target
    refine ⟨L.source ∩ L ⁻¹' (V₁ ∩ V₂),
      hL.continuousOn.isOpen_inter_preimage L.open_source (hV₁.inter hV₂),
      ⟨hl.localInverse_mem_source, by rw [mem_preimage, hL0]; exact ⟨h₁, h₂⟩⟩, ?_⟩
    exact (hs₂.comp (hL.mono inter_subset_left) fun q hq => hq.2.2).sub
      (hs₁.comp (hL.mono inter_subset_left) fun q hq => hq.2.1)
  choose U hUo hUm hUs using hℓ
  obtain ⟨f, hf, hfc, hfe⟩ := exists_contDiff_eventuallyEq
    (x := fun i => planeGerm (P i) 0)
    (fun a b e => hPd (by simpa only [planeGerm_zero] using e)) hUo hUm hUs
  obtain ⟨Φ, hΦ, hΦs, -, rfl, K, hK, hKfix⟩ := hg
  set g' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p => (Φ 1).symm p
  have hgg' : ∀ p, g' (Φ 1 p) = p := (Φ 1).symm_apply_apply
  have hg'g : ∀ p, Φ 1 (g' p) = p := (Φ 1).apply_symm_apply
  obtain ⟨R, hR⟩ := ((hK.union hfc).isBounded).subset_closedBall 0
  have houtK : ∀ p : EuclideanSpace ℝ (Fin 2), R < ‖p‖ → Φ 1 p = p ∧ f p = 0 := fun p hp => by
    have hpK : p ∉ K ∪ tsupport f := fun hh => by
      have := hR hh; rw [mem_closedBall_zero_iff] at this; linarith
    exact ⟨hKfix 1 p fun hh => hpK (.inl hh), image_eq_zero_of_notMem_tsupport fun hh =>
      hpK (.inr hh)⟩
  have hout' : ∀ p : EuclideanSpace ℝ (Fin 2), R < ‖p‖ → g' p = p ∧ -f (g' p) = 0 := fun p hp => by
    have e : g' p = p := by
      conv_lhs => rw [← (houtK p hp).1]
      exact hgg' p
    exact ⟨e, by rw [e, (houtK p hp).2, neg_zero]⟩
  have hgs : ContDiff ℝ ∞ (Φ 1) := contMDiff_iff_contDiff.1 (Φ 1).contMDiff
  have hg's : ContDiff ℝ ∞ g' := contMDiff_iff_contDiff.1 (Φ 1).symm.contMDiff
  have hl : ∀ y, y ≠ 0 → ∀ {a : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
      {b : EuclideanSpace ℝ (Fin 2) → ℝ} {a' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ a' → ContDiff ℝ ∞ b → (∀ p, a' (a p) = p) →
      (∀ p, a (a' p) = p) → (∀ p, R < ‖p‖ → a p = p ∧ b p = 0) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (rayExtend a b) y := by
    intro y hy a b a' ha ha' hb h1 h2 hsupp
    by_cases hyr : y ∈ offRay
    · let S : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
        { toFun := shear a b
          invFun := shear a' fun p => -b (a' p)
          left_inv := shear_shear h1
          right_inv := fun z => by simpa [h1] using shear_shear (f := fun p => -b (a' p)) h2 z
          contMDiff_toFun := (contDiff_shear ha hb).contMDiff
          contMDiff_invFun := (contDiff_shear ha' (hb.comp ha').neg).contMDiff }
      refine (((isLocalDiffeomorphAt_coneCoord hyr).comp (g := S)
        (hg := S.isLocalDiffeomorph _)).comp (g := coneMap)
        (hg := isLocalDiffeomorph_coneMap _)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_offRay.mem_nhds hyr] with v hv
      exact rayExtend_of_mem hv
    · exact ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph y).congr_of_eventuallyEq
        (rayExtend_eventuallyEq_id (fun p hp => (hsupp p hp).1) (fun p hp => (hsupp p hp).2)
          hyr hy)
  refine ⟨rayExtend (Φ 1) f, rayExtend g' fun p => -f (g' p), rayExtend_rayExtend hgg', ?_,
    rayExtend_of_notMem zero_notMem_offRay, rayExtend_exp_smul, fun y hy =>
      ⟨hl y hy hgs hg's hf hgg' hg'g houtK,
        hl y hy hg's hgs (hf.comp hg's).neg hg'g hgg' hout', ?_⟩, fun i => ?_⟩
  · intro y
    have := rayExtend_rayExtend (f := fun p => -f (g' p)) hg'g y
    simpa [hgg'] using this
  · have hd : ∀ v ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (rayExtend (Φ 1) f) v := fun v hv =>
      hl v hv hgs hg's hf hgg' hg'g houtK
    have hconn : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := by
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have he0 : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun e => by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    refine PreservesOrientationAt.of_isPreconnected hconn
      (fun v hv => (hd v hv).contMDiffAt.of_le (by simp))
      (fun v hv => bijective_differential (hd v hv) (by simp))
      (x := EuclideanSpace.single 2 1) he0 ?_ hy
    refine (preservesOrientationAt_id _).congr (rayExtend_eventuallyEq_id
      (fun p hp => (houtK p hp).1) (fun p hp => (houtK p hp).2) ?_ he0)
    simp [offRay]
  · set hlp := (hP i).isLocalDiffeomorphAt_planeGerm
    have hw : Tendsto (fun z : EuclideanSpace ℝ (Fin 3) => planeProj z) (𝓝 0) (𝓝 0) := by
      have := planeProj.continuous.tendsto (0 : EuclideanSpace ℝ (Fin 3))
      rwa [map_zero] at this
    have hj : Tendsto (fun z => planeGerm (P i) (planeProj z)) (𝓝 0)
        (𝓝 (planeGerm (P i) 0)) :=
      hlp.contMDiffAt.continuousAt.tendsto.comp hw
    have hPm : ∀ {R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}, IsConeGerm R →
        ∀ᶠ z in 𝓝 0, R z ∈ offRay := fun hR =>
      hR.isLocalDiffeomorphAt.contMDiffAt.continuousAt.preimage_mem_nhds
        (isOpen_offRay.mem_nhds hR.mem_offRay)
    filter_upwards [(hP i).coneCoord_eventuallyEq, (hQ i).coneCoord_eventuallyEq, hPm (hP i),
      hPm (hQ i), hw.eventually (hgerm' i), hj.eventually (hfe i),
      hw.eventually hlp.localInverse_eventuallyEq_left] with z hzP hzQ hmP hmQ hzg hzf hzl
    simp only [comp_apply] at hzP hzQ hzg hzl
    rw [id] at hzl
    have e : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), join q 0 = q.1 := fun q => rfl
    rw [rayExtend_of_mem hmP, hzP, shear, planeProj_join, e, hzg, hzf, hzl]
    conv_rhs => rw [← coneMap_coneCoord hmQ, hzQ]
    congr 3
    ring

end Canon.Cone
