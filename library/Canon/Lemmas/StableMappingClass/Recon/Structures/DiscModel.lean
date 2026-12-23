/-
Diffeomorphisms putting parametrised discs into coordinates.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Coordinate
import Canon.Lemmas.StableMappingClass.Recon.Structures.Normalise
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discs in coordinates

Let disjoint parametrised planes lie in an oriented surface, with positive coordinates at their
centres.  For every small radius `r` a diffeomorphism isotopic to the identity fixes the centres
and reads on each disc of radius two, in the coordinate, as the plane squashed into the disc of
radius `r` without change of the differential at the centre.  So near the discs it is determined by
the coordinates and the radius.

## Main definitions

* `StableMappingClass.Recon.discSquash r`: the squash of the plane.
* `StableMappingClass.Recon.discModel o e`: the plane as `ℂ`, positively for a parametrisation.

## Main results

* `StableMappingClass.Recon.exists_isotopy_eqOn_discs`: the diffeomorphisms.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-! ### The squash -/

/-- The plane squashed into the disc of radius `r`, with the identity as differential at `0`. -/
def discSquash (r : ℝ) (z : Plane) : Plane :=
  r • OpenPartialHomeomorph.univUnitBall (r⁻¹ • z)

@[simp]
theorem discSquash_zero (r : ℝ) : discSquash r 0 = 0 := by
  simp [discSquash, OpenPartialHomeomorph.univUnitBall_apply_zero]

/-- The squash is smooth. -/
theorem contDiff_discSquash (r : ℝ) : ContDiff ℝ ∞ (discSquash r) :=
  (OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_const_smul r⁻¹)).const_smul r

variable {r : ℝ}

/-- The squash lands in the open disc of radius `r`. -/
theorem norm_discSquash_lt (hr : 0 < r) (z : Plane) : ‖discSquash r z‖ < r := by
  have h : OpenPartialHomeomorph.univUnitBall (r⁻¹ • z) ∈ ball (0 : Plane) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
  rw [discSquash, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 h)

/-- The squash is injective. -/
theorem injective_discSquash (hr : 0 < r) : Injective (discSquash r) := fun z w h => by
  have h1 := smul_right_injective Plane hr.ne' h
  exact smul_right_injective Plane (inv_ne_zero hr.ne')
    (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h1)

/-- The differential of the squash is injective. -/
theorem injective_fderiv_discSquash (hr : 0 < r) (z : Plane) :
    Injective (fderiv ℝ (discSquash r) z) := by
  let G : Plane → Plane := fun w => r • OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • w)
  have hmem : r⁻¹ • discSquash r z ∈ ball (0 : Plane) 1 := by
    rw [discSquash, inv_smul_smul₀ hr.ne']
    exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
  have hG : DifferentiableAt ℝ G (discSquash r z) :=
    ((((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds hmem)).comp _ (contDiff_const_smul r⁻¹).contDiffAt).const_smul
        r).differentiableAt (by simp)
  have hid : G ∘ discSquash r = id := funext fun w => by
    change r • OpenPartialHomeomorph.univUnitBall.symm (r⁻¹ • discSquash r w) = w
    rw [discSquash, inv_smul_smul₀ hr.ne',
      OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _), smul_inv_smul₀ hr.ne']
  have hc := fderiv_comp z hG ((contDiff_discSquash r).differentiable (by simp) z)
  rw [hid, fderiv_id] at hc
  exact LeftInverse.injective (g := fderiv ℝ G (discSquash r z)) fun v =>
    (DFunLike.congr_fun hc v).symm

/-- The differential of the squash at the origin is the identity. -/
theorem hasFDerivAt_discSquash_zero (hr : 0 < r) :
    HasFDerivAt (discSquash r) (ContinuousLinearMap.id ℝ Plane) 0 := by
  let f : Plane → ℝ := fun x => (√(1 + ‖x‖ ^ 2))⁻¹
  have hf : DifferentiableAt ℝ f (r⁻¹ • (0 : Plane)) :=
    ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity).inv
      fun x => by positivity).differentiable (n := ∞) (by simp)) _
  have hs : HasFDerivAt (fun x : Plane => r⁻¹ • x) (r⁻¹ • ContinuousLinearMap.id ℝ Plane) 0 :=
    (hasFDerivAt_id 0).const_smul r⁻¹
  have hu : HasFDerivAt (fun x => f x • x)
      (f (r⁻¹ • (0 : Plane)) • ContinuousLinearMap.id ℝ Plane +
        (fderiv ℝ f (r⁻¹ • 0)).smulRight (r⁻¹ • (0 : Plane))) (r⁻¹ • (0 : Plane)) :=
    hf.hasFDerivAt.smul (hasFDerivAt_id _)
  refine ((hu.comp 0 hs).const_smul r).congr_fderiv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  · ext v
    simp [f, smul_smul, mul_inv_cancel₀ hr.ne']
  · simp [discSquash, f, OpenPartialHomeomorph.univUnitBall_apply]

/-! ### The model -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  (o : Manifold.Orientation (𝓡 2) X)

/-- The plane as `ℂ`, so that a parametrisation read in it preserves orientation at the centre. -/
def discModel (e : Plane → X) : Plane ≃L[ℝ] ℂ :=
  if 0 < (((orientedModel o (e 0) : Plane →L[ℝ] ℂ).comp (planeDeriv e 0)).comp
      (planeToComplex.symm : ℂ →L[ℝ] Plane)).det then planeToComplex
  else planeToComplex.trans Complex.conjCLE

/-- The model preserves norms. -/
theorem norm_discModel (e : Plane → X) (z : Plane) : ‖discModel o e z‖ = ‖z‖ := by
  have h : ‖planeToComplex z‖ = ‖z‖ :=
    Complex.orthonormalBasisOneI.repr.symm.norm_map z
  rw [discModel]
  split_ifs
  · exact h
  · exact (Complex.norm_conj _).trans h

/-- The model takes the first basis vector to `1`. -/
theorem discModel_planeBasis (e : Plane → X) : discModel o e (planeBasis 0) = 1 := by
  have h : planeToComplex (planeBasis 0) = 1 := by
    simp [planeToComplex, planeBasis]
  rw [discModel]
  split_ifs
  · exact h
  · simp [h]

/-- In the model a parametrisation with bijective differential is positive at the centre. -/
theorem det_discModel_pos {e : Plane → X} (he : Bijective (planeDeriv e 0)) :
    0 < (((orientedModel o (e 0) : Plane →L[ℝ] ℂ).comp (planeDeriv e 0)).comp
      ((discModel o e).symm : ℂ →L[ℝ] Plane)).det := by
  set A : ℂ →L[ℝ] ℂ := ((orientedModel o (e 0) : Plane →L[ℝ] ℂ).comp (planeDeriv e 0)).comp
    (planeToComplex.symm : ℂ →L[ℝ] Plane) with hA
  rw [discModel]
  split_ifs with h
  · exact h
  · have hne : A.det ≠ 0 := (LinearEquiv.ofBijective A.toLinearMap
      ((orientedModel o (e 0)).bijective.comp (he.comp planeToComplex.symm.bijective))
        ).isUnit_det'.ne_zero
    have hcomp : ((orientedModel o (e 0) : Plane →L[ℝ] ℂ).comp (planeDeriv e 0)).comp
        ((planeToComplex.trans Complex.conjCLE).symm : ℂ →L[ℝ] Plane) =
          A.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      ext1 z
      rfl
    have hmul : (A.comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)).det =
        A.det * (Complex.conjCLE : ℂ →L[ℝ] ℂ).det := LinearMap.det_comp _ _
    rw [hcomp, hmul, show (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 from Complex.det_conjAe]
    have := hne.lt_of_le (not_lt.1 h)
    linarith

/-- A global embedding of the plane, positive at the origin, agrees on the disc of radius two
with the end of a supported family. -/
theorem exists_supportedFamily_eqOn_two {ψ : Plane → Plane} (hψ : ContDiff ℝ ∞ ψ)
    (hinj : Injective ψ) (hbij : ∀ z, Bijective (fderiv ℝ ψ z))
    (hdet : 0 < (fderiv ℝ ψ 0).det) :
    ∃ Θ : ℝ → Plane → Plane, Manifold.IsSupportedFamily univ Θ ∧
      ∀ z, ‖z‖ < 2 → Θ 1 z = ψ z := by
  let ψ₂ : Plane → Plane := fun w => (2 : ℝ)⁻¹ • ψ ((2 : ℝ) • w)
  have hψ₂ : ContDiff ℝ ∞ ψ₂ := (hψ.comp (contDiff_const_smul 2)).const_smul _
  have hd : ∀ w, fderiv ℝ ψ₂ w = fderiv ℝ ψ ((2 : ℝ) • w) := fun w => by
    have hs : HasFDerivAt (fun v : Plane => (2 : ℝ) • v)
        ((2 : ℝ) • ContinuousLinearMap.id ℝ Plane) w := (hasFDerivAt_id w).const_smul (2 : ℝ)
    have h : HasFDerivAt ψ₂ ((2 : ℝ)⁻¹ • (fderiv ℝ ψ ((2 : ℝ) • w)).comp
        ((2 : ℝ) • ContinuousLinearMap.id ℝ Plane)) w :=
      (((hψ.differentiable (by simp) ((2 : ℝ) • w)).hasFDerivAt).comp w hs).const_smul (2 : ℝ)⁻¹
    rw [h.fderiv]
    ext1 u
    simp [smul_smul]
  obtain ⟨Θ, ⟨hΘ, hΘ0, ⟨Θ', hΘ', hinv⟩, C, hC, -, hid⟩, hΘ1⟩ :=
    Manifold.exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _) hψ₂.contDiffOn
      (fun v _ w _ h => smul_right_injective Plane (two_ne_zero (α := ℝ))
        (hinj (smul_right_injective Plane (inv_ne_zero (two_ne_zero (α := ℝ))) h)))
      (fun w _ => (hd w).symm ▸ hbij _) (by rwa [hd, smul_zero])
  refine ⟨fun t z => (2 : ℝ) • Θ t ((2 : ℝ)⁻¹ • z),
    ⟨(hΘ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).const_smul _,
      fun z => by simp [hΘ0], ⟨fun t z => (2 : ℝ) • Θ' t ((2 : ℝ)⁻¹ • z),
        (hΘ'.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).const_smul _,
        fun t z => by simp [(hinv t _).1, (hinv t _).2]⟩,
      (fun w => (2 : ℝ) • w) '' C, hC.image (continuous_const_smul _), subset_univ _,
      fun t z hz => ?_⟩, fun z hz => ?_⟩
  · change (2 : ℝ) • Θ t ((2 : ℝ)⁻¹ • z) = z
    rw [hid t _ fun h => hz ⟨_, h, smul_inv_smul₀ two_ne_zero z⟩, smul_inv_smul₀ two_ne_zero]
  · have hw : (2 : ℝ)⁻¹ • z ∈ closedBall (0 : Plane) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    change (2 : ℝ) • Θ 1 ((2 : ℝ)⁻¹ • z) = ψ z
    rw [(eventually_nhdsSet_iff_forall.1 hΘ1 _ hw).self_of_nhds]
    simp [ψ₂]

variable [T2Space X]

/-- The isotopy putting one disc into a coordinate. -/
theorem exists_implanted_disc {e : Plane → X} (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (hei : Injective e) (hed : ∀ z, Bijective (planeDeriv e z)) {ξ : X → ℂ} {W : Set X}
    (hW : IsOpen W) (hξ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ξ W) (heW : e 0 ∈ W) (h0 : ξ (e 0) = 0)
    (hdet : 0 < (coordDeriv o ξ (e 0)).det) :
    ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ → ∃ F F' : ℝ × X → X,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F' ∧
      (∀ t x, F' (t, F (t, x)) = x ∧ F (t, F' (t, x)) = x) ∧ (∀ x, F (0, x) = x) ∧
      (∀ t, ∀ x ∉ range e, F (t, x) = x) ∧ F (1, e 0) = e 0 ∧
      ∀ z, ‖z‖ < 2 → F (1, e z) ∈ W ∧ ξ (F (1, e z)) = discModel o e (discSquash r z) := by
  obtain ⟨g, hg⟩ : ∃ g : Plane → ℂ, g = ξ ∘ e := ⟨_, rfl⟩
  have hS : IsOpen (e ⁻¹' W) := hW.preimage he.continuous
  have hgs : ∀ z ∈ e ⁻¹' W, ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ g z := fun z hz =>
    hg ▸ (hξ.contMDiffAt (hW.mem_nhds hz)).comp z (he z)
  -- the differential at the centre in the model
  set L : Plane ≃L[ℝ] ℂ := discModel o e with hL
  obtain ⟨A, hA⟩ : ∃ A : Plane →L[ℝ] ℂ, A = mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g 0 := ⟨_, rfl⟩
  have hAL : A.comp (L.symm : ℂ →L[ℝ] Plane) = (coordDeriv o ξ (e 0)).comp
      (((orientedModel o (e 0) : Plane →L[ℝ] ℂ).comp (planeDeriv e 0)).comp
        (L.symm : ℂ →L[ℝ] Plane)) := by
    rw [hA, hg, mfderiv_comp (0 : Plane)
      ((hξ.contMDiffAt (hW.mem_nhds heW)).mdifferentiableAt (by simp))
      (he.mdifferentiable (by simp) 0)]
    ext1 v
    exact (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ξ (e 0))
      ((orientedModel o (e 0)).symm_apply_apply _)).symm
  have hALpos : 0 < (A.comp (L.symm : ℂ →L[ℝ] Plane)).det := by
    rw [hAL]
    exact lt_of_lt_of_eq (mul_pos hdet (det_discModel_pos o (hed 0)))
      (LinearMap.det_comp _ _).symm
  have hAb : Bijective A := by
    have h : Bijective (A.comp (L.symm : ℂ →L[ℝ] Plane)) := by
      exact ((A.comp (L.symm : ℂ →L[ℝ] Plane)).toContinuousLinearEquivOfDetNeZero
        hALpos.ne').bijective
    exact (Function.Bijective.of_comp_iff A L.symm.bijective).1 h
  obtain ⟨Φ, hΦ0, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (f := g)
    (I := 𝓡 2) (J := 𝓘(ℝ, ℂ)) (x := (0 : Plane)) (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_of_mem (hS.mem_nhds heW) hgs) (hA ▸ hAb)
  have hg0 : Φ 0 = 0 := ((hΦ hΦ0).symm.trans (congrFun hg 0)).trans h0
  have h0t : (0 : ℂ) ∈ Φ.target := hg0 ▸ Φ.map_source hΦ0
  have hΦsymm0 : Φ.symm 0 = 0 := (congrArg Φ.symm hg0.symm).trans (Φ.left_inv hΦ0)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
    (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hS) 0
    ⟨h0t, show Φ.symm 0 ∈ e ⁻¹' W by rwa [hΦsymm0]⟩
  refine ⟨r₀, hr₀, fun r hr hrr₀ => ?_⟩
  -- the disc read in the parametrisation
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : Plane → Plane, ψ = fun z => Φ.symm (L (discSquash r z)) := ⟨_, rfl⟩
  have hin : ∀ z, L (discSquash r z) ∈ Φ.target ∧ Φ.symm (L (discSquash r z)) ∈ e ⁻¹' W :=
    fun z => hball (mem_ball_zero_iff.2 (by
      rw [hL, norm_discModel]
      exact (norm_discSquash_lt hr z).trans hrr₀))
  have hψmem : ∀ z, ψ z ∈ e ⁻¹' W := fun z => by rw [hψdef]; exact (hin z).2
  have hgψ : ∀ z, g (ψ z) = L (discSquash r z) := fun z => by
    rw [hψdef]
    exact (hΦ (Φ.map_target (hin z).1)).trans (Φ.right_inv (hin z).1)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_iff_contDiffAt.2 fun z => by
    rw [hψdef]
    exact contMDiffAt_iff_contDiffAt.1 ((Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (hin z).1)).comp z
        (L.contDiff.comp (contDiff_discSquash r)).contMDiff.contMDiffAt)
  have hψinj : Injective ψ := fun z w h =>
    injective_discSquash hr (L.injective ((hgψ z).symm.trans ((congrArg g h).trans (hgψ w))))
  have hchain : ∀ z, (fderiv ℝ g (ψ z)).comp (fderiv ℝ ψ z) =
      (L : Plane →L[ℝ] ℂ).comp (fderiv ℝ (discSquash r) z) := fun z => by
    have hgd : DifferentiableAt ℝ g (ψ z) :=
      (contMDiffAt_iff_contDiffAt.1 (hgs _ (hψmem z))).differentiableAt (by simp)
    rw [← fderiv_comp z hgd (hψ.differentiable (by simp) z),
      show g ∘ ψ = L ∘ discSquash r from funext hgψ, L.comp_fderiv]
  have hψd : ∀ z, Bijective (fderiv ℝ ψ z) := fun z => by
    have hi : Injective (fderiv ℝ ψ z) := fun v w h => by
      refine injective_fderiv_discSquash hr z (L.injective ?_)
      have hv := DFunLike.congr_fun (hchain z) v
      have hw := DFunLike.congr_fun (hchain z) w
      exact hv.symm.trans ((congrArg (fderiv ℝ g (ψ z)) h).trans hw)
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ ψ z).toLinearMap) hi⟩
  have hψ0 : ψ 0 = 0 := by
    rw [hψdef]
    change Φ.symm (L (discSquash r 0)) = 0
    rw [discSquash_zero, map_zero]
    exact hΦsymm0
  have hψdet : 0 < (fderiv ℝ ψ 0).det := by
    have h1 : A.comp (fderiv ℝ ψ 0) = (L : Plane →L[ℝ] ℂ) := by
      have h := hchain 0
      rw [hψ0, (hasFDerivAt_discSquash_zero hr).fderiv, ContinuousLinearMap.comp_id] at h
      rwa [hA, mfderiv_eq_fderiv]
    have h2 : (A.comp (L.symm : ℂ →L[ℝ] Plane)).comp
        (((L : Plane →L[ℝ] ℂ).comp (fderiv ℝ ψ 0)).comp (L.symm : ℂ →L[ℝ] Plane)) =
          ContinuousLinearMap.id ℝ ℂ := by
      ext1 v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        L.symm_apply_apply]
      exact (DFunLike.congr_fun h1 (L.symm v)).trans (L.apply_symm_apply v)
    have h3 : (((L : Plane →L[ℝ] ℂ).comp (fderiv ℝ ψ 0)).comp
        (L.symm : ℂ →L[ℝ] Plane)).det = (fderiv ℝ ψ 0).det :=
      LinearMap.det_conj (fderiv ℝ ψ 0 : Plane →ₗ[ℝ] Plane) L.toLinearEquiv
    have h4 := congrArg ContinuousLinearMap.det h2
    have h5 : ((A.comp (L.symm : ℂ →L[ℝ] Plane)).comp
        (((L : Plane →L[ℝ] ℂ).comp (fderiv ℝ ψ 0)).comp (L.symm : ℂ →L[ℝ] Plane))).det =
        (A.comp (L.symm : ℂ →L[ℝ] Plane)).det * (fderiv ℝ ψ 0).det :=
      (LinearMap.det_comp _ _).trans (congrArg _ h3)
    rw [h5] at h4
    have h6 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := LinearMap.det_id
    exact pos_of_mul_pos_right (h4.trans h6 ▸ one_pos) hALpos.le
  obtain ⟨Θ, ⟨hΘ, hΘ0, ⟨Θ', hΘ', hinv⟩, C, hC, -, hid⟩, hΘ1⟩ :=
    exists_supportedFamily_eqOn_two hψ hψinj hψd hψdet
  have hid' : ∀ t, ∀ z ∉ C, Θ' t z = z := fun t z hz => by
    conv_lhs => rw [← hid t z hz]
    exact (hinv t z).1
  have hloc : ∀ z ∈ (univ : Set Plane), IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡 2) ∞ e z := fun z _ =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w => he w) (hed z)
  have hei' : InjOn e univ := hei.injOn
  refine ⟨fun p => Manifold.implantOn e univ (fun z => Θ p.1 z) p.2,
    fun p => Manifold.implantOn e univ (fun z => Θ' p.1 z) p.2,
    Manifold.contMDiff_implantOn isOpen_univ hloc hei' hC (subset_univ _)
      (h := fun q => Θ q.1 q.2) hΘ hid fun _ _ _ => trivial,
    Manifold.contMDiff_implantOn isOpen_univ hloc hei' hC (subset_univ _)
      (h := fun q => Θ' q.1 q.2) hΘ' hid' fun _ _ _ => trivial,
    fun t x => ?_, fun x => ?_, fun t x hx => ?_, ?_, ?_⟩
  · by_cases hx : x ∈ e '' univ
    · obtain ⟨z, hz, rfl⟩ := hx
      simp only [Manifold.implantOn_apply hei' _ (mem_univ _), (hinv t z).1, (hinv t z).2,
        and_self]
    · simp only [Manifold.implantOn_of_notMem _ hx, and_self]
  · by_cases hx : x ∈ e '' univ
    · obtain ⟨z, hz, rfl⟩ := hx
      exact (Manifold.implantOn_apply hei' _ (mem_univ z)).trans (congrArg e (hΘ0 z))
    · exact Manifold.implantOn_of_notMem _ hx
  · exact Manifold.implantOn_of_notMem _ (by rwa [image_univ])
  · refine (Manifold.implantOn_apply hei' _ (mem_univ _)).trans (congrArg e ?_)
    rw [hΘ1 0 (by simp), hψ0]
  · intro z hz
    change Manifold.implantOn e univ (fun z => Θ 1 z) (e z) ∈ W ∧
      ξ (Manifold.implantOn e univ (fun z => Θ 1 z) (e z)) = L (discSquash r z)
    rw [Manifold.implantOn_apply hei' _ (mem_univ _), hΘ1 z hz]
    exact ⟨hψmem z, (congrFun hg (ψ z)).symm.trans (hgψ z)⟩

/-- **Discs in coordinates**: an isotopy from the identity whose end fixes the centres and reads
on each disc of radius two, in its coordinate, as the squash. -/
theorem exists_isotopy_eqOn_discs {ι : Type*} [Finite ι] {e : ι → Plane → X}
    (he : ∀ j, ContMDiff (𝓡 2) (𝓡 2) ∞ (e j)) (hei : ∀ j, Injective (e j))
    (hed : ∀ j z, Bijective (planeDeriv (e j) z))
    (hdis : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    {ξ : ι → X → ℂ} {W : ι → Set X} (hW : ∀ j, IsOpen (W j))
    (hξ : ∀ j, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (ξ j) (W j)) (heW : ∀ j, e j 0 ∈ W j)
    (h0 : ∀ j, ξ j (e j 0) = 0) (hdet : ∀ j, 0 < (coordDeriv o (ξ j) (e j 0)).det) :
    ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ → ∃ F F' : ℝ × X → X,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F' ∧
      (∀ t x, F' (t, F (t, x)) = x ∧ F (t, F' (t, x)) = x) ∧ (∀ x, F (0, x) = x) ∧
      (∀ j, F (1, e j 0) = e j 0) ∧
      ∀ j z, ‖z‖ < 2 →
        F (1, e j z) ∈ W j ∧ ξ j (F (1, e j z)) = discModel o (e j) (discSquash r z) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ r₀ > (0 : ℝ), ∀ r, 0 < r → r < r₀ → ∃ F F' : ℝ × X → X,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ F' ∧
      (∀ t x, F' (t, F (t, x)) = x ∧ F (t, F' (t, x)) = x) ∧ (∀ x, F (0, x) = x) ∧
      (∀ t x, (∀ j ∈ s, x ∉ range (e j)) → F (t, x) = x) ∧ (∀ j, F (1, e j 0) = e j 0) ∧
      ∀ j ∈ s, ∀ z, ‖z‖ < 2 →
        F (1, e j z) ∈ W j ∧ ξ j (F (1, e j z)) = discModel o (e j) (discSquash r z) by
    have := Fintype.ofFinite ι
    obtain ⟨r₀, hr₀, h⟩ := h Finset.univ
    refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
    obtain ⟨F, F', h1, h2, h3, h4, -, h5, h6⟩ := h r hr hrr
    exact ⟨F, F', h1, h2, h3, h4, h5, fun j => h6 j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun r _ _ => ⟨Prod.snd, Prod.snd, contMDiff_snd, contMDiff_snd,
      fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl,
      fun j hj => absurd hj (Finset.notMem_empty j)⟩⟩
  | @insert i s his ih =>
    obtain ⟨a, ha, ih⟩ := ih
    obtain ⟨b, hb, hi⟩ := exists_implanted_disc o (he i) (hei i) (hed i) (hW i) (hξ i) (heW i)
      (h0 i) (hdet i)
    refine ⟨min a b, lt_min ha hb, fun r hr hrr => ?_⟩
    obtain ⟨F, F', hF, hF', hinv, hF0, hout, hfix, heq⟩ := ih r hr (hrr.trans_le (min_le_left _ _))
    obtain ⟨G, G', hG, hG', hGinv, hG0, hGout, hGfix, hGeq⟩ :=
      hi r hr (hrr.trans_le (min_le_right _ _))
    have hsep : ∀ j, j ≠ i → ∀ z, e j z ∉ range (e i) := fun j hj z hz =>
      disjoint_left.1 (hdis hj) (mem_range_self z) hz
    -- the two supports are invariant
    have hFstay : ∀ t, ∀ x ∉ range (e i), F (t, x) ∉ range (e i) := fun t x hx hx' => by
      have h : F (t, F (t, x)) = F (t, x) := hout t _ fun j hj hxj =>
        disjoint_left.1 (hdis (show j ≠ i from fun h => his (h ▸ hj))) hxj hx'
      have h' : F (t, x) = x :=
        (hinv t _).1.symm.trans ((congrArg (fun y => F' (t, y)) h).trans (hinv t x).1)
      exact hx (h' ▸ hx')
    refine ⟨fun p => G (p.1, F p), fun p => F' (p.1, G' p),
      hG.comp (contMDiff_fst.prodMk hF), hF'.comp (contMDiff_fst.prodMk hG'),
      fun t x => ?_, fun x => ?_, fun t x hx => ?_, fun j => ?_, fun j hj => ?_⟩
    · simp only [(hGinv t _).1, (hGinv t _).2, (hinv t _).1, (hinv t _).2, and_self]
    · simp only [hF0, hG0]
    · change G (t, F (t, x)) = x
      rw [hout t x fun j hj => hx j (Finset.mem_insert_of_mem hj)]
      exact hGout t x (hx i (Finset.mem_insert_self i s))
    · change G (1, F (1, e j 0)) = e j 0
      rw [hfix j]
      by_cases hj : j = i
      · exact hj ▸ hGfix
      · exact hGout 1 _ (hsep j hj 0)
    · rcases Finset.mem_insert.1 hj with rfl | hjs
      · intro z hz
        simpa only [hout 1 (e j z) fun k hk =>
          disjoint_left.1 (hdis (show j ≠ k from fun h => his (h ▸ hk))) (mem_range_self z)]
          using hGeq z hz
      · have hji : j ≠ i := fun h => his (h ▸ hjs)
        intro z hz
        simpa only [hGout 1 _ (hFstay 1 _ (hsep j hji z))] using heq j hjs z hz

end StableMappingClass.Recon
