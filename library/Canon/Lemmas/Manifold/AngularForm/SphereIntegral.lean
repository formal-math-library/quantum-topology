/-
The integral over the unit sphere of a form with a radial weight.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.TopForm
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Manifold.Integral
import Canon.Manifold.Orientation.Sphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Polar coordinates and forms on the sphere

The form on the unit sphere whose value is the volume form weighted by the radial integral of
`ρ ^ n h (ρ v)` integrates to the integral of `h` over the whole space.

## Main results

* `AngularForm.integral_sphere_radial`: this identity.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace AngularForm

/-- The sign of a family of vectors for the orientation of a top form, times the value of the
form, is the absolute value. -/
theorem frameSign_rayOfNeZero_mul {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    [DecidableEq ι] (e : Basis ι ℝ V) (f : V [⋀^ι]→ₗ[ℝ] ℝ) (hf : f ≠ 0) (v : ι → V) :
    Manifold.frameSign (rayOfNeZero ℝ f hf) v * f v = |f v| := by
  by_cases h0 : f v = 0
  · rw [h0, mul_zero, abs_zero]
  have hd : e.det v ≠ 0 := fun h => h0 (by rw [f.eq_smul_basis_det e]; simp [h])
  obtain ⟨hli, hsp⟩ := (e.is_basis_iff_det).2 (isUnit_iff_ne_zero.2 hd)
  set b := Basis.mk hli hsp.ge with hb
  have hbv : ⇑b = v := Basis.coe_mk hli hsp.ge
  have key : ∀ b' : Basis ι ℝ V, ⇑b' = v →
      (b'.orientation = rayOfNeZero ℝ f hf ↔ 0 < f v) := fun b' hb' => by
    have := AlternatingMap.rayOfNeZero_eq_iff_mul_pos b' b'.det f b'.det_ne_zero hf
    rwa [b'.det_self, one_mul, hb'] at this
  unfold Manifold.frameSign
  split_ifs with h
  · obtain ⟨b', hb', ho⟩ := h
    rw [one_mul, abs_of_pos ((key b' hb').1 ho)]
  · have : ¬0 < f v := fun hp => h ⟨b, hbv, (key b hbv).2 hp⟩
    rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.1 this) h0)]

variable {n : ℕ}

/-- The coordinates of a vector with the first one last, as an equivalence of measurable spaces. -/
theorem exists_measurePreserving_tailHead :
    ∃ κ : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin n) × ℝ,
      MeasurePreserving κ volume ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume) ∧
        ∀ x, κ x = (WithLp.toLp 2 (fun i : Fin n => x i.succ), x 0) := by
  set κ₁ := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  set κ₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  set κ₃ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (MeasurableEquiv.toLp 2 (Fin n → ℝ))
  refine ⟨((κ₁.trans κ₂).trans κ₃).trans MeasurableEquiv.prodComm, ?_, fun x => ?_⟩
  · have h1 : MeasurePreserving κ₁ volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have h2 : MeasurePreserving κ₂ volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have h3 : MeasurePreserving κ₃ ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        ((volume : Measure ℝ).prod volume) :=
      (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin n))
    exact Measure.measurePreserving_swap.comp ((h3.comp h2).comp h1)
  · simp [κ₁, κ₂, κ₃, MeasurableEquiv.piFinSuccAbove, Fin.zero_succAbove,
      Fin.insertNthEquiv]
    rfl

/-- **Polar coordinates through a chart of the sphere.**  The integral over the cone on the image
of a parametrisation of a part of the sphere. -/
theorem integral_cone {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT : IsOpen T) (hg : ContDiffOn ℝ ∞ g T)
    (hg1 : ∀ y ∈ T, ‖g y‖ = 1) (hginj : InjOn g T) (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (hf : IntegrableOn f ((fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 • g p.1) ''
      (T ×ˢ Ioi 0))) :
    ∫ x in (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 • g p.1) '' (T ×ˢ Ioi 0), f x =
      ∫ y in T, |(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (g y) fun i => fderiv ℝ g y (EuclideanSpace.single i 1))| *
          ∫ ρ in Ioi (0 : ℝ), ρ ^ n * f (ρ • g y) := by
  obtain ⟨κ, hκ, hκv⟩ := exists_measurePreserving_tailHead (n := n)
  set τ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm : (Fin n → ℝ) →L[ℝ] _).comp
      (ContinuousLinearMap.pi fun i : Fin n => EuclideanSpace.proj (𝕜 := ℝ) i.succ) with hτ
  have hκτ : ∀ x, κ x = (τ x, x 0) := fun x => (hκv x).trans (Prod.ext rfl rfl)
  set Ψ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p => p.2 • g p.1 with hΨ
  set U : Set (EuclideanSpace ℝ (Fin (n + 1))) := κ ⁻¹' (T ×ˢ Ioi 0) with hU
  have hUm : MeasurableSet U := κ.measurable (hT.measurableSet.prod measurableSet_Ioi)
  set Φ' : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun x =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).smulRight (g (τ x)) +
      x 0 • (fderiv ℝ g (τ x)).comp τ with hΦ'
  have hder : ∀ x ∈ U, HasFDerivWithinAt (Ψ ∘ κ) (Φ' x) U x := by
    intro x hx
    have hxT : τ x ∈ T := by
      have := hx.1
      rwa [hκτ] at this
    have h1 : HasFDerivAt g (fderiv ℝ g (τ x)) (τ x) :=
      ((hg.contDiffAt (hT.mem_nhds hxT)).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt (x := x)).fun_smul
      (h1.comp x τ.hasFDerivAt)
    refine ((h2.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z => ?_)).hasFDerivWithinAt
    · rw [hΦ']
      exact add_comm _ _
    · simp [Ψ, hκτ]
  have hinj : InjOn (Ψ ∘ κ) U := by
    intro x hx x' hx' h
    refine κ.injective (Prod.ext ?_ ?_)
    all_goals
      have hn : (κ x).2 = (κ x').2 := by
        have := congrArg norm h
        simp only [Ψ, Function.comp_apply, norm_smul, hg1 _ hx.1, hg1 _ hx'.1, mul_one,
          Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < (κ x).2 from hx.2),
          abs_of_pos (show (0 : ℝ) < (κ x').2 from hx'.2)] at this
        exact this
    · refine hginj hx.1 hx'.1 ?_
      simp only [Ψ, Function.comp_apply, hn] at h
      exact smul_right_injective _ (ne_of_gt (show (0 : ℝ) < (κ x').2 from hx'.2)) h
    · exact hn
  have hdet : ∀ x ∈ U, (Φ' x).det = (x 0) ^ n *
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
        (Fin.cons (g (τ x)) fun i => fderiv ℝ g (τ x) (EuclideanSpace.single i 1)) := by
    intro x _
    set e := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    have h1 : e.det ((Φ' x).toLinearMap ∘ e) = (Φ' x).det := by
      rw [Basis.det_comp, e.det_self, mul_one]
    rw [← h1]
    set w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      Fin.cons (g (τ x)) fun i => fderiv ℝ g (τ x) (EuclideanSpace.single i 1) with hw
    have h2 : ((Φ' x).toLinearMap ∘ e) =
        fun j =>
          (Fin.cons (α := fun _ => ℝ) 1 (fun _ : Fin n => x 0) : Fin (n + 1) → ℝ) j • w j := by
      funext j
      simp only [Function.comp_apply, e, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, Φ', add_apply,
        ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply]
      refine Fin.cases ?_ (fun i => ?_) j
      · have hτ0 : τ (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
          ext i
          simp [τ]
        simp [hτ0, w]
      · have hτs : τ (EuclideanSpace.single i.succ (1 : ℝ)) = EuclideanSpace.single i 1 := by
          ext k
          simp [τ, PiLp.single_apply]
        simp [hτs, w]
    rw [h2]
    refine (e.det.toMultilinearMap.map_smul_univ _ w).trans ?_
    rw [Fin.prod_univ_succ]
    simp
  have himage : (Ψ ∘ κ) '' U = Ψ '' (T ×ˢ Ioi 0) := by
    rw [image_comp, hU, image_preimage_eq _ κ.surjective]
  rw [← himage, integral_image_eq_integral_abs_det_fderiv_smul volume hUm hder hinj]
  rw [← himage, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hUm hder hinj] at hf
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p =>
    |(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (g p.1) fun i => fderiv ℝ g p.1 (EuclideanSpace.single i 1))| *
        (p.2 ^ n * f (p.2 • g p.1)) with hF
  have hFx : ∀ x ∈ U, |(Φ' x).det| • f ((Ψ ∘ κ) x) = F (κ x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x 0 := by
      have := hx.2
      rwa [hκτ] at this
    rw [hdet x hx, abs_mul, abs_of_pos (pow_pos hx0 n), hκτ]
    simp only [F, Ψ, Function.comp_apply, hκτ, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun hUm hFx, hκ.setIntegral_preimage_emb κ.measurableEmbedding F]
  rw [integrableOn_congr_fun hFx hUm, show (fun x => F (κ x)) = F ∘ κ from rfl,
    hκ.integrableOn_comp_preimage κ.measurableEmbedding] at hf
  rw [setIntegral_prod F hf]
  refine setIntegral_congr_fun hT.measurableSet fun y _ => ?_
  simp only [F]
  exact integral_const_mul _ _

/-- **The integral over the sphere of a form with a radial weight.** -/
theorem integral_sphere_radial {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hc : Continuous h)
    (hs : HasCompactSupport h)
    {b : (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →
      TangentSpace (𝓡 n) v [⋀^Fin n]→L[ℝ] ℝ}
    (hb : ∀ v (η : Fin n → TangentSpace (𝓡 n) v), b v η =
      (∫ ρ in Ioi (0 : ℝ), ρ ^ n * h (ρ • (v : EuclideanSpace ℝ (Fin (n + 1))))) *
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
          (Fin.cons (v : EuclideanSpace ℝ (Fin (n + 1))) fun i => mvfderiv (𝓡 n)
            (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
              EuclideanSpace ℝ (Fin (n + 1))) v (η i))) :
    Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) b = ∫ x, h x := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 with hS
  have hm : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  set bb : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr hm) with hbb
  have hvol : bb.addHaar = volume := by
    rw [hbb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume
  set ρ := (Manifold.chartPartition (𝓡 n) S).1 with hρdef
  have hρ : ρ.IsSubordinate fun c => (chartAt (EuclideanSpace ℝ (Fin n)) c).source :=
    (Manifold.chartPartition (𝓡 n) S).2
  -- the direction of a nonzero vector
  set π : EuclideanSpace ℝ (Fin (n + 1)) → S := fun x =>
    if hx : x = 0 then ⟨EuclideanSpace.single 0 1, by simp [S]⟩
    else ⟨‖x‖⁻¹ • x, by simp [S, norm_smul, norm_ne_zero_iff.2 hx]⟩ with hπ
  have hπv : ∀ x, x ≠ 0 → (π x : EuclideanSpace ℝ (Fin (n + 1))) = ‖x‖⁻¹ • x := fun x hx => by
    simp [π, hx]
  have hπc : ContinuousOn π {0}ᶜ := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact ((continuousOn_id.norm.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
      continuousOn_id).congr fun x hx => hπv x hx
  have hπs : ∀ (v : S) (r : ℝ), 0 < r →
      π (r • (v : EuclideanSpace ℝ (Fin (n + 1)))) = v := fun v r hr => by
    have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := norm_eq_of_mem_sphere v
    have hne : r • (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
      smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))
    refine Subtype.ext ?_
    rw [hπv _ hne, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hr, smul_smul,
      inv_mul_cancel₀ hr.ne', one_smul]
  set f : S → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun c x => ρ c (π x) * h x with hf
  have hint : Integrable h := hc.integrable_of_hasCompactSupport hs
  have hfi : ∀ c, Integrable (f c) := fun c => by
    refine hint.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have h1 : AEStronglyMeasurable (f c) (volume.restrict {0}ᶜ) :=
        (((ρ c).contMDiff.continuous.comp_continuousOn hπc).mul
          hc.continuousOn).aestronglyMeasurable
          (measurableSet_singleton 0).compl
      rwa [restrict_compl_singleton] at h1
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg c _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one c _)
  have hterm : ∀ c : S, (∫ y in (extChartAt (𝓡 n) c).target,
      (ρ c ((extChartAt (𝓡 n) c).symm y) * Manifold.frameSign
          ((Manifold.sphereOrientation n).toFun ((extChartAt (𝓡 n) c).symm y)) (fun j =>
            tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm y)
              ((extChartAt (𝓡 n) c).symm y) (bb j))) •
        b ((extChartAt (𝓡 n) c).symm y) (fun j =>
          tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm y)
            ((extChartAt (𝓡 n) c).symm y) (bb (Fin.cast hm j))) ∂bb.addHaar) =
      ∫ x, f c x := by
    intro c
    rw [hvol]
    set φ := extChartAt (𝓡 n) c with hφ
    set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun z => (φ.symm z : EuclideanSpace ℝ (Fin (n + 1))) with hg
    have hφs : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ φ.symm φ.target :=
      contMDiffOn_extChartAt_symm c
    have hgs : ContDiffOn ℝ ∞ g φ.target :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_coe_sphere.comp_contMDiffOn hφs)
    have ho : IsOpen φ.target := isOpen_extChartAt_target c
    have hg1 : ∀ y ∈ φ.target, ‖g y‖ = 1 := fun y _ => norm_eq_of_mem_sphere _
    have hginj : InjOn g φ.target := fun y hy y' hy' h' =>
      φ.symm.injOn hy hy' (Subtype.ext h')
    have hzero : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
        x ∈ ((fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 • g p.1) '' (φ.target ×ˢ Ioi 0))ᶜ →
          f c x = 0 := by
      filter_upwards [ae_iff.2 (show (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
        {x | ¬x ≠ 0} = 0 by simp)] with x hx0 hx
      refine mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport fun hxs => hx ?_) _
      have hxs' : π x ∈ φ.source := by
        rw [hφ, extChartAt_source]
        exact hρ c hxs
      refine ⟨(φ (π x), ‖x‖), ⟨φ.map_source hxs', norm_pos_iff.2 hx0⟩, ?_⟩
      show ‖x‖ • (φ.symm (φ (π x)) : EuclideanSpace ℝ (Fin (n + 1))) = x
      rw [φ.left_inv hxs', hπv x hx0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0),
        one_smul]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero,
      integral_cone ho hgs hg1 hginj _ (hfi c).integrableOn]
    refine setIntegral_congr_fun ho.measurableSet fun y hy => ?_
    set v : S := φ.symm y with hv
    have hvs : v ∈ φ.source := φ.map_target hy
    have hvs' : v ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
      rwa [← extChartAt_source (I := 𝓡 n)]
    -- the coordinate frame in the ambient space
    have hframe : ∀ u : EuclideanSpace ℝ (Fin n),
        mvfderiv (𝓡 n) (Subtype.val : S → EuclideanSpace ℝ (Fin (n + 1))) v
          (tangentCoordChange (𝓡 n) c v v u) = fderiv ℝ g y u := by
      intro u
      have h1 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hvs'
      rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
        show extChartAt (𝓡 n) c v = y from φ.right_inv hy] at h1
      have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) φ.symm y :=
        (hφs.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
          (Subtype.val : S → EuclideanSpace ℝ (Fin (n + 1))) (φ.symm y) :=
        (contMDiff_coe_sphere (n := n) (m := ∞) _).mdifferentiableAt (by simp)
      rw [← mfderiv_eq_fderiv, show g = Subtype.val ∘ φ.symm from rfl, mfderiv_comp _ h3 h2]
      show _ = mfderiv (𝓡 n) _ (Subtype.val : S → EuclideanSpace ℝ (Fin (n + 1))) (φ.symm y)
        (mfderiv _ _ φ.symm y u)
      rw [h1]
      rfl
    set D := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det
      (Fin.cons (g y) fun i => fderiv ℝ g y (EuclideanSpace.single i 1)) with hD
    set w := fun j => tangentCoordChange (𝓡 n) c v v (bb j) with hw
    have hwi : ∀ i : Fin n, fderiv ℝ g y (EuclideanSpace.single i (1 : ℝ)) =
        mvfderiv (𝓡 n) (Subtype.val : S → EuclideanSpace ℝ (Fin (n + 1))) v (w (Fin.cast hm i)) :=
      fun i => by
      rw [hw, hframe]
      simp [bb]
    have hform : Manifold.sphereForm n v w = D := by
      simp only [hD, hwi]
      rfl
    have hsign : Manifold.frameSign ((Manifold.sphereOrientation n).toFun v) w * D = |D| := by
      rw [← hform]
      exact frameSign_rayOfNeZero_mul (V := TangentSpace (𝓡 n) v) bb
        (Manifold.sphereForm n v) (Manifold.sphereForm_ne_zero n v) w
    have hr : ∫ r in Ioi (0 : ℝ), r ^ n * f c (r • g y) =
        ρ c v * ∫ r in Ioi (0 : ℝ), r ^ n * h (r • (v : EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      show r ^ n * (ρ c (π (r • (v : EuclideanSpace ℝ (Fin (n + 1))))) * _) = _
      rw [hπs v r hr]
      exact mul_left_comm _ _ _
    show (ρ c v * Manifold.frameSign _ w) * b v (fun j => w (Fin.cast hm j)) = |D| * _
    refine (congrArg (fun t => (ρ c v * Manifold.frameSign
      ((Manifold.sphereOrientation n).toFun v) w) * t) ((hb v _).trans
        (congrArg (fun t => _ * t) hform))).trans ?_
    rw [hr, ← hsign]
    ring
  unfold Manifold.integral
  rw [dif_pos hm]
  refine (Manifold.chartSum_basis (𝓡 n) (Manifold.sphereOrientation n) b hm bb (finBasis ℝ _)
    (fun c => ⇑(ρ c)) id).trans ?_
  refine (finsum_congr hterm).trans ?_
  have hfin : {c : S | (Function.support (ρ c)).Nonempty}.Finite :=
    ρ.locallyFinite.finite_nonempty_of_compact
  have hzero : ∀ c ∉ hfin.toFinset, ∀ v, ρ c v = 0 := fun c hc v => by
    by_contra hne
    exact hc (hfin.mem_toFinset.2 ⟨v, hne⟩)
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun c hc => by
      by_contra hn
      exact hc (by simp [f, hzero c hn]),
    ← integral_finsetSum _ fun c _ => hfi c]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [f]
  have h1 : ∑ c ∈ hfin.toFinset, ρ c (π x) = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun c hc => by
      by_contra hn
      exact hc (hzero c hn _)]
    exact ρ.sum_eq_one (mem_univ (π x))
  rw [← Finset.sum_mul, h1, one_mul]

end AngularForm
