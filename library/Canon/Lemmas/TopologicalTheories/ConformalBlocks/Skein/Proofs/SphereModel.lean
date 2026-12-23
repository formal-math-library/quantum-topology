/-
The standard marked spheres as standard spheres with holes.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.EuclideanPlane
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.EquatorChart
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Chart

/-!
# The standard marked spheres as standard spheres with holes

The plane with its point at infinity is mapped onto the sphere so that the real axis is the
equator and the point `2k` goes to the standard point numbered `n - 1 - k`.  As the rays of the
marked spheres point north and the discs of the parametrised surfaces are turned by a quarter,
downward is north: the lower half plane is the northern hemisphere and the equator is run through
by decreasing angle.  The discs are the round discs of radius `1 / 2` about the points `2k`.

## Main results

* `FarTopology.ConformalBlocks.Skein.exists_interpolation`: an increasing diffeomorphism of the
  line through increasing values.
* `FarTopology.ConformalBlocks.Skein.exists_sphereModel`: the map of the plane onto the sphere.
* `FarTopology.ConformalBlocks.Skein.exists_standardDiscs`: the discs and the model.
-/

open Set Function Filter Metric BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff Topology

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace FarTopology.ConformalBlocks.Skein

/-- **An increasing diffeomorphism of the line through increasing values** at the even numbers. -/
theorem exists_interpolation {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ Surjective f ∧
      ∀ k : Fin n, f (2 * (k : ℕ)) = x k := by
  obtain _ | m := n
  · exact ⟨id, contDiff_id, fun t => by simp, surjective_id, fun k => k.elim0⟩
  obtain ⟨ε, hε, hgap⟩ : ∃ ε > (0 : ℝ), ∀ i : Fin m, 2 * ε ≤ x i.succ - x i.castSucc := by
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · exact ⟨1, one_pos, fun i => i.elim0⟩
    · have : NeZero m := ⟨hm.ne'⟩
      obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin m => x i.succ - x i.castSucc) Finset.univ_nonempty
      have := hx (Fin.castSucc_lt_succ (i := i₀))
      exact ⟨(x i₀.succ - x i₀.castSucc) / 2, by linarith,
        fun i => le_trans (by linarith) (hi₀ i (Finset.mem_univ i))⟩
  set a : Fin m → ℝ := fun i => x i.succ - x i.castSucc - 2 * ε
  let f : ℝ → ℝ := fun t =>
    x 0 + ε * t + ∑ i : Fin m, a i * Real.smoothTransition (t / 2 - (i : ℕ))
  have hterm : ∀ i : Fin m,
      ContDiff ℝ ∞ fun t : ℝ => a i * Real.smoothTransition (t / 2 - (i : ℕ)) := fun i =>
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.div_const 2).sub contDiff_const))
  have hf : ContDiff ℝ ∞ f := (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (ContDiff.sum fun i _ => hterm i)
  set g : ℝ → ℝ := fun t => ∑ i : Fin m, a i * Real.smoothTransition (t / 2 - (i : ℕ))
  have hgm : Monotone g := fun s t hst => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith))
      (sub_nonneg.2 (hgap i))
  have hgd : Differentiable ℝ g :=
    (ContDiff.sum fun i _ => hterm i).differentiable (by simp)
  have hd : ∀ t, 0 < deriv f t := fun t => by
    have h := (((hasDerivAt_id t).const_mul ε).const_add (x 0)).add (hgd t).hasDerivAt
    have e : deriv f t = ε * 1 + deriv g t := h.deriv
    rw [e]
    linarith [hgm.deriv_nonneg (x := t)]
  refine ⟨f, hf, hd, fun y => ?_, fun k => ?_⟩
  · have hsplit : ∀ t, f t = x 0 + ε * t + g t := fun t => rfl
    obtain ⟨t₁, h₁⟩ : ∃ t, f t ≤ y := by
      refine ⟨min 0 ((y - x 0 - g 0) / ε), ?_⟩
      set t := min 0 ((y - x 0 - g 0) / ε)
      have h1 : t ≤ (y - x 0 - g 0) / ε := min_le_right _ _
      rw [le_div_iff₀ hε] at h1
      linarith [hgm (show t ≤ 0 from min_le_left _ _), hsplit t]
    obtain ⟨t₂, h₂⟩ : ∃ t, y ≤ f t := by
      refine ⟨max 0 ((y - x 0 - g 0) / ε), ?_⟩
      set t := max 0 ((y - x 0 - g 0) / ε)
      have h1 : (y - x 0 - g 0) / ε ≤ t := le_max_right _ _
      rw [div_le_iff₀ hε] at h1
      linarith [hgm (show 0 ≤ t from le_max_left _ _), hsplit t]
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := t₁) (b := t₂) hf.continuous.continuousOn
      (show y ∈ uIcc (f t₁) (f t₂) from Icc_subset_uIcc ⟨h₁, h₂⟩)
    exact ⟨t, ht⟩
  · induction k using Fin.induction with
    | zero =>
      simp only [f, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero, zero_div, zero_sub]
      rw [Finset.sum_eq_zero fun i _ => by
        rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 (Nat.cast_nonneg _)), mul_zero],
        add_zero]
    | succ j ih =>
      have hstep : ∀ i : Fin m, Real.smoothTransition (2 * ((j : ℕ) + 1 : ℝ) / 2 - (i : ℕ)) =
          Real.smoothTransition (2 * (j : ℕ) / 2 - (i : ℕ)) + if i = j then 1 else 0 := fun i => by
        rw [mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero]
        rcases lt_trichotomy i j with h | h | h
        · have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
          rw [if_neg h.ne, Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith), add_zero]
        · subst h
          simp [Real.smoothTransition.zero_of_nonpos]
        · have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
          rw [if_neg h.ne', Real.smoothTransition.zero_of_nonpos (by linarith),
            Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
      simp only [f, Fin.val_castSucc] at ih
      simp only [f, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      simp only [hstep]
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [a] at ih ⊢
      linarith

/-- The angle at the middle of the standard points. -/
def middleAngle (n : ℕ) : ℝ :=
  Real.pi * (n - 1) / n

/-- The coordinate of the point numbered `n - 1 - k`, centred at the middle, up to sign. -/
def halfCoord (n : ℕ) (k : Fin n) : ℝ :=
  Real.tan (Real.pi * (2 * (k : ℕ) + 1 - n) / (2 * n))

/-- The angle of `halfCoord` is less than a quarter turn. -/
theorem halfCoord_arg_mem {n : ℕ} (k : Fin n) :
    Real.pi * (2 * (k : ℕ) + 1 - n) / (2 * n) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have hπ := Real.pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- The coordinates increase. -/
theorem strictMono_halfCoord (n : ℕ) : StrictMono (halfCoord n) := fun i j h => by
  have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
  have h' : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
  refine Real.tan_lt_tan_of_lt_of_lt_pi_div_two (halfCoord_arg_mem i).1 (halfCoord_arg_mem j).2 ?_
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos

/-- The point of the equator at the coordinate `-halfCoord n k` about the middle. -/
theorem equatorChart_halfCoord {n : ℕ} (k : Fin n) :
    equatorChart (middleAngle n) ((-halfCoord n k : ℝ) : ℂ) = standardPoint n k.rev := by
  have hn : (0 : ℝ) < n := by exact_mod_cast k.pos
  set β : ℝ := -(Real.pi * (2 * (k : ℕ) + 1 - n) / n) with hβ
  have hβ2 : β / 2 = -(Real.pi * (2 * (k : ℕ) + 1 - n) / (2 * n)) := by
    rw [hβ]
    field_simp
  have hcos : Real.cos (β / 2) ≠ 0 := by
    rw [hβ2, Real.cos_neg]
    exact (Real.cos_pos_of_mem_Ioo (halfCoord_arg_mem k)).ne'
  apply Subtype.ext
  rw [standardPoint_val]
  show chartVec (middleAngle n) _ = _
  rw [show -halfCoord n k = Real.tan (β / 2) by rw [hβ2, Real.tan_neg, halfCoord],
    chartVec_tan _ _ hcos]
  congr 1
  rw [middleAngle, standardAngle, Fin.val_rev, Nat.cast_sub k.2, hβ]
  push_cast
  field_simp
  ring

/-- The rotation taking the north to a point of the equator preserves orientation. -/
theorem det_chartIso (α : ℝ) :
    0 < LinearMap.det ((chartIso α).toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, chartIso_apply]
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- The rotation as a diffeomorphism of the sphere. -/
def chartTurn (α : ℝ) : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
    (ClosedOrientedManifold.sphere 2).carrier where
  toEquiv := Manifold.sphereEquiv (chartIso α)
  contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (n := 2) (chartIso α)).of_le le_top
  contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (n := 2) (chartIso α).symm).of_le le_top

/-- The chart is the rotated stereographic one. -/
theorem chartTurn_model (α : ℝ) (z : ℂ) :
    chartTurn α (StereoSphere.model (z : OnePoint ℂ)) = equatorChart α z :=
  rfl

/-- The chart preserves orientation. -/
theorem preservesAt_equatorChart (α : ℝ) (z : ℂ) :
    planeOrientation.PreservesAt (Manifold.sphereOrientation 2) (equatorChart α) z := by
  have hpl : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (Surface.CircleDomain.planeEquiv) :=
    Surface.CircleDomain.planeEquiv.contDiff.contMDiff
  have h0 : planeOrientation.PreservesAt (Manifold.Orientation.euclidean 2)
      (Surface.CircleDomain.planeEquiv) z := BordismB.preserves_complexToEuclidean z
  have h1 : planeOrientation.PreservesAt (Manifold.sphereOrientation 2) StereoSphere.finite z :=
    (StereoSphere.preservesAt_proj (Surface.CircleDomain.planeEquiv z)).comp h0
      (StereoSphere.contMDiff_proj.mdifferentiableAt (by simp)) (hpl.mdifferentiableAt (by simp))
  have h2 : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ StereoSphere.finite :=
    StereoSphere.contMDiff_proj.comp hpl
  have h3 : ContMDiff (𝓡 2) (𝓡 2) ∞ (Manifold.sphereEquiv (chartIso α)) :=
    (Manifold.contMDiff_sphereEquiv (n := 2) (chartIso α)).of_le le_top
  have key := ((Manifold.preserves_sphereEquiv_iff 2 (chartIso α)).2 (det_chartIso α)
    (StereoSphere.finite z)).comp h1 (h3.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))
  exact key

/-- The sign of the first coordinate in the chart is that of the imaginary part. -/
theorem sign_equatorChart_zero (α : ℝ) (z : ℂ) :
    SignType.sign ((equatorChart α z).1 0) = SignType.sign z.im := by
  show SignType.sign (chartVec α z 0) = _
  rw [chartVec_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, sign_mul, Matrix.cons_val_zero]
  rw [sign_pos (show (0 : ℝ) < (1 + z.re ^ 2 + z.im ^ 2)⁻¹ by positivity),
    sign_pos (show (0 : ℝ) < 2 by norm_num), one_mul, one_mul]

/-- The derivative of a composite at a point whose image is known. -/
theorem mfderiv_eq_smul {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {F g : ℂ → M} {t : ℂ → ℂ} (hF : F = g ∘ t) {L : ℂ →L[ℝ] ℂ} {z w p v : ℂ}
    (ht : HasFDerivAt t L z) (hp : t z = p) (hL : L w = v)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) g p) {x : M} {V : TangentSpace (𝓡 2) x} {c : ℝ}
    (hv : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g p v : EuclideanSpace ℝ (Fin 2)) =
      c • (V : EuclideanSpace ℝ (Fin 2))) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) F z w : EuclideanSpace ℝ (Fin 2)) =
      c • (V : EuclideanSpace ℝ (Fin 2)) := by
  subst hF hp hL
  refine (mfderiv_comp_apply z hg ht.differentiableAt.mdifferentiableAt w).trans (Eq.trans ?_ hv)
  rw [mfderiv_eq_fderiv, ht.fderiv]
  rfl

/-- **The model of the standard sphere**: lower is north and `2k` is the point numbered
`n - 1 - k`. -/
theorem exists_sphereModel (n : ℕ) :
    ∃ Φ : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier,
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => Φ (z : OnePoint ℂ)) ∧
      (∀ z, planeOrientation.PreservesAt (Manifold.sphereOrientation 2)
        (fun z : ℂ => Φ (z : OnePoint ℂ)) z) ∧
      (∀ z, Surface.PreservesOrientationAt (Manifold.sphereOrientation 2)
        (fun z : ℂ => Φ (z : OnePoint ℂ)) z) ∧
      (∀ k : Fin n, Φ ((2 * (k : ℕ) : ℂ) : OnePoint ℂ) = standardPoint n k.rev) ∧
      (∀ k : Fin n, ∃ c : ℝ, 0 < c ∧
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => Φ (z : OnePoint ℂ)) (2 * (k : ℕ) : ℂ) (-Complex.I) :
          EuclideanSpace ℝ (Fin 2)) =
            c • (standardVector n k.rev : EuclideanSpace ℝ (Fin 2))) ∧
      (∀ z : ℂ, SignType.sign ((Φ (z : OnePoint ℂ)).1 0) = SignType.sign (-z.im)) ∧
      (Φ OnePoint.infty).1 0 = 0 ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
        (∀ k : Fin n, f (2 * (k : ℕ)) = halfCoord n k) ∧
        ∀ z : ℂ, Φ (z : OnePoint ℂ) = equatorChart (middleAngle n)
          (((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨f, hf, hfd, hfs, hfk⟩ := exists_interpolation (halfCoord n) (strictMono_halfCoord n)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  let fh : ℝ ≃ₜ ℝ := (hfm.orderIsoOfSurjective f hfs).toHomeomorph
  have hfh : ∀ t, HasDerivAt fh (deriv f t) t := fun t =>
    ((hf.differentiable (by simp)) t).hasDerivAt
  have hfi : ContDiff ℝ ∞ (fh.symm : ℝ → ℝ) :=
    fh.contDiff_symm_deriv (fun t => (hfd t).ne') hfh hf
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  let τ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toFun := fun z => ((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I
      invFun := fun w => ((fh.symm (-w.re) : ℝ) : ℂ) + ((-w.im : ℝ) : ℂ) * Complex.I
      left_inv := fun z => by
        apply Complex.ext <;> simp
        exact fh.symm_apply_apply z.re
      right_inv := fun w => by
        apply Complex.ext <;> simp
        exact neg_eq_iff_eq_neg.2 (fh.apply_symm_apply (-w.re))
      contMDiff_toFun := ((Complex.ofRealCLM.contDiff.comp (hf.comp hre).neg).add
        ((Complex.ofRealCLM.contDiff.comp him.neg).mul contDiff_const)).contMDiff
      contMDiff_invFun := ((Complex.ofRealCLM.contDiff.comp (hfi.comp hre.neg)).add
        ((Complex.ofRealCLM.contDiff.comp him.neg).mul contDiff_const)).contMDiff }
  have hτ : ∀ z, τ z = ((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I := fun z => rfl
  let α := middleAngle n
  let Φ := τ.toHomeomorph.onePointCongr.trans
    (StereoSphere.model.trans (chartTurn α).toHomeomorph)
  have hΦ : (fun z : ℂ => Φ (z : OnePoint ℂ)) = equatorChart α ∘ τ := funext fun z => rfl
  have hτd : ∀ z, HasFDerivAt τ (-((Complex.ofRealCLM.comp (deriv f z.re • Complex.reCLM)) +
      ((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
        (Complex.ofRealCLM.comp Complex.imCLM))) z := fun z => by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z
      (((hfh z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt))
    have h2 := (((ContinuousLinearMap.mul ℝ ℂ).flip Complex.I).comp
      (Complex.ofRealCLM.comp Complex.imCLM)).hasFDerivAt (x := z)
    refine ((h1.add h2).neg.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_))
    simp [hτ, fh]
    ring
  have hdet : ∀ z, 0 < (fderiv ℝ τ z).det := fun z => by
    rw [(hτd z).fderiv, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
    exact hfd _
  have hsm : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ z := fun z =>
    τ.contMDiff.mdifferentiableAt (by simp)
  have hpres : ∀ z, planeOrientation.PreservesAt (Manifold.sphereOrientation 2)
      (equatorChart α ∘ τ) z := fun z =>
    (preservesAt_equatorChart α (τ z)).comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hdet z))
      ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) (hsm z)
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (equatorChart α) := fun z =>
    (BordismPresentation.ModularFunctor.isLocalDiffeomorph_stereoFinite z).comp _ _
      ((chartTurn α).isLocalDiffeomorph _)
  have hpoint : ∀ k : Fin n, τ (2 * (k : ℕ) : ℂ) = ((-halfCoord n k : ℝ) : ℂ) := fun k => by
    simp [hτ, hfk k]
  refine ⟨Φ, hΦ ▸ fun z => (τ.isLocalDiffeomorph z).comp _ _ (hloc _), hΦ ▸ hpres, ?_,
    fun k => ?_, fun k => ?_, fun z => ?_, ?_, f, hf, hfd, hfk, fun z => rfl⟩
  · intro z
    show Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation _ z
    refine Surface.PreservesOrientationAt.comp_homeomorph (h := (chartTurn α).toHomeomorph)
      ((StereoSphere.preservesOrientationAt_model (τ z)).comp_right
        (isOrientationPreservingAt_of_hasFDerivAt (hτd z)
          (Eventually.of_forall fun y => τ.continuous.continuousAt)
          ((hτd z).fderiv ▸ hdet z)))
      (StereoSphere.isEmbedding_finite.continuous.comp τ.continuous).continuousAt
      ((BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves (chartTurn α)).1
        ((Manifold.preserves_sphereEquiv_iff 2 (chartIso α)).2 (det_chartIso α)))
  · exact (congrArg (equatorChart α) (hpoint k)).trans (equatorChart_halfCoord k)
  · obtain ⟨c, hc, hv⟩ :=
      exists_mfderiv_equatorChart_I k.rev α (-halfCoord n k) (equatorChart_halfCoord k)
    exact ⟨c, hc, mfderiv_eq_smul hΦ (hτd _) (hpoint k) (by simp)
      ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) hv⟩
  · refine (sign_equatorChart_zero α (τ z)).trans ?_
    simp [hτ]
  · show (chartIso α (StereoSphere.model OnePoint.infty).1) 0 = 0
    rw [chartIso_apply]
    show StereoSphere.pole.1 1 = 0
    simp [StereoSphere.pole]

/-- **The discs of the standard sphere**: marked discs with disjoint images which are the round
discs of radius `1 / 2` about the points `2k` of a model. -/
theorem exists_standardDiscs (n : ℕ) :
    ∃ (D : (standardSphere n).points → ℂ → (standardSphere n).surface.carrier)
      (Φ : OnePoint ℂ ≃ₜ (standardSphere n).surface.carrier),
      (∀ x, IsMarkedDisc (standardSphere n) x (D x)) ∧
      (Pairwise fun x y => Disjoint (range (D x)) (range (D y))) ∧
      (∀ z : ℂ, Surface.PreservesOrientationAt (standardSphere n).surface.orientation
        (fun w : ℂ => Φ (w : OnePoint ℂ)) z) ∧
      (∀ (k : Fin n), ∀ w ∈ closedBall (0 : ℂ) 1,
        D (standardNumbering n k.rev) (Complex.I * w) =
          Φ ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)) ∧
      (∀ z : ℂ, SignType.sign ((Φ (z : OnePoint ℂ)).1 0) = SignType.sign (-z.im)) ∧
      (Φ OnePoint.infty).1 0 = 0 ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z : ℂ => Φ (z : OnePoint ℂ)) ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
        (∀ k : Fin n, f (2 * (k : ℕ)) = halfCoord n k) ∧
        ∀ z : ℂ, Φ (z : OnePoint ℂ) = equatorChart (middleAngle n)
          (((-f z.re : ℝ) : ℂ) + ((-z.im : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨Φ, hΦl, hΦp, hΦo, hΦk, hΦv, hΦs, hΦi, hΦf⟩ := exists_sphereModel n
  obtain ⟨g, σ, hg, hσ, hgb, hσg, hgσ, hgid, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) (b := 3 / 4) (c := 1 / 2) (by norm_num) (by norm_num)
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-Complex.I / 2)
  let idx : standardPoints n → Fin n := fun x => ((standardNumbering n).symm x).rev
  let q : Fin n → ℂ → ℂ := fun k u => 2 * (k : ℕ) + g (A u)
  let D : standardPoints n → ℂ → (ClosedOrientedManifold.sphere 2).carrier := fun x u =>
    Φ (q (idx x) u : OnePoint ℂ)
  have hA : ∀ u, A u = -Complex.I / 2 * u := fun u => rfl
  have hAi : Injective A := fun u v h => by simpa [hA] using h
  have hqi : ∀ k, Injective (q k) := fun k u v h =>
    hAi (LeftInverse.injective hσg (add_left_cancel h))
  have hqd : ∀ {k l : Fin n} {u v : ℂ}, q k u = q l v → k = l := fun {k l u v} h => by
    have hr := congrArg Complex.re h
    simp only [q, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.natCast_re, Complex.natCast_im] at hr
    have h1 := abs_le.1 ((Complex.abs_re_le_norm (g (A u))).trans (hgb _).le)
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (g (A v))).trans (hgb _).le)
    refine Fin.ext (Nat.le_antisymm ?_ ?_) <;>
      refine Nat.lt_succ_iff.1 ((Nat.cast_lt (α := ℝ)).1 ?_) <;> push_cast <;> linarith
  have hidx : ∀ x, standardNumbering n (idx x).rev = x := fun x => by simp [idx]
  have hpt : ∀ x : standardPoints n, standardPoint n (idx x).rev = x.1 := fun x =>
    congrArg Subtype.val (hidx x)
  have hg0 : g 0 = 0 := hgid 0 (by norm_num)
  have hD0 : ∀ x, D x 0 = x.1 := fun x => by
    show Φ ((2 * ((idx x : ℕ) : ℂ) + g (A 0) : ℂ) : OnePoint ℂ) = _
    rw [map_zero, hg0, add_zero, hΦk, hpt]
  have hgl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g := fun w =>
    PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      { toFun := g
        invFun := σ
        source := univ
        target := ball 0 (3 / 4)
        map_source' := fun w _ => mem_ball_zero_iff.2 (hgb w)
        map_target' := fun _ _ => trivial
        left_inv' := fun w _ => hσg w
        right_inv' := fun y hy => hgσ y (mem_ball_zero_iff.1 hy)
        open_source := isOpen_univ
        open_target := isOpen_ball
        contMDiffOn_toFun := hg.contMDiff.contMDiffOn
        contMDiffOn_invFun := hσ.contMDiffOn } (mem_univ w)
  have hAl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ A := fun u =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => A.contDiff.contMDiff y)
      (by
        rw [mfderiv_eq_fderiv, A.fderiv]
        exact ⟨hAi, LinearMap.surjective_of_injective (f := (A : ℂ →ₗ[ℝ] ℂ)) hAi⟩)
  have hql : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (q k) := fun k u => by
    refine ((hAl u).comp _ _ (hgl _)).comp _ _ (g := fun z : ℂ => 2 * (k : ℕ) + z) ?_
    exact ({ toEquiv := Equiv.addLeft (2 * (k : ℕ) : ℂ)
             contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
             contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff } :
      ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ).isLocalDiffeomorph _
  have hqat : ∀ k, q k =ᶠ[𝓝 0] fun u => 2 * (k : ℕ) + A u := fun k => by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with u hu
    simp only [q]
    rw [hgid _ ?_]
    rw [mem_closedBall_zero_iff] at hu
    simp [hA]
    linarith
  have hqder : ∀ k, HasFDerivAt (q k) A 0 := fun k =>
    (A.hasFDerivAt.const_add _).congr_of_eventuallyEq (hqat k)
  have hq0 : ∀ k, q k 0 = 2 * (k : ℕ) := fun k => by simp [q, hg0]
  refine ⟨D, Φ, fun x => ⟨hD0 x, fun z => (hql _ z).comp _ _ (hΦl _),
    fun u v h => hqi _ (OnePoint.coe_injective (Φ.injective h)), ?_, ?_, ?_⟩, fun x y hxy => ?_,
    hΦo, fun k w hw => ?_, hΦs, hΦi, hΦl, hΦf⟩
  · refine (hΦp _).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
      (hΦl.contMDiff.mdifferentiableAt (by simp)) ((hql _).contMDiff.mdifferentiableAt (by simp))
    rw [(hqder _).fderiv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hA]
  · obtain ⟨c, hc, hv⟩ := hΦv (idx x)
    have hder : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (D x) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) =
        (c / 2) • (standardVector n (idx x).rev : EuclideanSpace ℝ (Fin 2)) := by
      refine (mfderiv_comp_apply (0 : ℂ) (hΦl.contMDiff.mdifferentiableAt (by simp))
        ((hql _).contMDiff.mdifferentiableAt (by simp)) (1 : ℂ)).trans ?_
      rw [mfderiv_eq_fderiv, (hqder _).fderiv, hq0]
      let F : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z : ℂ => Φ (z : OnePoint ℂ)) (2 * (idx x : ℕ) : ℂ)
      show F (A 1) = _
      rw [show A 1 = (1 / 2 : ℝ) • (-Complex.I) by simp [hA, Complex.real_smul]; ring, map_smul]
      refine (congrArg ((1 / 2 : ℝ) • ·) hv).trans ?_
      refine (smul_smul (1 / 2 : ℝ) c (standardVector n (idx x).rev :
        EuclideanSpace ℝ (Fin 2))).trans ?_
      congr 1
      ring
    have hne : (c / 2) • (standardVector n (idx x).rev : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
      smul_ne_zero (by positivity) (standardVector_ne_zero n _)
    refine ⟨fun h => hne (hder.symm.trans h), ((ray_eq_iff _ _).2 ?_)⟩
    refine (congrArg (fun w : EuclideanSpace ℝ (Fin 2) =>
      SameRay ℝ w (standardVector n ((standardNumbering n).symm x))) hder).mpr ?_
    have e : (idx x).rev = (standardNumbering n).symm x := Fin.rev_rev _
    rw [e]
    exact SameRay.sameRay_pos_smul_left _ (by positivity)
  · rintro y ⟨u, hu⟩
    have h1 : Φ (q (idx x) u : OnePoint ℂ) = Φ ((2 * (idx y : ℕ) : ℂ) : OnePoint ℂ) := by
      refine hu.trans ?_
      exact ((hΦk (idx y)).trans (hpt y)).symm
    have e := hqd ((OnePoint.coe_injective (Φ.injective h1)).trans (hq0 (idx y)).symm)
    exact (hidx y).symm.trans ((congrArg (fun k : Fin n => standardNumbering n k.rev) e.symm).trans
      (hidx x))
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have e := hqd (OnePoint.coe_injective (Φ.injective hv))
    exact hxy ((hidx x).symm.trans ((congrArg (fun k : Fin n => standardNumbering n k.rev)
      e.symm).trans (hidx y)))
  · show Φ (q (idx (standardNumbering n k.rev)) (Complex.I * w) : OnePoint ℂ) = _
    have e : idx (standardNumbering n k.rev) = k := by simp [idx]
    rw [e]
    refine congrArg (fun z : ℂ => Φ (z : OnePoint ℂ)) (congrArg (2 * ((k : ℕ) : ℂ) + ·) ?_)
    rw [show A (Complex.I * w) = w / 2 by rw [hA]; linear_combination (-w / 2) * Complex.I_sq]
    refine hgid _ ?_
    rw [mem_closedBall_zero_iff] at hw
    simp
    linarith

end FarTopology.ConformalBlocks.Skein

end
