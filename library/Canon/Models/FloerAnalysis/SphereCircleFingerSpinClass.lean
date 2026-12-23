/-
With the basepoint in a bigon no generator has the class of the frame.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.NotConstantClass
import Canon.Lemmas.HeegaardFloer.SphereCirclePairing
import Canon.Models.FloerAnalysis.SphereCircleFinger

/-!
# The classes of the generators for a basepoint in a bigon

On the diagram of genus one of `S² × S¹` whose circles meet twice, with the basepoint in the
bigon `0 < t < h`, the equator over `-1` has the part `0 < t < π` of the torus on one side and
the part `-π < t < h` on the other.  Both hold the basepoint, the first is off the lower and the
second off the upper circle.  So neither generator has the class of the frame.

## Main results

* `FloerAnalysis.SphereCircleFinger.coefficients`: the coefficients of a vector in the frame.
* `FloerAnalysis.SphereCircleFinger.not_isGeneratorSpinClass_frame`: the result.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Metric Filter Function Module Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleFinger

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The identification of space with the line times the plane. -/
def lineTimesPlane : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ where
  toFun y := (y 0, ⟨y 1, y 2⟩)
  map_add' x y := rfl
  map_smul' r y := by
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

/-- The velocity in punctured space of a vector at a point of the product. -/
def spaceVelocity (p : Space) : TangentSpace (𝓡 3) p →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (show TangentSpace (𝓡 3) p →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3))) p).toLinearMap +
    (Complex.imLm.comp ((LinearMap.mulLeft ℝ (conj (p.2 : ℂ))).comp
      (show TangentSpace (𝓡 3) p →L[ℝ] ℂ from
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun q : Space => (q.2 : ℂ)) p).toLinearMap)).smulRight
      (p.1 : EuclideanSpace ℝ (Fin 3))

/-- The coefficients in the frame, as a point of the line times the plane. -/
def coefficients (p : Space) : TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ × ℂ :=
  lineTimesPlane.comp (spaceVelocity p)

/-- The left inverse of the covering has this velocity. -/
theorem spaceVelocity_eq (p : Space) (v : TangentSpace (𝓡 3) p) : spaceVelocity p v =
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (SphereCircleModel.developing p) p v := by
  have hc : (p.2 : ℂ) / (p.2 : ℂ) = 1 := div_self (Circle.coe_ne_zero p.2)
  have h1 : HasDerivAt (fun ζ : ℂ => Complex.log (ζ / (p.2 : ℂ))) ((p.2 : ℂ))⁻¹ (p.2 : ℂ) := by
    have hlog := Complex.hasDerivAt_log (z := (p.2 : ℂ) / (p.2 : ℂ))
      (hc.symm ▸ Complex.one_mem_slitPlane)
    have := HasDerivAt.comp (p.2 : ℂ) (h := fun ζ : ℂ => ζ / (p.2 : ℂ)) hlog ((hasDerivAt_id' (p.2 : ℂ)).div_const (p.2 : ℂ))
    rw [hc, inv_one, one_mul, one_div] at this
    exact this
  have hg : HasFDerivAt (fun ζ : ℂ => Real.exp (Complex.log (ζ / (p.2 : ℂ))).im)
      (Real.exp (Complex.log ((p.2 : ℂ) / (p.2 : ℂ))).im •
        Complex.imCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ ((p.2 : ℂ))⁻¹).restrictScalars ℝ))
      (p.2 : ℂ) :=
    (Complex.imCLM.hasFDerivAt.comp (p.2 : ℂ) (h1.hasFDerivAt.restrictScalars ℝ)).exp
  have hsnd := (SphereCircleModel.contMDiff_coe_snd.mdifferentiableAt (by simp)
    (x := p)).hasMFDerivAt
  have hfst := (SphereCircleModel.contMDiff_coe_fst.mdifferentiableAt (by simp)
    (x := p)).hasMFDerivAt
  have hG := (hg.comp ((p.2 : ℂ), (p.1 : EuclideanSpace ℝ (Fin 3)))
      (f := fun a : ℂ × EuclideanSpace ℝ (Fin 3) => a.1) hasFDerivAt_fst).smul
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := EuclideanSpace ℝ (Fin 3))
      (p := ((p.2 : ℂ), (p.1 : EuclideanSpace ℝ (Fin 3)))))
  have hpair : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3))
      (fun q : Space => ((q.2 : ℂ), (q.1 : EuclideanSpace ℝ (Fin 3)))) p
      ((show TangentSpace (𝓡 3) p →L[ℝ] ℂ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun q : Space => (q.2 : ℂ)) p).prod
        (show TangentSpace (𝓡 3) p →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3))) p)) :=
    ⟨hsnd.1.prodMk hfst.1, hsnd.2.prodMk hfst.2⟩
  have h := (hG.hasMFDerivAt.comp p hpair).mfderiv
  rw [show SphereCircleModel.developing p = (fun a : ℂ × EuclideanSpace ℝ (Fin 3) =>
      Real.exp (Complex.log (a.1 / (p.2 : ℂ))).im • a.2) ∘
    fun q : Space => ((q.2 : ℂ), (q.1 : EuclideanSpace ℝ (Fin 3))) from rfl]
  erw [h]
  have hexp : Real.exp (Complex.log ((p.2 : ℂ) / (p.2 : ℂ))).im = 1 := by
    rw [hc]
    simp
  have hinv : ((p.2 : ℂ))⁻¹ = conj (p.2 : ℂ) := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
  simp only [Function.comp_apply, hexp, one_smul, hinv]
  set a : ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun q : Space => (q.2 : ℂ)) p v
  set b : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3))) p v
  show b + (conj (p.2 : ℂ) * a).im • (p.1 : EuclideanSpace ℝ (Fin 3)) =
    b + (a • conj (p.2 : ℂ)).im • (p.1 : EuclideanSpace ℝ (Fin 3))
  rw [smul_eq_mul, mul_comm]

/-- The frame has constant coefficients. -/
theorem coefficients_frame (j : Fin 3) (p : Space) :
    coefficients p (SphereCircleModel.frame j p) =
      lineTimesPlane ((1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ)) :=
  congrArg lineTimesPlane ((spaceVelocity_eq p _).trans
    (SphereCircleModel.mfderiv_developing_frame j p))

/-- The coefficients determine the vector. -/
theorem coefficients_injective (p : Space) : Injective (coefficients p) := by
  have hline : Injective lineTimesPlane := fun x y h => by
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun z : ℝ × ℂ => z.2.re) h
    have h2 := congrArg (fun z : ℝ × ℂ => z.2.im) h
    ext i
    fin_cases i
    exacts [h0, h1, h2]
  refine hline.comp ?_
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := spaceVelocity p
  show Injective f
  refine LinearMap.injective_iff_surjective.2 (LinearMap.range_eq_top.1 ?_)
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine ⟨(2 : ℝ) • (show EuclideanSpace ℝ (Fin 3) from SphereCircleModel.frame j p), ?_⟩
  rw [map_smul, show f (show EuclideanSpace ℝ (Fin 3) from SphereCircleModel.frame j p) =
    (1 / 2 : ℝ) • EuclideanSpace.single j (1 : ℝ) from
      (spaceVelocity_eq p _).trans (SphereCircleModel.mfderiv_developing_frame j p)]
  simp [smul_smul]

/-- The coefficients depend continuously on the vector. -/
theorem continuous_coefficients :
    Continuous fun v : TangentBundle (𝓡 3) Space => coefficients v.1 v.2 := by
  have hfst : Continuous fun v : TangentBundle (𝓡 3) Space =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (tangentMap (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun q : Space => (q.1 : EuclideanSpace ℝ (Fin 3))) v)).2 :=
    continuous_snd.comp ((Homeomorph.continuous _).comp
      (SphereCircleModel.contMDiff_coe_fst.continuous_tangentMap (by simp)))
  have hsnd : Continuous fun v : TangentBundle (𝓡 3) Space =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)
        (tangentMap (𝓡 3) 𝓘(ℝ, ℂ) (fun q : Space => (q.2 : ℂ)) v)).2 :=
    continuous_snd.comp ((Homeomorph.continuous _).comp
      (SphereCircleModel.contMDiff_coe_snd.continuous_tangentMap (by simp)))
  have hp : Continuous fun v : TangentBundle (𝓡 3) Space => v.1 :=
    FiberBundle.continuous_proj _ _
  exact lineTimesPlane.continuous_of_finiteDimensional.comp (hfst.add
    ((Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (SphereCircleModel.contMDiff_coe_snd.continuous.comp hp)).mul hsnd)).smul
      (SphereCircleModel.contMDiff_coe_fst.continuous.comp hp)))

/-- The product is connected. -/
theorem preconnectedSpace : PreconnectedSpace Space := by
  have h1 : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 1)
  have h2 : PreconnectedSpace Circle :=
    ⟨Circle.exp_surjective.range_eq ▸ isPreconnected_range Circle.exp.continuous⟩
  infer_instance

/-- The band about the equator over `-1`. -/
abbrev sideBand (a : ℝ × ℝ) : Space := point a.1 (π - a.2)

/-- The band is smooth. -/
theorem contMDiff_sideBand : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ sideBand := by
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun a : ℝ × ℝ =>
      (!₂[Real.cos a.1, Real.sin a.1, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i
    exacts [contDiff_fst.cos, contDiff_fst.sin, contDiff_const]
  have hmem : ∀ a : ℝ × ℝ, (!₂[Real.cos a.1, Real.sin a.1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun a => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine (SphereCircleModel.contMDiff_ofProd.comp ((hc.codRestrict_sphere hmem).prodMk
    (contMDiff_circleExp.comp ((contDiff_const (c := π)).sub contDiff_snd).contMDiff))).congr
    fun a => ?_
  refine Prod.ext (Subtype.ext ?_) rfl
  show _ = (!₂[Real.cos a.1, Real.sin a.1, 0] : EuclideanSpace ℝ (Fin 3))
  rw [coe_equator_fst, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The band is an immersion along the equator. -/
theorem injective_mfderiv_sideBand (θ : ℝ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) sideBand (θ, 0)) := by
  let F : Space → ℝ × ℝ × ℝ := fun q => ((q.1 : EuclideanSpace ℝ (Fin 3)) 0,
    (q.1 : EuclideanSpace ℝ (Fin 3)) 1, (q.2 : ℂ).im)
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F :=
    (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp
      SphereCircleModel.contMDiff_coe_fst).prodMk_space
        (((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contMDiff.comp
          SphereCircleModel.contMDiff_coe_fst).prodMk_space
            (Complex.imCLM.contMDiff.comp SphereCircleModel.contMDiff_coe_snd)))
  have hFψ : F ∘ sideBand = fun a => (Real.cos a.1, Real.sin a.1, Real.sin (π - a.2)) := by
    funext a
    show (((equator _ _).1 : EuclideanSpace ℝ (Fin 3)) 0,
      ((equator _ _).1 : EuclideanSpace ℝ (Fin 3)) 1, (Circle.exp (π - a.2) : ℂ).im) = _
    rw [coe_equator_fst, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]
    rfl
  have hfst : HasFDerivAt (fun a : ℝ × ℝ => a.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (θ, 0) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun a : ℝ × ℝ => π - a.2) (-ContinuousLinearMap.snd ℝ ℝ ℝ) (θ, 0) :=
    hasFDerivAt_snd.const_sub π
  have hd := hfst.cos.prodMk (hfst.sin.prodMk hsnd.sin)
  have hcomp := mfderiv_comp (θ, (0 : ℝ)) (hF.mdifferentiableAt (by simp) (x := sideBand (θ, 0)))
    (contMDiff_sideBand.mdifferentiableAt (by simp) (x := (θ, (0 : ℝ))))
  rw [hFψ, hd.hasMFDerivAt.mfderiv] at hcomp
  intro u v huv
  have h := (congrArg (fun A => A u) hcomp).trans ((congrArg
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) F (sideBand (θ, 0))) huv).trans
      (congrArg (fun A => A v) hcomp).symm)
  obtain ⟨u₁, u₂⟩ := u
  obtain ⟨v₁, v₂⟩ := v
  have h1 : -Real.sin θ * u₁ = -Real.sin θ * v₁ := congrArg (fun w : ℝ × ℝ × ℝ => w.1) h
  have h2 : Real.cos θ * u₁ = Real.cos θ * v₁ := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) h
  have h3' : Real.cos (π - 0) * -u₂ = Real.cos (π - 0) * -v₂ :=
    congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) h
  have h3 : u₂ = v₂ := by simpa using h3'
  refine Prod.ext ?_ h3
  linear_combination (-Real.sin θ) * h1 + Real.cos θ * h2 -
    (u₁ - v₁) * Real.sin_sq_add_cos_sq θ

/-- No tuple on the two circles has the class of the frame when the basepoint is in a bigon. -/
theorem not_isGeneratorSpinClass_frame {x : Fin 1 → Space}
    (hxα : x 0 ∈ range (lowerCircle 0)) (hxβ : x 0 ∈ range (upperCircle 0)) :
    ¬ IsGeneratorSpinClass lower upper lowerCircle upperCircle bigonPoint x
      SphereCircleModel.frameClass := by
  have := preconnectedSpace
  have hπ := Real.pi_gt_three
  have hfar : ∀ t ∈ Ioc (0 : ℝ) π, ∀ s, point s t ∉ range (lowerCircle 0) := by
    rintro t ⟨h0, h1⟩ s ⟨u, hu⟩
    have e : Circle.exp t = Circle.exp 0 := by
      rw [Circle.exp_zero]
      exact (congrArg Prod.snd hu).symm
    have := eq_of_exp_eq e (by rw [sub_zero, abs_lt]; constructor <;> linarith)
    linarith
  have hup : ∀ s t, (t = π ∨ t ∈ Ioo (-π) (Real.sin s)) → point s t ∉ range (upperCircle 0) := by
    rintro s t ht ⟨u, hu⟩
    have e1 : u = Circle.exp s := by
      have := congrArg angle hu
      rwa [angle_equator, angle_equator] at this
    have e : Circle.exp (Real.sin s) = Circle.exp t := by
      rw [e1] at hu
      simpa [equator_snd, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using congrArg Prod.snd hu
    have hs := Real.sin_le_one s
    have hs' := Real.neg_one_le_sin s
    rcases ht with rfl | ⟨h0, h1⟩
    · have := eq_of_exp_eq e (by rw [abs_lt]; constructor <;> linarith)
      linarith
    · have := eq_of_exp_eq e (by rw [abs_lt]; constructor <;> linarith)
      linarith
  have hb : bigonPoint = point (π / 2) (1 / 2) := rfl
  refine SpinClass.not_isGeneratorSpinClass_of_sides coefficients coefficients_injective
    continuous_coefficients contMDiff_sideBand ?_ ?_ (fun _ => equator_mem _ _)
    injective_mfderiv_sideBand
    (Ra := (fun a : ℝ × ℝ => point a.1 a.2) '' (univ ×ˢ Ioo 0 π))
    (Rb := (fun a : ℝ × ℝ => point a.1 (-π + a.2 * (Real.sin a.1 + π))) '' (univ ×ˢ Ioo 0 1))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_ _
    (c₀ := lineTimesPlane ((1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))
    (coefficients_frame 0)
  · intro θ
    simp [sideBand, point, Circle.exp_add]
  · intro θ hθ θ' hθ' h
    have e := congrArg angle h
    simp only [sideBand, point, angle_equator] at e
    exact eq_of_exp_eq e (by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2])
  · rintro _ ⟨a, -, rfl⟩
    exact equator_mem _ _
  · rintro _ ⟨a, -, rfl⟩
    exact equator_mem _ _
  · refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    exact continuous_equator.comp
      (f := fun a : ℝ × ℝ => (Circle.exp a.2, Circle.exp a.1)) (by fun_prop)
  · refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
    exact continuous_equator.comp (f := fun a : ℝ × ℝ =>
      (Circle.exp (-π + a.2 * (Real.sin a.1 + π)), Circle.exp a.1)) (by fun_prop)
  · exact ⟨(π / 2, 1 / 2), ⟨mem_univ _, by norm_num, by linarith⟩, rfl⟩
  · refine ⟨(π / 2, (1 / 2 + π) / (1 + π)), ⟨mem_univ _, by positivity, ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]
      linarith
    · show point (π / 2) _ = point (π / 2) (1 / 2)
      rw [Real.sin_pi_div_two, div_mul_cancel₀ _ (by linarith : (1 + π) ≠ 0)]
      ring_nf
  · rintro i q (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨θ, rfl⟩) <;> rw [Subsingleton.elim i 0]
    · exact hfar _ ⟨ha.1, ha.2.le⟩ _
    · exact hfar _ (by simp [Real.pi_pos]) _
  · rintro i q (⟨a, ⟨-, ha⟩, rfl⟩ | ⟨θ, rfl⟩) <;> rw [Subsingleton.elim i 0]
    · exact hup _ _ (Or.inr ⟨by nlinarith [ha.1, Real.neg_one_le_sin a.1],
        by nlinarith [ha.2, Real.neg_one_le_sin a.1]⟩)
    · exact hup _ _ (Or.inl (sub_zero π))
  · rintro θ ⟨a, ⟨-, ha⟩, e⟩
    have := eq_of_exp_eq (congrArg Prod.snd e)
      (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2])
    linarith [ha.2]
  · rintro θ ⟨a, ⟨-, ha⟩, e⟩
    have h1 : -π < -π + a.2 * (Real.sin a.1 + π) := by
      nlinarith [ha.1, Real.neg_one_le_sin a.1]
    have h2 : -π + a.2 * (Real.sin a.1 + π) < 1 := by
      nlinarith [ha.2, Real.sin_le_one a.1, Real.neg_one_le_sin a.1]
    have := eq_of_exp_eq (congrArg Prod.snd e) (by rw [abs_lt]; constructor <;> linarith)
    linarith
  · intro θ
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with l hl
    exact ⟨(θ, π - l), ⟨mem_univ _, by linarith [hl.2], by linarith [hl.1]⟩, rfl⟩
  · intro θ
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with l hl
    have hd : 0 < Real.sin θ + π := by linarith [Real.neg_one_le_sin θ]
    refine ⟨(θ, -l / (Real.sin θ + π)), ⟨mem_univ _, div_pos (by linarith [hl.2]) hd, ?_⟩, ?_⟩
    · rw [div_lt_one hd]
      linarith [hl.1, Real.neg_one_le_sin θ]
    · show point θ _ = point θ (π - l)
      rw [div_mul_cancel₀ _ hd.ne']
      refine congrArg (fun a => equator a (Circle.exp θ)) ?_
      rw [show π - l = -π + -l + 2 * π by ring, Circle.exp_add_two_pi]
  · intro k
    rw [Subsingleton.elim k 0]
    exact hxα
  · intro k
    rw [Subsingleton.elim k 0]
    exact hxβ

end SphereCircleFinger

end FloerAnalysis
