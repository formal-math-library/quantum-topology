import Canon.Lemmas.Port.Manifold.Disc.Morse
import Canon.Lemmas.Port.Notions.Manifold.ProductOrientation
import Canon.Lemmas.Port.Notions.TQFT.Circle

/-!
# The collar of the disc and orientations

With the circle oriented counter-clockwise and put before the half-line, which points into the
disc, the collar preserves orientations.
-/

open scoped Manifold Topology ContDiff
open Function Set Module Filter

noncomputable section

namespace Port

/-- A linear isomorphism that carries one positive frame to a positive frame preserves
orientations. -/
theorem preservesOrientation_of_isPositiveFrame {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] {A : E →ₗ[ℝ] F}
    {o : Orientation ℝ E (Fin (finrank ℝ E))} {o' : Orientation ℝ F (Fin (finrank ℝ F))}
    (hA : Bijective A) {v : Fin (finrank ℝ E) → E} (hv : IsPositiveFrame o v)
    (h : finrank ℝ F = finrank ℝ E) (hAv : IsPositiveFrame o' (frameMap A h v)) :
    PreservesOrientation A o o' := by
  refine (preservesOrientation_or_neg hA o o').resolve_right ?_
  rintro ⟨h', hneg⟩
  exact hAv.not_neg ((hneg v).1 hv)

namespace Manifold.CollaredDisc

open TQFT

/-- At `(0, 0)` the polar map `(θ, t) ↦ (1 - collarProfile t) • exp (i θ)` sends the standard frame
to `(i, -1)`, which is positive. -/
theorem hasFDerivAt_planeCollar_exp :
    HasFDerivAt (fun q : ℝ × ℝ ↦ planeCollar (Circle.exp q.1, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ)) ((0 : ℝ), (0 : ℝ)) := by
  have hp : HasDerivAt collarProfile 1 0 := by
    refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num)] with s hs
    exact collarProfile_of_le hs.le
  have he : HasDerivAt (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) Complex.I 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp
    simpa [Circle.coe_exp] using this
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - collarProfile q.2)
      (-ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (0 : ℝ)) := by
    have h := (hp.hasFDerivAt (𝕜 := ℝ)).comp ((0 : ℝ), (0 : ℝ))
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine (h.const_sub (1 : ℝ)).congr_fderiv ?_
    ext <;> simp
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ ↦ (Circle.exp q.1 : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I) ((0 : ℝ), (0 : ℝ)) := by
    have h := (he.hasFDerivAt (𝕜 := ℝ)).comp ((0 : ℝ), (0 : ℝ))
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h.congr_fderiv ?_
    ext <;> simp
  exact (h₁.smul h₂).congr_fderiv (by ext <;> simp [collarProfile_zero, sub_eq_add_neg])

/-- The counter-clockwise circle followed by the radius pointing inwards gives the orientation of
the plane along the whole extended collar. -/
theorem isOrientationPreserving_planeCollar :
    IsOrientationPreserving (circleOrientation.prod ManifoldOrientation.real)
      (ManifoldOrientation.ofVectorSpace
        ((Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation))
      planeCollar := by
  have hsm : MDifferentiable ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) planeCollar :=
    contMDiff_planeCollar.mdifferentiable (by simp)
  have hexp : MDifferentiable 𝓘(ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  have hpm : IsOrientationPreserving (ManifoldOrientation.real.prod ManifoldOrientation.real)
      (circleOrientation.prod ManifoldOrientation.real) (Prod.map Circle.exp id) :=
    isOrientationPreserving_circleExp.prodMap (isOrientationPreserving_id _) hexp
      mdifferentiable_id
  have h₀ : PreservesOrientationAt (ManifoldOrientation.real.prod ManifoldOrientation.real)
      (ManifoldOrientation.ofVectorSpace
        ((Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation))
      (planeCollar ∘ Prod.map Circle.exp id) (0, 0) := by
    set A : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight Complex.I -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ)
    have hd : differential (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ)
        (planeCollar ∘ Prod.map Circle.exp id) (0, 0) = A := by
      rw [differential, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact hasFDerivAt_planeCollar_exp.fderiv
    show PreservesOrientation (differential _ _ _ _).toLinearMap _ _
    rw [hd]
    have hA : Bijective A := by
      refine ⟨fun a b hab ↦ ?_, fun z ↦ ⟨(z.im, -z.re), ?_⟩⟩
      · have hr := congrArg Complex.re hab
        have hi := congrArg Complex.im hab
        simp [A] at hr hi
        exact Prod.ext hi hr
      · apply Complex.ext <;> simp [A]
    refine preservesOrientation_of_isPositiveFrame hA
      (v := prodFrame (fun _ ↦ (1 : ℝ)) fun _ ↦ (1 : ℝ)) ?_
      (by rw [Complex.finrank_real_complex, finrank_prod, finrank_self]) ?_
    · rw [ManifoldOrientation.prod_orient, isPositiveFrame_prodOrientation_iff]
      have h1 : IsPositiveFrame (ManifoldOrientation.real.orient (0 : ℝ)) fun _ ↦ (1 : ℝ) := by
        have h := isPositiveFrame_orientation_self
          ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm))
        simpa [ManifoldOrientation.real, realOrientation, ManifoldOrientation.ofVectorSpace,
          Function.comp_def] using h
      exact .inl ⟨h1, h1⟩
    · rw [show (ManifoldOrientation.ofVectorSpace
          ((Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
          ).orient ((planeCollar ∘ Prod.map Circle.exp id) (0, 0)) =
        (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation
        from rfl, Basis.isPositiveFrame_orientation, Basis.det_reindex, Basis.det_apply,
        Matrix.det_fin_two]
      simp [Basis.toMatrix_apply, frameMap, prodFrame, prodFrameEquiv, A,
        Complex.coe_basisOneI_repr, finSumFinEquiv, Fin.addCases]
  have h₁ := PreservesOrientationAt.of_comp_right
    (f := Prod.map Circle.exp id) (g := planeCollar) (hpm (0, 0)) h₀ (hsm _)
    ((hexp _).prodMap mdifferentiableAt_id)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  exact fun q ↦ h₁.of_isPreconnected isPreconnected_univ
    (fun y _ ↦ (contMDiff_planeCollar y).of_le (WithTop.coe_le_coe.2 le_top))
    (fun y _ ↦ bijective_differential (isLocalDiffeomorph_planeCollar y) (by simp))
    (mem_univ _) (mem_univ q)

/-- The collar preserves orientations, for any orientation of the half-line in which the
coordinate increases. -/
theorem isOrientationPreserving_collar
    (oh : ManifoldOrientation (𝓡∂ 1) (EuclideanHalfSpace 1))
    (hoh : IsOrientationPreserving oh ManifoldOrientation.real halfLineCoord) :
    IsOrientationPreserving (circleOrientation.prod oh) orientation collar := fun p ↦ by
  have hid : MDifferentiable (𝓡 1) (𝓡 1) (id : Circle → Circle) := mdifferentiable_id
  have hco : MDifferentiable (𝓡∂ 1) 𝓘(ℝ) halfLineCoord :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiable one_ne_zero
  have h := (isOrientationPreserving_planeCollar.comp
    ((isOrientationPreserving_id circleOrientation).prodMap hoh hid hco)
    (contMDiff_planeCollar.mdifferentiable (by simp)) (hid.prodMap hco)) p
  exact PreservesOrientationAt.of_comp_left (f := collar) (g := val)
    (ManifoldOrientation.isOrientationPreserving_comap _ val _ _ (collar p)) h
    ((contMDiff_val _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))

end Manifold.CollaredDisc

end Port
