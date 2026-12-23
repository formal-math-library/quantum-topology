import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ChartMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Frame

/-!
# Isometries in the invariant frame

An isometry of hyperbolic space moves the invariant frame by an orthogonal map of the tangent
vectors, and the values read at the base point by an isometry of the fibre. Both are smooth in
the point and multiplicative along composition.

## Main results

* `Canon.EquivariantForm.norm_frameRotation`
* `Canon.EquivariantForm.norm_fibreTransport`
-/

noncomputable section

open Set Topology Filter
open scoped MatrixGroups ContDiff ComplexConjugate

namespace Canon.EquivariantForm

open UpperHalfSpace3

/-- The isometry to the base point takes a point to the base point. -/
theorem toBasePoint_apply (p : UpperHalfSpace3) : toBasePoint p.toEuclidean p = default := by
  have hp : 0 < p.toEuclidean 2 := p.height_pos
  have hs : (Real.sqrt p.height : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p.height_pos).ne'
  have hb : (⟨p.toEuclidean 0, p.toEuclidean 1⟩ : ℂ) = p.base := rfl
  rw [toBasePoint, dif_pos hp, hb, toIsometryEquiv_apply]
  set A : SL(2, ℂ) := dilationMatrix (Units.mk0 ((Real.sqrt (p.toEuclidean 2) : ℂ))⁻¹
    (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hp).ne'))) *
      translationMatrix (-p.base)
  have hA : A.1 = !![(Real.sqrt p.height : ℂ)⁻¹, -((Real.sqrt p.height : ℂ)⁻¹ * p.base);
      0, (Real.sqrt p.height : ℂ)] := by
    show (A : Matrix (Fin 2) (Fin 2) ℂ) = _
    simp only [A, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [translationMatrix, dilationMatrix, Matrix.mul_apply, Fin.sum_univ_two,
        show p.toEuclidean 2 = p.height from rfl]
  have hN : p.heightFactor A = p.height := by
    simp [heightFactor, hA, Complex.normSq_ofReal, Real.mul_self_sqrt p.height_pos.le]
  ext1
  · show (A • p).base = 0
    simp [smul_def, poincareExtension, hN, hA]
  · show (A • p).height = 1
    simp [smul_def, poincareExtension, hN, p.height_pos.ne']

/-- An isometry that fixes the base point keeps the fibre norm. -/
theorem fibreNormSq_adjoint_of_apply_eq {k : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (hk : k default = default) (X : Sl2) :
    fibreNormSq (Sl2.adjoint k X) = fibreNormSq X := by
  have h := (exists_matrix_smul k).choose_spec.choose_spec default
  show fibreNormSq (Sl2.ofMatrix ((exists_matrix_smul k).choose.1 *
    cond (exists_matrix_smul k).choose_spec.choose ((Sl2.toMatrix X).map conj) (Sl2.toMatrix X) *
      ((exists_matrix_smul k).choose⁻¹).1)) = _
  generalize (exists_matrix_smul k).choose_spec.choose = ε at h ⊢
  generalize (exists_matrix_smul k).choose = A at h ⊢
  have hA : A • (default : UpperHalfSpace3) = default := by
    rw [hk] at h
    cases ε
    · exact h.symm
    · rwa [cond_true, show conjugation default = default by
        ext1
        · exact map_zero conj
        · rfl, eq_comm] at h
  have hN : Complex.normSq (A 1 1) + Complex.normSq (A 1 0) = 1 := by
    have := congrArg UpperHalfSpace3.height hA
    simpa [smul_def, poincareExtension, heightFactor, default] using this
  have hb : A 0 1 * conj (A 1 1) + A 0 0 * conj (A 1 0) = 0 := by
    have := congrArg UpperHalfSpace3.base hA
    simpa [smul_def, poincareExtension, heightFactor, default, hN] using this
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := (Matrix.det_fin_two A.1).symm.trans A.2
  have hN' : A 1 1 * conj (A 1 1) + A 1 0 * conj (A 1 0) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hN, Complex.ofReal_one]
  have hd1 : A 1 1 = conj (A 0 0) := by
    have : conj (A 1 1) = A 0 0 := by
      linear_combination -(conj (A 1 1)) * hd - (A 1 0) * hb + (A 0 0) * hN'
    rw [← this, Complex.conj_conj]
  have hb1 : A 0 1 = -conj (A 1 0) := by
    linear_combination -(conj (A 1 0)) * hd + (A 1 1) * hb - (A 0 1) * hN'
  have hA1 : (A⁻¹).1 = !![conj (A 0 0), conj (A 1 0); -A 1 0, A 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hd1, hb1]
    simp
  have hA0 : A.1 = !![A 0 0, -conj (A 1 0); A 1 0, conj (A 0 0)] := by
    rw [← hd1, ← hb1]
    exact Matrix.eta_fin_two _
  rw [hd1, Complex.normSq_conj] at hN
  generalize A 0 0 = a at hN hA0 hA1
  generalize A 1 0 = c at hN hA0 hA1
  rw [hA1, hA0]
  have key : ∀ x y z : ℂ, fibreNormSq (Sl2.ofMatrix (!![a, -conj c; c, conj a] * !![x, y; z, -x] *
      !![conj a, conj c; -c, a])) = 2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 := fun x y z => by
    calc _ = (Complex.normSq a + Complex.normSq c) ^ 2 *
          (2 * ‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
          simp only [fibreNormSq, Sl2.ofMatrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.sq_norm,
            Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.cons_val, PiLp.toLp_apply]
          rw [show ((a * x + -conj c * z) * conj a + (a * y + -conj c * -x) * -c -
              ((c * x + conj a * z) * conj c + (c * y + conj a * -x) * a)) / 2 =
            (a * conj a - c * conj c) * x - conj c * conj a * z - a * c * y by ring]
          simp [Complex.normSq_apply]
          ring
      _ = _ := by rw [hN, one_pow, one_mul]
  cases ε
  · exact key _ _ _
  · rw [cond_true, show (Sl2.toMatrix X).map conj =
        !![conj (X 0), conj (X 1); conj (X 2), -conj (X 0)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Sl2.toMatrix]]
    exact (key _ _ _).trans (by simp [fibreNormSq])

/-- The reading at the base point, undone. -/
def fromFibre (v : Space) : Fibre →L[ℝ] Sl2 :=
  (Sl2.adjoint (toBasePoint v)⁻¹).comp fibreCoord.symm.toContinuousLinearMap

/-- Reading at the base point after undoing it. -/
@[simp]
theorem toFibre_fromFibre (v : Space) (Y : Fibre) : toFibre v (fromFibre v Y) = Y := by
  simp [toFibre, fromFibre, ← Sl2.adjoint_mul, Sl2.adjoint_one]

/-- Undoing the reading at the base point. -/
@[simp]
theorem fromFibre_toFibre (v : Space) (X : Sl2) : fromFibre v (toFibre v X) = X := by
  simp [toFibre, fromFibre, ← Sl2.adjoint_mul, Sl2.adjoint_one]

/-- The inverse of the reading at the base point in coordinates. -/
theorem fromFibre_apply {v : Space} (hv : v ∈ upperHalf) (Y : Fibre) :
    fromFibre v Y = !₂[Y 0 / (Real.sqrt 2 : ℂ) + horizontal v * (Y 2 / (v 2 : ℂ)),
      (v 2 : ℂ) * Y 1 - 2 * horizontal v * (Y 0 / (Real.sqrt 2 : ℂ)) -
        horizontal v ^ 2 * (Y 2 / (v 2 : ℂ)), Y 2 / (v 2 : ℂ)] := by
  conv_rhs => rw [← fromFibre_toFibre v (!₂[_, _, _] : Sl2)]
  congr 1
  have hv0 : (v 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hv)
  rw [toFibre_apply hv]
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp <;> field_simp
  ring

/-- Undoing the reading at the base point depends smoothly on the point. -/
theorem contDiffOn_fromFibre : ContDiffOn ℝ ∞ fromFibre upperHalf := by
  refine contDiffOn_clm_apply.2 fun Y => ContDiffOn.congr ?_ fun w hw => fromFibre_apply hw Y
  have ht : ContDiffOn ℝ ∞ (fun w : Space => (w 2 : ℂ)) upperHalf :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))).contDiff.contDiffOn
  have hti : ContDiffOn ℝ ∞ (fun w : Space => (w 2 : ℂ)⁻¹) upperHalf :=
    ht.inv fun w hw => Complex.ofReal_ne_zero.2 (ne_of_gt hw)
  have hz : ContDiffOn ℝ ∞ (fun w => horizontal w) upperHalf := horizontal.contDiff.contDiffOn
  refine (contDiffOn_piLp 2).2 fun i => ?_
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, div_eq_mul_inv] <;> fun_prop

/-- The map of the fibre that an isometry induces at a point. -/
def fibreTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) : Fibre →L[ℝ] Fibre :=
  (toFibre (chartMap γ v)).comp ((Sl2.adjoint γ).comp (fromFibre v))

/-- The transport of a value read at the base point. -/
theorem fibreTransport_toFibre (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) (X : Sl2) :
    fibreTransport γ v (toFibre v X) = toFibre (chartMap γ v) (Sl2.adjoint γ X) := by
  simp [fibreTransport]

/-- The transport is an isometry of the fibre. -/
theorem norm_fibreTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) (Y : Fibre) : ‖fibreTransport γ v Y‖ = ‖Y‖ := by
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
  have hk : (toBasePoint (γ p).toEuclidean * γ * (toBasePoint p.toEuclidean)⁻¹) default =
      default := by
    show toBasePoint (γ p).toEuclidean (γ ((toBasePoint p.toEuclidean)⁻¹ default)) = _
    rw [← toBasePoint_apply p, show ((toBasePoint p.toEuclidean)⁻¹ : UpperHalfSpace3 ≃ᵢ _)
        (toBasePoint p.toEuclidean p) = p from (toBasePoint p.toEuclidean).symm_apply_apply p,
      toBasePoint_apply, toBasePoint_apply]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h := fibreNormSq_adjoint_of_apply_eq hk (fibreCoord.symm Y)
  rw [← norm_fibreCoord_sq, ← norm_fibreCoord_sq, Sl2.adjoint_mul, Sl2.adjoint_mul,
    ContinuousLinearEquiv.apply_symm_apply] at h
  simpa [fibreTransport, toFibre, fromFibre, chartMap_toEuclidean] using h

/-- Transports compose. -/
theorem fibreTransport_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) :
    fibreTransport (γ * δ) v = (fibreTransport γ (chartMap δ v)).comp (fibreTransport δ v) :=
  ContinuousLinearMap.ext fun Y => by simp [fibreTransport, chartMap_mul, Sl2.adjoint_mul]

/-- The transport of the identity. -/
theorem fibreTransport_one {v : Space} (hv : v ∈ upperHalf) :
    fibreTransport 1 v = ContinuousLinearMap.id ℝ Fibre :=
  ContinuousLinearMap.ext fun Y => by simp [fibreTransport, chartMap_one hv, Sl2.adjoint_one]

/-- The transport depends smoothly on the point. -/
theorem contDiffOn_fibreTransport (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ContDiffOn ℝ ∞ (fibreTransport γ) upperHalf :=
  (contDiffOn_toFibre.comp (contDiffOn_chartMap γ) (mapsTo_chartMap γ)).clm_comp
    (contDiffOn_const.clm_comp contDiffOn_fromFibre)

/-- The map of tangent vectors in the invariant frame that an isometry induces at a point. -/
def frameRotation (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (v : Space) : Space →L[ℝ] Space :=
  (v 2 / chartMap γ v 2) • fderiv ℝ (chartMap γ) v

/-- Isometries in coordinates keep the distance quotient of the upper half-space. -/
theorem norm_chartMap_sub_sq (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v w : Space}
    (hv : v ∈ upperHalf) (hw : w ∈ upperHalf) :
    ‖chartMap γ w - chartMap γ v‖ ^ 2 * (v 2 * w 2) =
      ‖w - v‖ ^ 2 * (chartMap γ v 2 * chartMap γ w 2) := by
  obtain ⟨p, rfl⟩ := exists_toEuclidean_eq hv
  obtain ⟨q, rfl⟩ := exists_toEuclidean_eq hw
  have h := congrArg Real.cosh (γ.dist_eq q p)
  rw [cosh_dist, cosh_dist, add_right_inj, div_eq_div_iff
    (by positivity [(γ q).height_pos, (γ p).height_pos])
    (by positivity [q.height_pos, p.height_pos]), dist_eq_norm, dist_eq_norm] at h
  rw [chartMap_toEuclidean, chartMap_toEuclidean]
  show _ * (p.height * q.height) = _ * ((γ p).height * (γ q).height)
  linarith

/-- The rotation of the frame is orthogonal. -/
theorem norm_frameRotation (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) (u : Space) : ‖frameRotation γ v u‖ = ‖u‖ := by
  have hv2 : 0 < v 2 := hv
  have hf2 : 0 < chartMap γ v 2 := mapsTo_chartMap γ hv
  have hd : HasFDerivAt (chartMap γ) (fderiv ℝ (chartMap γ) v) v :=
    (((contDiffOn_chartMap γ).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hv)).hasFDerivAt
  set L := fderiv ℝ (chartMap γ) v
  have hline : Tendsto (fun s : ℝ => v + s • u) (𝓝[≠] 0) (𝓝 v) := by
    have : Continuous fun s : ℝ => v + s • u := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun s : ℝ => s⁻¹ • (chartMap γ (v + s • u) - chartMap γ v)) (𝓝[≠] 0)
      (𝓝 (L u)) :=
    (hd.hasLineDerivAt u).tendsto_slope_zero
  have h2 : Tendsto (fun s : ℝ => (v + s • u) 2) (𝓝[≠] 0) (𝓝 (v 2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto v).comp hline
  have hg2 : Tendsto (fun s : ℝ => chartMap γ (v + s • u) 2) (𝓝[≠] 0) (𝓝 (chartMap γ v 2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp
      (hd.continuousAt.tendsto.comp hline)
  have hlim : ‖L u‖ ^ 2 * (v 2 * v 2) = ‖u‖ ^ 2 * (chartMap γ v 2 * chartMap γ v 2) := by
    refine tendsto_nhds_unique (((hs.norm.pow 2).mul (tendsto_const_nhds.mul h2)).congr' ?_)
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hg2))
    filter_upwards [hline (isOpen_upperHalf.mem_nhds hv), self_mem_nhdsWithin] with s hs' hs0
    have h := norm_chartMap_sub_sq γ hv hs'
    simp only [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h ⊢
    have hs0' : s ≠ 0 := hs0
    field_simp
    linarith
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  show ‖(v 2 / chartMap γ v 2) • L u‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hv2.le hf2.le)]
  field_simp
  linear_combination hlim

/-- Rotations compose. -/
theorem frameRotation_mul (γ δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {v : Space}
    (hv : v ∈ upperHalf) :
    frameRotation (γ * δ) v = (frameRotation γ (chartMap δ v)).comp (frameRotation δ v) := by
  have hd : ∀ (k : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {w : Space}, w ∈ upperHalf →
      DifferentiableAt ℝ (chartMap k) w := fun k w hw =>
    ((contDiffOn_chartMap k).differentiableOn (by simp)).differentiableAt
      (isOpen_upperHalf.mem_nhds hw)
  have hne : chartMap δ v 2 ≠ 0 := ne_of_gt (mapsTo_chartMap δ hv)
  rw [frameRotation, frameRotation, frameRotation, chartMap_mul,
    show chartMap (γ * δ) = chartMap γ ∘ chartMap δ from funext (chartMap_mul γ δ),
    fderiv_comp v (hd γ (mapsTo_chartMap δ hv)) (hd δ hv), ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_smul]
  congr 1
  field_simp

/-- The rotation of the identity. -/
theorem frameRotation_one {v : Space} (hv : v ∈ upperHalf) :
    frameRotation 1 v = ContinuousLinearMap.id ℝ Space := by
  have h : chartMap 1 =ᶠ[𝓝 v] id :=
    eventually_of_mem (isOpen_upperHalf.mem_nhds hv) fun w hw => chartMap_one hw
  rw [frameRotation, h.fderiv_eq, fderiv_id, chartMap_one hv, div_self (ne_of_gt hv), one_smul]

/-- The rotation depends smoothly on the point. -/
theorem contDiffOn_frameRotation (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    ContDiffOn ℝ ∞ (frameRotation γ) upperHalf := by
  have h2 : ContDiff ℝ ∞ fun w : Space => w 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (h2.contDiffOn.div (h2.comp_contDiffOn (contDiffOn_chartMap γ)) fun w hw =>
    ne_of_gt (mapsTo_chartMap γ hw)).smul
      ((contDiffOn_chartMap γ).fderiv_of_isOpen isOpen_upperHalf le_rfl)

end Canon.EquivariantForm

end
