/-
The functional at a pair of a one-form and a spinor for a path of data, as a function of the time.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearTimes
import Canon.Lemmas.MonopoleFloer.Levels.Value
import Canon.Lemmas.SeibergWitten.FrameTransport.Family
import Canon.Lemmas.SeibergWitten.FrameTransport.RatioFamily
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The functional at different times

The frames of a path of data, which stand for the metrics, and the perturbations by one-forms
depend on the time.  At a fixed pair of a one-form and a spinor, the perturbed functional is an
integral for one of the frames, whose integrand is bilinear in coefficients that depend smoothly on
the time and in terms of the pair.  So it has a derivative in the time, which is Lipschitz with one
constant for all pairs with bounded norm and gradient.

## Main definition

* `FurtherProofs.MonopoleKnot.functionalChange`: the density of the functional in another frame.

## Main results

* `FurtherProofs.MonopoleKnot.chernSimonsDirac_add_fieldInner_mulVec`: the functional in another
  frame.
* `FurtherProofs.MonopoleKnot.DataPath.det_frameMatrix_pos`: the frames have one orientation.
* `FurtherProofs.MonopoleKnot.DataPath.hasDerivAt_value`: the derivative in the time.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_hasDerivAt_value`: it is bounded and
  Lipschitz, with constants in terms of the norm and the gradient of the pair.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasDerivAt_value`: one constant for all pairs with
  bounded norm and gradient.
-/

open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology
open Filter Set Manifold MeasureTheory MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {b : Y → Fin 3 → ℝ} {z : MonopoleFloer.Field Y}

variable (u b z) in
/-- The density of the functional for the frame `e'` and the form `b`, at the pair `z`, without the
part of the one-form alone, in terms of the frame `e`. -/
def functionalChange (y : Y) : ℝ :=
  frameRatio he e' y * (-(1 / 2) * ∑ i, ∑ j, frameMatrix he e' y i j * ⟪z.2 y, imQ (Pi.single i 1) *
      spinorDeriv he u y (z.1 y) (z.2 y) (fun j => frameDeriv e j z.2 y) j⟫ -
    1 / 4 * ((∑ i, imQ (Pi.single i 1) *
      (spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y)).re * ‖z.2 y‖ ^ 2) +
    1 / 4 * ∑ k, b y k * (frameMatrix he e' y *ᵥ z.1 y) k)

private theorem inner_mul_self (q φ : ℍ[ℝ]) : ⟪φ, q * φ⟫ = q.re * ‖φ‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

/-- The density of the functional in another frame. -/
theorem frameRatio_mul_functionalDensity (h : direction he' u' = direction he u)
    (hz : IsSmoothField z) {y : Y} (hdet : 0 < (frameMatrix he e' y).det) :
    frameRatio he e' y * (functionalDensity he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2) y +
      1 / 4 * ∑ k, b y k * (frameMatrix he e' y *ᵥ z.1 y) k) =
        functionalChange he he' u b z y + functionalDensity he u (z.1, 0) y := by
  have h1 : functionalDensity he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2) y =
      1 / 2 * ⟪z.2 y, diracOperator he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y) z.2 y⟫ +
        functionalDensity he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y, 0) y := by
    simp [functionalDensity]
  rw [← FlowAsymptotics.frameRatio_mul_functionalDensity_mulVec he he' h hz.1 hdet, h1,
    functionalChange]
  set V := spinorDeriv he u y (z.1 y) (z.2 y) fun j => frameDeriv e j z.2 y
  set q := ∑ i, imQ (Pi.single i 1) *
    (spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y) with hq
  have h2 : diracOperator he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y) z.2 y =
      -∑ i, ∑ j, frameMatrix he e' y i j • (imQ (Pi.single i 1) * V j) -
        (1 / 2 : ℝ) • (q * z.2 y) := by
    simp only [hq, diracOperator, dirac, spinorDeriv_mulVec he he' h, SeibergWitten.clifford,
      smul_sub, Finset.sum_sub_distrib, mul_add, mul_sub, Finset.mul_sum, mul_smul_comm, sub_mul,
      Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, mul_assoc, Finset.sum_add_distrib,
      smul_comm (1 / 2 : ℝ)]
    abel
  simp only [h2, inner_sub_right, inner_neg_right, inner_sum, real_inner_smul_right, inner_mul_self]
  ring

/-- The coefficients of the functional in another frame. -/
private def frameCoeff (b : Y → Fin 3 → ℝ) (y : Y) : Fin 3 × Fin 3 ⊕ Option (Fin 3) → ℝ
  | .inl p => -(1 / 2) * frameRatio he e' y * frameMatrix he e' y p.1 p.2
  | .inr none => -(1 / 4) * frameRatio he e' y * (∑ i, imQ (Pi.single i 1) *
      (spinCoeff he' i y - ∑ j, frameMatrix he e' y i j • spinCoeff he j y)).re
  | .inr (some l) => 1 / 4 * frameRatio he e' y * ∑ k, b y k * frameMatrix he e' y k l

variable (u) in
/-- The terms of a pair in the functional. -/
private def frameTerm (z : MonopoleFloer.Field Y) (y : Y) : Fin 3 × Fin 3 ⊕ Option (Fin 3) → ℝ
  | .inl p => ⟪z.2 y, imQ (Pi.single p.1 1) *
      spinorDeriv he u y (z.1 y) (z.2 y) (fun j => frameDeriv e j z.2 y) p.2⟫
  | .inr none => ‖z.2 y‖ ^ 2
  | .inr (some l) => z.1 y l

private theorem functionalChange_eq (y : Y) :
    functionalChange he he' u b z y = frameCoeff he he' b y ⬝ᵥ frameTerm he u z y := by
  have h : ∑ k, b y k * (frameMatrix he e' y *ᵥ z.1 y) k =
      ∑ l, (∑ k, b y k * frameMatrix he e' y k l) * z.1 y l := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  simp only [functionalChange, h, dotProduct, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_prod_type, frameCoeff, frameTerm, mul_assoc, ← Finset.mul_sum]
  ring

/-- The coefficients for a smooth family of frames are smooth. -/
private theorem contMDiff_frameCoeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ)
    (hdet : ∀ s y, 0 < (frameMatrix he (f s) y).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : V × Y => frameMatrix he (f p.1) p.2 i j) {b : V → Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => b p.1 p.2) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 × Fin 3 ⊕ Option (Fin 3) → ℝ) ∞
      fun p : V × Y => frameCoeff he (hf p.1) (b p.1) p.2 := by
  have hr := contMDiff_frameRatio_family he hdet hA
  refine contMDiff_pi_space.2 fun i => ?_
  rcases i with p | _ | l
  · exact (contMDiff_const.mul hr).mul (hA p.1 p.2)
  · have hq : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : V × Y =>
        ∑ i, imQ (Pi.single i 1) * (spinCoeff (hf p.1) i p.2 -
          ∑ j, frameMatrix he (f p.1) p.2 i j • spinCoeff he j p.2) :=
      .sum fun i _ => contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) contMDiff_const
        ((contMDiff_spinCoeff_family he hf hA i).sub (.sum fun j _ => (hA i j).smul
          (contMDiff_family_of_point (contMDiff_spinCoeff j))))
    refine (contMDiff_const.mul hr).mul
      (((innerSL ℝ (1 : ℍ[ℝ])).contMDiff.comp hq).congr fun p => ?_)
    simp [Quaternion.inner_def]
  · exact (contMDiff_const.mul hr).mul (.sum fun k _ => (contMDiff_pi_space.1 hb k).mul (hA k l))

private theorem contMDiff_frameTerm (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 × Fin 3 ⊕ Option (Fin 3) → ℝ) ∞
      fun p : ℝ × Y => frameTerm he u (z p.1) p.2 := by
  refine contMDiff_pi_space.2 fun i => ?_
  rcases i with p | _ | l
  · exact contMDiff_bilin (innerSL ℝ) hz.2 (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      contMDiff_const (contMDiff_spinorDeriv_family he hdir hz p.2))
  · exact (contDiff_norm_sq ℝ).comp_contMDiff hz.2
  · exact contMDiff_pi_space.1 hz.1 l

private theorem continuous_frameTerm (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hz : IsSmoothField z) : Continuous (frameTerm he u z) :=
  (contMDiff_frameTerm he hdir (z := fun _ => z) ⟨contMDiff_family_of_point hz.1,
    contMDiff_family_of_point hz.2⟩).continuous.comp (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop)

/-- **The product rule** for the functional in a moving frame at a moving pair. -/
theorem hasDerivAt_functionalChange_of_isSmoothFamily
    {f : ℝ → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (hf : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (f s) univ)
    (hdet : ∀ s y, 0 < (frameMatrix he (f s) y).det)
    (hA : ∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℝ × Y => frameMatrix he (f p.1) p.2 i j) {b : ℝ → Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {t : ℝ} {y : Y} {D D' : ℝ}
    (h : HasDerivAt (fun s => functionalChange he (hf s) u (b s) (z t) y) D t)
    (h' : HasDerivAt (fun s => functionalChange he (hf t) u (b t) (z s) y) D' t) :
    HasDerivAt (fun s => functionalChange he (hf s) u (b s) (z s) y) (D + D') t := by
  have hc := hasDerivAt_pi.1 (((contMDiff_frameCoeff he hf hdet hA hb).comp
    (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable
      (by simp) t).hasDerivAt
  have hF := hasDerivAt_pi.1 (((contMDiff_frameTerm he hdir hz).comp
    (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff.differentiable
      (by simp) t).hasDerivAt
  simp only [functionalChange_eq, dotProduct] at h h' ⊢
  have h1 := h.unique (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hc i).mul_const _)
  have h2 := h'.unique (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hF i).const_mul _)
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hc i).fun_mul (hF i)).congr_deriv ?_
  rw [h1, h2, Finset.sum_add_distrib]
  rfl

private theorem sum_abs_frameTerm_le (y : Y) : ∑ i, |frameTerm he u z y i| ≤
    6 * (‖z.2 y‖ ^ 2 + ∑ k, z.1 y k ^ 2) + 2 * sliceDensity he u z y + 2 := by
  set V := spinorDeriv he u y (z.1 y) (z.2 y) fun j => frameDeriv e j z.2 y
  have h1 (i j : Fin 3) : |⟪z.2 y, imQ (Pi.single i 1) * V j⟫| ≤ (‖z.2 y‖ ^ 2 + ‖V j‖ ^ 2) / 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_mul, norm_imQ_single, one_mul]
    linarith [two_mul_le_add_sq ‖z.2 y‖ ‖V j‖]
  have h2 (l : Fin 3) : |z.1 y l| ≤ (1 + z.1 y l ^ 2) / 2 := by
    rw [← sq_abs]
    linarith [two_mul_le_add_sq 1 |z.1 y l|]
  have h3 : 0 ≤ ∑ k, starCurvature he u z.1 y k ^ 2 := by positivity
  have h4 : 0 ≤ ‖z.2 y‖ ^ 4 := by positivity
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, frameTerm,
    sliceDensity, abs_sq]
  have h5 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 i j
  have h6 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h2 l
  simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h5 h6
  push_cast at h5 h6
  have h7 : 0 ≤ ∑ j, ‖V j‖ ^ 2 := by positivity
  have h8 : 0 ≤ ∑ l, z.1 y l ^ 2 := by positivity
  linarith [sq_nonneg ‖z.2 y‖]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

omit [T2Space Y] in
/-- **The functional in another frame.** -/
theorem chernSimonsDirac_add_fieldInner_mulVec
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h : direction he' u' = direction he u) (hz : IsSmoothField z)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hdet : ∀ y, 0 < (frameMatrix he e' y).det) :
    chernSimonsDirac he' u' (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2) +
        fieldInner e' (b, 0) (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2) =
      ∫ y, functionalChange he he' u b z y ∂frameVolume e + chernSimonsDirac he u (z.1, 0) := by
  have hz' : IsSmoothField (fun y => frameMatrix he e' y *ᵥ z.1 y, z.2) :=
    ⟨contMDiff_pi_space.2 fun i => .sum (t := Finset.univ) fun j _ =>
      (contMDiff_frameMatrix he he' i j).mul (contMDiff_pi_space.1 hz.1 j), hz.2⟩
  have hz0 : IsSmoothField ((z.1, 0) : MonopoleFloer.Field Y) := ⟨hz.1, contMDiff_const⟩
  have hc : Continuous (frameCoeff he he' b) := (contMDiff_frameCoeff he (fun _ : ℝ => he')
    (fun _ => hdet) (fun i j => contMDiff_family_of_point (contMDiff_frameMatrix he he' i j))
      (b := fun _ => b) (contMDiff_family_of_point hb)).continuous.comp
        (f := fun y : Y => ((0 : ℝ), y)) (by fun_prop)
  have hF := continuous_frameTerm he hdir hz
  have hi : Integrable (functionalChange he he' u b z) (frameVolume e) :=
    (integrable_frameVolume he (hc.dotProduct hF)).congr
      (ae_of_all _ fun y => (functionalChange_eq he he' y).symm)
  rw [chernSimonsDirac_eq he' u' hz', chernSimonsDirac_eq he u hz0, fieldInner,
    ← integral_add (integrable_functionalDensity he' u' (h ▸ hdir) hz')
      (integrable_frameVolume he' (continuous_fieldInner ⟨hb, contMDiff_const⟩ hz')),
    ← integral_add hi (integrable_functionalDensity he u hdir hz0),
    integral_frameVolume_eq_integral_frameRatio_smul he he']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  refine Eq.trans ?_ (frameRatio_mul_functionalDensity he he' h hz (hdet y) (b := b))
  simp

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]

section Family

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- All frames of a path have the same orientation. -/
theorem det_frameMatrix_pos (P : DataPath Y V) (s t : V) (y : Y) :
    0 < (frameMatrix (P.isLocalFrameOn t) (P.frame s) y).det := by
  have hc : Continuous fun s => (frameMatrix (P.isLocalFrameOn t) (P.frame s) y).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      (P.contMDiff_frameMatrix t i j).continuous.comp (f := fun s : V => (s, y)) (by fun_prop))
  by_contra! h
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨s, h⟩
    ⟨t, by simp [frameMatrix_self (P.isLocalFrameOn t) y]⟩
  exact (isUnit_det_frameMatrix (P.isLocalFrameOn t) (P.isLocalFrameOn r) y).ne_zero hr

variable [ConnectedSpace Y] {P : DataPath Y V}

omit [ConnectedSpace Y] in
private theorem contMDiff_coeff (t : V) :
    ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 × Fin 3 ⊕ Option (Fin 3) → ℝ) ∞ fun p : V × Y =>
      frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn p.1) (P.form p.1) p.2 :=
  contMDiff_frameCoeff _ P.isLocalFrameOn (P.det_frameMatrix_pos · t) (P.contMDiff_frameMatrix t)
    P.contMDiff_form

private theorem value_transfer {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (s t : V)
    (m : ℤ) : (P.datum s).value (P.transfer t s x) m =
      ∫ y : (P.datum t).Slice, frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn s) (P.form s) y ⬝ᵥ
        frameTerm (P.isLocalFrameOn t) (P.datum t).field x y ∂frameVolume (P.datum t).frame +
      (chernSimonsDirac (P.datum t).isLocalFrameOn (P.datum t).field (x.1, 0) +
        2 * Real.pi ^ 2 * m) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (P.form s) :=
    P.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id)
  have h := chernSimonsDirac_add_fieldInner_mulVec (P.isLocalFrameOn t) (P.isLocalFrameOn s)
    (SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) (P.datum t).field
      (P.datum t).contMDiff_field (P.datum t).field_ne_zero) (u' := (P.datum s).field)
    (funext fun y => (direction_datum s y).trans (direction_datum t y).symm) hx hb
    (P.det_frameMatrix_pos s t)
  refine (SliceDatum.value_eq (D := P.datum s) rfl (isSmoothField_transfer hx) m).trans
    ((congrArg (· + _) h).trans ((add_assoc _ _ _).trans (congrArg (· + _) ?_)))
  exact integral_congr_ae (ae_of_all _ fun y => functionalChange_eq _ _ y)

/-- The terms of a pair are bounded by its norm and gradient. -/
private theorem exists_integral_abs_frameTerm_le (P : DataPath Y V) (t : V) : ∃ C ≥ 0,
    ∀ x, IsSmoothField x →
      ∫ y : (P.datum t).Slice, ∑ i, |frameTerm (P.isLocalFrameOn t) (P.datum t).field x y i|
        ∂frameVolume (P.datum t).frame ≤ C * (1 + fieldNorm (P.datum t).frame 0 x ^ 2 +
          fieldNorm (P.datum t).frame 0 (gradient (P.datum t).isLocalFrameOn (P.datum t).field
            (P.datum t).perturbation x) ^ 2) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn t
  have := isFiniteMeasure_frameVolume he
  set u := (P.datum t).field
  have hu := (P.datum t).contMDiff_field
  have hu0 := (P.datum t).field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (P.form t) :=
    P.contMDiff_form.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨K, hK0, hK⟩ := exists_sliceEnergy_le_of_linear he u hu hu0
    (fieldNorm (P.frame t) 0 (P.form t, 0))
  set S := (frameVolume (P.frame t)).real univ
  have hS0 : 0 ≤ S := measureReal_nonneg
  refine ⟨6 + 2 * K + 2 * S, by positivity,
    fun (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) => ?_⟩
  have hF := (continuous_frameTerm he hdir hx).integrable_of_hasCompactSupport
    (μ := frameVolume (P.frame t)) (.of_compactSpace _)
  have hi1 : Integrable (fun y => ‖x.2 y‖ ^ 2 + ∑ k, x.1 y k ^ 2) (frameVolume (P.frame t)) :=
    integrable_frameVolume he ((hx.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hx.1.continuous).pow 2))
  have hi2 := integrable_sliceDensity he hdir hx
  have h2 := integral_mono (μ := frameVolume (P.frame t))
    (integrable_finsetSum _ fun i _ => (hF.eval i).abs)
    (((hi1.const_mul 6).add (hi2.const_mul 2)).add (integrable_const 2))
    (sum_abs_frameTerm_le he (u := u) (z := x))
  have h3 : ∫ y, (6 * (‖x.2 y‖ ^ 2 + ∑ k, x.1 y k ^ 2) + 2 * sliceDensity he u x y + 2)
      ∂frameVolume (P.frame t) =
        6 * fieldNorm (P.frame t) 0 x ^ 2 + 2 * sliceEnergy he u x + 2 * S := by
    rw [integral_add (by exact (hi1.const_mul 6).add (hi2.const_mul 2)) (integrable_const 2),
      integral_add (hi1.const_mul 6) (hi2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_const, smul_eq_mul, fieldNorm_zero_sq, mul_comm _ (2 : ℝ)]
    rfl
  refine h2.trans (h3.trans_le ?_)
  set X := fieldNorm (P.frame t) 0 x
  set G := fieldNorm (P.frame t) 0 (gradient he u (fun _ => (P.form t, 0)) x)
  have h4 : sliceEnergy he u x ≤ K * (1 + G ^ 2) :=
    hK x (P.form t, 0) hx ⟨hb, contMDiff_const⟩ (le_mul_of_one_le_right
      (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)))
  show _ ≤ (6 + 2 * K + 2 * S) * (1 + X ^ 2 + G ^ 2)
  nlinarith [mul_nonneg hK0 (sq_nonneg X), mul_nonneg hS0 (add_nonneg (sq_nonneg X)
    (sq_nonneg G)), sq_nonneg G]

/-- **The values at near parameters** differ little, relative to the norm and the gradient of the
pair. -/
theorem exists_forall_abs_value_transfer_sub_le (P : DataPath Y V) (t : V) : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ s, ‖s - t‖ ≤ ρ → ∀ x, IsSmoothField x →
      |(P.datum s).value (P.transfer t s x) 0 - (P.datum t).value x 0| ≤
        C * (1 + fieldNorm (P.datum t).frame 0 x ^ 2 + fieldNorm (P.datum t).frame 0
          (gradient (P.datum t).isLocalFrameOn (P.datum t).field (P.datum t).perturbation x) ^ 2) *
            ‖s - t‖ := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨C, hC, h1⟩ := P.exists_integral_abs_frameTerm_le t
  obtain ⟨K, hK, h2⟩ := exists_norm_sub_le_of_contMDiff (F := fun s =>
    frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn s) (P.form s)) (P.contMDiff_coeff t) t
  obtain ⟨ρ, hρ, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h2
  refine ⟨ρ, hρ, K * C, by positivity, fun s hs (x : MonopoleFloer.Field Y) hx => ?_⟩
  have := isFiniteMeasure_frameVolume (P.isLocalFrameOn t)
  let c (r : V) (y : Y) := frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn r) (P.form r) y
  let F (y : Y) := frameTerm (P.isLocalFrameOn t) (P.datum t).field x y
  have hF : Integrable F (frameVolume (P.frame t)) :=
    (continuous_frameTerm (P.isLocalFrameOn t) (SeibergWitten.contMDiff_direction
      (P.isLocalFrameOn t) (P.datum t).field (P.datum t).contMDiff_field (P.datum t).field_ne_zero)
        hx).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hi (r : V) : Integrable (fun y => c r y ⬝ᵥ F y) (frameVolume (P.frame t)) :=
    integrable_dotProduct ((P.contMDiff_coeff t).continuous.comp (f := fun y : Y => (r, y))
      (by fun_prop)) hF
  have h4 : ‖∫ y, (c s y ⬝ᵥ F y - c t y ⬝ᵥ F y) ∂frameVolume (P.frame t)‖ ≤
      ∫ y, K * ‖s - t‖ * ∑ i, |F y i| ∂frameVolume (P.frame t) := by
    refine norm_integral_le_of_norm_le ((integrable_finsetSum _ fun i _ =>
      (hF.eval i).abs).const_mul _) (ae_of_all _ fun y => ?_)
    have h5 (i) : |c s y i - c t y i| ≤ K * ‖s - t‖ :=
      (norm_le_pi_norm (c s y - c t y) i).trans (h3 (mem_closedBall_iff_norm.2 hs) y)
    rw [← sub_dotProduct, Finset.mul_sum]
    exact norm_sum_le_of_le _ fun i _ => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (h5 i) (norm_nonneg _))
  rw [integral_sub (hi s) (hi t), integral_const_mul] at h4
  have h5 := value_transfer (P := P) hx t t 0
  rw [transfer_self] at h5
  rw [value_transfer hx s t 0, h5, add_sub_add_right_eq_sub]
  exact h4.trans ((mul_le_mul_of_nonneg_left (h1 x hx) (by positivity)).trans_eq (by ring))

end Family

variable [ConnectedSpace Y] {P : DataPath Y}

private theorem hasDerivAt_integral {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (s t : ℝ)
    (m : ℤ) : HasDerivAt (fun s => (P.datum s).value (P.transfer t s x) m)
      (∫ y : (P.datum t).Slice, deriv (fun s => frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn s)
        (P.form s) y) s ⬝ᵥ frameTerm (P.isLocalFrameOn t) (P.datum t).field x y
          ∂frameVolume (P.datum t).frame) s := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have := isFiniteMeasure_frameVolume (P.isLocalFrameOn t)
  have hF := continuous_frameTerm (P.isLocalFrameOn t) (SeibergWitten.contMDiff_direction
    (P.isLocalFrameOn t) (P.datum t).field (P.datum t).contMDiff_field (P.datum t).field_ne_zero) hx
  exact ((hasDerivAt_integral_dotProduct (μ := frameVolume (P.frame t))
    (c := fun s => frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn s) (P.form s))
    (P.contMDiff_coeff t) (hF.integrable_of_hasCompactSupport (.of_compactSpace _)) s).add_const
      _).congr_of_eventuallyEq (.of_forall fun s => value_transfer hx s t m)

/-- **The derivative of the value** in the time. -/
theorem hasDerivAt_value {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (s t : ℝ) (m : ℤ) :
    HasDerivAt (fun s => (P.datum s).value (P.transfer t s x) m)
      (∫ y : (P.datum t).Slice, deriv (fun s => functionalChange (P.isLocalFrameOn t)
        (P.isLocalFrameOn s) (P.datum t).field (P.form s) x y) s ∂frameVolume (P.datum t).frame)
          s := by
  refine (hasDerivAt_integral hx s t m).congr_deriv
    (integral_congr_ae (ae_of_all _ fun (y : Y) => ?_))
  have h1 : DifferentiableAt ℝ
      (fun s => frameCoeff (P.isLocalFrameOn t) (P.isLocalFrameOn s) (P.form s) y) s :=
    ((P.contMDiff_coeff t).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
      (by simp) s
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.1 h1.hasDerivAt i).mul_const
      (frameTerm (P.isLocalFrameOn t) (P.datum t).field x y i)
  exact (h2.congr_of_eventuallyEq (.of_forall fun s => functionalChange_eq _ _ y)).deriv.symm

/-- **The functional at different times** changes at most linearly, with one constant relative to
the norm and the gradient of the pair. -/
theorem exists_forall_hasDerivAt_value (t : ℝ) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ v : MonopoleFloer.Field Y → ℝ → ℝ, ∀ x, IsSmoothField x →
      let N := 1 + fieldNorm (P.datum t).frame 0 x ^ 2 + fieldNorm (P.datum t).frame 0
        (gradient (P.datum t).isLocalFrameOn (P.datum t).field (P.datum t).perturbation x) ^ 2
      ∀ s ∈ Metric.ball t ρ,
        (∀ m, HasDerivAt (fun s => (P.datum s).value (P.transfer t s x) m) (v x s) s) ∧
          |v x s| ≤ C * N ∧ ∀ s' ∈ Metric.ball t ρ, |v x s - v x s'| ≤ C * N * |s - s'| := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn t
  have := isFiniteMeasure_frameVolume he
  have hdir := SeibergWitten.contMDiff_direction he (P.datum t).field (P.datum t).contMDiff_field
    (P.datum t).field_ne_zero
  obtain ⟨ρ, hρ, C, hC0, hC⟩ := exists_abs_integral_deriv_le (μ := frameVolume (P.frame t))
    (c := fun s => frameCoeff he (P.isLocalFrameOn s) (P.form s)) (P.contMDiff_coeff t) t
  obtain ⟨K, hK, h1⟩ := P.exists_integral_abs_frameTerm_le t
  refine ⟨ρ, hρ, C * K, by positivity, fun x s =>
    ∫ y, deriv (fun s => frameCoeff he (P.isLocalFrameOn s) (P.form s) y) s ⬝ᵥ
      frameTerm he (P.datum t).field x y ∂frameVolume (P.frame t),
        fun (x : MonopoleFloer.Field Y) (hx : IsSmoothField x) => ?_⟩
  intro N
  refine fun s hs => ⟨hasDerivAt_integral hx s t, ?_⟩
  have hF := (continuous_frameTerm he hdir hx).integrable_of_hasCompactSupport
    (μ := frameVolume (P.frame t)) (.of_compactSpace _)
  have h2 := mul_le_mul_of_nonneg_left (h1 x hx) hC0
  rw [← mul_assoc] at h2
  refine ⟨(hC _ hF s hs).1.trans h2, fun s' hs' => ((hC _ hF s hs).2 s' hs').trans
    ((mul_le_mul_of_nonneg_left (h1 x hx) (by positivity)).trans_eq ?_)⟩
  ring

/-- **The functional at different times** of pairs with bounded norm and gradient. -/
theorem exists_hasDerivAt_value (t B : ℝ) :
    ∃ ρ > 0, ∃ (C : ℝ) (v : MonopoleFloer.Field Y → ℝ → ℝ), ∀ x, IsSmoothField x →
      fieldNorm (P.datum t).frame 0 x ≤ B →
      fieldNorm (P.datum t).frame 0 (gradient (P.datum t).isLocalFrameOn (P.datum t).field
        (P.datum t).perturbation x) ≤ B → ∀ s ∈ Metric.ball t ρ,
        (∀ m, HasDerivAt (fun s => (P.datum s).value (P.transfer t s x) m) (v x s) s) ∧
          |v x s| ≤ C ∧ ∀ s' ∈ Metric.ball t ρ, |v x s - v x s'| ≤ C * |s - s'| := by
  obtain ⟨ρ, hρ, C, hC, v, hv⟩ := exists_forall_hasDerivAt_value (P := P) t
  refine ⟨ρ, hρ, C * (1 + B ^ 2 + B ^ 2), v, fun x hx h1 h2 s hs => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hv x hx s hs
  have h6 := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2) 1)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2)) hC
  exact ⟨h3, h4.trans h6, fun s' hs' =>
    (h5 s' hs').trans (mul_le_mul_of_nonneg_right h6 (abs_nonneg _))⟩

end DataPath

end FurtherProofs.MonopoleKnot
