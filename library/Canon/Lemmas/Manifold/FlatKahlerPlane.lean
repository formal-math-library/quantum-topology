/-
The flat plane as a Kähler manifold: its connection, its area and its Ricci form.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex

/-!
# The flat Kähler plane

The plane `ℂ` with the area form `dx ∧ dy` and the multiplication by `√-1` is a Kähler manifold.
Its Kähler connection is the derivative, its Ricci form is zero and its Liouville measure is
Lebesgue measure.  Its function `-|z|² / 2` has `dd^c = -2 dx ∧ dy` and is not integrable.
-/

open MeasureTheory VectorField Complex
open scoped Manifold ContDiff InnerProductSpace Real

noncomputable section

namespace Manifold.FlatKahlerPlane

attribute [local instance] Complex.finrank_real_complex_fact

/-- Multiplication by `√-1`. -/
def rotation : ℂ →L[ℝ] ℂ :=
  Complex.I • ContinuousLinearMap.id ℝ ℂ

theorem rotation_apply (v : ℂ) : rotation v = Complex.I * v := rfl

/-- The area form on a pair of vectors. -/
def areaPair : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (E := ℂ)).comp rotation

theorem areaPair_apply (v w : ℂ) : areaPair v w = v.re * w.im - v.im * w.re := by
  change ⟪Complex.I * v, w⟫_ℝ = _
  rw [Complex.inner]
  simp only [map_mul, conj_I, mul_re, mul_im, conj_re, conj_im, neg_re, neg_im, I_re, I_im]
  ring

/-- The area form on the tangent spaces. -/
def form (z : ℂ) : TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] ℝ :=
  areaPair

/-- The area form as an alternating map. -/
def area : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.orientation.volumeForm.mkContinuous 1 fun m => by
    simpa only [Real.norm_eq_abs, one_mul] using Complex.orientation.abs_volumeForm_apply_le m

theorem area_apply (v w : ℂ) : area ![v, w] = v.re * w.im - v.im * w.re := by
  change Complex.orientation.volumeForm ![v, w] = _
  rw [← Complex.orientation.areaForm_to_volumeForm, Complex.areaForm]
  simp only [mul_im, conj_re, conj_im]
  ring

theorem lieBracketWithin_univ_apply (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ X Y .univ x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [lieBracketWithin_univ, lieBracket_eq]

theorem mlieBracket_apply (X Y : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z) (x : ℂ) :
    mlieBracket 𝓘(ℝ, ℂ) X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := by
  simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  exact lieBracketWithin_univ_apply X Y x

theorem differentiableAt_of_mdifferentiableAt {σ : Π z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z} {x : ℂ}
    (h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent
      (fun z => (⟨z, σ z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) x) : DifferentiableAt ℝ σ x := by
  have h' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => σ z) x :=
    ((contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ) (n := 1)).mdifferentiableAt
      (by norm_num)).comp x h
  exact mdifferentiableAt_iff_differentiableAt.mp h'

theorem fderiv_rotation_comp {Y : ℂ → ℂ} {x : ℂ} (hY : DifferentiableAt ℝ Y x) (v : ℂ) :
    fderiv ℝ (fun y => Complex.I * Y y) x v = Complex.I * fderiv ℝ Y x v := by
  rw [fderiv_const_mul hY]
  rfl

theorem lieBracketWithin_rotation (X Y : ℂ → ℂ) (x : ℂ) :
    lieBracketWithin ℝ (fun y => Complex.I * X y) (fun y => Complex.I * Y y) .univ x -
      Complex.I * lieBracketWithin ℝ (fun y => Complex.I * X y) Y .univ x -
      Complex.I * lieBracketWithin ℝ X (fun y => Complex.I * Y y) .univ x -
      lieBracketWithin ℝ X Y .univ x = 0 := by
  have h (Z : ℂ → ℂ) : fderiv ℝ (fun y => Complex.I * Z y) x = Complex.I • fderiv ℝ Z x := by
    rw [show (fun y => Complex.I * Z y) = Complex.I • Z from rfl, fderiv_const_smul_field]; rfl
  simp only [lieBracketWithin_univ, lieBracket_eq, h, smul_apply, smul_eq_mul]
  linear_combination (fderiv ℝ X x (Y x) - fderiv ℝ Y x (X x)) * I_mul_I

/-- The area form as a symplectic form. -/
def symplectic : SymplecticForm 𝓘(ℝ, ℂ) ℂ where
  toFun _ := area
  contDiffWithinAt x := by
    have h : Manifold.localTwoForm 𝓘(ℝ, ℂ) ℂ (fun _ => area) x = fun _ => area := by
      funext y
      have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
          ContinuousLinearMap.id ℝ ℂ := by
        rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
        exact mfderiv_id
      simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id,
        mfderivWithin_univ, hm]
      rfl
    rw [h]
    exact contDiffWithinAt_const
  closed x := by
    ext v
    have hv : ¬ LinearIndependent ℝ v := fun h => by
      have := h.fintype_card_le_finrank
      rw [Complex.finrank_real_complex, Fintype.card_fin] at this
      omega
    exact (extDerivWithin _ _ _).toAlternatingMap.map_linearDependent v hv
  nondegenerate x (v : ℂ) hv := by
    have h := hv (Complex.I * v)
    change area ![v, Complex.I * v] = 0 at h
    rw [area_apply] at h
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add] at h
    show v = (0 : ℂ)
    exact Complex.ext (by rw [zero_re]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])
      (by rw [zero_im]; nlinarith [sq_nonneg v.re, sq_nonneg v.im])

/-- The flat Kähler plane. -/
def kahler : KahlerStructure 𝓘(ℝ, ℂ) form where
  J _ := rotation
  contMDiff_J X hX := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX ⊢
    exact rotation.contDiff.comp hX
  J_J x (v : ℂ) := by
    change Complex.I * (Complex.I * v) = -v
    rw [← mul_assoc, I_mul_I, neg_one_mul]
  symplecticForm := symplectic
  symplecticForm_apply x (v w : ℂ) := by
    change area ![v, w] = areaPair v w
    rw [area_apply, areaPair_apply]
  Ω_J x (v w : ℂ) := by
    change areaPair (Complex.I * v) (Complex.I * w) = areaPair v w
    simp only [areaPair_apply, mul_re, mul_im, I_re, I_im]
    ring
  Ω_pos x (v : ℂ) hv := by
    change 0 < areaPair v (Complex.I * v)
    rw [areaPair_apply]
    simp only [mul_re, mul_im, I_re, I_im]
    have := Complex.normSq_pos.mpr (show v ≠ 0 from hv)
    rw [Complex.normSq_apply] at this
    nlinarith
  nijenhuis X Y hX hY x := by
    simp only [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact lieBracketWithin_rotation X Y x

/-- The derivative, as a connection of the tangent bundle. -/
def cov : CovariantDerivative 𝓘(ℝ, ℂ) ℂ (TangentSpace 𝓘(ℝ, ℂ) : ℂ → Type _) where
  toFun σ x := fderiv ℝ (σ : ℂ → ℂ) x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ => fderiv_add (differentiableAt_of_mdifferentiableAt hσ)
        (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun {σ g x} hσ hg _ => by
        have e : mvfderiv 𝓘(ℝ, ℂ) g x = fderiv ℝ g x := by
          unfold mvfderiv
          rw [mfderiv_eq_fderiv]
          rfl
        rw [e]
        exact fderiv_smul (mdifferentiableAt_iff_differentiableAt.mp hg)
          (differentiableAt_of_mdifferentiableAt hσ) }

theorem fderiv_fderiv_apply {σ Y : ℂ → ℂ} (hσ : ContDiff ℝ ∞ σ) (hY : ContDiff ℝ ∞ Y)
    (x v : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ σ y (Y y)) x v =
      fderiv ℝ (fderiv ℝ σ) x v (Y x) + fderiv ℝ σ x (fderiv ℝ Y x v) := by
  have hσ' : DifferentiableAt ℝ (fderiv ℝ σ) x :=
    (contDiff_infty_iff_fderiv.mp hσ).2.differentiable (by simp) x
  rw [(hσ'.hasFDerivAt.clm_apply (hY.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  ring

theorem fderiv_metric {Y Z : ℂ → ℂ} {x : ℂ} (dY : DifferentiableAt ℝ Y x)
    (dZ : DifferentiableAt ℝ Z x) (v : ℂ) :
    fderiv ℝ (fun y => areaPair (Y y) (Complex.I * Z y)) x v =
      areaPair (fderiv ℝ Y x v) (Complex.I * Z x) + areaPair (Y x) (Complex.I * fderiv ℝ Z x v) := by
  have h := (dY.hasFDerivAt.const_mul Complex.I).inner ℝ (dZ.hasFDerivAt.const_mul Complex.I)
  rw [show (fun y => areaPair (Y y) (Complex.I * Z y)) =
      fun y => ⟪Complex.I * Y y, Complex.I * Z y⟫_ℝ from rfl,
    h.fderiv, areaPair_apply, areaPair_apply]
  simp [Complex.inner, mul_re, mul_im]
  ring

theorem fderiv_curvature {X Y Z : ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (x : ℂ) :
    (0 : ℂ) = fderiv ℝ (fun y => fderiv ℝ Z y (Y y)) x (X x) -
      fderiv ℝ (fun y => fderiv ℝ Z y (X y)) x (Y x) -
      fderiv ℝ Z x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) := by
  have hs := (hZ.contDiffAt (x := x)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) (X x) (Y x)
  rw [fderiv_fderiv_apply hZ hY, fderiv_fderiv_apply hZ hX, map_sub]
  linear_combination -hs

/-- The Kähler connection of the flat plane, of curvature zero. -/
def connection : KahlerConnection kahler where
  cov := cov
  contMDiff_cov X Y hX hY := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY ⊢
    exact (contDiff_infty_iff_fderiv.mp hY).2.clm_apply hX
  torsion_eq_zero := by
    rw [CovariantDerivative.torsion_eq_zero_iff]
    intro X Y x _ _
    rw [mlieBracket_apply]
    rfl
  cov_metric Y Z hY hZ x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY hZ
    rw [mfderiv_eq_fderiv]
    exact fderiv_metric (hY.differentiable (by simp) x) (hZ.differentiable (by simp) x) v
  cov_J Y hY x v := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hY
    exact fderiv_rotation_comp (hY.differentiable (by simp) x) v
  R := fun _ => (0 : ℂ →L[ℝ] ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
  R_apply X Y Z hX hY hZ x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY hZ
    rw [mlieBracket_apply]
    exact fderiv_curvature hX hY hZ x

/-- The Ricci form of the flat plane is zero. -/
theorem isRicciForm : IsRicciForm kahler fun _ => 0 :=
  ⟨inferInstance, connection, fun x v w => by
    show (0 : ℝ) = LinearMap.trace ℝ ℂ
      (rotation.comp (0 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) / 2
    simp⟩

/-- Lebesgue measure as the Liouville measure of the flat plane. -/
def liouville : LiouvilleMeasure 𝓘(ℝ, ℂ) form where
  μ := volume
  map_chart x := by
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_source, PartialEquiv.refl_target,
      PartialEquiv.refl_coe, Measure.restrict_univ, Measure.map_id]
    conv_lhs => rw [← withDensity_one (μ := (volume : Measure ℂ))]
    congr 1
    funext y
    have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x).symm y =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe]
      exact mfderiv_id
    have hdet : Matrix.det (fun i j =>
        areaPair (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j)) = 1 := by
      set b := stdOrthonormalBasis ℝ ℂ
      set e := finCongr Complex.finrank_real_complex
      refine (Matrix.det_reindex_self e (Matrix.of fun i j => areaPair (b i) (b j))).symm.trans ?_
      rw [Matrix.det_fin_two]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, areaPair_apply]
      have hn : ∀ i, (b i).re ^ 2 + (b i).im ^ 2 = 1 := fun i => by
        have := Complex.sq_norm (b i)
        rw [b.orthonormal.1 i, Complex.normSq_apply] at this
        linarith
      have ho : ⟪b (e.symm 0), b (e.symm 1)⟫_ℝ = 0 := b.orthonormal.2 (by simp [e])
      rw [Complex.inner] at ho
      simp only [mul_re, conj_re, conj_im] at ho
      linear_combination ((b (e.symm 1)).re ^ 2 + (b (e.symm 1)).im ^ 2) * hn (e.symm 0) +
        hn (e.symm 1) - ((b (e.symm 0)).re * (b (e.symm 1)).re +
          (b (e.symm 0)).im * (b (e.symm 1)).im) * ho
    rw [hm]
    change 1 = ENNReal.ofReal √(Matrix.det fun i j =>
      areaPair (stdOrthonormalBasis ℝ ℂ i) (stdOrthonormalBasis ℝ ℂ j))
    rw [hdet, Real.sqrt_one, ENNReal.ofReal_one]

/-- Zero is a Ricci potential of the flat plane for the constant zero. -/
theorem isRicciPotential_zero :
    IsRicciPotential kahler liouville 0 (fun _ => 0) (fun _ => 0) where
  isRicciForm := isRicciForm
  contMDiff := contMDiff_const
  integral_eq_zero := integral_zero _ _
  ric_eq X Y _ _ x := by
    have h0 (y : ℂ) : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun _ : ℂ => (0 : ℝ)) y = 0 := mfderiv_const
    have h1 (Z : Π y : ℂ, TangentSpace 𝓘(ℝ, ℂ) y) :
        (fun y => -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun _ : ℂ => (0 : ℝ)) y) (kahler.J y (Z y))) =
          fun _ => 0 := by
      funext y; rw [h0]; exact neg_zero
    have hddc : ddc kahler (fun _ => (0 : ℝ)) X Y x = 0 := by
      unfold ddc
      simp only []
      erw [h1 X, h1 Y, h0]
      show (0 : ℝ) - 0 - -0 = 0
      simp
    rw [hddc]
    show (0 : ℝ) = 2 * ((0 : ℕ) : ℝ) * _ + 0
    simp

/-- The function `-|z|² / 2`. -/
def potential (z : ℂ) : ℝ :=
  -(1 / 2) * ‖z‖ ^ 2

theorem not_integrable_potential : ¬ Integrable potential (volume : Measure ℂ) := by
  intro h
  have h1 : Integrable (fun z : ℂ => ‖z‖ ^ 2) (volume : Measure ℂ) :=
    (h.const_mul (-2)).congr (Filter.Eventually.of_forall fun z => by simp [potential])
  have hsub : (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆ {z : ℂ | (1 : ℝ) ≤ ‖z‖ ^ 2} := fun z hz => by
    simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
    show (1 : ℝ) ≤ ‖z‖ ^ 2
    nlinarith
  have hlt : volume {z : ℂ | (1 : ℝ) ≤ ‖z‖ ^ 2} < ⊤ := h1.measure_ge_lt_top one_pos
  have hball : volume (Metric.closedBall (0 : ℂ) 1) < ⊤ :=
    (isCompact_closedBall 0 1).measure_lt_top
  have huniv : volume (Set.univ : Set ℂ) = ⊤ := measure_univ_of_isAddLeftInvariant _
  have := measure_union_le (μ := volume) (Metric.closedBall (0 : ℂ) 1)
    (Metric.closedBall (0 : ℂ) 1)ᶜ
  rw [Set.union_compl_self, huniv, top_le_iff, ENNReal.add_eq_top] at this
  rcases this with h2 | h2
  · exact hball.ne h2
  · exact ((measure_mono hsub).trans_lt hlt).ne h2

theorem ddc_potential_identity (v w x a b : ℂ) :
    (0 : ℝ) = 2 * ((1 : ℕ) : ℝ) * areaPair v w +
      (⟪v, Complex.I * w⟫_ℝ + ⟪x, Complex.I * a⟫_ℝ -
        (⟪w, Complex.I * v⟫_ℝ + ⟪x, Complex.I * b⟫_ℝ) -
          - -⟪x, Complex.I * (a - b)⟫_ℝ) := by
  rw [areaPair_apply]
  simp only [Complex.inner, mul_re, mul_im, conj_re, conj_im, I_re, I_im, sub_re, sub_im,
    Nat.cast_one]
  ring

/-- With the junk integral `-|z|² / 2` would be a Ricci potential for the constant one. -/
theorem isRicciPotential_potential :
    IsRicciPotential kahler liouville 1 (fun _ => 0) potential where
  isRicciForm := isRicciForm
  contMDiff := (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  integral_eq_zero := integral_undef not_integrable_potential
  ric_eq X Y hX hY x := by
    rw [contMDiff_vectorSpace_iff_contDiff] at hX hY
    have hd : ∀ y v, fderiv ℝ potential y v = -(⟪y, v⟫_ℝ) := fun y v => by
      have h := ((hasFDerivAt_id y).norm_sq).const_mul (-(1 / 2) : ℝ)
      rw [show fderiv ℝ potential y = _ from HasFDerivAt.fderiv h]
      simp
      ring
    have hdc (Z : ℂ → ℂ) :
        (fun y => -(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) potential y) (kahler.J y (Z y))) =
          fun y => ⟪y, Complex.I * Z y⟫_ℝ := by
      funext y
      rw [mfderiv_eq_fderiv]
      exact (congrArg Neg.neg (hd y _)).trans (neg_neg _)
    have hD {Z : ℂ → ℂ} (hZ : ContDiff ℝ ∞ Z) (v : ℂ) :
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun y => ⟪y, Complex.I * Z y⟫_ℝ) x v =
          ⟪v, Complex.I * Z x⟫_ℝ + ⟪x, Complex.I * fderiv ℝ Z x v⟫_ℝ := by
      rw [mfderiv_eq_fderiv]
      have h := (hasFDerivAt_id x).inner ℝ
        ((hZ.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I)
      rw [show fderiv ℝ (fun y => ⟪y, Complex.I * Z y⟫_ℝ) x = _ from HasFDerivAt.fderiv h]
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, id, smul_apply, smul_eq_mul]
      exact add_comm _ _
    unfold ddc
    simp only []
    erw [hdc X, hdc Y, hD hY, hD hX, mlieBracket_apply, mfderiv_eq_fderiv, hd x]
    change (0 : ℝ) = 2 * ((1 : ℕ) : ℝ) * areaPair (X x) (Y x) + ((_ : ℝ) - _ -
      -(-⟪x, Complex.I * (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x))⟫_ℝ))
    exact ddc_potential_identity (X x) (Y x) x (fderiv ℝ Y x (X x)) (fderiv ℝ X x (Y x))

end Manifold.FlatKahlerPlane

end
