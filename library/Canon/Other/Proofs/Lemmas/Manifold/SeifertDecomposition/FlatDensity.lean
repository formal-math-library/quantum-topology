import Canon.Other.Proofs.Lemmas.Analysis.PlaneCurl
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.FlatCutoff
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Parametrisation

/-!
# The remaining density of the flat connection

Less the two exact parts the Chern–Simons density vanishes outside the tubes, and in a tube it is
minus the curl on the disc of a one-form which is a multiple of the angle far out.

## Main results

* `Canon.SeifertDecomposition.FlatData.remainder_eq_zero`,
  `Canon.SeifertDecomposition.FlatData.remainder_tube`
-/

noncomputable section

open Set Filter Topology Function Matrix Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

/-- The last two coordinates as a complex number. -/
def discPlane : (Fin 3 → ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).smulRight Complex.I

theorem discPlane_apply (t : Fin 3 → ℝ) : discPlane t = ⟨t 1, t 2⟩ := by
  apply Complex.ext <;> simp [discPlane]

theorem angleTorus_eq (t : Fin 3 → ℝ) : angleTorus t = (Circle.exp (t 0), discPlane t) := by
  rw [angleTorus, discPlane_apply]

theorem discPlane_coordinateVector :
    discPlane (coordinateVector 0) = 0 ∧ discPlane (coordinateVector 1) = 1 ∧
      discPlane (coordinateVector 2) = Complex.I := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [discPlane, coordinateVector]

theorem coordinateVector_zero : coordinateVector 0 0 = 1 ∧ coordinateVector 1 0 = 0 ∧
    coordinateVector 2 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coordinateVector]

theorem fderiv_comp_discPlane {F : ℂ → ℝ} {t : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (discPlane t)) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun z => F (discPlane z)) t v = fderiv ℝ F (discPlane t) (discPlane v) := by
  rw [show (fun z => F (discPlane z)) = F ∘ discPlane from rfl,
    fderiv_comp t hF discPlane.differentiableAt, discPlane.fderiv]
  rfl

theorem argDifferential_circleExp (t v : Fin 3 → ℝ) :
    argDifferential 𝓘(ℝ, Fin 3 → ℝ) (fun z => ((Circle.exp (z 0) : Circle) : ℂ)) t v = v 0 := by
  have hd : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => z 0) t := differentiableAt_apply 0 t
  have h := argDifferential_exp (I := 𝓘(ℝ, Fin 3 → ℝ)) hd.mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at h
  simp only [Circle.coe_exp]
  refine h.trans ?_
  show fderiv ℝ (fun z : Fin 3 → ℝ => z 0) t v = v 0
  rw [show (fun z : Fin 3 → ℝ => z 0) =
    ⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) from rfl,
    ContinuousLinearMap.fderiv]
  rfl

/-- The one-form `Im (dz / z)` of the plane. -/
def planeAngularForm (z v : ℂ) : ℝ := (v / z).im

theorem planeAngularForm_zero (z : ℂ) : planeAngularForm z 0 = 0 := by simp [planeAngularForm]

theorem differentiableAt_planeAngularForm {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    DifferentiableAt ℝ (fun y => planeAngularForm y v) z :=
  Complex.imCLM.differentiableAt.comp z
    ((show DifferentiableAt ℂ (fun y => v / y) z from
      (differentiableAt_const v).div differentiableAt_id hz).restrictScalars ℝ)

/-- The angle is closed. -/
theorem planeCurl_planeAngularForm {z : ℂ} (hz : z ≠ 0) : planeCurl planeAngularForm z = 0 := by
  have h : ∀ v w : ℂ, fderiv ℝ (fun y => planeAngularForm y v) z w = (w * (-(v / z ^ 2))).im :=
    fun v w => by
    have hd : HasDerivAt (fun y : ℂ => v / y) (-(v / z ^ 2)) z := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul v
    rw [show (fun y => planeAngularForm y v) = Complex.imCLM ∘ fun y : ℂ => v / y from rfl,
      (Complex.imCLM.hasFDerivAt.comp z hd.complexToReal_fderiv).fderiv]
    simp [mul_comm]
  rw [planeCurl, h, h, sub_eq_zero]
  congr 1
  ring

variable {n : ℕ}

/-- On the plane a diagonal of powers of `z / |z|` has the angle as its form. -/
theorem matrixDeriv_diagonal_unit (m : Fin n → ℤ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    matrixDeriv (fun y : ℂ => diagonal fun k => (y / (‖y‖ : ℂ)) ^ m k) z v =
      diagonal (fun k => (z / (‖z‖ : ℂ)) ^ m k) *
        diagonal fun k => ((m k * planeAngularForm z v : ℝ) : ℂ) * Complex.I := by
  have hu : ∀ y : ℂ, y ≠ 0 → ContDiffAt ℝ ∞ (fun y : ℂ => y / (‖y‖ : ℂ)) y := fun y hy =>
    (ContDiffAt.mul (𝕜 := ℝ) (f := fun z : ℂ => z) (g := fun z : ℂ => ((‖z‖⁻¹ : ℝ) : ℂ))
      contDiffAt_id (Complex.ofRealCLM.contDiff.contDiffAt.comp _
        ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)))).congr_of_eventuallyEq
      (.of_forall fun z => by push_cast; rw [div_eq_mul_inv])
  have h := matrixDifferential_diagonal_zpow (I := 𝓘(ℝ, ℂ)) (f := fun y : ℂ => y / (‖y‖ : ℂ)) m
    (isOpen_compl_singleton (x := (0 : ℂ))) (fun y hy => (hu y hy).contMDiffAt.contMDiffWithinAt)
    (fun y hy => by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hy)]) hz v
  have e : matrixDifferential 𝓘(ℝ, ℂ) (fun y : ℂ => diagonal fun k => (y / (‖y‖ : ℂ)) ^ m k) z v =
      matrixDeriv (fun y : ℂ => diagonal fun k => (y / (‖y‖ : ℂ)) ^ m k) z v := by
    ext i j
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (fun y : ℂ => (diagonal fun k => (y / (‖y‖ : ℂ)) ^ m k : Matrix (Fin n) (Fin n) ℂ) i j) z :
        ℂ →L[ℝ] ℂ) v = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hr : DifferentiableAt ℝ (fun y : ℂ => ‖y‖⁻¹) z :=
    ((contDiffAt_norm ℝ (n := ∞) hz).differentiableAt (by simp)).inv (norm_ne_zero_iff.2 hz)
  have hrC : DifferentiableAt ℝ (fun y : ℂ => ((‖y‖⁻¹ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z hr
  have ha : argDifferential 𝓘(ℝ, ℂ) (fun y : ℂ => y / (‖y‖ : ℂ)) z v = planeAngularForm z v := by
    refine (argDifferential_congr (g := fun y : ℂ => y * ((‖y‖⁻¹ : ℝ) : ℂ))
      (.of_forall fun y => by push_cast; rw [div_eq_mul_inv]) v).trans
        ((argDifferential_mul (f := fun y : ℂ => y) mdifferentiableAt_id hrC.mdifferentiableAt hz
          (by simpa using hz) v).trans ?_)
    refine (congrArg₂ (· + ·) rfl (argDifferential_ofReal hr.mdifferentiableAt v)).trans ?_
    rw [add_zero]
    show ((show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : ℂ => y) z v) / z).im = _
    rw [mfderiv_eq_fderiv, fderiv_fun_id]
    rfl
  rw [← e]
  exact h.trans (congrArg (fun d : ℝ => diagonal (fun k => (z / (‖z‖ : ℂ)) ^ m k) *
    diagonal fun k : Fin n => ((m k * d : ℝ) : ℂ) * Complex.I) ha)

namespace SeifertDecomposition.FlatData

variable {M : ClosedOrientedManifold 3} {D : SeifertDecomposition M} (d : D.FlatData n)
  {i : Fin D.count}

/-- The frame change turned round. -/
def fillBack (i : Fin D.count) (z v : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  pureGauge (fun y => (d.fill i y)ᴴ) z v

/-- The one-form on the disc whose curl is the remainder in the tube. -/
def coreField (i : Fin D.count) (z v : ℂ) : ℝ :=
  weightIm (d.tubeWeight i) (d.fillBack i z v) -
    (∑ k, d.weight k * d.residue i k) * ((1 - d.discBump z) ^ 2 * planeAngularForm z v)

theorem fill_conjTranspose_mul (i : Fin D.count) (z : ℂ) : (d.fill i z)ᴴ * d.fill i z = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (d.fill_mem i z)).1

theorem fill_mul_conjTranspose (i : Fin D.count) (z : ℂ) : d.fill i z * (d.fill i z)ᴴ = 1 :=
  mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (d.fill_mem i z)).1

theorem fillBack_eq (i : Fin D.count) (z v : ℂ) :
    d.fillBack i z v = -(d.fill i z * pureGauge (d.fill i) z v * (d.fill i z)ᴴ) := by
  have h := pureGauge_conjTranspose (g := d.fill i) (y := z)
    (fun a b => (d.fill_smooth i a b).differentiable (by simp) z)
    (.of_forall (d.fill_conjTranspose_mul i)) v
  rw [pureGauge, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  rw [fillBack, pureGauge, Matrix.conjTranspose_conjTranspose, matrixDeriv_conjTranspose,
    ← neg_mul, ← mul_neg, pureGauge, ← h, mul_assoc, mul_assoc, d.fill_mul_conjTranspose, mul_one]

theorem pureGauge_fill (i : Fin D.count) {z : ℂ} (hz : d.radius / 8 < ‖z‖) (v : ℂ) :
    pureGauge (d.fill i) z v =
      diagonal fun k => ((d.charge i k * planeAngularForm z v : ℝ) : ℂ) * Complex.I := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [d.radius_pos]) hz)
  have e : ∀ a b, (fun y => d.fill i y a b) =ᶠ[𝓝 z] fun y =>
      (diagonal fun k => (y / (‖y‖ : ℂ)) ^ d.charge i k : Matrix (Fin n) (Fin n) ℂ) a b :=
    fun a b => (continuousAt_id.norm.eventually_const_lt hz).mono fun y hy =>
      congrFun₂ (d.fill_eq i y hy.le) a b
  have em : matrixDeriv (d.fill i) z v =
      matrixDeriv (fun y : ℂ => diagonal fun k => (y / (‖y‖ : ℂ)) ^ d.charge i k) z v := by
    ext a b
    simp only [matrixDeriv, Matrix.of_apply, (e a b).fderiv_eq]
  rw [pureGauge, em, matrixDeriv_diagonal_unit _ hz0, ← d.fill_eq i z hz.le, ← mul_assoc,
    d.fill_conjTranspose_mul, one_mul]

theorem fillBack_of_lt (i : Fin D.count) {z : ℂ} (hz : d.radius / 8 < ‖z‖) (v : ℂ) :
    d.fillBack i z v =
      diagonal fun k => ((-(d.charge i k * planeAngularForm z v) : ℝ) : ℂ) * Complex.I := by
  rw [d.fillBack_eq, d.pureGauge_fill i hz, d.fill_eq i z hz.le]
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_neg]
  refine congrArg diagonal (funext fun k => ?_)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [d.radius_pos]) hz)
  have h : (z / (‖z‖ : ℂ)) ^ d.charge i k *
      (starRingEnd ℂ) ((z / (‖z‖ : ℂ)) ^ d.charge i k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, norm_div, Complex.norm_real,
      norm_norm, div_self (norm_ne_zero_iff.2 hz0)]
    simp
  rw [Pi.star_apply, Complex.star_def]
  push_cast
  linear_combination (-((d.charge i k : ℂ) * (planeAngularForm z v : ℂ) * Complex.I)) * h

theorem contDiff_fillBack (i : Fin D.count) (v : ℂ) (a b : Fin n) :
    ContDiff ℝ ∞ fun z => d.fillBack i z v a b := by
  have hc : ∀ a b, ContDiff ℝ ∞ fun z => (d.fill i z)ᴴ a b := fun a b =>
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (d.fill_smooth i b a)
  simp only [fillBack, pureGauge, Matrix.mul_apply, Matrix.conjTranspose_conjTranspose, matrixDeriv,
    Matrix.of_apply]
  exact ContDiff.sum fun c _ => (d.fill_smooth i a c).mul
    (((hc c b).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem contDiff_cutAngle (v : ℂ) :
    ContDiff ℝ ∞ fun z => (1 - d.discBump z) ^ 2 * planeAngularForm z v :=
  contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      subst hz
      filter_upwards [ball_mem_nhds (0 : ℂ) (by linarith [d.radius_pos] : (0 : ℝ) < d.radius / 4)]
        with y hy
      rw [d.discBump_eq_one (le_of_lt (by simpa using hy))]
      ring
    · exact ((contDiff_const.sub d.contDiff_discBump).pow 2).contDiffAt.mul
        (Complex.imCLM.contDiff.contDiffAt.comp z
          ((contDiffAt_const (c := v)).mul (contDiffAt_inv ℝ hz)))

theorem contDiff_weightedFillBack (i : Fin D.count) (v : ℂ) :
    ContDiff ℝ ∞ fun z => weightIm (d.tubeWeight i) (d.fillBack i z v) :=
  ContDiff.sum (s := Finset.univ) (f := fun k z => d.tubeWeight i k * (d.fillBack i z v k k).im)
    fun k _ => contDiff_const.mul (Complex.imCLM.contDiff.comp (d.contDiff_fillBack i v k k))

theorem contDiff_coreField (i : Fin D.count) (v : ℂ) : ContDiff ℝ ∞ fun z => d.coreField i z v :=
  (d.contDiff_weightedFillBack i v).sub (contDiff_const.mul (d.contDiff_cutAngle v))

/-- Far out the field is a multiple of the angle. -/
theorem coreField_of_le (i : Fin D.count) {z : ℂ} (hz : d.radius / 2 ≤ ‖z‖) (v : ℂ) :
    d.coreField i z v =
      -((∑ k, d.tubeWeight i k * d.charge i k) + ∑ k, d.weight k * d.residue i k) *
        planeAngularForm z v := by
  rw [coreField, d.fillBack_of_lt i (by linarith [d.radius_pos]), weightIm_diagonal,
    d.discBump_eq_zero hz]
  have e : ∑ k, d.tubeWeight i k * -(d.charge i k * planeAngularForm z v) =
      -(∑ k, d.tubeWeight i k * d.charge i k) * planeAngularForm z v := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  ring

theorem planeCurl_coreField_of_lt (i : Fin D.count) {z : ℂ} (hz : d.radius / 2 < ‖z‖) :
    planeCurl (d.coreField i) z = 0 := by
  set C := -((∑ k, d.tubeWeight i k * (d.charge i k : ℝ)) + ∑ k, d.weight k * d.residue i k)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [d.radius_pos]) hz)
  rw [planeCurl_congr (g := fun y v => C * planeAngularForm y v)
    ((continuous_norm.continuousAt.eventually_const_lt hz).mono fun y hy =>
      funext fun v => d.coreField_of_le i hy.le v)]
  have h := planeCurl_planeAngularForm hz0
  rw [planeCurl] at h ⊢
  rw [fderiv_const_mul (differentiableAt_planeAngularForm hz0 _),
    fderiv_const_mul (differentiableAt_planeAngularForm hz0 _)]
  simp only [_root_.smul_apply, smul_eq_mul, ← mul_sub, h, mul_zero]

/-- In coordinates over a chart of the base the connection is twisted from that of the base. -/
theorem pullback_baseTube {c : ℂ → (StandardCollar.surface D.genus).carrier}
    (hc : IsPositiveDiscChart (StandardCollar.surface D.genus) c) (hcs : range c ⊆ D.puncturedBase)
    {K : Set M.carrier} (hT : IsOrientedTube M.orientation K (D.baseTube c)) {z : Fin 3 → ℝ}
    (hz : tubeAngleParam (D.baseTube c) z ∈ d.farPart) (v : Fin 3 → ℝ) :
    d.form.pullback (tubeAngleParam (D.baseTube c)) z v =
      (d.twist (tubeAngleParam (D.baseTube c) z))ᴴ *
          d.baseForm.pullback c (discPlane z) (discPlane v) *
            d.twist (tubeAngleParam (D.baseTube c) z) +
        diagonal fun k => ((d.weight k * v 0 : ℝ) : ℂ) * Complex.I := by
  set g := tubeAngleParam (D.baseTube c) with hg
  have hco : ∀ y, g y ∈ D.regularPart ∧ D.projection (g y) = c (discPlane y) ∧
      D.fibreCoord (g y) = Circle.exp (y 0) := fun y => by
    rw [hg, tubeAngleParam, angleTorus_eq]
    exact D.baseTube_coordinates hcs _
  have hgs : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g z :=
    (hT.isLocalDiffeomorph.contMDiff.comp contMDiff_angleTorus).mdifferentiableAt (by simp)
  have hco' := (D.contMDiffAt_projection_fibreCoord (hco z).1)
  set X : TangentSpace (𝓡 3) (g z) := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g z v
  have hθ : argDifferential (𝓡 3) D.fibreCoord (g z) X = v 0 := by
    rw [← argDifferential_comp (hco'.2.mdifferentiableAt (by simp)) hgs v,
      show D.fibreCoord ∘ g = fun y => ((Circle.exp (y 0) : Circle) : ℂ) from
        funext fun y => (hco y).2.2, argDifferential_circleExp]
  have hπ : d.baseForm (D.projection (g z)) (mfderiv (𝓡 3) (𝓡 2) D.projection (g z) X) =
      d.baseForm.pullback c (discPlane z) (discPlane v) := by
    have hv : ∀ (a b : (StandardCollar.surface D.genus).carrier), a = b →
        ∀ w : EuclideanSpace ℝ (Fin 2), d.baseForm a w = d.baseForm b w := by
      rintro a b rfl w; rfl
    have h1 := mfderiv_comp z (hco'.1.mdifferentiableAt (by simp)) hgs
    have h2 := mfderiv_comp z (hc.contMDiff.mdifferentiableAt (by simp))
      (discPlane.differentiableAt (x := z)).mdifferentiableAt
    rw [show D.projection ∘ g = c ∘ discPlane from funext fun y => (hco y).2.1] at h1
    rw [h2, mfderiv_eq_fderiv, discPlane.fderiv] at h1
    refine (hv _ _ (hco z).2.1 _).trans ?_
    exact congrArg (d.baseForm (c (discPlane z)))
      (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v) h1).symm
  show d.form (g z) X = _
  rw [d.form_eq_of_mem_outerPart (d.farPart_subset_outerPart hz), productForm, gaugeTransform_apply,
    show matrixDifferential (𝓡 3) d.twist (g z) X =
      diagonal (fun k => D.fibreCoord (g z) ^ d.winding k) *
        argumentForm (𝓡 3) (fun k => (d.winding k : ℝ)) D.fibreCoord (g z) X from
      matrixDifferential_diagonal_zpow d.winding D.isOpen_regularPart
        (fun y hy => (D.contMDiffAt_projection_fibreCoord hy).2.contMDiffWithinAt)
        (fun y _ => D.norm_fibreCoord y) (hco z).1 X,
    argumentForm_apply, hθ]
  show (d.twist (g z))ᴴ * ((d.baseForm.comap (𝓡 3) D.projection (g z) X +
    argumentForm (𝓡 3) (fun _ => d.shift) D.fibreCoord (g z) X) * d.twist (g z) + _) = _
  rw [MatrixOneForm.comap_apply, hπ, argumentForm_apply, hθ]
  set G := d.twist (g z) with hG
  have hGu : Gᴴ * G = 1 := by
    rw [hG, twist, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun k => ?_)
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_zpow, D.norm_fibreCoord]
    simp
  rw [show diagonal (fun k => D.fibreCoord (g z) ^ d.winding k) = G from rfl,
    ← smul_one_eq_diagonal, add_mul, smul_mul_assoc, one_mul, mul_add, mul_add, mul_smul_comm, hGu,
    smul_one_eq_diagonal, ← mul_assoc Gᴴ G, hGu, one_mul, ← mul_assoc, add_assoc, diagonal_add]
  congr 1
  refine congrArg diagonal (funext fun k => ?_)
  rw [weight]
  push_cast
  ring

theorem remainder_baseTube_eq_zero {c : ℂ → (StandardCollar.surface D.genus).carrier}
    (hc : IsPositiveDiscChart (StandardCollar.surface D.genus) c) (hcs : range c ⊆ D.puncturedBase)
    {K : Set M.carrier} (hT : IsOrientedTube M.orientation K (D.baseTube c)) {a : ℝ}
    {u : Fin 3 → ℝ} (hu : u ∈ angleWindow a)
    (hx : tubeAngleParam (D.baseTube c) u ∈ d.farPart) :
    d.remainder (tubeAngleParam (D.baseTube c)) u = 0 := by
  set g := tubeAngleParam (D.baseTube c) with hg
  have hp := hT.isPositiveParametrisation a
  set N := angleWindow a ∩ g ⁻¹' d.farPart
  have hN : N ∈ 𝓝 u := ((hp.contMDiffOn.continuousOn.isOpen_inter_preimage hp.isOpen
    d.isOpen_farPart).mem_nhds ⟨hu, hx⟩)
  have hval : ∀ y ∈ N, ∀ v, d.form.pullback g y v =
      (d.twist (g y))ᴴ * d.baseForm.pullback c (discPlane y) (discPlane v) * d.twist (g y) +
        diagonal fun k => ((d.weight k * v 0 : ℝ) : ℂ) * Complex.I :=
    fun y hy v => d.pullback_baseTube hc hcs hT hy.2 v
  set w := discPlane u with hw
  set B := d.baseForm.pullback c with hB
  obtain ⟨e0, e1, e2⟩ := discPlane_coordinateVector
  have hB0 : ∀ y, B y 0 = 0 := fun y =>
    (congrArg (d.baseForm (c y)) (map_zero (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c y))).trans (map_zero _)
  -- the flatness of the base form
  obtain ⟨U, h, hU, hwU, hm⟩ := d.exists_gauge _ (hcs ⟨w, rfl⟩)
  have hk : ∀ i j, ContDiffAt ℝ ∞ (fun y => h (c y) i j) w := fun i j =>
    hU.contDiffAt_comp hwU hc.contMDiff.contMDiffAt i j
  have hku : ∀ᶠ y in 𝓝 w, (h (c y))ᴴ * h (c y) = 1 :=
    eventually_of_mem (hc.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.1.mem_nhds hwU))
      fun y hy => mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hm _ hy)).1
  have hBg : B =ᶠ[𝓝 w] pureGauge (h ∘ c) := hU.pullback_eventuallyEq
    (fun y hy => mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hm y hy)).1) hwU
    (.of_forall fun y => hc.contMDiff.mdifferentiableAt (by simp))
  have hBd : ∀ v i j, DifferentiableAt ℝ (fun y => B y v i j) w := fun v i j => by
    refine DifferentiableAt.congr_of_eventuallyEq ?_
      (hBg.mono fun y hy => congrFun₂ (congrFun hy v) i j)
    simp only [pureGauge, Matrix.mul_apply, Function.comp_apply, conjTranspose_apply, matrixDeriv,
      Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun l _ => ((hk l i).differentiableAt (by simp)).star.fun_mul
      ((((hk l j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
        (by simp))
  set C := B w 1 * B w Complex.I - B w Complex.I * B w 1 with hC
  have hflat : ∀ k, fderiv ℝ (fun y => B y Complex.I k k) w 1 -
      fderiv ℝ (fun y => B y 1 k k) w Complex.I = -C k k := fun k => by
    have hcur := curvature_pureGauge (g := h ∘ c)
      (fun i j => (hk i j).of_le (WithTop.coe_le_coe.mpr le_top)) hku 1 Complex.I
    have e : ∀ v, (fun y => B y v k k) =ᶠ[𝓝 w] fun y => pureGauge (h ∘ c) y v k k := fun v =>
      hBg.mono fun y hy => congrFun₂ (congrFun hy v) k k
    have h' := congrFun₂ hcur k k
    simp only [curvature, directionalDerivative, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.zero_apply, ← (e _).fderiv_eq, ← congrFun hBg.self_of_nhds] at h'
    rw [hC, Matrix.sub_apply]
    linear_combination h'
  set b : ℂ → ℂ → ℝ := fun y v => weightIm d.weight (B y v) with hb
  have hcurl : planeCurl b w = -∑ k, d.weight k * (C k k).im := by
    have hd : ∀ v v', fderiv ℝ (fun y => b y v) w v' =
        ∑ k, d.weight k * (fderiv ℝ (fun y => B y v k k) w v').im := fun v v' => by
      show fderiv ℝ (fun y => ∑ k, d.weight k * (B y v k k).im) w v' = _
      have hs : ∀ k, HasFDerivAt (fun y => d.weight k * (B y v k k).im)
          (d.weight k • Complex.imCLM.comp (fderiv ℝ (fun y => B y v k k) w)) w := fun k =>
        (Complex.imCLM.hasFDerivAt.comp w (hBd v k k).hasFDerivAt).const_mul _
      rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hs k).fderiv]
      simp
    rw [planeCurl, hd, hd, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, ← Complex.sub_im, hflat, Complex.neg_im, mul_neg]
  -- the density
  have hdens : chernSimonsDensity (d.form.pullback g) u = ∑ k, d.weight k * (C k k).im := by
    obtain ⟨V, H, hV, hxV, hHm⟩ := d.exists_gauge_form (g u)
    have hVu : ∀ y ∈ V, (H y)ᴴ * H y = 1 := fun y hy =>
      mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hHm y hy)).1
    have hg' := hV.pullback_eventuallyEq hVu hxV (eventually_of_mem (hp.isOpen.mem_nhds hu)
      fun y hy => (hp.contMDiffAt hy).mdifferentiableAt (by simp))
    rw [chernSimonsDensity_congr hg', chernSimonsDensity_pureGauge_eq_trace (g := H ∘ g)
      (fun i j => (hV.contDiffAt_comp hxV (hp.contMDiffAt hu) i j).of_le
        (WithTop.coe_le_coe.mpr le_top))
      (eventually_of_mem ((hp.contMDiffAt hu).continuousAt.preimage_mem_nhds (hV.1.mem_nhds hxV))
        fun y hy => hVu _ hy)]
    have ev : ∀ v, pureGauge (H ∘ g) u v = (d.twist (g u))ᴴ * B w (discPlane v) * d.twist (g u) +
        diagonal fun k => ((d.weight k * v 0 : ℝ) : ℂ) * Complex.I := fun v => by
      rw [← congrFun hg'.self_of_nhds v, hval u (mem_of_mem_nhds hN) v]
    set G := d.twist (g u) with hG
    have hz : ∀ j : Fin 3, j ≠ 0 →
        pureGauge (H ∘ g) u (coordinateVector j) = Gᴴ * B w (discPlane (coordinateVector j)) * G :=
      fun j hj => by
        rw [ev]
        simp [coordinateVector, hj]
    have h0 : pureGauge (H ∘ g) u (coordinateVector 0) =
        diagonal fun k => (d.weight k : ℂ) * Complex.I := by
      rw [ev, e0, hB0]
      simp [coordinateVector]
    rw [h0, hz 1 (by decide), hz 2 (by decide), e1, e2]
    have hGG : G * Gᴴ = 1 := by
      rw [hG, twist, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun k => ?_)
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_zpow, D.norm_fibreCoord]
      simp
    have key : ∀ X Y : Matrix (Fin n) (Fin n) ℂ, Gᴴ * X * G * (Gᴴ * Y * G) = Gᴴ * (X * Y) * G :=
      fun X Y => by
        calc _ = Gᴴ * X * (G * Gᴴ) * Y * G := by simp only [mul_assoc]
          _ = _ := by rw [hGG, mul_one]; simp only [mul_assoc]
    rw [key, key, ← sub_mul, ← mul_sub, ← hC, Matrix.trace, Complex.re_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, diagonal_mul, hG, twist, mul_diagonal, diagonal_conjTranspose,
      diagonal_mul, Pi.star_apply, Complex.star_def]
    have hu1 : (starRingEnd ℂ) (D.fibreCoord (g u) ^ d.winding k) *
        D.fibreCoord (g u) ^ d.winding k = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, D.norm_fibreCoord]
      simp
    rw [show ((d.weight k : ℂ) * Complex.I) * ((starRingEnd ℂ) (D.fibreCoord (g u) ^ d.winding k) *
        C k k * D.fibreCoord (g u) ^ d.winding k) = ((d.weight k : ℂ) * Complex.I) * C k k by
      linear_combination ((d.weight k : ℂ) * Complex.I * C k k) * hu1]
    simp
  -- the exact parts
  have hreg : g u ∈ D.regularPart := (d.farPart_subset_outerPart hx).1
  have hpairs := d.pairs_eq hp hu hreg
  rw [ChernSimonsForm.alternation_apply fun i j k =>
    argDifferential 𝓘(ℝ, Fin 3 → ℝ) (D.fibreCoord ∘ g) u (coordinateVector i) *
      fderiv ℝ (fun z => d.cutoff (g z) ^ 2 * d.weighted g z (coordinateVector k)) u
        (coordinateVector j)] at hpairs
  have hθ : ∀ j, argDifferential 𝓘(ℝ, Fin 3 → ℝ) (D.fibreCoord ∘ g) u (coordinateVector j) =
      coordinateVector j 0 := fun j => by
    rw [show D.fibreCoord ∘ g = fun y => ((Circle.exp (y 0) : Circle) : ℂ) from funext fun y => by
      rw [Function.comp_apply, hg, tubeAngleParam, angleTorus_eq]
      exact (D.baseTube_coordinates hcs _).2.2, argDifferential_circleExp]
  have hW : ∀ j l, fderiv ℝ (fun z => d.cutoff (g z) ^ 2 * d.weighted g z (coordinateVector l)) u
      (coordinateVector j) = fderiv ℝ (fun y => b y (discPlane (coordinateVector l))) w
        (discPlane (coordinateVector j)) := fun j l => by
    set r := ∑ k, d.weight k * (d.weight k * coordinateVector l 0)
    have e : (fun z => d.cutoff (g z) ^ 2 * d.weighted g z (coordinateVector l)) =ᶠ[𝓝 u]
        fun z => b (discPlane z) (discPlane (coordinateVector l)) + r := by
      filter_upwards [hN] with z hz
      rw [d.cutoff_eq_one hz.2, one_pow, one_mul, weighted, hval z hz, map_add, weightIm_diagonal,
        hb]
      refine congrArg (· + r) ?_
      show ∑ k : Fin n, _ = ∑ k : Fin n, _
      refine Finset.sum_congr rfl fun k _ => congrArg (fun X : ℂ => d.weight k * X.im) ?_
      rw [twist, mul_diagonal, diagonal_conjTranspose, diagonal_mul, Pi.star_apply,
        Complex.star_def]
      have hu1 : (starRingEnd ℂ) (D.fibreCoord (g z) ^ d.winding k) *
          D.fibreCoord (g z) ^ d.winding k = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, D.norm_fibreCoord]
        simp
      linear_combination (B (discPlane z) (discPlane (coordinateVector l)) k k) * hu1
    have hbd : DifferentiableAt ℝ (fun y => b y (discPlane (coordinateVector l))) w := by
      show DifferentiableAt ℝ
        (fun y => ∑ k, d.weight k * (B y (discPlane (coordinateVector l)) k k).im) w
      exact DifferentiableAt.fun_sum fun k _ =>
        (Complex.imCLM.differentiableAt.comp w (hBd _ k k)).const_mul _
    rw [e.fderiv_eq, fderiv_add_const, fderiv_comp_discPlane hbd]
  obtain ⟨c0, c1, c2⟩ := coordinateVector_zero
  simp only [hθ, hW, e0, e1, e2, c0, c1, c2, zero_mul, one_mul, sub_zero, add_zero] at hpairs
  rw [remainder, hdens, sub_sub, hpairs]
  rw [planeCurl] at hcurl
  linear_combination hcurl

/-- Outside the tubes the remainder vanishes. -/
theorem remainder_eq_zero (hn : 2 ≤ n) {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M.carrier}
    {t : Fin 3 → ℝ} (hp : IsPositiveParametrisation M.orientation U p) (ht : t ∈ U)
    (hx : p t ∈ d.farPart) : d.remainder p t = 0 := by
  obtain ⟨c, hc, -, hcr, hT, z, hz⟩ :=
    D.exists_baseTube (d.farPart_subset_outerPart hx).1 univ_mem
  have hcs : range c ⊆ D.puncturedBase := hcr.trans inter_subset_right
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  set a := s - Real.pi
  have hmem : p t ∈ tubeAngleParam (D.baseTube c) '' angleWindow a := by
    refine ⟨![s, 0, 0], ?_, ?_⟩
    · simp only [angleWindow, mem_ofPred_eq, Matrix.cons_val_zero, mem_Ioo, a]
      constructor <;> linarith [Real.pi_pos]
    · rw [← hz, tubeAngleParam, angleTorus_eq, discPlane_apply]
      rfl
  have hg := hT.isPositiveParametrisation a
  rw [d.remainder_change hn hp hg ⟨ht, hmem⟩]
  obtain ⟨hm, he⟩ := IsPositiveParametrisation.change_mem (g := p) (t := t) ⟨ht, hmem⟩
  rw [d.remainder_baseTube_eq_zero hc hcs hT hm (he ▸ hx), mul_zero]

/-- In a tube the connection is the frame change of the diagonal form along the core. -/
theorem pullback_tube {z : Fin 3 → ℝ} (hz : ‖discPlane z‖ < d.radius) (v : Fin 3 → ℝ) :
    d.form.pullback (tubeAngleParam (D.tube i)) z v =
      (d.fill i (discPlane z))ᴴ *
          (diagonal fun k => ((d.tubeWeight i k * v 0 : ℝ) : ℂ) * Complex.I) *
            d.fill i (discPlane z) +
        pureGauge (d.fill i) (discPlane z) (discPlane v) := by
  set g := tubeAngleParam (D.tube i) with hg
  have hω : ∀ y, D.meridianCoord i (g y) = discPlane y := fun y => by
    rw [hg, tubeAngleParam, angleTorus_eq, D.meridianCoord_tube]
  have he : ∀ y, D.longitudeCoord i (g y) = Circle.exp (y 0) := fun y => by
    rw [hg, tubeAngleParam, angleTorus_eq, D.longitudeCoord_tube]
  have hmem : ∀ y, g y ∈ range (D.tube i) := fun y => ⟨_, rfl⟩
  have hgs : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g z :=
    ((D.isOrientedTube i).isLocalDiffeomorph.contMDiff.comp
      contMDiff_angleTorus).mdifferentiableAt (by simp)
  have hco := D.contMDiffAt_tubeCoords (hmem z)
  set X : TangentSpace (𝓡 3) (g z) := mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) g z v
  have hη : argDifferential (𝓡 3) (D.longitudeCoord i) (g z) X = v 0 := by
    rw [← argDifferential_comp (hco.2.mdifferentiableAt (by simp)) hgs v,
      show D.longitudeCoord i ∘ g = fun y => ((Circle.exp (y 0) : Circle) : ℂ) from funext he,
      argDifferential_circleExp]
  have hd : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (D.meridianCoord i) (g z) X) = discPlane v := by
    have h1 := mfderiv_comp z (hco.1.mdifferentiableAt (by simp)) hgs
    rw [show D.meridianCoord i ∘ g = ⇑discPlane from funext hω, mfderiv_eq_fderiv,
      discPlane.fderiv] at h1
    exact (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℂ => L v) h1).symm
  show d.form (g z) X = _
  rw [d.form_eq_tube (D.mem_tubeBall.2 ⟨hmem z, by rwa [hω]⟩), tubeForm, gaugeTransform_apply,
    argumentForm_apply, hη, hω, mul_add, ← mul_assoc, pureGauge]
  refine congrArg (_ + ·) (congrArg ((d.fill i (discPlane z))ᴴ * ·) (Matrix.ext fun a b => ?_))
  have hc := mfderiv_comp (g z) (((d.fill_smooth i a b).contMDiff).mdifferentiableAt (by simp))
    (hco.1.mdifferentiableAt (by simp))
  rw [matrixDifferential_apply, show (fun y => d.fill i (D.meridianCoord i y) a b) =
    (fun y => d.fill i y a b) ∘ D.meridianCoord i from rfl, hc, mfderiv_eq_fderiv]
  show fderiv ℝ (fun y => d.fill i y a b) (D.meridianCoord i (g z))
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (D.meridianCoord i) (g z) X) = _
  rw [hd, hω]
  rfl

theorem density_tube {u : Fin 3 → ℝ} (hu : ‖discPlane u‖ < d.radius) :
    chernSimonsDensity (d.form.pullback (tubeAngleParam (D.tube i))) u =
      -planeCurl (fun y v => weightIm (d.tubeWeight i) (d.fillBack i y v)) (discPlane u) := by
  set g := tubeAngleParam (D.tube i) with hg
  set w := discPlane u
  obtain ⟨e0, e1, e2⟩ := discPlane_coordinateVector
  have hgs : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ g :=
    (D.isOrientedTube i).isLocalDiffeomorph.contMDiff.comp contMDiff_angleTorus
  obtain ⟨V, H, hV, hxV, hHm⟩ := d.exists_gauge_form (g u)
  have hVu : ∀ y ∈ V, (H y)ᴴ * H y = 1 := fun y hy =>
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hHm y hy)).1
  have hg' := hV.pullback_eventuallyEq hVu hxV
    (.of_forall fun y => hgs.mdifferentiableAt (by simp) (x := y))
  rw [chernSimonsDensity_congr hg', chernSimonsDensity_pureGauge_eq_trace (g := H ∘ g)
    (fun i j => (hV.contDiffAt_comp hxV hgs.contMDiffAt i j).of_le (WithTop.coe_le_coe.mpr le_top))
    (eventually_of_mem (hgs.continuous.continuousAt.preimage_mem_nhds (hV.1.mem_nhds hxV))
      fun y hy => hVu _ hy)]
  set K := d.fill i w with hK
  set P := pureGauge (d.fill i) w
  have ev : ∀ v, pureGauge (H ∘ g) u v =
      Kᴴ * (diagonal fun k => ((d.tubeWeight i k * v 0 : ℝ) : ℂ) * Complex.I) * K +
        P (discPlane v) := fun v => by
    rw [← congrFun hg'.self_of_nhds v, d.pullback_tube hu v]
  set L : Matrix (Fin n) (Fin n) ℂ := diagonal fun k => (d.tubeWeight i k : ℂ) * Complex.I
  have h0 : pureGauge (H ∘ g) u (coordinateVector 0) = Kᴴ * L * K := by
    have hP0 : P 0 = 0 := by
      show (d.fill i w)ᴴ * matrixDeriv (d.fill i) w 0 = 0
      rw [show matrixDeriv (d.fill i) w 0 = 0 from Matrix.ext fun a b =>
        map_zero (fderiv ℝ (fun y => d.fill i y a b) w), mul_zero]
    rw [ev, e0, hP0, add_zero]
    simp [L, coordinateVector]
  have hz : ∀ j : Fin 3, j ≠ 0 →
      pureGauge (H ∘ g) u (coordinateVector j) = P (discPlane (coordinateVector j)) :=
    fun j hj => by
    rw [ev]
    simp [coordinateVector, hj]
  rw [h0, hz 1 (by decide), hz 2 (by decide), e1, e2]
  set Q := d.fillBack i w
  set C := Q 1 * Q Complex.I - Q Complex.I * Q 1 with hC
  have hQ : ∀ X Y, Q X * Q Y = K * (P X * P Y) * Kᴴ := fun X Y => by
    show d.fillBack i w X * d.fillBack i w Y = _
    rw [d.fillBack_eq, d.fillBack_eq, neg_mul_neg]
    calc _ = K * P X * (Kᴴ * K) * P Y * Kᴴ := by simp only [mul_assoc]; rfl
      _ = _ := by rw [hK, d.fill_conjTranspose_mul, mul_one]; simp only [mul_assoc]
  have ht : (Kᴴ * L * K * (P 1 * P Complex.I - P Complex.I * P 1)).trace = (L * C).trace := by
    have e : Kᴴ * L * K * (P 1 * P Complex.I - P Complex.I * P 1) =
        Kᴴ * (L * K * (P 1 * P Complex.I - P Complex.I * P 1)) := by simp only [mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    refine congrArg Matrix.trace ?_
    rw [hC, hQ, hQ]
    simp only [mul_sub, sub_mul, mul_assoc]
  rw [ht]
  have hflat : ∀ k, fderiv ℝ (fun y => d.fillBack i y Complex.I k k) w 1 -
      fderiv ℝ (fun y => d.fillBack i y 1 k k) w Complex.I = -C k k := fun k => by
    have hs : ∀ a b, ContDiffAt ℝ 2 (fun y => (d.fill i y)ᴴ a b) w := fun a b =>
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp (d.fill_smooth i b a)).contDiffAt).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hcur := curvature_pureGauge (g := fun y => (d.fill i y)ᴴ) hs
      (.of_forall fun y => by
        rw [Matrix.conjTranspose_conjTranspose, d.fill_mul_conjTranspose]) 1 Complex.I
    have h' := congrFun₂ hcur k k
    simp only [curvature, directionalDerivative, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.zero_apply] at h'
    rw [hC, Matrix.sub_apply]
    show fderiv ℝ (fun y => pureGauge (fun y => (d.fill i y)ᴴ) y Complex.I k k) w 1 -
      fderiv ℝ (fun y => pureGauge (fun y => (d.fill i y)ᴴ) y 1 k k) w Complex.I = _
    simp only [show ∀ v, Q v = pureGauge (fun y => (d.fill i y)ᴴ) w v from fun _ => rfl]
    linear_combination h'
  have hd : ∀ v v', fderiv ℝ (fun y => weightIm (d.tubeWeight i) (d.fillBack i y v)) w v' =
      ∑ k, d.tubeWeight i k * (fderiv ℝ (fun y => d.fillBack i y v k k) w v').im := fun v v' => by
    show fderiv ℝ (fun y => ∑ k, d.tubeWeight i k * (d.fillBack i y v k k).im) w v' = _
    have hs : ∀ k, HasFDerivAt (fun y => d.tubeWeight i k * (d.fillBack i y v k k).im)
        (d.tubeWeight i k • Complex.imCLM.comp (fderiv ℝ (fun y => d.fillBack i y v k k) w)) w :=
      fun k => (Complex.imCLM.hasFDerivAt.comp w
        ((d.contDiff_fillBack i v k k).differentiable (by simp) w).hasFDerivAt).const_mul _
    rw [(HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hs k).fderiv]
    simp
  rw [planeCurl, hd, hd, ← Finset.sum_sub_distrib, Matrix.trace, Complex.re_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  rw [← mul_sub, ← Complex.sub_im, hflat, Matrix.diag_apply, diagonal_mul]
  simp

theorem pairs_tube {a : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ angleWindow a)
    (hur : ‖discPlane u‖ < d.radius) :
    d.firstPair (tubeAngleParam (D.tube i)) u + d.secondPair (tubeAngleParam (D.tube i)) u =
      -(∑ k, d.weight k * d.residue i k) *
        planeCurl (fun y v => (1 - d.discBump y) ^ 2 * planeAngularForm y v) (discPlane u) := by
  set g := tubeAngleParam (D.tube i) with hg
  set w := discPlane u with hw
  have hp := (D.isOrientedTube i).isPositiveParametrisation a
  have hω : ∀ y, D.meridianCoord i (g y) = discPlane y := fun y => by
    rw [hg, tubeAngleParam, angleTorus_eq, D.meridianCoord_tube]
  have hχ : ∀ y, d.cutoff (g y) = 1 - d.discBump (discPlane y) := fun y => by
    rw [d.cutoff_eq_of_mem (i := i) (x := g y) ⟨_, rfl⟩, hω]
  by_cases hr : ‖w‖ ≤ d.radius / 8
  · have h4 : ‖w‖ < d.radius / 4 := by linarith [d.radius_pos]
    have hev : ∀ᶠ z in 𝓝 u, d.cutoff (g z) = 0 :=
      (discPlane.continuous.continuousAt.norm.eventually_lt_const h4).mono fun z hz => by
        rw [hχ, d.discBump_eq_one hz.le, sub_self]
    have hev' : (fun y v => (1 - d.discBump y) ^ 2 * planeAngularForm y v) =ᶠ[𝓝 w] fun _ _ => 0 :=
      (continuous_norm.continuousAt.eventually_lt_const h4).mono fun y hy => funext fun v => by
        show (1 - d.discBump y) ^ 2 * planeAngularForm y v = 0
        rw [d.discBump_eq_one hy.le]
        ring
    rw [d.pairs_eq_zero hev, planeCurl_congr hev']
    simp [planeCurl]
  rw [not_le] at hr
  have hw0 : w ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [d.radius_pos]) hr)
  have hgreg : ∀ y, discPlane y ≠ 0 → g y ∈ D.regularPart ∧
      D.fibreCoord (g y) = (discPlane y / ‖discPlane y‖) ^ D.q i *
        ((Circle.exp (y 0) : Circle) : ℂ) ^ D.a i := fun y hy => by
    rw [hg, tubeAngleParam, angleTorus_eq]
    exact ⟨(D.tube_coordinates i _ hy).1, (D.tube_coordinates i _ hy).2.2⟩
  have hpairs := d.pairs_eq hp hu (hgreg u hw0).1
  rw [ChernSimonsForm.alternation_apply fun i' j k =>
    argDifferential 𝓘(ℝ, Fin 3 → ℝ) (D.fibreCoord ∘ g) u (coordinateVector i') *
      fderiv ℝ (fun z => d.cutoff (g z) ^ 2 * d.weighted g z (coordinateVector k)) u
        (coordinateVector j)] at hpairs
  obtain ⟨e0, e1, e2⟩ := discPlane_coordinateVector
  have hθ : ∀ v, argDifferential 𝓘(ℝ, Fin 3 → ℝ) (D.fibreCoord ∘ g) u v =
      D.q i * planeAngularForm w (discPlane v) + D.a i * v 0 := fun v => by
    set V : ℂ → ℂ := fun y => y / (‖y‖ : ℂ)
    have hr' : DifferentiableAt ℝ (fun y : ℂ => ‖y‖⁻¹) w :=
      ((contDiffAt_norm ℝ (n := ∞) hw0).differentiableAt (by simp)).inv (norm_ne_zero_iff.2 hw0)
    have hz' : ∀ {f : (Fin 3 → ℝ) → ℂ}, DifferentiableAt ℝ f u → f u ≠ 0 → ∀ k : ℤ,
        DifferentiableAt ℝ (fun z => f z ^ k) u := fun hf hne k =>
      ((hasDerivAt_zpow k _ (Or.inl hne)).complexToReal_fderiv.comp u
        hf.hasFDerivAt).differentiableAt
    have hV : DifferentiableAt ℝ (fun z => V (discPlane z)) u := by
      have h : DifferentiableAt ℝ (fun y : ℂ => y * ((‖y‖⁻¹ : ℝ) : ℂ)) w :=
        differentiableAt_id.fun_mul (Complex.ofRealCLM.differentiableAt.comp w hr')
      have e : (fun z => V (discPlane z)) =
          (fun y : ℂ => y * ((‖y‖⁻¹ : ℝ) : ℂ)) ∘ discPlane := funext fun z => by
        simp only [V, Function.comp_apply]
        push_cast
        rw [div_eq_mul_inv]
      rw [e]
      exact h.comp u discPlane.differentiableAt
    have hE : DifferentiableAt ℝ (fun z : Fin 3 → ℝ => ((Circle.exp (z 0) : Circle) : ℂ)) u := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.differentiableAt.comp u
        (differentiableAt_apply 0 u)).mul_const Complex.I).cexp
    have hV0 : V w ≠ 0 := div_ne_zero hw0 (by simpa using hw0)
    rw [argDifferential_congr (f := D.fibreCoord ∘ g) (g := fun z => V (discPlane z) ^ D.q i *
        ((Circle.exp (z 0) : Circle) : ℂ) ^ D.a i)
      ((discPlane.continuous.continuousAt.eventually_ne hw0).mono fun z hz => (hgreg z hz).2),
      argDifferential_mul (hz' hV hV0 _).mdifferentiableAt
        (hz' hE (Circle.coe_ne_zero _) _).mdifferentiableAt (zpow_ne_zero _ hV0)
        (zpow_ne_zero _ (Circle.coe_ne_zero _)),
      argDifferential_zpow hV.mdifferentiableAt hV0,
      argDifferential_zpow hE.mdifferentiableAt (Circle.coe_ne_zero _)]
    refine congrArg₂ (fun r r' : ℝ => (D.q i : ℝ) * r + (D.a i : ℝ) * r') ?_
      (argDifferential_circleExp u v)
    have hR : DifferentiableAt ℝ (fun z => ‖discPlane z‖⁻¹) u :=
      DifferentiableAt.comp (g := fun y : ℂ => ‖y‖⁻¹) (f := discPlane) u hr'
        discPlane.differentiableAt
    have hRC : DifferentiableAt ℝ (fun z => ((‖discPlane z‖⁻¹ : ℝ) : ℂ)) u :=
      Complex.ofRealCLM.differentiableAt.comp u hR
    refine (argDifferential_congr (g := fun z => discPlane z * ((‖discPlane z‖⁻¹ : ℝ) : ℂ))
        (.of_forall fun z => by simp only [V]; push_cast; rw [div_eq_mul_inv]) v).trans
      ((argDifferential_mul (f := fun z => discPlane z) discPlane.differentiableAt.mdifferentiableAt
        hRC.mdifferentiableAt hw0 (by simpa using hw0) v).trans ?_)
    refine (congrArg₂ (· + ·) rfl (argDifferential_ofReal hR.mdifferentiableAt v)).trans ?_
    rw [add_zero]
    show ((show ℂ from mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℂ) (fun z => discPlane z) u v) / w).im = _
    rw [mfderiv_eq_fderiv, discPlane.fderiv]
    rfl
  set H : ℂ → ℝ := fun y => (1 - d.discBump y) ^ 2
  have hH : DifferentiableAt ℝ H w :=
    ((contDiff_const.sub d.contDiff_discBump).pow 2).differentiable (by simp) w
  set R := ∑ k, d.weight k * (d.charge i k : ℝ) with hR
  set P := ∑ k, d.weight k * d.tubeWeight i k with hP
  have hA : ∀ v : ℂ, DifferentiableAt ℝ (fun y => planeAngularForm y v) w :=
    differentiableAt_planeAngularForm hw0
  have hW : ∀ j l, fderiv ℝ (fun z => d.cutoff (g z) ^ 2 * d.weighted g z (coordinateVector l)) u
      (coordinateVector j) =
      P * coordinateVector l 0 * fderiv ℝ H w (discPlane (coordinateVector j)) +
        R * (planeAngularForm w (discPlane (coordinateVector l)) *
            fderiv ℝ H w (discPlane (coordinateVector j)) +
          H w * fderiv ℝ (fun y => planeAngularForm y (discPlane (coordinateVector l))) w
            (discPlane (coordinateVector j))) := fun j l => by
    set F : ℂ → ℝ := fun y =>
      H y * (P * coordinateVector l 0 + R * planeAngularForm y (discPlane (coordinateVector l)))
    have e : (fun z => d.cutoff (g z) ^ 2 * d.weighted g z (coordinateVector l)) =ᶠ[𝓝 u]
        fun z => F (discPlane z) := by
      filter_upwards [discPlane.continuous.continuousAt.norm.eventually_lt_const hur,
        discPlane.continuous.continuousAt.norm.eventually_const_lt hr] with z hz1 hz2
      rw [hχ, weighted, d.pullback_tube hz1, d.pureGauge_fill i hz2, d.fill_eq i _ hz2.le,
        diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add]
      refine congrArg (H (discPlane z) * ·) ?_
      simp only [weightIm, LinearMap.coe_mk, AddHom.coe_mk, diagonal_apply_eq]
      rw [hP, hR, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hz0 : discPlane z ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [d.radius_pos]) hz2)
      have h : (starRingEnd ℂ) ((discPlane z / (‖discPlane z‖ : ℂ)) ^ d.charge i k) *
          (discPlane z / (‖discPlane z‖ : ℂ)) ^ d.charge i k = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zpow, norm_div,
          Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz0)]
        simp
      rw [Pi.star_apply, Complex.star_def, mul_right_comm _ _
        ((discPlane z / (‖discPlane z‖ : ℂ)) ^ d.charge i k), h, one_mul]
      simp
      ring
    have hF : DifferentiableAt ℝ F w :=
      hH.fun_mul (((hA _).const_mul R).const_add _)
    rw [e.fderiv_eq, fderiv_comp_discPlane hF, fderiv_fun_mul hH (((hA _).const_mul R).const_add _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    rw [fderiv_const_add, fderiv_const_mul (hA _)]
    simp only [_root_.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c0, c1, c2⟩ := coordinateVector_zero
  have hθ' : ∀ j, argDifferential 𝓘(ℝ, Fin 3 → ℝ) (D.fibreCoord ∘ g) u (coordinateVector j) =
      D.q i * planeAngularForm w (discPlane (coordinateVector j)) + D.a i * coordinateVector j 0 :=
    fun j => hθ _
  simp only [hθ', hW, e0, e1, e2, c0, c1, c2, planeAngularForm_zero, map_zero,
    fderiv_fun_const, Pi.zero_apply, _root_.zero_apply] at hpairs
  have hclosed := planeCurl_planeAngularForm hw0
  rw [planeCurl] at hclosed
  have hcurl : planeCurl (fun y v => H y * planeAngularForm y v) w =
      fderiv ℝ H w 1 * planeAngularForm w Complex.I -
        fderiv ℝ H w Complex.I * planeAngularForm w 1 := by
    rw [planeCurl, fderiv_fun_mul hH (hA _), fderiv_fun_mul hH (hA _)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination H w * hclosed
  have hcoef : (D.a i : ℝ) * R - (D.q i : ℝ) * P = ∑ k, d.weight k * d.residue i k := by
    rw [hR, hP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdet : (D.p i : ℝ) * D.a i - D.q i * D.b i = 1 := by exact_mod_cast D.det_eq_one i
    rw [d.charge_eq, tubeWeight, weight]
    linear_combination ((d.winding k + d.shift) * d.residue i k) * hdet
  rw [hpairs, hcurl, ← hcoef]
  linear_combination (-((D.a i : ℝ) * R * H w)) * hclosed

/-- In a tube the remainder is minus the curl of the field on the disc. -/
theorem remainder_tube {a : ℝ} {u : Fin 3 → ℝ} (hu : u ∈ angleWindow a)
    (hur : ‖discPlane u‖ < d.radius) :
    d.remainder (tubeAngleParam (D.tube i)) u = -planeCurl (d.coreField i) (discPlane u) := by
  rw [remainder, sub_sub, d.pairs_tube hu hur, d.density_tube hur]
  set w := discPlane u
  have h1 : ∀ v, DifferentiableAt ℝ (fun y => weightIm (d.tubeWeight i) (d.fillBack i y v)) w :=
    fun v => (d.contDiff_weightedFillBack i v).differentiable (by simp) w
  have h2 : ∀ v, DifferentiableAt ℝ (fun y => (1 - d.discBump y) ^ 2 * planeAngularForm y v) w :=
    fun v => (d.contDiff_cutAngle v).differentiable (by simp) w
  simp only [planeCurl, coreField]
  rw [fderiv_fun_sub (h1 _) ((h2 _).const_mul _), fderiv_fun_sub (h1 _) ((h2 _).const_mul _),
    fderiv_const_mul (h2 _), fderiv_const_mul (h2 _)]
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

end SeifertDecomposition.FlatData

end Canon

end
