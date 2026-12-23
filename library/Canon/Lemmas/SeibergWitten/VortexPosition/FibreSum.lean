/-
The power sums of the zeros over families of discs.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.SeibergWitten.VortexPosition.DiscSection
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatTube
import Canon.Lemmas.SeibergWitten.VortexPosition.PowerSum

/-!
# The power sums of the zeros over families of discs

Let a section of a line bundle over a family of discs be holomorphic up to a small error. The power
sums of its zeros on the discs are nearly holomorphic functions of the parameter.

## Main definitions

* `SeibergWitten.VortexPosition.barPart`: the part of type `(0, 1)` of a connection.
* `SeibergWitten.VortexPosition.fibreSum`: the power sums of the zeros on the discs.

## Main results

* `SeibergWitten.VortexPosition.IsFlatSection.isDiscSection`: the section on one disc.
* `SeibergWitten.VortexPosition.exists_norm_wirtingerBar_fibreSum_le`: **the power sums of the
  zeros** are nearly holomorphic.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric Set Topology
open SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexPosition

variable {D S : Set ℂ} {φ : ℂ → ℂ} {g w : ℂ × ℂ → ℂ} {b z : ℂ}

/-- Derivatives along the factors of the plane. -/
theorem wirtinger_prodMk (hg : DifferentiableAt ℝ g (b, z)) :
    (wirtinger (fun z => g (b, z)) z =
      (fderiv ℝ g (b, z) (0, 1) - I * fderiv ℝ g (b, z) (0, I)) / 2 ∧
    wirtingerBar (fun z => g (b, z)) z =
      (fderiv ℝ g (b, z) (0, 1) + I * fderiv ℝ g (b, z) (0, I)) / 2) ∧
    wirtingerBar (fun b => g (b, z)) b =
      (fderiv ℝ g (b, z) (1, 0) + I * fderiv ℝ g (b, z) (I, 0)) / 2 := by
  have h1 : HasFDerivAt (fun z => g (b, z)) _ z :=
    hg.hasFDerivAt.comp z (hasFDerivAt_prodMk_right b z)
  have h2 : HasFDerivAt (fun b => g (b, z)) _ b :=
    HasFDerivAt.comp (f := fun b => (b, z)) b hg.hasFDerivAt (hasFDerivAt_prodMk_left b z)
  rw [wirtinger, wirtingerBar, wirtingerBar, h1.fderiv, h2.fderiv]
  simp

/-- The derivatives of the logarithm of a function commute. -/
theorem wirtingerBar_wirtinger_div (hw : ContDiffAt ℝ 2 w (b, z)) (h0 : w (b, z) ≠ 0) :
    wirtingerBar (fun b => wirtinger (fun z => w (b, z)) z / w (b, z)) b =
      wirtinger (fun z => wirtingerBar (fun b => w (b, z)) b / w (b, z)) z := by
  set G : ℂ × ℂ → ℂ × ℂ → ℂ := fun v p => fderiv ℝ w p v * (w p)⁻¹
  have hd : DifferentiableAt ℝ (fderiv ℝ w) (b, z) :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hw1 : DifferentiableAt ℝ w (b, z) := hw.differentiableAt two_ne_zero
  have he : ∀ᶠ p in 𝓝 (b, z), DifferentiableAt ℝ w p ∧ w p ≠ 0 :=
    ((hw.eventually (by simp)).mono fun p hp => hp.differentiableAt two_ne_zero).and
      (hw1.continuousAt.eventually_ne h0)
  have hGd (v : ℂ × ℂ) : DifferentiableAt ℝ (G v) (b, z) :=
    (hd.clm_apply (differentiableAt_const v)).mul (hw1.inv h0)
  have hG (u v : ℂ × ℂ) : fderiv ℝ (G v) (b, z) u = fderiv ℝ (G u) (b, z) v := by
    have h1 (u v : ℂ × ℂ) : fderiv ℝ (fderiv ℝ w) (b, z) u v =
        G v (b, z) * fderiv ℝ w (b, z) u + w (b, z) * fderiv ℝ (G v) (b, z) u := by
      have h2 : (fun p => fderiv ℝ w p v) =ᶠ[𝓝 (b, z)] fun p => G v p * w p :=
        he.mono fun p hp => (inv_mul_cancel_right₀ hp.2 _).symm
      have h3 := congrArg (· u) (h2.fderiv_eq (𝕜 := ℝ))
      rw [fderiv_fun_mul (hGd v) hw1, fderiv_clm_apply hd (differentiableAt_const v)] at h3
      simpa using h3
    have h2 := h1 u v
    rw [(hw.isSymmSndFDerivAt (by simp)).eq u v, h1 v u] at h2
    exact mul_left_cancel₀ h0 (by linear_combination -h2)
  have hm1 : ∀ᶠ b' in 𝓝 b, wirtinger (fun z => w (b', z)) z / w (b', z) =
      2⁻¹ * (G (0, 1) (b', z) - I * G (0, I) (b', z)) := by
    filter_upwards [(Continuous.prodMk_left z).continuousAt.eventually he] with b' hb
    rw [(wirtinger_prodMk hb.1).1.1]
    ring
  have hm2 : ∀ᶠ z' in 𝓝 z, wirtingerBar (fun b => w (b, z')) b / w (b, z') =
      2⁻¹ * (G (1, 0) (b, z') + I * G (I, 0) (b, z')) := by
    filter_upwards [(Continuous.prodMk_right b).continuousAt.eventually he] with z' hz
    rw [(wirtinger_prodMk hz.1).2]
    ring
  have h1 : HasFDerivAt (fun p => 2⁻¹ * (G (0, 1) p - I * G (0, I) p)) _ (b, z) :=
    ((hGd (0, 1)).hasFDerivAt.fun_sub ((hGd (0, I)).hasFDerivAt.const_mul I)).const_mul 2⁻¹
  have h2 : HasFDerivAt (fun p => 2⁻¹ * (G (1, 0) p + I * G (I, 0) p)) _ (b, z) :=
    ((hGd (1, 0)).hasFDerivAt.fun_add ((hGd (I, 0)).hasFDerivAt.const_mul I)).const_mul 2⁻¹
  rw [(wirtinger_congr hm1).2, (wirtinger_congr hm2).1, (wirtinger_prodMk h1.differentiableAt).2,
    (wirtinger_prodMk h2.differentiableAt).1.1, h1.fderiv, h2.fderiv]
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul, hG (1, 0), hG (I, 0)]
  ring

/-- Integrals over the fibres are smooth, and differentiated under the integral sign. -/
theorem contDiffOn_integral_mul (hD : IsOpen D) (hS : IsOpen S) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ S) (hg : ContDiffOn ℝ ∞ g (D ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun b => ∫ z, φ z * g (b, z)) D ∧ ∀ b ∈ D,
      wirtingerBar (fun b => ∫ z, φ z * g (b, z)) b =
        ∫ z, φ z * wirtingerBar (fun b => g (b, z)) b := by
  have hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => φ p.2 * g p) (D ×ˢ S) :=
    (hφ.comp contDiff_snd).contDiffOn.mul hg
  have h0 (f : ℂ → ℂ) : ∫ z, φ z * f z = ∫ z in tsupport φ, (1 : ℝ) • (φ z * f z) := by
    simp only [one_smul]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]).symm
  simp only [h0]
  refine ⟨ParametricSetIntegral.contDiffOn_setIntegral hD hS.uniqueDiffOn hc hs continuousOn_const
    hf, fun b hb => ?_⟩
  have hd (v : ℂ) := ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume) (w := fun _ => 1)
    hD hS.uniqueDiffOn hc hs continuousOn_const (hf.of_le (by simp)) hb v
  have hi (v : ℂ) : IntegrableOn (fun z => (1 : ℝ) • fderivWithin ℝ (fun p : ℂ × ℂ => φ p.2 * g p)
      (D ×ˢ S) (b, z) (v, 0)) (tsupport φ) := by
    simp only [one_smul]
    exact (((hf.continuousOn_fderivWithin (hD.prod hS).uniqueDiffOn (by simp)).clm_apply
      continuousOn_const).comp (Continuous.prodMk_right b).continuousOn
        fun z hz => ⟨hb, hs hz⟩).integrableOn_compact hc
  rw [wirtingerBar, hd, hd, ← integral_const_mul, ← integral_add (hi 1) ((hi I).const_mul I),
    ← integral_div]
  refine setIntegral_congr_fun (isClosed_tsupport φ).measurableSet fun z hz => ?_
  have hp : (b, z) ∈ D ×ˢ S := ⟨hb, hs hz⟩
  have h1 : DifferentiableAt ℝ g (b, z) :=
    (hg.contDiffAt ((hD.prod hS).mem_nhds hp)).differentiableAt (by simp)
  have h2 (v : ℂ) : fderivWithin ℝ (fun p : ℂ × ℂ => φ p.2 * g p) (D ×ˢ S) (b, z) (v, 0) =
      φ z * fderiv ℝ g (b, z) (v, 0) := by
    have h3 : HasFDerivAt (fun p : ℂ × ℂ => φ p.2) _ (b, z) :=
      (hφ.differentiable (by simp) z).hasFDerivAt.comp (b, z) hasFDerivAt_snd
    rw [fderivWithin_of_isOpen (hD.prod hS) hp, (h3.fun_mul h1.hasFDerivAt).fderiv]
    simp
  simp only [h2, one_smul, (wirtinger_prodMk h1).2]
  ring

/-- Minus twice the part of type `(0, 1)` of the connection `d + i A` along `x`, divided by `i`. -/
def barPart (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (x p : ℂ × ℂ) : ℂ := -(A p x + I * A p (I • x))

variable {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {K r η d : ℝ} {m : ℕ}

theorem contDiffOn_barPart {U : Set (ℂ × ℂ)} (hA : ContDiffOn ℝ ∞ A U) (x : ℂ × ℂ) :
    ContDiffOn ℝ ∞ (barPart A x) U :=
  ((ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)).add
    (contDiffOn_const.mul (ofRealCLM.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)))).neg

theorem fderiv_barPart {p : ℂ × ℂ} (hA : DifferentiableAt ℝ A p) (x u : ℂ × ℂ) :
    fderiv ℝ (barPart A x) p u = -(fderiv ℝ A p u x + I * fderiv ℝ A p u (I • x)) := by
  have h1 (x : ℂ × ℂ) : HasFDerivAt (fun p => (A p x : ℂ)) _ p :=
    ofRealCLM.hasFDerivAt.comp p (hA.hasFDerivAt.clm_apply (hasFDerivAt_const x p))
  have h2 : HasFDerivAt (barPart A x) _ p := ((h1 x).fun_add ((h1 (I • x)).const_mul I)).fun_neg
  rw [h2.fderiv]
  simp

/-- The curvature of the bundle has almost no part of type `(0, 2)`. -/
theorem IsFlatSection.norm_wirtingerBar_barPart_sub_le (h : IsFlatSection K r η d m D w A)
    (hD : IsOpen D) (hb : b ∈ D) (hz : z ∈ ball 0 d) :
    ‖wirtingerBar (fun z => barPart A (1, 0) (b, z)) z -
      wirtingerBar (fun b => barPart A (0, 1) (b, z)) b‖ ≤ η := by
  have hp : D ×ˢ ball 0 d ∈ 𝓝 (b, z) := (hD.prod isOpen_ball).mem_nhds ⟨hb, hz⟩
  have hA : DifferentiableAt ℝ A (b, z) :=
    (h.contDiffOn_form.contDiffAt hp).differentiableAt (by simp)
  have h1 (x : ℂ × ℂ) : DifferentiableAt ℝ (barPart A x) (b, z) :=
    ((contDiffOn_barPart h.contDiffOn_form x).contDiffAt hp).differentiableAt (by simp)
  have e1 := h.abs_curvature_sub_le (b, z) ⟨hb, hz⟩ (0, 1) (1, 0)
  have e2 := h.abs_curvature_sub_le (b, z) ⟨hb, hz⟩ (0, 1) (I, 0)
  have e3 : wirtingerBar (fun z => barPart A (1, 0) (b, z)) z -
      wirtingerBar (fun b => barPart A (0, 1) (b, z)) b =
      ((connectionCurvature A (b, z) (I • (0, 1)) (I • (1, 0)) -
        connectionCurvature A (b, z) (0, 1) (1, 0) : ℝ) +
          I * (connectionCurvature A (b, z) (I • (0, 1)) (I • (I, 0)) -
            connectionCurvature A (b, z) (0, 1) (I, 0) : ℝ)) / 2 := by
    have e4 : I • ((I, 0) : ℂ × ℂ) = -(1, 0) := by simp
    have e5 : I • ((1, 0) : ℂ × ℂ) = (I, 0) := by simp
    have e6 : I • ((0, 1) : ℂ × ℂ) = (0, I) := by simp
    rw [(wirtinger_prodMk (h1 (1, 0))).1.2, (wirtinger_prodMk (h1 (0, 1))).2]
    simp only [fderiv_barPart hA, connectionCurvature, e4, e5, e6, map_neg, neg_apply, ofReal_sub,
      ofReal_neg]
    linear_combination (((fderiv ℝ A (b, z) (I, 0) (0, I) : ℝ) : ℂ) -
      (fderiv ℝ A (b, z) (0, I) (I, 0) : ℝ)) / 2 * I_sq
  rw [e3, norm_div, RCLike.norm_two, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [Prod.norm_mk, norm_zero, norm_one, norm_I, zero_le_one, sup_of_le_left,
    sup_of_le_right, mul_one] at e1 e2
  linarith

/-- On each disc the section is nearly holomorphic. -/
theorem IsFlatSection.isDiscSection (h : IsFlatSection K r η d m D w A) (hD : IsOpen D)
    (hb : b ∈ D) :
    IsDiscSection K r η d m (fun z => barPart A (0, 1) (b, z)) fun z => w (b, z) := by
  have hi : ContDiff ℝ ∞ fun z : ℂ => (b, z) := contDiff_prodMk_right b
  have hp (z : ℂ) (hz : z ∈ ball 0 d) : D ×ˢ ball 0 d ∈ 𝓝 (b, z) :=
    (hD.prod isOpen_ball).mem_nhds ⟨hb, hz⟩
  have e1 : I • ((0, 1) : ℂ × ℂ) = (0, I) := by simp
  have hc (z : ℂ) (hz : z ∈ ball 0 d) : 2 * (wirtinger (fun z => barPart A (0, 1) (b, z)) z).im =
      -connectionCurvature A (b, z) (0, 1) (0, I) := by
    have e2 : I • ((0, I) : ℂ × ℂ) = -(0, 1) := by simp
    have hA := (h.contDiffOn_form.contDiffAt (hp z hz)).differentiableAt (by simp)
    rw [(wirtinger_prodMk (((contDiffOn_barPart h.contDiffOn_form _).contDiffAt
      (hp z hz)).differentiableAt (by simp))).1.1, fderiv_barPart hA, fderiv_barPart hA, e1,
      connectionCurvature]
    simp
    ring
  constructor
  · exact (contDiffOn_barPart h.contDiffOn_form _).comp hi.contDiffOn fun z hz => ⟨hb, hz⟩
  · exact h.contDiffOn.comp hi.contDiffOn fun z hz => ⟨hb, hz⟩
  · exact fun z hz => h.norm_le _ ⟨hb, hz⟩
  · intro z hz
    have h1 := h.norm_sub_le (b, z) ⟨hb, hz⟩ (0, 1)
    have h2 : dbar (fun z => barPart A (0, 1) (b, z)) (fun z => w (b, z)) z =
        I * (covariantDeriv A w (b, z) (I • (0, 1)) - I * covariantDeriv A w (b, z) (0, 1)) := by
      rw [dbar, (wirtinger_prodMk ((h.contDiffOn.contDiffAt (hp z hz)).differentiableAt
        (by simp))).1.2, barPart, covariantDeriv, covariantDeriv, e1]
      linear_combination (fderiv ℝ w (b, z) (0, 1) + I * A (b, z) (0, 1) * w (b, z)) * I_sq
    rw [h2, norm_mul, norm_I, one_mul]
    simpa using h1
  · intro z hz
    rw [hc z hz, abs_neg]
    simpa using h.abs_curvature_le (b, z) ⟨hb, hz⟩ (0, 1) (0, I)
  · intro z hz
    rw [hc z hz, neg_le_neg_iff, ← e1]
    simpa using h.curvature_le (b, z) ⟨hb, hz⟩ (0, 1)
  · exact fun z hz hd => h.le_norm_sq (b, z) ⟨hb, hz⟩ hd
  · exact h.hasWinding b hb

/-- The sum of the `k`-th powers of the zeros on the disc at `b`. -/
def fibreSum (d : ℝ) (w : ℂ × ℂ → ℂ) (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (k : ℕ) (b : ℂ) : ℂ :=
  zeroSum d (fun z => barPart A (0, 1) (b, z)) (fun z => w (b, z)) k

/-- **The power sums of the zeros** are nearly holomorphic. -/
theorem exists_norm_wirtingerBar_fibreSum_le (hd : 0 < d) (k : ℕ) :
    ∃ C, ∀ {K r η : ℝ} {m : ℕ} {D : Set ℂ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, IsOpen D →
      IsFlatSection K r η d m D w A → ContDiffOn ℝ ∞ (fibreSum d w A k) D ∧
        ∀ b ∈ D, ‖wirtingerBar (fibreSum d w A k) b‖ ≤ C * η := by
  set Y := cutPower d k
  have hY : ContDiff ℝ ∞ Y := contDiff_cutPower d k
  have hc : HasCompactSupport Y := hasCompactSupport_cutPower hd
  have hY' := contDiff_wirtinger hY
  have hc' := hasCompactSupport_wirtinger hc
  refine ⟨(∫ z, ‖wirtinger (wirtingerBar Y) z‖) + ∫ z, ‖wirtinger Y z‖,
    fun {K r η m D w A} hD h => ?_⟩
  set V : Set ℂ := annulus (d / 2) d
  have hV : IsOpen V := isOpen_annulus _ _
  have hVd : V ⊆ ball 0 d := fun z hz => mem_ball_zero_iff.2 hz.2
  have hsV : tsupport (wirtingerBar Y) ⊆ V := fun z hz =>
    ⟨(tsupport_wirtingerBar_cutPower_subset hd hz).1,
      (tsupport_wirtingerBar_cutPower_subset hd hz).2.trans_lt (by linarith)⟩
  have hsd : tsupport Y ⊆ ball 0 d :=
    (tsupport_cutPower_subset hd).trans (closedBall_subset_ball (by linarith))
  have hw0 (b z : ℂ) (hb : b ∈ D) (hz : z ∈ V) : 1 / 2 < ‖w (b, z)‖ :=
    (h.isDiscSection hD hb).half_lt_norm hz.2 hz.1.le
  have hwd (p : ℂ × ℂ) (hp : p ∈ D ×ˢ ball 0 d) : ContDiffAt ℝ ∞ w p :=
    h.contDiffOn.contDiffAt ((hD.prod isOpen_ball).mem_nhds hp)
  have hG (v : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ w p v * (w p)⁻¹) (D ×ˢ V) :=
    (((h.contDiffOn.mono (prod_mono_right hVd)).fderiv_of_isOpen (hD.prod hV) (by simp)).clm_apply
      contDiffOn_const).mul ((h.contDiffOn.mono (prod_mono_right hVd)).inv fun p hp =>
        norm_pos_iff.1 (one_half_pos.trans (hw0 p.1 p.2 hp.1 hp.2)))
  have hg : ContDiffOn ℝ ∞ (fun p => wirtinger (fun z => w (p.1, z)) p.2 / w p) (D ×ˢ V) :=
    (((hG (0, 1)).sub (contDiffOn_const.mul (hG (0, I)))).div_const 2).congr fun p hp => by
      rw [(wirtinger_prodMk ((hwd p ⟨hp.1, hVd hp.2⟩).differentiableAt (by simp))).1.1]
      ring
  have hq (x : ℂ × ℂ) := contDiffOn_barPart h.contDiffOn_form x
  obtain ⟨s1, t1⟩ := contDiffOn_integral_mul hD hV hY'.2 hc'.2 hsV hg
  obtain ⟨s2, t2⟩ := contDiffOn_integral_mul hD isOpen_ball hY'.1 hc'.1
    ((tsupport_wirtinger_subset Y).1.trans hsd) (hq (0, 1))
  refine ⟨contDiffOn_const.mul (s1.sub (contDiffOn_const.mul s2)), fun b hb => ?_⟩
  set q : ℂ → ℂ := fun z => barPart A (1, 0) (b, z)
  set u : ℂ → ℂ := fun z => wirtingerBar (fun b => w (b, z)) b / w (b, z) - I / 2 * q z
  have hqs : ContDiffOn ℝ ∞ q (ball 0 d) :=
    (hq (1, 0)).comp (contDiff_prodMk_right b).contDiffOn fun z hz => ⟨hb, hz⟩
  have hwb (z : ℂ) (hz : z ∈ V) := (wirtinger_prodMk ((hwd (b, z) ⟨hb, hVd hz⟩).differentiableAt
    (by simp))).2
  have hus : ContDiffOn ℝ ∞ u V := by
    refine ((((hG (1, 0)).add ((contDiffOn_const (c := I)).mul (hG (I, 0)))).div_const 2).comp
      (contDiff_prodMk_right b).contDiffOn fun z hz => ⟨hb, hz⟩).sub
        ((contDiffOn_const (c := I / 2)).mul (hqs.mono hVd)) |>.congr fun z hz => ?_
    simp only [u, hwb z hz, Function.comp_apply]
    ring
  have hu (z : ℂ) (hz : z ∈ V) : ‖u z‖ ≤ η := by
    have e1 := h.norm_sub_le (b, z) ⟨hb, hVd hz⟩ (1, 0)
    have e2 := hw0 b z hb hz
    have e3 : I • ((1, 0) : ℂ × ℂ) = (I, 0) := by simp
    have e4 : u z * (2 * w (b, z)) = I * (covariantDeriv A w (b, z) (I • (1, 0)) -
        I * covariantDeriv A w (b, z) (1, 0)) := by
      have := norm_pos_iff.1 (one_half_pos.trans e2)
      simp only [u, hwb z hz, q, barPart, covariantDeriv, e3]
      field_simp
      linear_combination (fderiv ℝ w (b, z) (1, 0) + I * A (b, z) (1, 0) * w (b, z)) * I_sq
    have e5 := congrArg norm e4
    rw [norm_mul, norm_mul, norm_mul, norm_I, RCLike.norm_two, one_mul] at e5
    simp only [Prod.norm_mk, norm_zero, norm_one, zero_le_one, sup_of_le_left, mul_one] at e1
    nlinarith [norm_nonneg (u z)]
  have hq' := contDiffOn_wirtinger isOpen_ball hqs
  have i3 := integrable_mul_of_tsupport_subset isOpen_ball hq'.2.continuousOn
    hY'.1.continuous hc'.1 ((tsupport_wirtinger_subset Y).1.trans hsd)
  have i4 : Integrable fun z =>
      wirtingerBar (fun b => barPart A (0, 1) (b, z)) b * wirtinger Y z := by
    refine integrable_mul_of_tsupport_subset isOpen_ball ?_ hY'.1.continuous hc'.1
      ((tsupport_wirtinger_subset Y).1.trans hsd)
    have e1 (v : ℂ × ℂ) : ContinuousOn (fun z => fderiv ℝ (barPart A (0, 1)) (b, z) v) (ball 0 d) :=
      (((hq (0, 1)).continuousOn_fderiv_of_isOpen (hD.prod isOpen_ball) (by simp)).clm_apply
        continuousOn_const).comp (Continuous.prodMk_right b).continuousOn fun z hz => ⟨hb, hz⟩
    exact (((e1 (1, 0)).add (continuousOn_const.mul (e1 (I, 0)))).div_const 2).congr fun z hz =>
      (wirtinger_prodMk (((hq (0, 1)).contDiffAt ((hD.prod isOpen_ball).mem_nhds
        ⟨hb, hz⟩)).differentiableAt (by simp))).2
  have h1 : ∫ z, wirtingerBar Y z *
      wirtingerBar (fun b => wirtinger (fun z => w (b, z)) z / w (b, z)) b =
        -(∫ z, u z * wirtinger (wirtingerBar Y) z) +
          I / 2 * ∫ z, wirtingerBar q z * wirtinger Y z := by
    have i1 := integrable_mul_of_tsupport_subset hV (contDiffOn_wirtinger hV hus).1.continuousOn
      hY'.2.continuous hc'.2 hsV
    have i2 := integrable_mul_of_tsupport_subset isOpen_ball hq'.1.continuousOn
      hY'.2.continuous hc'.2 (hsV.trans hVd)
    have e1 := integral_wirtinger_mul_sub_eq_zero isOpen_ball (hqs.of_le (by simp))
      (hY.of_le (by simp)) hc hsd
    have e2 (z : ℂ) : wirtingerBar Y z *
        wirtingerBar (fun b => wirtinger (fun z => w (b, z)) z / w (b, z)) b =
          wirtinger u z * wirtingerBar Y z + I / 2 * (wirtinger q z * wirtingerBar Y z) := by
      by_cases hz : z ∈ V
      · have e3 := (hus.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp)
        have e4 := (hqs.contDiffAt (isOpen_ball.mem_nhds (hVd hz))).differentiableAt (by simp)
        have e5 : (fun z => wirtingerBar (fun b => w (b, z)) b / w (b, z)) =
            fun z => u z + I / 2 * q z := by
          ext z
          simp [u]
        rw [wirtingerBar_wirtinger_div (contDiffAt_infty.1 (hwd (b, z) ⟨hb, hVd hz⟩) 2)
          (norm_pos_iff.1 (one_half_pos.trans (hw0 b z hb hz))), e5,
          (wirtinger_add e3 (e4.const_mul _)).1, (wirtinger_const_mul _ e4).1]
        ring
      · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hsV h)]
        ring
    rw [integral_sub i2 i3] at e1
    simp only [e2]
    rw [integral_add i1 (i2.const_mul _), integral_const_mul,
      (integral_mul_wirtinger hV hus hY'.2 hc'.2 hsV).1]
    linear_combination I / 2 * e1
  have h2 : wirtingerBar (fibreSum d w A k) b = (Real.pi : ℂ)⁻¹ *
      ((∫ z, u z * wirtinger (wirtingerBar Y) z) + I / 2 * ∫ z, wirtinger Y z *
        (wirtingerBar (fun b => barPart A (0, 1) (b, z)) b - wirtingerBar q z)) := by
    have e1 := (s1.contDiffAt (hD.mem_nhds hb)).differentiableAt (by simp)
    have e2 := (s2.contDiffAt (hD.mem_nhds hb)).differentiableAt (by simp)
    have e3 : fibreSum d w A k = fun b => -(Real.pi : ℂ)⁻¹ *
        ((∫ z, wirtingerBar Y z * (wirtinger (fun z => w (b, z)) z / w (b, z))) +
          -(I / 2) * ∫ z, wirtinger Y z * barPart A (0, 1) (b, z)) := by
      ext b
      rw [fibreSum, zeroSum, neg_mul (I / 2), ← sub_eq_add_neg]
    rw [e3, (wirtinger_const_mul _ (e1.fun_add (e2.const_mul _))).2,
      (wirtinger_add e1 (e2.const_mul _)).2, (wirtinger_const_mul _ e2).2, t1 b hb, t2 b hb, h1]
    simp only [mul_comm (wirtinger Y _), sub_mul]
    rw [integral_sub i4 i3]
    ring
  have i5 : Integrable (wirtinger (wirtingerBar Y)) :=
    (contDiff_wirtinger hY'.2).1.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wirtinger hc'.2).1
  have h3 : ‖∫ z, u z * wirtinger (wirtingerBar Y) z‖ ≤
      ∫ z, η * ‖wirtinger (wirtingerBar Y) z‖ := by
    refine norm_integral_le_of_norm_le (i5.norm.const_mul _) (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    by_cases hz : z ∈ V
    · exact mul_le_mul_of_nonneg_right (hu z hz) (norm_nonneg _)
    · rw [(wirtinger_of_notMem_tsupport fun h => hz (hsV h)).1]
      simp
  have h4 : ‖∫ z, wirtinger Y z *
      (wirtingerBar (fun b => barPart A (0, 1) (b, z)) b - wirtingerBar q z)‖ ≤
        ∫ z, η * ‖wirtinger Y z‖ := by
    refine norm_integral_le_of_norm_le
      ((hY'.1.continuous.integrable_of_hasCompactSupport hc'.1).norm.const_mul _)
        (ae_of_all _ fun z => ?_)
    rw [norm_mul, mul_comm]
    by_cases hz : z ∈ ball 0 d
    · rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (h.norm_wirtingerBar_barPart_sub_le hD hb hz) (norm_nonneg _)
    · rw [(wirtinger_of_notMem_tsupport fun h => hz (hsd h)).1]
      simp
  rw [integral_const_mul] at h3 h4
  have h5 : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  rw [h2, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) h5).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_div, norm_I, RCLike.norm_two]
  linarith [norm_nonneg (∫ z, wirtinger Y z *
      (wirtingerBar (fun b => barPart A (0, 1) (b, z)) b - wirtingerBar q z))]

end SeibergWitten.VortexPosition
