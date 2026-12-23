import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.BoundaryCoupling

/-!
# A coupling seen from a cusp

An isometry `G` puts a cusp at `∞`, and the plane coordinate of `G θ` moves a coupling to the
product of the plane and the target sphere, weighted so that the plane carries Lebesgue measure.
The pairs of a parabolic element fixing `∞` and its image keep this measure, and the measure of a
point of the source is the plane kernel of its image by `G`.

## Main definitions

* `Canon.UpperHalfSpace3.cuspMeasure`
* `Canon.UpperHalfSpace3.planeKernel`

## Main results

* `Canon.UpperHalfSpace3.IsBoundaryCoupling.map_translate_cuspMeasure`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.map_fst_cuspMeasure`
* `Canon.UpperHalfSpace3.IsBoundaryCoupling.lintegral_targetMeasure_eq`
-/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Canon.UpperHalfSpace3

/-- The coordinate in the boundary plane of the image of an ideal point; zero over `∞`. -/
def cuspBase (G : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (θ : IdealSphere) : ℂ :=
  ⟨formAction G θ.1 2 / formAction G θ.1 1, formAction G θ.1 3 / formAction G θ.1 1⟩

/-- The weight that turns the round measure into the Lebesgue measure of the plane at the cusp. -/
def cuspWeight (G : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (θ : IdealSphere) : ℝ :=
  ((formAction G θ.1 1 / 2) ^ 2)⁻¹

/-- The kernel of a point on the plane, the Poisson kernel in the plane coordinate. -/
def planeKernel (q : UpperHalfSpace3) (z : ℂ) : ℝ :=
  (q.height / (Complex.normSq (z - q.base) + q.height ^ 2)) ^ 2

/-- A measure on pairs of ideal points, carried to the plane at the cusp. -/
def cuspMeasure (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (P : Measure (IdealSphere × IdealSphere)) :
    Measure (ℂ × IdealSphere) :=
  (P.withDensity fun z => ENNReal.ofReal (cuspWeight G z.1)).map fun z => (cuspBase G z.1, z.2)

/-- The weight is measurable. -/
@[fun_prop]
theorem measurable_cuspWeight (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : Measurable
    (cuspWeight G) := by
  have h : ∀ i, Measurable fun θ : IdealSphere => formAction G θ.1 i := fun i =>
    (by fun_prop : Continuous fun θ : IdealSphere => formAction G θ.1 i).measurable
  exact (((h 1).div_const 2).pow_const 2).inv

/-- The coordinate is measurable. -/
@[fun_prop]
theorem measurable_cuspBase (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : Measurable (cuspBase G) := by
  have h : ∀ i, Measurable fun θ : IdealSphere => formAction G θ.1 i := fun i =>
    (by fun_prop : Continuous fun θ : IdealSphere => formAction G θ.1 i).measurable
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (((h 2).div (h 1)).prodMk ((h 3).div (h 1)))

/-- The plane kernel is continuous. -/
@[fun_prop]
theorem continuous_planeKernel (q : UpperHalfSpace3) : Continuous (planeKernel q) :=
  (continuous_const.div (by fun_prop) fun z => ne_of_gt <|
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos q.height_pos 2)).pow 2

/-- The product with the form of a point in the coordinates of a frame. -/
theorem formInner_lorentzPoint_eq (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (y : UpperHalfSpace3)
    {θ : IdealSphere} (h : formAction G θ.1 1 ≠ 0) :
    formInner (lorentzPoint y) θ.1 = formAction G θ.1 1 *
      (Complex.normSq (cuspBase G θ - (G y).base) + (G y).height ^ 2) / (2 * (G y).height) := by
  have hn : formInner (formAction G θ.1) (formAction G θ.1) = 0 := by
    rw [formInner_formAction]; exact θ.2.1
  have ht := (G y).height_pos
  rw [← formInner_formAction G, formAction_lorentzPoint, lorentzPoint_eq]
  simp only [formInner] at hn ⊢
  simp only [cuspBase, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val]
  field_simp
  linear_combination hn

/-- An isometry that translates the plane in a frame has translations as its integer powers. -/
theorem zpow_apply_of_translate {G e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} {w : ℂ}
    (he : ∀ x, (G (e x)).base = (G x).base + w ∧ (G (e x)).height = (G x).height) (k : ℤ)
    (x : UpperHalfSpace3) :
    (G ((e ^ k) x)).base = (G x).base + k * w ∧ (G ((e ^ k) x)).height = (G x).height := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, IsometryEquiv.mul_apply, (ih (e x)).1, (ih (e x)).2, (he x).1, (he x).2]
    exact ⟨by push_cast; ring, rfl⟩
  | pred n ih =>
    obtain ⟨hb, hh⟩ := he (e⁻¹ x)
    rw [IsometryEquiv.apply_inv_self] at hb hh
    rw [zpow_sub_one, IsometryEquiv.mul_apply, (ih (e⁻¹ x)).1, (ih (e⁻¹ x)).2, ← hh, hb]
    exact ⟨by push_cast; ring, rfl⟩

/-- The Poisson kernel in the coordinates of the cusp. -/
theorem poisson_eq_cuspWeight_mul (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (x : UpperHalfSpace3)
    (θ : IdealSphere)
    (h : formAction G θ.1 1 ≠ 0) :
    poisson x θ = cuspWeight G θ * planeKernel (G x) (cuspBase G θ) := by
  have ht := (G x).height_pos
  rw [poisson, formInner_lorentzPoint_eq G x h, cuspWeight, planeKernel]
  have : 0 < Complex.normSq (cuspBase G θ - (G x).base) + (G x).height ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos ht 2)
  field_simp

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {φ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {P : Measure (IdealSphere × IdealSphere)}

/-- Integrals over the cusp measure. -/
theorem lintegral_cuspMeasure (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) {H : ℂ × IdealSphere → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ a, H a ∂cuspMeasure G P =
      ∫⁻ z, ENNReal.ofReal (cuspWeight G z.1) * H (cuspBase G z.1, z.2) ∂P := by
  rw [cuspMeasure, lintegral_map hH (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  rfl

/-- An isometry that translates the plane keeps the bottom coordinate of forms and shifts the
others by multiples of it. -/
theorem formAction_apply_of_translate {T : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {w : ℂ}
    (hT : ∀ p : UpperHalfSpace3, (T p).base = p.base + w ∧ (T p).height = p.height)
    (x : Fin 4 → ℝ) :
    formAction T x 1 = x 1 ∧ formAction T x 2 = x 2 + w.re * x 1 ∧
      formAction T x 3 = x 3 + w.im * x 1 := by
  let A : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i =>
    LinearMap.proj i ∘ₗ (formAction T : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
  let e : Fin 4 → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i => LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i
  have key : ∀ i p, A i (lorentzPoint p) = lorentzPoint (T p) i := fun i p => by
    simp [A]
  have h1 : A 1 = e 1 := formMap_ext fun p => by
    rw [key]; simp [e, lorentzPoint_eq, hT p]
  have h2 : A 2 = e 2 + w.re • e 1 := formMap_ext fun p => by
    rw [key]; simp [e, lorentzPoint_eq, hT p]; ring
  have h3 : A 3 = e 3 + w.im • e 1 := formMap_ext fun p => by
    rw [key]; simp [e, lorentzPoint_eq, hT p]; ring
  exact ⟨LinearMap.congr_fun h1 x, LinearMap.congr_fun h2 x, LinearMap.congr_fun h3 x⟩

/-- A parabolic pair acts on the plane coordinate by its translation and keeps the weight, up to
the Poisson kernel of the coupling. -/
theorem cuspBase_smul_of_translate {G e : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {w : ℂ}
    (he : ∀ x : UpperHalfSpace3, (G (e x)).base = (G x).base + w ∧ (G (e x)).height = (G x).height)
    (θ : IdealSphere) :
    cuspWeight G (e • θ) = cuspWeight G θ * poisson (e default) (e • θ) ∧
      (formAction G θ.1 1 ≠ 0 → cuspBase G (e • θ) = cuspBase G θ + w) := by
  obtain ⟨h1, h2, h3⟩ := formAction_apply_of_translate (T := G * e * G⁻¹) (w := w)
    (fun p => by simpa [IsometryEquiv.apply_inv_self] using he (G⁻¹ p)) (formAction G θ.1)
  have hc : formAction (G * e * G⁻¹) (formAction G θ.1) = formAction G (formAction e θ.1) := by
    rw [map_mul, map_mul]
    exact congrArg (fun v => formAction G (formAction e v)) (formAction_inv_apply G θ.1)
  rw [hc] at h1 h2 h3
  have hr : formAction G (e • θ).1 =
      (2 / formTrace (formAction e θ.1)) • formAction G (formAction e θ.1) := by
    rw [IdealSphere.coe_smul, map_smul]
  have hl : 0 < 2 / formTrace (formAction e θ.1) :=
    div_pos two_pos (IdealSphere.formTrace_formAction_pos e θ)
  refine ⟨?_, fun hne => ?_⟩
  · have hp : poisson (e default) (e • θ) = (formTrace (formAction e θ.1) / 2) ^ 2 := by
      rw [poisson_smul_smul, poisson_default, poisson, half_formTrace_formAction]
      simp
    rw [hp, cuspWeight, cuspWeight, hr, Pi.smul_apply, h1, smul_eq_mul]
    field_simp
  · have htr := (IdealSphere.formTrace_formAction_pos e θ).ne'
    refine Complex.ext ?_ ?_ <;>
      simp only [cuspBase, hr, Pi.smul_apply, h1, h2, h3, smul_eq_mul, Complex.add_re,
        Complex.add_im] <;>
      field_simp

/-- The pairs of a parabolic element at the cusp and of its image keep the cusp measure. -/
theorem IsBoundaryCoupling.map_translate_cuspMeasure (hP : IsBoundaryCoupling φ P)
    {G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    {γ : Γ} {w : ℂ}
    (hγ : ∀ x, (G (γ.1 x)).base = (G x).base + w ∧ (G (γ.1 x)).height = (G x).height) :
    (cuspMeasure G P).map (fun a => (a.1 + w, φ γ • a.2)) = cuspMeasure G P := by
  have hs : ∀ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, Measurable
      (fun θ : IdealSphere => e • θ) := fun e =>
    (continuous_const_smul e).measurable
  have hM : Measurable fun a : ℂ × IdealSphere => (a.1 + w, φ γ • a.2) :=
    (measurable_fst.add_const w).prodMk ((hs _).comp measurable_snd)
  have hg : Measurable fun z : IdealSphere × IdealSphere => (γ.1 • z.1, φ γ • z.2) :=
    ((hs _).comp measurable_fst).prodMk ((hs _).comp measurable_snd)
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  rw [lintegral_map hH hM, lintegral_cuspMeasure G (H := fun a => H (a.1 + w, φ γ • a.2))
    (hH.comp hM), lintegral_cuspMeasure G hH]
  have hd : Measurable fun z : IdealSphere × IdealSphere =>
      ENNReal.ofReal (poisson (γ.1 default) z.1) :=
    ((by fun_prop : Continuous (poisson (γ.1 default))).measurable.comp
      measurable_fst).ennreal_ofReal
  have hK : Measurable fun z : IdealSphere × IdealSphere =>
      ENNReal.ofReal (cuspWeight G z.1 / poisson (γ.1 default) z.1) *
        H (cuspBase G z.1, z.2) :=
    ((((measurable_cuspWeight G).comp measurable_fst).div
      ((by fun_prop : Continuous (poisson (γ.1 default))).measurable.comp
        measurable_fst)).ennreal_ofReal).mul (hH.comp (by fun_prop))
  have key := congrArg (fun μ => ∫⁻ z, ENNReal.ofReal (cuspWeight G z.1 /
    poisson (γ.1 default) z.1) * H (cuspBase G z.1, z.2) ∂μ) (hP.map_smul γ)
  simp only [lintegral_map hK hg, lintegral_withDensity_eq_lintegral_mul _ hd hK,
    Pi.mul_apply] at key
  refine Eq.trans (lintegral_congr fun z => ?_) (key.trans (lintegral_congr fun z => ?_))
  · obtain ⟨hw, hb⟩ := cuspBase_smul_of_translate hγ z.1
    rw [hw, mul_div_cancel_right₀ _ (poisson_pos _ _).ne']
    rcases eq_or_ne (formAction G z.1.1 1) 0 with h0 | h0
    · simp [cuspWeight, h0]
    · rw [hb h0]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (poisson_pos _ _).le,
      mul_div_cancel₀ _ (poisson_pos _ _).ne']

/-- Integer powers of a parabolic pair keep the cusp measure. -/
theorem IsBoundaryCoupling.map_zpow_cuspMeasure (hP : IsBoundaryCoupling φ P)
    {G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    {γ : Γ} {w : ℂ}
    (hγ : ∀ x, (G (γ.1 x)).base = (G x).base + w ∧ (G (γ.1 x)).height = (G x).height)
    (k : ℤ) :
    (cuspMeasure G P).map (fun a => (a.1 + k * w, φ γ ^ k • a.2)) = cuspMeasure G P := by
  have hs : ∀ (v : ℂ) (e : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)),
      Measurable fun a : ℂ × IdealSphere => (a.1 + v, e • a.2) := fun v e =>
    (measurable_fst.add_const v).prodMk ((continuous_const_smul e).measurable.comp measurable_snd)
  have h1 := hP.map_translate_cuspMeasure hγ
  have h2 : (cuspMeasure G P).map (fun a => (a.1 + -w, (φ γ)⁻¹ • a.2)) = cuspMeasure G P := by
    conv_lhs => rw [← h1, Measure.map_map (hs _ _) (hs _ _)]
    simp [Function.comp_def]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [← h1, ← ih, Measure.map_map (hs _ _) (hs _ _)]
    congr 1
    funext a
    simp only [Function.comp_apply, smul_smul]
    refine Prod.ext ?_ ?_
    · push_cast; ring
    · dsimp only
      rw [add_comm (n : ℤ) 1, zpow_one_add]
  | pred n ih =>
    conv_rhs => rw [← h2, ← ih, Measure.map_map (hs _ _) (hs _ _)]
    congr 1
    funext a
    simp only [Function.comp_apply, smul_smul]
    refine Prod.ext ?_ ?_
    · push_cast; ring
    · dsimp only
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one]

/-- The round measure of a single ideal point is zero. -/
theorem visualMeasure_singleton (θ : IdealSphere) : visualMeasure {θ} = 0 := by
  have hc : Continuous IdealSphere.ofBase := IdealSphere.continuous_ofBase
  rw [visualMeasure, Measure.map_apply hc.measurable (measurableSet_singleton θ),
    withDensity_apply _ (hc.measurable (measurableSet_singleton θ))]
  refine setLIntegral_measure_zero _ _ (Set.Subsingleton.measure_zero (fun a ha b hb => ?_) _)
  simp only [mem_preimage, mem_singleton_iff] at ha hb
  have key : ∀ z : ℂ, (IdealSphere.ofBase z).1 2 / (IdealSphere.ofBase z).1 1 = z.re ∧
      (IdealSphere.ofBase z).1 3 / (IdealSphere.ofBase z).1 1 = z.im := fun z => by
    have := Complex.normSq_nonneg z
    constructor <;> simp [IdealSphere.ofBase] <;> field_simp
  exact Complex.ext (by rw [← (key a).1, ← (key b).1, ha, hb])
    (by rw [← (key a).2, ← (key b).2, ha, hb])

/-- The plane coordinate fails on a null set of ideal points. -/
theorem ae_formAction_ne_zero (G : (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) :
    ∀ᵐ θ ∂visualMeasure, formAction G θ.1 1 ≠ 0 := by
  have key : ∀ θ : IdealSphere, formAction G θ.1 1 = 0 →
      formAction G θ.1 = formTrace (formAction G θ.1) • ![1, 0, 0, 0] := fun θ h => by
    have hn : formInner (formAction G θ.1) (formAction G θ.1) = 0 := by
      rw [formInner_formAction]; exact θ.2.1
    simp only [formInner, h] at hn
    have h2 : formAction G θ.1 2 = 0 := by nlinarith [sq_nonneg (formAction G θ.1 3)]
    have h3 : formAction G θ.1 3 = 0 := by nlinarith [sq_nonneg (formAction G θ.1 2)]
    funext i
    fin_cases i <;> simp [formTrace, h, h2, h3]
  refine ae_iff.2 ?_
  simp only [not_not]
  rcases Set.eq_empty_or_nonempty {θ : IdealSphere | formAction G θ.1 1 = 0} with he | ⟨η, hη⟩
  · rw [he, measure_empty]
  refine measure_mono_null (fun θ hθ => ?_) (visualMeasure_singleton η)
  have hη' := (IdealSphere.formTrace_formAction_pos G η).ne'
  set c := formTrace (formAction G θ.1) / formTrace (formAction G η.1) with hc
  have h : formAction G θ.1 = formAction G (c • η.1) := by
    rw [map_smul, key θ hθ, key η hη, smul_smul, hc, div_mul_cancel₀ _ hη']
  have h' := congrArg (formAction G⁻¹) h
  rw [formAction_inv_apply, formAction_inv_apply] at h'
  have h1 := congrArg formTrace h'
  rw [map_smul, θ.2.2, η.2.2, smul_eq_mul] at h1
  have : c = 1 := by linarith
  exact Subtype.ext (by rw [h', this, one_smul])

/-- The round measure in the plane coordinate at `∞`, weighted. -/
theorem lintegral_cuspWeight_one {H : ℂ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ θ, ENNReal.ofReal (cuspWeight 1 θ) * H (cuspBase 1 θ) ∂visualMeasure =
      ∫⁻ z, (ENNReal.ofReal Real.pi)⁻¹ * H z := by
  rw [lintegral_visualMeasure (f := fun θ => ENNReal.ofReal (cuspWeight 1 θ) * H (cuspBase 1 θ))
    ((measurable_cuspWeight 1).ennreal_ofReal.mul (hH.comp (measurable_cuspBase 1)))]
  refine lintegral_congr fun z => ?_
  have hz : 0 < Complex.normSq z + 1 := by linarith [Complex.normSq_nonneg z]
  have hb : cuspBase 1 (IdealSphere.ofBase z) = z := by
    refine Complex.ext ?_ ?_ <;>
      simp [cuspBase, IdealSphere.ofBase, mul_div_cancel_left₀, hz.ne']
  have hc : cuspWeight 1 (IdealSphere.ofBase z) = (Complex.normSq z + 1) ^ 2 := by
    simp [cuspWeight, IdealSphere.ofBase]
    field_simp
  rw [hb, hc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_inv_of_pos Real.pi_pos]
  congr 2
  field_simp

/-- The plane carries Lebesgue measure over `π`. -/
theorem IsBoundaryCoupling.map_fst_cuspMeasure (hP : IsBoundaryCoupling φ P)
    (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    (cuspMeasure G P).map Prod.fst = (ENNReal.ofReal Real.pi)⁻¹ • (volume : Measure ℂ) := by
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  rw [lintegral_smul_measure, lintegral_map hH measurable_fst,
    lintegral_cuspMeasure G (H := fun a => H a.1) (hH.comp measurable_fst)]
  have hw : Measurable fun θ => ENNReal.ofReal (cuspWeight G θ) * H (cuspBase G θ) :=
    (measurable_cuspWeight G).ennreal_ofReal.mul (hH.comp (measurable_cuspBase G))
  rw [← lintegral_map (g := Prod.fst) hw measurable_fst, hP.map_fst]
  set W : IdealSphere → ℝ≥0∞ := fun θ => ENNReal.ofReal (cuspWeight 1 θ) * H (cuspBase 1 θ)
  have hW : Measurable W :=
    (measurable_cuspWeight 1).ennreal_ofReal.mul (hH.comp (measurable_cuspBase 1))
  have hG : ∀ θ, ENNReal.ofReal (poisson (G⁻¹ default) θ) * W (G • θ) =
      ENNReal.ofReal (cuspWeight G θ) * H (cuspBase G θ) := fun θ => by
    have hl : 0 < 2 / formTrace (formAction G θ.1) :=
      div_pos two_pos (IdealSphere.formTrace_formAction_pos G θ)
    have hp : poisson (G⁻¹ default) θ = (2 / formTrace (formAction G θ.1)) ^ 2 := by
      rw [poisson, ← half_formTrace_formAction, ← inv_pow, inv_div]
    have hb : cuspBase 1 (G • θ) = cuspBase G θ := by
      refine Complex.ext ?_ ?_ <;>
        simp [cuspBase, IdealSphere.coe_smul, mul_div_mul_left, hl.ne']
    have hc : cuspWeight 1 (G • θ) * poisson (G⁻¹ default) θ = cuspWeight G θ := by
      have htr := (IdealSphere.formTrace_formAction_pos G θ).ne'
      simp only [cuspWeight, hp, map_one, one_apply_eq_self, IdealSphere.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [W]
    rw [hb, ← mul_assoc, ← ENNReal.ofReal_mul (poisson_pos _ _).le, mul_comm (poisson _ _), hc]
  rw [smul_eq_mul, ← lintegral_const_mul _ hH, ← lintegral_cuspWeight_one hH]
  calc ∫⁻ θ, ENNReal.ofReal (cuspWeight G θ) * H (cuspBase G θ) ∂visualMeasure
      = ∫⁻ θ, ENNReal.ofReal (poisson (G⁻¹ default) θ) * W (G • θ) ∂visualMeasure :=
        lintegral_congr fun θ => (hG θ).symm
    _ = ∫⁻ θ, W θ ∂visualMeasure := by
        have hs : ∀ e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3, Measurable
            fun θ : IdealSphere => e • θ := fun e =>
          (continuous_const_smul e).measurable
        have e1 := congrArg (fun μ => ∫⁻ θ, W (G • θ) ∂μ) (map_smul_visualMeasure G⁻¹)
        simp only [lintegral_map (f := fun θ => W (G • θ)) (hW.comp (hs G)) (hs G⁻¹),
          smul_inv_smul] at e1
        rw [e1, lintegral_withDensity_eq_lintegral_mul _
          (f := fun θ => ENNReal.ofReal (poisson (G⁻¹ default) θ))
          (by fun_prop : Continuous (poisson (G⁻¹ default))).measurable.ennreal_ofReal
          (g := fun θ => W (G • θ)) (hW.comp (hs G))]
        rfl
    _ = _ := rfl

/-- The measure of a point of the source is the plane kernel of its image at the cusp. -/
theorem IsBoundaryCoupling.lintegral_targetMeasure_eq (hP : IsBoundaryCoupling φ P)
    (G : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (x : UpperHalfSpace3) {h : IdealSphere → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ η, h η ∂targetMeasure P x =
      ∫⁻ a, ENNReal.ofReal (planeKernel (G x) a.1) * h a.2 ∂cuspMeasure G P := by
  have hp : Measurable fun z : IdealSphere × IdealSphere => ENNReal.ofReal (poisson x z.1) :=
    ((by fun_prop : Continuous (poisson x)).measurable.comp measurable_fst).ennreal_ofReal
  have hk : Measurable fun a : ℂ × IdealSphere => ENNReal.ofReal (planeKernel (G x) a.1) * h a.2 :=
    ((continuous_planeKernel (G x)).measurable.comp measurable_fst).ennreal_ofReal.mul
      (hh.comp measurable_snd)
  rw [targetMeasure, lintegral_map hh measurable_snd, lintegral_cuspMeasure G hk]
  refine (lintegral_withDensity_eq_lintegral_mul _ hp (g := fun z => h z.2)
    (hh.comp measurable_snd)).trans ?_
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ z ∂P, formAction G z.1.1 1 ≠ 0 := by
    refine ae_of_ae_map (p := fun θ : IdealSphere => formAction G θ.1 1 ≠ 0)
      measurable_fst.aemeasurable ?_
    rw [hP.map_fst]
    exact ae_formAction_ne_zero G
  filter_upwards [hae] with z hz
  simp only [Pi.mul_apply]
  rw [poisson_eq_cuspWeight_mul G x z.1 hz,
    ENNReal.ofReal_mul (by unfold cuspWeight; positivity), mul_assoc]

end Canon.UpperHalfSpace3

end
