/-
A round cylinder in ℂ³ as a Lagrangian, with two flaps.
-/
import Canon.Lemmas.SkeinCount.FlatModel
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OrientedBoundarySumMap
import Canon.Lemmas.Manifold.Sum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The round cylinder

The punctured space `{x ∈ ℝ³ | (x₁, x₂) ≠ 0}` goes by `x ↦ (ρ w / |w|, log |w|, x₃)`,
`w = x₁ + i x₂`, onto the Lagrangian cylinder `{|z₁| = ρ} × ℝ × ℝ`.  The two flaps
`z₃ ∈ ℝ ± i [0, ∞)` over it form a chain with boundary twice the cylinder.
-/

noncomputable section

open Set Module Filter Topology
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Cylinder

open Flat

/-- The number `x₁ + i x₂`. -/
def planar : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight Complex.I

theorem planar_apply (x : EuclideanSpace ℝ (Fin 3)) : planar x = ⟨x 0, x 1⟩ := by
  apply Complex.ext <;> simp [planar]

/-- The punctured space. -/
def space : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | planar x ≠ 0}, isOpen_ne_fun planar.continuous continuous_const⟩

theorem mem_space {x : EuclideanSpace ℝ (Fin 3)} : x ∈ space ↔ planar x ≠ 0 := Iff.rfl

/-- The parametrisation of the cylinder of radius `ρ`. -/
def cylinderFun (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℂ :=
  ![((ρ / ‖planar x‖ : ℝ) : ℂ) * planar x, ((Real.log ‖planar x‖ : ℝ) : ℂ), ((x 2 : ℝ) : ℂ)]

theorem contDiffAt_cylinderFun_prod (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (s : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : planar x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => cylinderFun (ρ q.1) q.2) (s, x) := by
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => planar q.2) (s, x) :=
    planar.contDiff.contDiffAt.comp _ contDiffAt_snd
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => ‖planar q.2‖) (s, x) :=
    hp.norm ℝ hx
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hρ.contDiffAt.comp _ contDiffAt_fst).div
      hn (norm_ne_zero_iff.2 hx))).mul hp
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hn.log (norm_ne_zero_iff.2 hx))
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt.comp _ contDiffAt_snd)

theorem contDiffAt_cylinderFun (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : planar x ≠ 0) :
    ContDiffAt ℝ ∞ (cylinderFun ρ) x :=
  (contDiffAt_cylinderFun_prod (fun _ => ρ) contDiff_const 0 hx).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The inverse of the parametrisation. -/
def cylinderInv (ρ : ℝ) (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.exp (z 1).re / ρ * (z 0).re, Real.exp (z 1).re / ρ * (z 0).im, (z 2).re]

theorem cylinderInv_cylinderFun {ρ : ℝ} (hρ : ρ ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : planar x ≠ 0) : cylinderInv ρ (cylinderFun ρ x) = x := by
  have hn : 0 < ‖planar x‖ := norm_pos_iff.2 hx
  have h0 : (planar x).re = x 0 := by rw [planar_apply]
  have h1 : (planar x).im = x 1 := by rw [planar_apply]
  ext k
  fin_cases k
  all_goals simp only [cylinderInv, cylinderFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Real.exp_log hn, h0, h1]
  all_goals field_simp

theorem differentiableAt_cylinderInv (ρ : ℝ) (z : Fin 3 → ℂ) :
    DifferentiableAt ℝ (cylinderInv ρ) z := by
  refine differentiableAt_piLp 2 |>.2 fun k => ?_
  have hc : ∀ j : Fin 3, DifferentiableAt ℝ (fun w : Fin 3 → ℂ => w j) z := fun j =>
    differentiableAt_apply j z
  have hr := fun j => Complex.reCLM.differentiableAt.comp z (hc j)
  have hi := fun j => Complex.imCLM.differentiableAt.comp z (hc j)
  have he : DifferentiableAt ℝ (fun w : Fin 3 → ℂ => Real.exp (w 1).re / ρ) z := by
    simp only [div_eq_mul_inv]
    exact (Real.differentiable_exp.differentiableAt.comp z (hr 1)).mul_const ρ⁻¹
  fin_cases k
  · exact he.mul (hr 0)
  · exact he.mul (hi 0)
  · exact hr 2

/-- The parametrisation is an immersion. -/
theorem fderiv_cylinderFun_injective {ρ : ℝ} (hρ : ρ ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : planar x ≠ 0) : Function.Injective (fderiv ℝ (cylinderFun ρ) x) := by
  have h := (differentiableAt_cylinderInv ρ (cylinderFun ρ x)).hasFDerivAt.comp x
    ((contDiffAt_cylinderFun ρ hx).differentiableAt (by norm_num)).hasFDerivAt
  have h' : HasFDerivAt (fun y => cylinderInv ρ (cylinderFun ρ y))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq (by
      filter_upwards [space.2.mem_nhds (mem_space.2 hx)] with y hy
      exact cylinderInv_cylinderFun hρ hy)
  intro v w hvw
  have e := h.unique h'
  have hv := DFunLike.congr_fun e v
  have hw := DFunLike.congr_fun e w
  rw [ContinuousLinearMap.comp_apply] at hv hw
  rw [hvw] at hv
  exact hv.symm.trans hw

/-- The cylinder is the product of a circle and two lines. -/
theorem mem_range_cylinderFun {ρ : ℝ} (hρ : 0 < ρ) (z : Fin 3 → ℂ) :
    (∃ x ∈ space, cylinderFun ρ x = z) ↔ ‖z 0‖ = ρ ∧ (z 1).im = 0 ∧ (z 2).im = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, Complex.ofReal_im _, Complex.ofReal_im _⟩
    show ‖((ρ / ‖planar x‖ : ℝ) : ℂ) * planar x‖ = ρ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
  · rintro ⟨h0, h1, h2⟩
    have hp : planar (cylinderInv ρ z) = ((Real.exp (z 1).re / ρ : ℝ) : ℂ) * z 0 := by
      rw [planar_apply]
      apply Complex.ext <;> simp [cylinderInv, -Complex.ofReal_div]
    have hn : ‖planar (cylinderInv ρ z)‖ = Real.exp (z 1).re := by
      rw [hp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), h0,
        div_mul_cancel₀ _ hρ.ne']
    refine ⟨cylinderInv ρ z, mem_space.2 fun h => ?_, funext fun k => ?_⟩
    · rw [h, norm_zero] at hn
      exact (Real.exp_pos _).ne hn
    · fin_cases k
      · show ((ρ / ‖planar (cylinderInv ρ z)‖ : ℝ) : ℂ) * planar (cylinderInv ρ z) = z 0
        rw [hn, hp, ← mul_assoc, ← Complex.ofReal_mul]
        have : ρ / Real.exp (z 1).re * (Real.exp (z 1).re / ρ) = 1 := by
          field_simp
        rw [this, Complex.ofReal_one, one_mul]
      · show ((Real.log ‖planar (cylinderInv ρ z)‖ : ℝ) : ℂ) = z 1
        rw [hn, Real.log_exp]
        exact Complex.ext rfl h1.symm
      · exact Complex.ext rfl h2.symm

/-- The derivative along the axis. -/
theorem fderiv_cylinderFun_axis (ρ : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : planar x ≠ 0) :
    fderiv ℝ (cylinderFun ρ) x field = real field := by
  have h := ((contDiffAt_cylinderFun ρ hx).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => x + t • field) field 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const field).const_add x
  have h3 : HasDerivAt (fun t : ℝ => cylinderFun ρ (x + t • field))
      (fderiv ℝ (cylinderFun ρ) x field) 0 := h.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have e : (fun t : ℝ => cylinderFun ρ (x + t • field)) =
      fun t : ℝ => cylinderFun ρ x + t • real field := by
    funext t
    have hp : planar (x + t • field) = planar x := by
      rw [planar_apply, planar_apply]
      simp [field]
    funext k
    fin_cases k <;> simp only [cylinderFun, hp] <;> simp [real_apply, field, Complex.real_smul]
  have h4 : HasDerivAt (fun t : ℝ => cylinderFun ρ (x + t • field)) (real field) 0 := by
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (real field)).const_add (cylinderFun ρ x)
  exact h3.unique h4

/-- The derivative is tangent to the circle and to the two lines. -/
theorem fderiv_cylinderFun_tangent {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : planar x ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ (cylinderFun ρ) x v 0).re * (cylinderFun ρ x 0).re +
        (fderiv ℝ (cylinderFun ρ) x v 0).im * (cylinderFun ρ x 0).im = 0 ∧
      (fderiv ℝ (cylinderFun ρ) x v 1).im = 0 ∧ (fderiv ℝ (cylinderFun ρ) x v 2).im = 0 := by
  have h := ((contDiffAt_cylinderFun ρ hx).differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h3 : HasDerivAt (fun t : ℝ => cylinderFun ρ (x + t • v))
      (fderiv ℝ (cylinderFun ρ) x v) 0 := h.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • v ∈ space := by
    refine h2.continuousAt.eventually (space.2.mem_nhds ?_)
    simpa using mem_space.2 hx
  have hc := fun k => hasDerivAt_pi.1 h3 k
  have hk := fun k => Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc k)
  have hj := fun k => Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hc k)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), ‖cylinderFun ρ (x + t • v) 0‖ = ρ ∧
      (cylinderFun ρ (x + t • v) 1).im = 0 ∧ (cylinderFun ρ (x + t • v) 2).im = 0 :=
    hev.mono fun t ht => (mem_range_cylinderFun hρ _).1 ⟨_, ht, rfl⟩
  refine ⟨?_, ((hj 1).congr_of_eventuallyEq (hm.mono fun t ht => ht.2.1.symm)).unique
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)), ((hj 2).congr_of_eventuallyEq
      (hm.mono fun t ht => ht.2.2.symm)).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))⟩
  have hq := (((hk 0).pow 2).add ((hj 0).pow 2)).congr_of_eventuallyEq
    (f₁ := fun _ : ℝ => ρ ^ 2) (hm.mono fun t ht => by
      have := congrArg (· ^ 2) ht.1
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      simp only [Pi.add_apply, Pi.pow_apply, Function.comp_apply, Complex.reCLM_apply,
        Complex.imCLM_apply]
      linarith)
  have := hq.unique (hasDerivAt_const (0 : ℝ) (ρ ^ 2))
  simp at this
  linarith

theorem form_cylinderFun {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 3)} (hx : planar x ≠ 0)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    form ![fderiv ℝ (cylinderFun ρ) x v, fderiv ℝ (cylinderFun ρ) x w] = 0 := by
  obtain ⟨a, a1, a2⟩ := fderiv_cylinderFun_tangent hρ hx v
  obtain ⟨b, b1, b2⟩ := fderiv_cylinderFun_tangent hρ hx w
  have hne : (cylinderFun ρ x 0).re ^ 2 + (cylinderFun ρ x 0).im ^ 2 ≠ 0 := by
    have h := ((mem_range_cylinderFun hρ _).1 ⟨x, mem_space.2 hx, rfl⟩).1
    have h2 := congrArg (· ^ 2) h
    simp only [Complex.sq_norm, Complex.normSq_apply] at h2
    intro h0
    nlinarith [pow_pos hρ 2]
  rw [form_apply, Fin.sum_univ_three, a1, a2, b1, b2]
  simp only [mul_zero, sub_self, add_zero]
  refine (mul_eq_zero.1 ?_).resolve_left hne
  set c := cylinderFun ρ x 0
  set p := fderiv ℝ (cylinderFun ρ) x v 0
  set q := fderiv ℝ (cylinderFun ρ) x w 0
  linear_combination (c.re * q.im - c.im * q.re) * a - (c.re * p.im - c.im * p.re) * b

/-- The cylinder. -/
def cylinderMap (ρ : ℝ) (x : space) : Fin 3 → ℂ := cylinderFun ρ x

theorem contMDiff_cylinderMap_prod (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun p : ℝ × space => cylinderMap (ρ p.1) p.2 := by
  intro p
  exact ((contDiffAt_cylinderFun_prod ρ hρ p.1 p.2.2).contMDiffAt).comp p
    ((contMDiff_fst.prodMk_space (contMDiff_subtype_val.comp contMDiff_snd)) p)

theorem contMDiff_cylinderMap (ρ : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ (cylinderMap ρ) :=
  fun x => (contDiffAt_cylinderFun ρ x.2).contMDiffAt.comp x (contMDiff_subtype_val x)

theorem mfderiv_cylinderMap (ρ : ℝ) (x : space) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (cylinderMap ρ) x v = fderiv ℝ (cylinderFun ρ) x v := by
  have h := (((contDiffAt_cylinderFun ρ x.2).differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt).comp
    x ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞)).mdifferentiable (by norm_num) x).hasMFDerivAt
  have hm := DFunLike.congr_fun h.mfderiv v
  rw [Manifold.mfderiv_opens_subtype_val] at hm
  exact hm

theorem range_cylinderMap {ρ : ℝ} (hρ : 0 < ρ) :
    range (cylinderMap ρ) = {z | ‖z 0‖ = ρ ∧ (z 1).im = 0 ∧ (z 2).im = 0} := by
  ext z
  rw [mem_ofPred_eq, ← mem_range_cylinderFun hρ]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩⟩

theorem isClosedEmbedding_family (ρ : ℝ → ℝ) (hc : Continuous ρ) (hρ : ∀ s, 0 < ρ s) :
    IsClosedEmbedding fun p : ℝ × space => (p.1, cylinderMap (ρ p.1) p.2) := by
  have hcm : Continuous fun p : ℝ × space => (p.1, cylinderMap (ρ p.1) p.2) := by
    refine continuous_fst.prodMk (continuous_pi fun k => ?_)
    have hp : Continuous fun p : ℝ × space => planar p.2.1 :=
      planar.continuous.comp (continuous_subtype_val.comp continuous_snd)
    fin_cases k
    · exact (Complex.continuous_ofReal.comp ((hc.comp continuous_fst).div hp.norm
        fun p => norm_ne_zero_iff.2 p.2.2)).mul hp
    · exact Complex.continuous_ofReal.comp (hp.norm.log fun p => norm_ne_zero_iff.2 p.2.2)
    · exact Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_subtype_val.comp continuous_snd))
  refine ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp hcm (g := fun q : ℝ × (Fin 3 → ℂ) =>
      (q.1, cylinderInv (ρ q.1) q.2)) ?_ ?_
    · refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
      have he : Continuous fun q : ℝ × (Fin 3 → ℂ) => Real.exp (q.2 1).re / ρ q.1 :=
        (Real.continuous_exp.comp (by fun_prop)).div (hc.comp continuous_fst) fun q => (hρ _).ne'
      fin_cases k
      · exact he.mul (by fun_prop)
      · exact he.mul (by fun_prop)
      · simp; fun_prop
    · have e : ((fun q : ℝ × (Fin 3 → ℂ) => (q.1, cylinderInv (ρ q.1) q.2)) ∘
          fun p : ℝ × space => (p.1, cylinderMap (ρ p.1) p.2)) = Prod.map id Subtype.val :=
        funext fun p => Prod.ext rfl (cylinderInv_cylinderFun (hρ p.1).ne' p.2.2)
      rw [e]
      exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  · have e : (range fun p : ℝ × space => (p.1, cylinderMap (ρ p.1) p.2)) =
        {q : ℝ × (Fin 3 → ℂ) | ‖q.2 0‖ = ρ q.1 ∧ (q.2 1).im = 0 ∧ (q.2 2).im = 0} := by
      ext ⟨s, z⟩
      constructor
      · rintro ⟨⟨t, x⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact (range_cylinderMap (hρ _)).subset (mem_range_self x)
      · intro h
        obtain ⟨x, hx⟩ := (range_cylinderMap (hρ s)).symm.subset h
        exact ⟨(s, x), Prod.ext rfl hx⟩
    rw [e]
    exact (isClosed_eq (by fun_prop) (hc.comp continuous_fst)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))

theorem isLagrangian {ρ : ℝ} (hρ : 0 < ρ) :
    symplectic.IsLagrangianEmbedding (𝓡 3) (cylinderMap ρ) := by
  have hemb : IsEmbedding (cylinderMap ρ) := by
    have h := (isClosedEmbedding_family (fun _ => ρ) continuous_const fun _ => hρ).isEmbedding.comp
      (isEmbedding_prodMkRight (Y := space) (0 : ℝ))
    exact IsEmbedding.of_comp (contMDiff_cylinderMap ρ).continuous
      (continuous_const.prodMk continuous_id) h
  refine ⟨⟨hemb, contMDiff_cylinderMap ρ, fun x v w h => ?_⟩, ?_, fun x v w => ?_⟩
  · exact fderiv_cylinderFun_injective hρ.ne' x.2
      ((mfderiv_cylinderMap ρ x v).symm.trans (h.trans (mfderiv_cylinderMap ρ x w)))
  · rw [finrank_real_of_complex, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  · exact (congrArg₂ (fun a b : Fin 3 → ℂ => form ![a, b]) (mfderiv_cylinderMap ρ x v)
      (mfderiv_cylinderMap ρ x w)).trans (form_cylinderFun hρ x.2 v w)

/-- The projection of the half-space on its edge. -/
def base : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 1, EuclideanSpace.proj 2, EuclideanSpace.proj 3])

theorem base_edgeLinear (x : EuclideanSpace ℝ (Fin 3)) : base (edgeLinear x) = x := by
  ext k
  fin_cases k <;> simp [base, edgeLinear_apply]

/-- The flaps' domain. -/
def halfDomain : TopologicalSpace.Opens (EuclideanHalfSpace 4) :=
  ⟨{v | planar (base v.val) ≠ 0},
    isOpen_ne_fun (planar.continuous.comp (base.continuous.comp continuous_subtype_val))
      continuous_const⟩

/-- One flap. -/
def flapFun (ρ e : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℂ :=
  cylinderFun ρ (base v) + (e * v 0) • mulI (real field)

theorem contDiffAt_flapFun_prod (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (e s : ℝ)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : planar (base v) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 4) => flapFun (ρ q.1) e q.2) (s, v) :=
  ((contDiffAt_cylinderFun_prod ρ hρ s hv).comp (s, v)
    (contDiffAt_fst.prodMk (base.contDiff.contDiffAt.comp _ contDiffAt_snd))).add
    ((contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.comp _
      contDiffAt_snd)).smul contDiffAt_const)

theorem flapFun_apply (ρ e : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    flapFun ρ e v 0 = cylinderFun ρ (base v) 0 ∧ flapFun ρ e v 1 = cylinderFun ρ (base v) 1 ∧
      flapFun ρ e v 2 = (base v 2 : ℂ) + ((e * v 0 : ℝ) : ℂ) * Complex.I := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [flapFun, mulI_apply, real_apply, field, cylinderFun, Complex.real_smul]

/-- The derivative of a flap. -/
theorem fderiv_flapFun (ρ e : ℝ) {v : EuclideanSpace ℝ (Fin 4)} (hv : planar (base v) ≠ 0)
    (ν : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (flapFun ρ e) v ν =
      fderiv ℝ (cylinderFun ρ) (base v) (base ν) + (e * ν 0) • mulI (real field) := by
  have h1 := ((contDiffAt_cylinderFun ρ hv).differentiableAt (by norm_num)).hasFDerivAt.comp v
    base.hasFDerivAt
  have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) => (e * u 0) • mulI (real field))
      ((e • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (mulI (real field))) v :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.const_mul e).smul_const _
  have h : HasFDerivAt (flapFun ρ e) _ v := h1.add h2
  rw [h.fderiv]
  simp

/-- The inverse of a flap. -/
def flapInv (ρ e : ℝ) (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![e * (z 2).im, cylinderInv ρ z 0, cylinderInv ρ z 1, cylinderInv ρ z 2]

theorem flapInv_flapFun {ρ e : ℝ} (hρ : ρ ≠ 0) (he : e * e = 1) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : planar (base v) ≠ 0) : flapInv ρ e (flapFun ρ e v) = v := by
  obtain ⟨h0, h1, h2⟩ := flapFun_apply ρ e v
  have hi := cylinderInv_cylinderFun hρ hv
  have hk : cylinderInv ρ (flapFun ρ e v) = base v := by
    rw [← hi]
    ext k
    fin_cases k <;> simp [cylinderInv, h0, h1, h2, cylinderFun]
  ext k
  fin_cases k
  · simp [flapInv, h2, ← mul_assoc, he]
  all_goals simp [flapInv, hk]; simp [base]

theorem flapFun_mem {ρ e : ℝ} (hρ : 0 < ρ) (he : e * e = 1) (z : Fin 3 → ℂ) :
    (∃ v : halfDomain, flapFun ρ e v.1.val = z) ↔
      ‖z 0‖ = ρ ∧ (z 1).im = 0 ∧ 0 ≤ e * (z 2).im := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨h0, h1, h2⟩ := flapFun_apply ρ e v.1.val
    obtain ⟨g0, g1, -⟩ := (mem_range_cylinderFun hρ _).1 ⟨base v.1.val, v.2, rfl⟩
    refine ⟨h0 ▸ g0, h1 ▸ g1, ?_⟩
    rw [h2]
    simp [← mul_assoc, he, v.1.2]
  · rintro ⟨g0, g1, g2⟩
    obtain ⟨x, hx, hxz⟩ := (mem_range_cylinderFun hρ ![z 0, z 1, ((z 2).re : ℂ)]).2
      ⟨g0, g1, Complex.ofReal_im _⟩
    have hbase : base (WithLp.toLp 2 ![e * (z 2).im, x 0, x 1, x 2]) = x := by
      ext k
      fin_cases k <;> simp [base]
    refine ⟨⟨⟨WithLp.toLp 2 ![e * (z 2).im, x 0, x 1, x 2], by simpa using g2⟩, ?_⟩, ?_⟩
    · show planar (base _) ≠ 0
      rw [hbase]
      exact hx
    · obtain ⟨h0, h1, h2⟩ := flapFun_apply ρ e (WithLp.toLp 2 ![e * (z 2).im, x 0, x 1, x 2])
      have hx2 := congrArg Complex.re (congrFun hxz 2)
      simp [cylinderFun] at hx2
      funext k
      fin_cases k
      · exact h0.trans (by rw [hbase]; exact congrFun hxz 0)
      · exact h1.trans (by rw [hbase]; exact congrFun hxz 1)
      · refine h2.trans ?_
        rw [hbase]
        apply Complex.ext <;> simp [hx2, ← mul_assoc, he]

theorem isClosedEmbedding_flap (ρ : ℝ → ℝ) (hc : ContDiff ℝ ∞ ρ) (hρ : ∀ s, 0 < ρ s) {e : ℝ}
    (he : e * e = 1) :
    IsClosedEmbedding fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) e p.2.1.val) := by
  have hcm : Continuous fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) e p.2.1.val) := by
    refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p => ?_)
    have hf : Continuous fun q : ℝ × halfDomain => (q.1, q.2.1.val) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_subtype_val).comp
        continuous_snd)
    exact ContinuousAt.comp (g := fun r : ℝ × EuclideanSpace ℝ (Fin 4) => flapFun (ρ r.1) e r.2)
      (f := fun q : ℝ × halfDomain => (q.1, q.2.1.val))
      (contDiffAt_flapFun_prod ρ hc e p.1 p.2.2).continuousAt hf.continuousAt
  have hval : IsEmbedding fun v : halfDomain => v.1.val :=
    (IsEmbedding.subtypeVal (p := fun v : EuclideanSpace ℝ (Fin 4) => 0 ≤ v 0)).comp
      IsEmbedding.subtypeVal
  refine ⟨?_, ?_⟩
  · refine IsEmbedding.of_comp hcm (g := fun q : ℝ × (Fin 3 → ℂ) =>
      (q.1, flapInv (ρ q.1) e q.2)) ?_ ?_
    · refine continuous_fst.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_))
      have hd : Continuous fun q : ℝ × (Fin 3 → ℂ) => Real.exp (q.2 1).re / ρ q.1 :=
        (Real.continuous_exp.comp (by fun_prop)).div (hc.continuous.comp continuous_fst)
          fun q => (hρ _).ne'
      fin_cases k
      · simp; fun_prop
      · simp [cylinderInv]; exact hd.mul (by fun_prop)
      · simp [cylinderInv]; exact hd.mul (by fun_prop)
      · simp [cylinderInv]; fun_prop
    · have h : ((fun q : ℝ × (Fin 3 → ℂ) => (q.1, flapInv (ρ q.1) e q.2)) ∘
          fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) e p.2.1.val)) =
          Prod.map id fun v : halfDomain => v.1.val :=
        funext fun p => Prod.ext rfl (flapInv_flapFun (hρ p.1).ne' he p.2.2)
      rw [h]
      exact IsEmbedding.id.prodMap hval
  · have h : (range fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) e p.2.1.val)) =
        {q : ℝ × (Fin 3 → ℂ) | ‖q.2 0‖ = ρ q.1 ∧ (q.2 1).im = 0 ∧ 0 ≤ e * (q.2 2).im} := by
      ext ⟨s, z⟩
      constructor
      · rintro ⟨⟨t, v⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        exact (flapFun_mem (hρ _) he _).1 ⟨v, rfl⟩
      · intro h
        obtain ⟨v, hv⟩ := (flapFun_mem (hρ s) he z).2 h
        exact ⟨(s, v), Prod.ext rfl hv⟩
    rw [h]
    exact (isClosed_eq (by fun_prop) (hc.continuous.comp continuous_fst)).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (Complex.continuous_im.comp
          ((continuous_apply 2).comp continuous_snd)))))

/-- The domain of the chain. -/
abbrev Chain : Type := halfDomain ⊕ halfDomain

/-- The chain over the cylinder of radius `ρ`. -/
def chainMap (ρ : ℝ) : Chain → (Fin 3 → ℂ) :=
  Sum.elim (fun v => flapFun ρ 1 v.1.val) (fun v => flapFun ρ (-1) v.1.val)

/-- The edge of a flap. -/
def edge (x : space) : halfDomain :=
  ⟨Flat.edge x.1, show planar (base (Flat.edgeLinear x.1)) ≠ 0 by
    rw [base_edgeLinear]; exact x.2⟩

/-- The two edges. -/
def boundaryParam : space ⊕ space → Chain := Sum.map edge edge

theorem chainMap_boundaryParam (ρ : ℝ) (m : space ⊕ space) :
    chainMap ρ (boundaryParam m) = cylinderMap ρ (Sum.elim id id m) := by
  rcases m with x | x <;>
    simp [chainMap, boundaryParam, flapFun, edge, Flat.edge_val, base_edgeLinear, cylinderMap,
      edgeLinear_apply]

theorem contMDiff_edge : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ edge :=
  fun x => contMDiffAt_iff.2
    ⟨((Flat.continuous_edge.comp continuous_subtype_val).subtype_mk _).continuousAt,
      (contMDiffAt_iff.1 ((Flat.contMDiff_edge.comp
        (contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := space))) x)).2⟩

theorem mfderiv_edge (x : space) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) edge x v = edgeLinear v := by
  have h1 := mfderiv_comp x
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := halfDomain)).mdifferentiable
      (by norm_num) (edge x)) (contMDiff_edge.mdifferentiable (by norm_num) x)
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  have h2 := mfderiv_comp x (Flat.contMDiff_edge.mdifferentiable (by norm_num) x.1)
    ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := space)).mdifferentiable (by norm_num) x)
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  have e : ((Subtype.val : halfDomain → EuclideanHalfSpace 4) ∘ edge) =
      Flat.edge ∘ (Subtype.val : space → EuclideanSpace ℝ (Fin 3)) := rfl
  rw [e] at h1
  exact (DFunLike.congr_fun (h1.symm.trans h2) v).trans (Flat.mfderiv_edge x.1 v)

theorem isBoundaryPoint_iff (v : halfDomain) :
    (𝓡∂ 4).IsBoundaryPoint v ↔ v.1.val 0 = 0 := by
  have h : (𝓡∂ 4).IsBoundaryPoint v ↔ (𝓡∂ 4).IsBoundaryPoint (v : EuclideanHalfSpace 4) := by
    rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff]
    rfl
  exact h.trans (Flat.mem_boundary_iff v.1)

theorem range_edge : range edge = (𝓡∂ 4).boundary halfDomain := by
  ext v
  rw [show (v ∈ (𝓡∂ 4).boundary halfDomain) = (𝓡∂ 4).IsBoundaryPoint v from rfl,
    isBoundaryPoint_iff]
  constructor
  · rintro ⟨x, rfl⟩
    show Flat.edgeLinear x.1 0 = 0
    rw [edgeLinear_apply]
    rfl
  · intro h
    refine ⟨⟨base v.1.val, v.2⟩, Subtype.ext (Subtype.ext ?_)⟩
    ext k
    fin_cases k <;> simp [edge, Flat.edge_val, edgeLinear_apply, base, h]

theorem isEmbedding_edge : IsEmbedding edge :=
  IsEmbedding.of_comp contMDiff_edge.continuous continuous_subtype_val
    (Flat.isEmbedding_edge.comp IsEmbedding.subtypeVal)

/-- The orientation of the chain. -/
def chainOrientation : Manifold.Orientation (𝓡∂ 4) Chain :=
  (Flat.halfOrientation.restrictOpens halfDomain).sum (Flat.halfOrientation.restrictOpens halfDomain)

/-- The orientation of the cylinder. -/
def orientation : Manifold.Orientation (𝓡 3) space :=
  (Manifold.Orientation.euclidean 3).restrictOpens space

theorem isBoundary_edge :
    orientation.IsBoundary edge (Flat.halfOrientation.restrictOpens halfDomain) := by
  obtain ⟨-, -, -, -, h₄, hor⟩ := Flat.isBoundary_edge
  refine ⟨contMDiff_edge.of_le (by norm_num), isEmbedding_edge, range_edge, fun x v w h => ?_,
    h₄, fun x b c hc0 hci => ?_⟩
  · exact edgeLinear_injective ((mfderiv_edge x v).symm.trans (h.trans (mfderiv_edge x w)))
  · have hbd : (𝓡∂ 4).IsBoundaryPoint (Flat.edge x.1) := by
      have hx : Flat.edge x.1 ∈ (𝓡∂ 4).boundary (EuclideanHalfSpace 4) :=
        Flat.range_edge ▸ mem_range_self x.1
      exact hx
    exact hor x.1 b c
      ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
        ⟨hbd, ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hc0).2⟩)
      fun i => (hci i).trans ((mfderiv_edge x _).trans (Flat.mfderiv_edge x.1 _).symm)

theorem isBoundary_boundaryParam :
    (orientation.sum orientation).IsBoundary boundaryParam chainOrientation :=
  Manifold.Orientation.IsBoundary.sumMap isBoundary_edge isBoundary_edge

theorem contMDiff_boundaryParam : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ boundaryParam :=
  ContMDiff.sumMap contMDiff_edge contMDiff_edge

theorem contMDiff_chainMap_prod (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun p : ℝ × Chain => chainMap (ρ p.1) p.2 := by
  have key : ∀ (e : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞
      fun p : ℝ × halfDomain => flapFun (ρ p.1) e p.2.1.val := fun e p =>
    (contDiffAt_flapFun_prod ρ hρ e p.1 p.2.2).contMDiffAt.comp p
      ((contMDiff_fst.prodMk_space (((𝓡∂ 4).contMDiff.comp contMDiff_subtype_val).comp
        contMDiff_snd)) p)
  have h : (fun p : ℝ × Chain => chainMap (ρ p.1) p.2) =
      Sum.elim (fun p : ℝ × halfDomain => flapFun (ρ p.1) 1 p.2.1.val)
        (fun p : ℝ × halfDomain => flapFun (ρ p.1) (-1) p.2.1.val) ∘
        Equiv.prodSumDistrib ℝ halfDomain halfDomain := by
    funext ⟨s, w⟩
    rcases w with v | v <;> rfl
  rw [h]
  exact ((key 1).sumElim (key (-1))).comp (Diffeomorph.contMDiff_prodSumDistrib _ _ _ _ _ _)

theorem isProperMap_chainMap (ρ : ℝ → ℝ) (hc : ContDiff ℝ ∞ ρ) (hρ : ∀ s, 0 < ρ s) :
    IsProperMap fun p : ℝ × Chain => (p.1, chainMap (ρ p.1) p.2) := by
  have h1 := (isClosedEmbedding_flap ρ hc hρ (e := 1) (by norm_num)).isProperMap
  have h2 := (isClosedEmbedding_flap ρ hc hρ (e := -1) (by norm_num)).isProperMap
  have h : (fun p : ℝ × Chain => (p.1, chainMap (ρ p.1) p.2)) =
      Sum.elim (fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) 1 p.2.1.val))
        (fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) (-1) p.2.1.val)) ∘
        (Homeomorph.prodSumDistrib : ℝ × Chain ≃ₜ _) := by
    funext ⟨s, w⟩
    rcases w with v | v <;> rfl
  rw [h]
  refine IsProperMap.comp ?_ (Homeomorph.prodSumDistrib : ℝ × Chain ≃ₜ _).isProperMap
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨h1.continuous.sumElim h2.continuous, h1.isClosedMap.sumElim h2.isClosedMap, fun y => ?_⟩
  have e : Sum.elim (fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) 1 p.2.1.val))
        (fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) (-1) p.2.1.val)) ⁻¹' {y} =
      Sum.inl '' ((fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) 1 p.2.1.val)) ⁻¹' {y}) ∪
        Sum.inr '' ((fun p : ℝ × halfDomain => (p.1, flapFun (ρ p.1) (-1) p.2.1.val)) ⁻¹' {y}) := by
    ext w
    rcases w with v | v <;> simp
  rw [e]
  exact ((h1.isCompact_preimage isCompact_singleton).image continuous_inl).union
    ((h2.isCompact_preimage isCompact_singleton).image continuous_inr)

theorem chainMap_notMem {ρ : ℝ} (hρ : 0 < ρ) (w : Chain) (hw : w ∉ range boundaryParam) :
    chainMap ρ w ∉ range (cylinderMap ρ) := by
  intro h
  rw [range_cylinderMap hρ] at h
  apply hw
  rcases w with v | v
  all_goals
    have hv : v ∈ range edge := by
      rw [range_edge]
      refine (isBoundaryPoint_iff v).2 ?_
      have h2 := h.2.2
      simp [chainMap, (flapFun_apply ρ _ v.1.val).2.2] at h2
      exact h2
  · obtain ⟨y, rfl⟩ := hv
    exact ⟨Sum.inl y, rfl⟩
  · obtain ⟨y, rfl⟩ := hv
    exact ⟨Sum.inr y, rfl⟩

theorem mfderiv_flap (ρ e : ℝ) (v : halfDomain) (ν : EuclideanSpace ℝ (Fin 4)) :
    mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun u : halfDomain => flapFun ρ e u.1.val) v ν =
      fderiv ℝ (cylinderFun ρ) (base v.1.val) (base ν) + (e * ν 0) • mulI (real field) := by
  rw [← fderiv_flapFun ρ e v.2]
  have hf : ContDiffAt ℝ ∞ (flapFun ρ e) v.1.val :=
    (contDiffAt_flapFun_prod (fun _ => ρ) contDiff_const e 0 v.2).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have h := ((hf.differentiableAt (by norm_num)).hasFDerivAt.hasMFDerivAt.comp v.1
    ((𝓡∂ 4).hasMFDerivAt (x := v.1))).comp v
    ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := halfDomain)).mdifferentiable
      (by norm_num) v).hasMFDerivAt
  have hm := DFunLike.congr_fun h.mfderiv ν
  rw [Manifold.mfderiv_opens_subtype_val] at hm
  exact hm

end SkeinsOnBranes.Cylinder
