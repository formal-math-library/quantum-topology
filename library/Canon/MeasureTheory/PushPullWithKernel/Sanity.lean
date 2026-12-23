/-
Tests for the push-pull quantization with kernel `e^{iS}`: the integral form of the pairing,
uniqueness, the identity correspondence with a constant action, closed bordisms (the path
integral), pull-back along a measure preserving map, finite spaces of fields (sums over the
fields with given boundary values, and the Fourier transform on `ℤ/2`), a correspondence with
no quantization, and the link with the push-pull without kernel.
-/
import Canon.MeasureTheory.PushPullWithKernel
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MeasureTheory.PushPullWithKernelSanity

open MeasureTheory

/-! ### The pairing and uniqueness -/

section General

variable {Φ Y₀ Y₁ : Type*} [MeasurableSpace Φ] [MeasurableSpace Y₀] [MeasurableSpace Y₁]
  {μ : Measure Φ} {μ₀ : Measure Y₀} {μ₁ : Measure Y₁} {s : Φ → Y₀} {t : Φ → Y₁} {S : Φ → ℂ}

/-- The pairing `⟨ḡ, Z f⟩` is the integral of `g · Z f`: the quantization is the linear map `Z`
with `∫ g · Z f dμ₁ = ∫ g(t φ) f(s φ) e^{iS(φ)} dμ(φ)`, the right side an existing integral, for
all square-integrable `f` and `g`. -/
theorem isPushPullWithKernel_iff_integral {Z : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₁} :
    IsPushPullWithKernel μ μ₀ μ₁ s t S Z ↔
      ∀ (f : Y₀ → ℂ) (g : Y₁ → ℂ) (hf : MemLp f 2 μ₀), MemLp g 2 μ₁ →
        Integrable (fun φ => g (t φ) * f (s φ) * Complex.exp (Complex.I * S φ)) μ ∧
          ∫ y, g y * Z (hf.toLp f) y ∂μ₁ =
            ∫ φ, g (t φ) * f (s φ) * Complex.exp (Complex.I * S φ) ∂μ := by
  have key : ∀ (f : Y₀ → ℂ) (g : Y₁ → ℂ) (hf : MemLp f 2 μ₀) (hg : MemLp g 2 μ₁),
      inner ℂ (hg.star.toLp (star g)) (Z (hf.toLp f)) = ∫ y, g y * Z (hf.toLp f) y ∂μ₁ := by
    intro f g hf hg
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.star.coeFn_toLp] with y hy
    rw [hy]
    simp [mul_comm]
  constructor
  · intro h f g hf hg
    rw [← key f g hf hg]
    exact h f g hf hg
  · intro h f g hf hg
    rw [key f g hf hg]
    exact h f g hf hg

/-- A correspondence with action has at most one quantization: the pairings `⟨ḡ, Z f⟩`
determine `Z`. -/
theorem eq_of_isPushPullWithKernel {Z Z' : Lp ℂ 2 μ₀ →ₗ[ℂ] Lp ℂ 2 μ₁}
    (h : IsPushPullWithKernel μ μ₀ μ₁ s t S Z) (h' : IsPushPullWithKernel μ μ₀ μ₁ s t S Z') :
    Z = Z' := by
  refine LinearMap.ext fun f => ?_
  have hf := Lp.memLp f
  have hg := (Lp.memLp (Z f - Z' f)).star
  have e1 := (h _ _ hf hg).2
  have e2 := (h' _ _ hf hg).2
  have e3 : hg.star.toLp (star (star ⇑(Z f - Z' f))) = Z f - Z' f := by
    simp only [star_star]
    exact Lp.toLp_coeFn _ _
  rw [Lp.toLp_coeFn, e3] at e1 e2
  have e4 : inner ℂ (Z f - Z' f) (Z f - Z' f) = 0 := by
    rw [inner_sub_right, e1, e2, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 e4)

end General

/-! ### The identity correspondence with a constant action -/

section Constant

variable {Φ : Type*} [MeasurableSpace Φ]

/-- The identity correspondence `Φ ← Φ → Φ` with the constant action `c` is quantized by the
multiplication by `e^{ic}`. -/
theorem isPushPullWithKernel_const (μ : Measure Φ) (c : ℂ) :
    IsPushPullWithKernel μ μ μ id id (fun _ => c)
      (Complex.exp (Complex.I * c) • LinearMap.id) := by
  rw [isPushPullWithKernel_iff_integral]
  intro f g hf hg
  refine ⟨(hg.integrable_mul hf).mul_const _, integral_congr_ae ?_⟩
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_smul (Complex.exp (Complex.I * c)) (hf.toLp f)]
    with y hy hy'
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, hy', Pi.smul_apply, hy, smul_eq_mul]
  ring

/-- With the zero action, the identity correspondence is quantized by the identity map. -/
theorem isPushPullWithKernel_id (μ : Measure Φ) :
    IsPushPullWithKernel μ μ μ id id 0 LinearMap.id := by
  have h := isPushPullWithKernel_const μ 0
  rw [mul_zero, Complex.exp_zero, one_smul] at h
  exact h

/-- With the constant action `π`, the kernel is `e^{iπ} = -1`: the quantization of the identity
correspondence is minus the identity. -/
theorem isPushPullWithKernel_pi (μ : Measure Φ) :
    IsPushPullWithKernel μ μ μ id id (fun _ => (Real.pi : ℂ)) (-LinearMap.id) := by
  have h := isPushPullWithKernel_const μ (Real.pi : ℂ)
  rw [mul_comm, Complex.exp_pi_mul_I, neg_smul, one_smul] at h
  exact h

/-- With the constant action `π / 2`, the kernel is `e^{iπ/2} = i`: the quantization of the
identity correspondence is the multiplication by `i`, not by `-i` and not by `e^{π/2}`. -/
theorem isPushPullWithKernel_pi_div_two (μ : Measure Φ) :
    IsPushPullWithKernel μ μ μ id id (fun _ => (Real.pi / 2 : ℂ)) (Complex.I • LinearMap.id) := by
  have h := isPushPullWithKernel_const μ (Real.pi / 2 : ℂ)
  rw [mul_comm, Complex.exp_pi_div_two_mul_I] at h
  exact h

/-- On a point of mass `1`, the zero action gives the identity map. -/
theorem point_zero :
    IsPushPullWithKernel (Measure.dirac ()) (Measure.dirac ()) (Measure.dirac ()) id id 0
      LinearMap.id :=
  isPushPullWithKernel_id _

/-- On a point of mass `1`, the action `π` gives minus the identity. -/
theorem point_pi :
    IsPushPullWithKernel (Measure.dirac ()) (Measure.dirac ()) (Measure.dirac ()) id id
      (fun _ => (Real.pi : ℂ)) (-LinearMap.id) :=
  isPushPullWithKernel_pi _

/-- On a point of mass `1`, the action `π / 2` gives the multiplication by `i`. -/
theorem point_pi_div_two :
    IsPushPullWithKernel (Measure.dirac ()) (Measure.dirac ()) (Measure.dirac ()) id id
      (fun _ => (Real.pi / 2 : ℂ)) (Complex.I • LinearMap.id) :=
  isPushPullWithKernel_pi_div_two _

/-- The zero map is not the quantization of the identity correspondence of a point. -/
theorem not_isPushPullWithKernel_point_zero :
    ¬ IsPushPullWithKernel (Measure.dirac ()) (Measure.dirac ()) (Measure.dirac ()) id id 0
      (0 : Lp ℂ 2 (Measure.dirac ()) →ₗ[ℂ] Lp ℂ 2 (Measure.dirac ())) := by
  intro h
  have hc : MemLp (fun _ : Unit => (1 : ℂ)) 2 (Measure.dirac ()) := memLp_const 1
  have e := (h _ _ hc hc).2
  rw [LinearMap.zero_apply, inner_zero_right, integral_dirac] at e
  simp at e

end Constant

/-! ### Closed bordisms: the path integral -/

section Closed

variable {Φ : Type*} [MeasurableSpace Φ]

/-- When both boundaries are empty, so that the fields on them form a point of mass `1`, and
`e^{iS}` is integrable, the quantization is the multiplication by the path integral
`∫ e^{iS} dμ`. -/
theorem isPushPullWithKernel_closed (μ : Measure Φ) (S : Φ → ℂ)
    (hS : Integrable (fun φ => Complex.exp (Complex.I * S φ)) μ) :
    IsPushPullWithKernel μ (Measure.dirac ()) (Measure.dirac ()) (fun _ => ()) (fun _ => ()) S
      ((∫ φ, Complex.exp (Complex.I * S φ) ∂μ) • LinearMap.id) := by
  rw [isPushPullWithKernel_iff_integral]
  intro f g hf hg
  refine ⟨hS.const_mul _, ?_⟩
  rw [integral_const_mul, integral_dirac]
  have h1 := Lp.coeFn_smul (∫ φ, Complex.exp (Complex.I * S φ) ∂μ) (hf.toLp f)
  have h2 := hf.coeFn_toLp
  rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at h1 h2
  simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, h1, Pi.smul_apply, h2, smul_eq_mul]
  ring

/-- When both boundaries are empty, a quantization exists exactly when the path integral
`∫ e^{iS} dμ` exists. -/
theorem exists_isPushPullWithKernel_closed_iff (μ : Measure Φ) (S : Φ → ℂ) :
    (∃ Z, IsPushPullWithKernel μ (Measure.dirac ()) (Measure.dirac ()) (fun _ => ())
      (fun _ => ()) S Z) ↔ Integrable (fun φ => Complex.exp (Complex.I * S φ)) μ := by
  refine ⟨fun ⟨Z, hZ⟩ => ?_, fun hS => ⟨_, isPushPullWithKernel_closed μ S hS⟩⟩
  have hc : MemLp (fun _ : Unit => (1 : ℂ)) 2 (Measure.dirac ()) := memLp_const 1
  simpa using (hZ _ _ hc hc).1

/-- When both boundaries are empty, every quantization is the multiplication by the path
integral. -/
theorem eq_integral_smul_of_closed {μ : Measure Φ} {S : Φ → ℂ}
    {Z : Lp ℂ 2 (Measure.dirac ()) →ₗ[ℂ] Lp ℂ 2 (Measure.dirac ())}
    (h : IsPushPullWithKernel μ (Measure.dirac ()) (Measure.dirac ()) (fun _ => ())
      (fun _ => ()) S Z) :
    Z = (∫ φ, Complex.exp (Complex.I * S φ) ∂μ) • LinearMap.id :=
  eq_of_isPushPullWithKernel h
    (isPushPullWithKernel_closed μ S ((exists_isPushPullWithKernel_closed_iff μ S).1 ⟨Z, h⟩))

/-- Fields of action `0` that have infinite mass, here the real line, have no path integral, so
the closed bordism has no quantization; in particular zero is none. -/
theorem not_isPushPullWithKernel_closed_real
    (Z : Lp ℂ 2 (Measure.dirac ()) →ₗ[ℂ] Lp ℂ 2 (Measure.dirac ())) :
    ¬ IsPushPullWithKernel (volume : Measure ℝ) (Measure.dirac ()) (Measure.dirac ())
      (fun _ => ()) (fun _ => ()) 0 Z := fun h => by
  have := (exists_isPushPullWithKernel_closed_iff (volume : Measure ℝ) 0).1 ⟨Z, h⟩
  simp [integrable_const_iff, isFiniteMeasure_iff] at this

/-- Two fields of actions `0` and `π` cancel: the path integral is `1 + e^{iπ} = 0`. -/
theorem isPushPullWithKernel_closed_bool :
    IsPushPullWithKernel (Measure.count : Measure Bool) (Measure.dirac ()) (Measure.dirac ())
      (fun _ => ()) (fun _ => ()) (fun b => if b then (Real.pi : ℂ) else 0) 0 := by
  have h := isPushPullWithKernel_closed (Measure.count : Measure Bool)
    (fun b => if b then (Real.pi : ℂ) else 0) (MemLp.of_discrete.integrable le_rfl)
  rw [integral_fintype (MemLp.of_discrete.integrable le_rfl)] at h
  simp only [Fintype.sum_bool, Measure.real, Measure.count_singleton, ENNReal.toReal_one,
    one_smul, if_true, Bool.false_eq_true, if_false, mul_zero, Complex.exp_zero] at h
  rw [mul_comm, Complex.exp_pi_mul_I, neg_add_cancel, zero_smul] at h
  exact h

end Closed

/-! ### Pull-back -/

section Pullback

variable {Φ Y₀ : Type*} [MeasurableSpace Φ] [MeasurableSpace Y₀] {μ : Measure Φ}
  {μ₀ : Measure Y₀} {s : Φ → Y₀}

/-- When the outgoing leg is the identity and the incoming leg `s` preserves the measures, the
quantization with zero action is the pull-back `f ↦ f ∘ s` along `s`. -/
theorem isPushPullWithKernel_compMeasurePreserving (hs : MeasurePreserving s μ μ₀) :
    IsPushPullWithKernel μ μ₀ μ s id 0 (Lp.compMeasurePreservingₗ ℂ s hs) := by
  rw [isPushPullWithKernel_iff_integral]
  intro f g hf hg
  refine ⟨by simpa [Pi.mul_def] using hg.integrable_mul (hf.comp_measurePreserving hs),
    integral_congr_ae ?_⟩
  filter_upwards [Lp.coeFn_compMeasurePreserving (hf.toLp f) hs,
    hs.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp] with y hy hy'
  have h : (Lp.compMeasurePreservingₗ ℂ s hs) (hf.toLp f) y = f (s y) := hy.trans hy'
  rw [h]
  simp

end Pullback

/-! ### Finite spaces of fields -/

section Finite

variable {Φ Y₀ Y₁ : Type*} [Fintype Φ] [MeasurableSpace Y₀] [MeasurableSpace Y₁] [Fintype Y₁]
  [MeasurableSingletonClass Y₁] [DecidableEq Y₁]

/-- For finite spaces of fields with the counting measures: the operator that sends `f` to the
function `y ↦ ∑_{t φ = y} e^{iS(φ)} f(s φ)`, the sum over the fields with outgoing boundary
value `y`. -/
noncomputable def finitePushPull (s : Φ → Y₀) (t : Φ → Y₁) (S : Φ → ℂ) :
    Lp ℂ 2 (Measure.count : Measure Y₀) →ₗ[ℂ] Lp ℂ 2 (Measure.count : Measure Y₁) where
  toFun f := (MemLp.of_discrete (μ := Measure.count) (p := 2)
    (f := fun y => ∑ φ, if t φ = y then Complex.exp (Complex.I * S φ) * f (s φ) else 0)).toLp _
  map_add' f f' := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => ?_)
    have h := Measure.ae_count_iff.1 (Lp.coeFn_add f f')
    simp only [h, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs
    · rw [mul_add]
    · rw [add_zero]
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => ?_)
    have h := Measure.ae_count_iff.1 (Lp.coeFn_smul c f)
    simp only [h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    split_ifs
    · ring
    · rw [mul_zero]

/-- The values of the finite push-pull operator: a sum over the fibre of `t`. -/
theorem finitePushPull_apply (s : Φ → Y₀) (t : Φ → Y₁) (S : Φ → ℂ) (f : Y₀ → ℂ)
    (hf : MemLp f 2 (Measure.count : Measure Y₀)) (y : Y₁) :
    finitePushPull s t S (hf.toLp f) y =
      ∑ φ, if t φ = y then Complex.exp (Complex.I * S φ) * f (s φ) else 0 := by
  have h1 := Measure.ae_count_iff.1 (MemLp.coeFn_toLp (MemLp.of_discrete (μ := Measure.count)
    (p := 2) (f := fun y => ∑ φ, if t φ = y then Complex.exp (Complex.I * S φ) *
      (hf.toLp f) (s φ) else 0))) y
  have h2 := Measure.ae_count_iff.1 hf.coeFn_toLp
  refine h1.trans ?_
  simp only [h2]

/-- For finite spaces of fields with the counting measures, the quantization is the sum over
the fibres of `t` of the pull-back along `s` times `e^{iS}`: its matrix entry at `(y₁, y₀)` is
the sum of `e^{iS(φ)}` over the fields `φ` with boundary values `y₀` and `y₁`. -/
theorem isPushPullWithKernel_finitePushPull [MeasurableSpace Φ] [MeasurableSingletonClass Φ]
    [Fintype Y₀] [MeasurableSingletonClass Y₀] (s : Φ → Y₀) (t : Φ → Y₁) (S : Φ → ℂ) :
    IsPushPullWithKernel Measure.count Measure.count Measure.count s t S
      (finitePushPull s t S) := by
  rw [isPushPullWithKernel_iff_integral]
  intro f g hf hg
  refine ⟨MemLp.of_discrete.integrable one_le_two, ?_⟩
  rw [integral_fintype (MemLp.of_discrete.integrable one_le_two),
    integral_fintype (MemLp.of_discrete.integrable one_le_two)]
  simp only [finitePushPull_apply, Measure.real, Measure.count_singleton, ENNReal.toReal_one,
    one_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_eq_single (t φ)]
  · simp only [if_true]
    ring
  · intro y _ hy
    rw [if_neg (Ne.symm hy), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The Fourier transform on `ℤ/2`: for the two projections of `Bool × Bool` and the action
`S(a, b) = π a b`, the duality pairing, the quantization sends `f` to
`b ↦ f(0) + (-1)^b f(1)`. -/
theorem finitePushPull_fourier (f : Bool → ℂ) (hf : MemLp f 2 (Measure.count : Measure Bool))
    (b : Bool) :
    finitePushPull (Prod.fst : Bool × Bool → Bool) Prod.snd
        (fun p => if p.1 && p.2 then (Real.pi : ℂ) else 0) (hf.toLp f) b =
      f false + (if b then -1 else 1) * f true := by
  have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [finitePushPull_apply]
  cases b <;> simp [Fintype.sum_prod_type, hpi] <;> ring

/-- The Fourier transform on `ℤ/2` is the quantization of the correspondence
`Bool ← Bool × Bool → Bool` with the duality pairing as action. -/
theorem isPushPullWithKernel_fourier :
    IsPushPullWithKernel (Measure.count : Measure (Bool × Bool)) Measure.count Measure.count
      Prod.fst Prod.snd (fun p => if p.1 && p.2 then (Real.pi : ℂ) else 0)
      (finitePushPull Prod.fst Prod.snd (fun p => if p.1 && p.2 then (Real.pi : ℂ) else 0)) :=
  isPushPullWithKernel_finitePushPull _ _ _

end Finite

/-! ### A correspondence without quantization -/

section Evaluation

/-- The correspondence `ℝ ← pt → pt` that sends the point to `0 ∈ ℝ`, with Lebesgue measure on
`ℝ`, has no quantization: the right side `g(pt) f(0)` changes with the function `f` within its
class in `L²(ℝ)`. -/
theorem not_exists_isPushPullWithKernel_eval :
    ¬ ∃ Z : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] Lp ℂ 2 (Measure.dirac ()),
      IsPushPullWithKernel (Measure.dirac ()) (volume : Measure ℝ) (Measure.dirac ())
        (fun _ => (0 : ℝ)) id 0 Z := by
  rintro ⟨Z, hZ⟩
  have hae : Set.indicator {(0 : ℝ)} (fun _ => (1 : ℂ)) =ᵐ[volume] (0 : ℝ → ℂ) :=
    indicator_meas_zero Real.volume_singleton
  have hf1 : MemLp (0 : ℝ → ℂ) 2 (volume : Measure ℝ) := MemLp.zero
  have hf2 : MemLp (Set.indicator {(0 : ℝ)} (fun _ => (1 : ℂ))) 2 (volume : Measure ℝ) :=
    hf1.ae_eq hae.symm
  have hg : MemLp (fun _ : Unit => (1 : ℂ)) 2 (Measure.dirac ()) := memLp_const 1
  have h1 := (hZ _ _ hf1 hg).2
  have h2 := (hZ _ _ hf2 hg).2
  rw [MemLp.toLp_congr hf2 hf1 hae, h1, integral_dirac, integral_dirac] at h2
  simp at h2

end Evaluation

end MeasureTheory.PushPullWithKernelSanity
