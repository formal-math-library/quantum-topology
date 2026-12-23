import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The differential of the argument of a complex function

For a function `f` to the nonzero complex numbers `Im (df / f)` is the differential of its
argument: it is additive on products, vanishes on real functions, and locally is exact.

## Main definitions

* `Canon.argDifferential`

## Main results

* `Canon.exists_localArg`
-/

noncomputable section

open Filter Complex
open scoped Manifold Topology ContDiff ComplexConjugate

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {f g : M → ℂ} {x : M}

variable (I) in
/-- The differential `Im (df / f)` of the argument of a complex function. -/
def argDifferential (f : M → ℂ) (x : M) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := ((show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v) / f x).im
  map_add' u v := by
    rw [← add_im, ← add_div]
    exact congrArg (fun c : ℂ => (c / f x).im) (map_add (mfderiv I 𝓘(ℝ, ℂ) f x) u v)
  map_smul' c v := by
    let L : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f x
    let w : E := v
    show (L (c • w) / f x).im = c * (L w / f x).im
    rw [map_smul, real_smul, mul_div_assoc, Complex.im_ofReal_mul]

theorem argDifferential_apply (v : TangentSpace I x) :
    argDifferential I f x v = ((show ℂ from mfderiv I 𝓘(ℝ, ℂ) f x v) / f x).im :=
  rfl

theorem argDifferential_congr (h : f =ᶠ[𝓝 x] g) (v : TangentSpace I x) :
    argDifferential I f x v = argDifferential I g x v := by
  rw [argDifferential_apply, argDifferential_apply, h.self_of_nhds]
  have e : (mfderiv I 𝓘(ℝ, ℂ) f x : E →L[ℝ] ℂ) = mfderiv I 𝓘(ℝ, ℂ) g x := h.mfderiv_eq
  let w : E := v
  exact congrArg (fun L : E →L[ℝ] ℂ => (L w / g x).im) e

/-- The argument of a composite is that of the outer function at the image vector. -/
theorem argDifferential_comp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N]
    [ChartedSpace H' N] {π : M → N} {F : N → ℂ} (hF : MDifferentiableAt J 𝓘(ℝ, ℂ) F (π x))
    (hπ : MDifferentiableAt I J π x) (v : TangentSpace I x) :
    argDifferential I (F ∘ π) x v = argDifferential J F (π x) (mfderiv I J π x v) := by
  rw [argDifferential_apply, argDifferential_apply, mfderiv_comp x hF hπ]
  rfl

theorem argDifferential_mul (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g x) (hf0 : f x ≠ 0) (hg0 : g x ≠ 0)
    (v : TangentSpace I x) :
    argDifferential I (fun y => f y * g y) x v =
      argDifferential I f x v + argDifferential I g x v := by
  set F : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f x
  set G : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) g x
  have h := (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv
  rw [argDifferential_apply, argDifferential_apply, argDifferential_apply, ← add_im]
  show ((show ℂ from mfderiv I 𝓘(ℝ, ℂ) (f * g) x v) / (f x * g x)).im = (F v / f x + G v / g x).im
  rw [h]
  show ((f x * G v + g x * F v) / (f x * g x)).im = _
  congr 1
  field_simp
  ring

/-- Real functions have constant argument. -/
theorem argDifferential_ofReal {r : M → ℝ} (hr : MDifferentiableAt I 𝓘(ℝ, ℝ) r x)
    (v : TangentSpace I x) : argDifferential I (fun y => (r y : ℂ)) x v = 0 := by
  have h := (ofRealCLM.hasMFDerivAt (x := r x)).comp x hr.hasMFDerivAt
  rw [argDifferential_apply, show (fun y => (r y : ℂ)) = ofRealCLM ∘ r from rfl, h.mfderiv]
  let R : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) r x
  let w : E := v
  show (((R w : ℝ) : ℂ) / (r x : ℂ)).im = 0
  rw [← ofReal_div, ofReal_im]

theorem argDifferential_zpow (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) (hf0 : f x ≠ 0) (k : ℤ)
    (v : TangentSpace I x) :
    argDifferential I (fun y => f y ^ k) x v = k * argDifferential I f x v := by
  set F : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f x
  have hd := (hasDerivAt_zpow k (f x) (Or.inl hf0)).complexToReal_fderiv
  have h := (hd.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  rw [argDifferential_apply, argDifferential_apply,
    show (fun y => f y ^ k) = (fun z : ℂ => z ^ k) ∘ f from rfl, h]
  show (((k : ℂ) * f x ^ (k - 1)) * F v / f x ^ k).im = k * (F v / f x).im
  rw [show ((k : ℂ) * f x ^ (k - 1)) * F v / f x ^ k = (k : ℂ) * (F v / f x) by
    rw [zpow_sub_one₀ hf0]
    field_simp [zpow_ne_zero k hf0]]
  simp

/-- A function to the circle has locally a smooth argument, with this differential. -/
theorem exists_localArg {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U)
    (h1 : ∀ y ∈ U, ‖f y‖ = 1) (hx : x ∈ U) :
    ∃ (V : Set M) (a : M → ℝ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ a V ∧
      ∀ y ∈ V, f y = Complex.exp (a y * Complex.I) ∧
        ∀ v, mfderiv I 𝓘(ℝ, ℝ) a y v = argDifferential I f y v := by
  set c : ℂ := conj (f x)
  have hc : f x * c = 1 := by rw [mul_conj, normSq_eq_norm_sq, h1 x hx]; simp
  refine ⟨U ∩ (fun y => f y * c) ⁻¹' slitPlane,
    fun y => (Complex.log (f y * c)).im + (f x).arg,
    (hf.continuousOn.mul continuousOn_const).isOpen_inter_preimage hU isOpen_slitPlane,
    ⟨hx, by simp [hc]⟩, Set.inter_subset_left, fun y hy => ?_, fun y hy => ?_⟩
  · have hy' : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y := hf.contMDiffAt (hU.mem_nhds hy.1)
    have hmul : ContDiffAt ℝ ∞ (fun z : ℂ => z * c) (f y) := contDiffAt_id.mul contDiffAt_const
    have hlog : ContDiffAt ℝ ∞ Complex.log (f y * c) := (contDiffAt_log hy.2).restrict_scalars ℝ
    have hl : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log (z * c)).im + (f x).arg) (f y) :=
      (imCLM.contDiff.contDiffAt.comp (f y) (hlog.comp (f y) hmul)).add contDiffAt_const
    exact (hl.contMDiffAt.comp y hy').contMDiffWithinAt
  · have hne : f y ≠ 0 := fun h => by simpa [h] using h1 y hy.1
    have hn : ‖f y * c‖ = 1 := by rw [norm_mul, Complex.norm_conj, h1 y hy.1, h1 x hx, one_mul]
    refine ⟨?_, fun v => ?_⟩
    · have e1 := norm_mul_exp_arg_mul_I (f y * c)
      have e2 := norm_mul_exp_arg_mul_I (f x)
      rw [hn, ofReal_one, one_mul] at e1
      rw [h1 x hx, ofReal_one, one_mul] at e2
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, log_im, e1, e2, mul_assoc,
        mul_comm c, hc, mul_one]
    · have hd : HasFDerivAt (fun z : ℂ => (Complex.log (z * c)).im + (f x).arg)
          (imCLM.comp (((f y * c)⁻¹ * c) • (1 : ℂ →L[ℝ] ℂ))) (f y) := by
        have h0 := ((hasDerivAt_id (f y)).mul_const c).clog hy.2
        refine ((imCLM.hasFDerivAt.comp (f y)
          (h0.complexToReal_fderiv.congr_fderiv ?_)).add_const _)
        ext w; simp [div_eq_inv_mul, mul_comm]
      have hm : MDifferentiableAt I 𝓘(ℝ, ℂ) f y :=
        (hf.contMDiffAt (hU.mem_nhds hy.1)).mdifferentiableAt (by simp)
      have h := (hd.hasMFDerivAt.comp y hm.hasMFDerivAt).mfderiv
      rw [show (fun y => (Complex.log (f y * c)).im + (f x).arg) =
        (fun z : ℂ => (Complex.log (z * c)).im + (f x).arg) ∘ f from rfl, h, argDifferential_apply]
      show (((f y * c)⁻¹ * c) * (show ℂ from mfderiv I 𝓘(ℝ, ℂ) f y v)).im = _
      congr 1
      have hc0 : c ≠ 0 := fun h => by simp [h] at hc
      field_simp

end Canon

end
