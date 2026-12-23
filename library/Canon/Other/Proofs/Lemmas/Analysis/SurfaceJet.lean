import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Analysis.PolynomialInterpolation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The jet of a parametrised surface that its slices see

For a germ of a surface `f (τ, t)` at the origin: the value, both first and all three second
partial derivatives, and the third derivative along the second axis.

## Main definitions

* `Canon.surfaceJet`: these seven vectors.

## Main results

* `Canon.SurfaceJet.exists_weighted_surfaceJet_eq`:
  they are prescribed by a weighted polynomial pulled back along an immersion.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : ℝ × ℝ → E} {u : ℝ × ℝ}

/-- The derivatives at the origin of a parametrised surface that its slices see. -/
def surfaceJet (f : ℝ × ℝ → E) : Fin 7 → E :=
  ![f 0, partialParam f 0, partialTime f 0, partialParam (partialParam f) 0,
    partialTime (partialParam f) 0, partialTime (partialTime f) 0,
    partialParam (partialParam (partialParam f)) 0]

namespace SurfaceJet

/-! ### Germs -/

/-- The parameter derivative depends on the germ only. -/
lemma eventuallyEq_partialParam (h : f =ᶠ[𝓝 u] g) : partialParam f =ᶠ[𝓝 u] partialParam g :=
  h.eventuallyEq_nhds.mono fun y hy => by simp [partialParam, hy.fderiv_eq]

/-- The time derivative depends on the germ only. -/
lemma eventuallyEq_partialTime (h : f =ᶠ[𝓝 u] g) : partialTime f =ᶠ[𝓝 u] partialTime g :=
  h.eventuallyEq_nhds.mono fun y hy => by simp [partialTime, hy.fderiv_eq]

/-- The parameter derivative of a germ is a germ of the same kind. -/
lemma contDiffAt_partialParam (hf : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (partialParam f) u :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- The time derivative of a germ is a germ of the same kind. -/
lemma contDiffAt_partialTime (hf : ContDiffAt ℝ ∞ f u) : ContDiffAt ℝ ∞ (partialTime f) u :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- A germ is differentiable near its point. -/
lemma eventually_differentiableAt (hf : ContDiffAt ℝ ∞ f u) :
    ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
    h.differentiableAt (by simp)

/-- Linear maps commute with the parameter derivative. -/
lemma eventuallyEq_partialParam_clm (L : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f u) :
    partialParam (fun y => L (f y)) =ᶠ[𝓝 u] fun y => L (partialParam f y) :=
  (eventually_differentiableAt hf).mono fun _ hy => partialParam_clm L hy

/-- Linear maps commute with the time derivative. -/
lemma eventuallyEq_partialTime_clm (L : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f u) :
    partialTime (fun y => L (f y)) =ᶠ[𝓝 u] fun y => L (partialTime f y) :=
  (eventually_differentiableAt hf).mono fun y hy => by
    simp [partialTime, fderiv_fun_comp y L.differentiableAt hy]

/-- Linear maps commute with the jet. -/
lemma surfaceJet_clm (L : E →L[ℝ] F) (hf : ContDiffAt ℝ ∞ f 0) :
    surfaceJet (fun y => L (f y)) = fun i => L (surfaceJet f i) := by
  have hp := eventuallyEq_partialParam_clm L hf
  have ht := eventuallyEq_partialTime_clm L hf
  have hf' := contDiffAt_partialParam hf
  have hpp := (eventuallyEq_partialParam hp).trans (eventuallyEq_partialParam_clm L hf')
  have htp := (eventuallyEq_partialTime hp).trans (eventuallyEq_partialTime_clm L hf')
  have htt := (eventuallyEq_partialTime ht).trans
    (eventuallyEq_partialTime_clm L (contDiffAt_partialTime hf))
  have hppp := (eventuallyEq_partialParam hpp).trans
    (eventuallyEq_partialParam_clm L (contDiffAt_partialParam hf'))
  funext i
  fin_cases i
  exacts [rfl, hp.self_of_nhds, ht.self_of_nhds, hpp.self_of_nhds, htp.self_of_nhds,
    htt.self_of_nhds, hppp.self_of_nhds]

/-- Parameter derivatives of sums. -/
lemma eventuallyEq_partialParam_add (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    partialParam (fun y => f y + g y) =ᶠ[𝓝 u] fun y => partialParam f y + partialParam g y :=
  ((eventually_differentiableAt hf).and (eventually_differentiableAt hg)).mono fun y hy => by
    simp [partialParam, fderiv_fun_add hy.1 hy.2]

/-- Time derivatives of sums. -/
lemma eventuallyEq_partialTime_add (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    partialTime (fun y => f y + g y) =ᶠ[𝓝 u] fun y => partialTime f y + partialTime g y :=
  ((eventually_differentiableAt hf).and (eventually_differentiableAt hg)).mono fun y hy => by
    simp [partialTime, fderiv_fun_add hy.1 hy.2]

/-- The parameter derivative at a point of a sum. -/
lemma partialParam_add (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    partialParam (fun y => f y + g y) u = partialParam f u + partialParam g u :=
  (eventuallyEq_partialParam_add hf hg).self_of_nhds

/-- The time derivative at a point of a sum. -/
lemma partialTime_add (hf : ContDiffAt ℝ ∞ f u) (hg : ContDiffAt ℝ ∞ g u) :
    partialTime (fun y => f y + g y) u = partialTime f u + partialTime g u :=
  (eventuallyEq_partialTime_add hf hg).self_of_nhds

/-- The jet of a sum. -/
lemma surfaceJet_add (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    surfaceJet (fun y => f y + g y) = surfaceJet f + surfaceJet g := by
  have hp := eventuallyEq_partialParam_add hf hg
  have ht := eventuallyEq_partialTime_add hf hg
  have hf' := contDiffAt_partialParam hf
  have hg' := contDiffAt_partialParam hg
  have hpp := (eventuallyEq_partialParam hp).trans (eventuallyEq_partialParam_add hf' hg')
  have htp := (eventuallyEq_partialTime hp).trans (eventuallyEq_partialTime_add hf' hg')
  have htt := (eventuallyEq_partialTime ht).trans
    (eventuallyEq_partialTime_add (contDiffAt_partialTime hf) (contDiffAt_partialTime hg))
  have hppp := (eventuallyEq_partialParam hpp).trans
    (eventuallyEq_partialParam_add (contDiffAt_partialParam hf') (contDiffAt_partialParam hg'))
  funext i
  fin_cases i
  exacts [rfl, hp.self_of_nhds, ht.self_of_nhds, hpp.self_of_nhds, htp.self_of_nhds,
    htt.self_of_nhds, hppp.self_of_nhds]

/-! ### Real functions -/

variable {a b : ℝ × ℝ → ℝ}

/-- The parameter derivative of a product. -/
lemma eventuallyEq_partialParam_mul (ha : ContDiffAt ℝ ∞ a u) (hb : ContDiffAt ℝ ∞ b u) :
    partialParam (fun y => a y * b y) =ᶠ[𝓝 u]
      fun y => partialParam a y * b y + a y * partialParam b y :=
  ((eventually_differentiableAt ha).and (eventually_differentiableAt hb)).mono fun y hy => by
    simp [partialParam, fderiv_fun_mul hy.1 hy.2]
    ring

/-- The time derivative of a product. -/
lemma eventuallyEq_partialTime_mul (ha : ContDiffAt ℝ ∞ a u) (hb : ContDiffAt ℝ ∞ b u) :
    partialTime (fun y => a y * b y) =ᶠ[𝓝 u]
      fun y => partialTime a y * b y + a y * partialTime b y :=
  ((eventually_differentiableAt ha).and (eventually_differentiableAt hb)).mono fun y hy => by
    simp [partialTime, fderiv_fun_mul hy.1 hy.2]
    ring

/-- The parameter derivative at a point of a product. -/
lemma partialParam_mul (ha : ContDiffAt ℝ ∞ a u) (hb : ContDiffAt ℝ ∞ b u) :
    partialParam (fun y => a y * b y) u = partialParam a u * b u + a u * partialParam b u :=
  (eventuallyEq_partialParam_mul ha hb).self_of_nhds

/-- The time derivative at a point of a product. -/
lemma partialTime_mul (ha : ContDiffAt ℝ ∞ a u) (hb : ContDiffAt ℝ ∞ b u) :
    partialTime (fun y => a y * b y) u = partialTime a u * b u + a u * partialTime b u :=
  (eventuallyEq_partialTime_mul ha hb).self_of_nhds

/-- The second derivatives of a product of a function with two functions that vanish. -/
lemma surfaceJet_mul_mul {w : ℝ × ℝ → ℝ} (hw : ContDiffAt ℝ ∞ w 0) (ha : ContDiffAt ℝ ∞ a 0)
    (hb : ContDiffAt ℝ ∞ b 0) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    let J := surfaceJet fun y => w y * (a y * b y)
    J 0 = 0 ∧ J 1 = 0 ∧ J 2 = 0 ∧ J 3 = 2 * w 0 * partialParam a 0 * partialParam b 0 ∧
      J 4 = w 0 * (partialTime a 0 * partialParam b 0 + partialParam a 0 * partialTime b 0) ∧
      J 5 = 2 * w 0 * partialTime a 0 * partialTime b 0 := by
  have hab := ha.mul hb
  have ha' := contDiffAt_partialParam ha
  have hb' := contDiffAt_partialParam hb
  have ha'' := contDiffAt_partialTime ha
  have hb'' := contDiffAt_partialTime hb
  have hp : partialParam (fun y => w y * (a y * b y)) =ᶠ[𝓝 0] fun y =>
      partialParam w y * (a y * b y) + w y * (partialParam a y * b y + a y * partialParam b y) := by
    filter_upwards [eventuallyEq_partialParam_mul hw hab, eventuallyEq_partialParam_mul ha hb]
      with y h₁ h₂
    rw [h₁, h₂]
  have ht : partialTime (fun y => w y * (a y * b y)) =ᶠ[𝓝 0] fun y =>
      partialTime w y * (a y * b y) + w y * (partialTime a y * b y + a y * partialTime b y) := by
    filter_upwards [eventuallyEq_partialTime_mul hw hab, eventuallyEq_partialTime_mul ha hb]
      with y h₁ h₂
    rw [h₁, h₂]
  have h1 := (contDiffAt_partialParam hw).mul hab
  have h2 := hw.mul ((ha'.mul hb).add (ha.mul hb'))
  have h1t := (contDiffAt_partialTime hw).mul hab
  have h2t := hw.mul ((ha''.mul hb).add (ha.mul hb''))
  simp only [surfaceJet, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by simp [ha0], by rw [hp.self_of_nhds]; simp [ha0, hb0],
    by rw [ht.self_of_nhds]; simp [ha0, hb0], ?_, ?_, ?_⟩
  · rw [(eventuallyEq_partialParam hp).self_of_nhds,
      partialParam_add h1 h2,
      partialParam_mul (contDiffAt_partialParam hw) hab, partialParam_mul ha hb,
      partialParam_mul hw ((ha'.mul hb).add (ha.mul hb')),
      partialParam_add (ha'.mul hb) (ha.mul hb'),
      partialParam_mul ha' hb, partialParam_mul ha hb']
    simp only [ha0, hb0, mul_zero, zero_mul, zero_add, add_zero]
    ring
  · rw [(eventuallyEq_partialTime hp).self_of_nhds,
      partialTime_add h1 h2,
      partialTime_mul (contDiffAt_partialParam hw) hab, partialTime_mul ha hb,
      partialTime_mul hw ((ha'.mul hb).add (ha.mul hb')),
      partialTime_add (ha'.mul hb) (ha.mul hb'),
      partialTime_mul ha' hb, partialTime_mul ha hb']
    simp only [ha0, hb0, mul_zero, zero_mul, zero_add, add_zero]
    ring
  · rw [(eventuallyEq_partialTime ht).self_of_nhds,
      partialTime_add h1t h2t,
      partialTime_mul (contDiffAt_partialTime hw) hab, partialTime_mul ha hb,
      partialTime_mul hw ((ha''.mul hb).add (ha.mul hb'')),
      partialTime_add (ha''.mul hb) (ha.mul hb''),
      partialTime_mul ha'' hb, partialTime_mul ha hb'']
    simp only [ha0, hb0, mul_zero, zero_mul, zero_add, add_zero]
    ring

/-- The parameter derivative of a multiple of a function that vanishes. -/
lemma partialParam_mul_of_eq_zero (ha : ContDiffAt ℝ ∞ a u) (hb : ContDiffAt ℝ ∞ b u)
    (hb0 : b u = 0) : partialParam (fun y => a y * b y) u = a u * partialParam b u := by
  simp [partialParam_mul ha hb, hb0]

/-- The third parameter derivative of a multiple of a cube. -/
lemma surfaceJet_mul_cube {w : ℝ × ℝ → ℝ} (hw : ContDiffAt ℝ ∞ w 0) (hb : ContDiffAt ℝ ∞ b 0)
    (hb0 : b 0 = 0) :
    surfaceJet (fun y => w y * (b y * (b y * b y))) 6 = 6 * w 0 * partialParam b 0 ^ 3 := by
  have hb' := contDiffAt_partialParam hb
  set W₁ := fun y => partialParam w y * b y + 3 * w y * partialParam b y with hW₁
  have hW₁s : ContDiffAt ℝ ∞ W₁ 0 :=
    ((contDiffAt_partialParam hw).mul hb).add ((contDiffAt_const.mul hw).mul hb')
  have e₁ : partialParam (fun y => w y * (b y * (b y * b y))) =ᶠ[𝓝 0]
      fun y => W₁ y * (b y * b y) := by
    filter_upwards [eventuallyEq_partialParam_mul hw (hb.mul (hb.mul hb)),
      eventuallyEq_partialParam_mul hb (hb.mul hb), eventuallyEq_partialParam_mul hb hb]
      with y h₁ h₂ h₃
    rw [h₁, h₂, h₃, hW₁]
    ring
  set W₂ := fun y => partialParam W₁ y * b y + 2 * W₁ y * partialParam b y with hW₂
  have hW₂s : ContDiffAt ℝ ∞ W₂ 0 :=
    ((contDiffAt_partialParam hW₁s).mul hb).add ((contDiffAt_const.mul hW₁s).mul hb')
  have e₂ : partialParam (fun y => W₁ y * (b y * b y)) =ᶠ[𝓝 0] fun y => W₂ y * b y := by
    filter_upwards [eventuallyEq_partialParam_mul hW₁s (hb.mul hb),
      eventuallyEq_partialParam_mul hb hb] with y h₁ h₂
    rw [h₁, h₂, hW₂]
    ring
  show partialParam (partialParam (partialParam _)) 0 = _
  rw [(eventuallyEq_partialParam ((eventuallyEq_partialParam e₁).trans e₂)).self_of_nhds,
    partialParam_mul_of_eq_zero hW₂s hb hb0]
  simp [W₁, W₂, hb0]
  ring

/-- Functions that vanish to order four have jet zero. -/
lemma surfaceJet_eq_zero_of_vanishesToOrder {n : ℕ} (hn : 4 ≤ n)
    (h : VanishesToOrder n a 0) : surfaceJet a = 0 := by
  have e : ∀ {k : ℕ} {c : ℝ × ℝ → ℝ} (v : ℝ × ℝ), VanishesToOrder (k + 1) c 0 →
      VanishesToOrder k (fun y => fderiv ℝ c y v) 0 := fun {k c} v hc => by
    refine ⟨(hc.1.fderiv_right (by simp)).clm_apply contDiffAt_const, fun j hj => ?_⟩
    rw [show (fun y => fderiv ℝ c y v) = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ c from rfl,
      (ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
        ((hc.1.fderiv_right (m := j) (mod_cast le_top))) le_rfl]
    have hz : iteratedFDeriv ℝ j (fderiv ℝ c) 0 = 0 := by
      refine ContinuousMultilinearMap.ext fun m => ContinuousLinearMap.ext fun x => ?_
      have := congrArg (fun T => T (Fin.snoc m x)) (hc.2 (j + 1) (Nat.succ_lt_succ hj))
      simpa [iteratedFDeriv_succ_apply_right] using this
    ext m
    simp [hz]
  have h4 := h.mono hn
  have hp : VanishesToOrder 3 (partialParam a) 0 := e (0, 1) h4
  have ht : VanishesToOrder 3 (partialTime a) 0 := e (1, 0) h4
  have hpp : VanishesToOrder 2 (partialParam (partialParam a)) 0 := e (0, 1) hp
  have hppp : VanishesToOrder 1 (partialParam (partialParam (partialParam a))) 0 := e (0, 1) hpp
  funext i
  fin_cases i
  exacts [h4.apply_eq_zero (by norm_num), hp.apply_eq_zero (by norm_num),
    ht.apply_eq_zero (by norm_num), hpp.apply_eq_zero (by norm_num),
    (e (k := 2) (1, 0) hp).apply_eq_zero (by norm_num),
    (e (k := 2) (1, 0) ht).apply_eq_zero (by norm_num), hppp.apply_eq_zero (by norm_num)]

/-- The jet of a multiple. -/
lemma surfaceJet_const_mul (k : ℝ) (ha : ContDiffAt ℝ ∞ a 0) :
    surfaceJet (fun y => k * a y) = k • surfaceJet a := by
  simpa [Pi.smul_def] using surfaceJet_clm (k • ContinuousLinearMap.id ℝ ℝ) ha

/-- Pulled back along an immersion, weighted polynomials of degree at most three have every
jet. -/
theorem exists_weighted_surfaceJet_eq [FiniteDimensional ℝ E] (hf : ContDiffAt ℝ ∞ f 0)
    (hinj : Function.Injective (fderiv ℝ f 0)) {w : E → ℝ} (hw : ContDiffAt ℝ ∞ w (f 0))
    (hw0 : w (f 0) ≠ 0) (c : Fin 7 → ℝ) :
    ∃ q ∈ polyFunctions E 3, surfaceJet (fun y => w (f y) * q (f y)) = c := by
  obtain ⟨π₀, hπ₀⟩ :=
    (fderiv ℝ f 0).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
  let π : E →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ z, π (fderiv ℝ f 0 z) = z := fun z => LinearMap.congr_fun hπ₀ z
  let α : E → ℝ := fun x => (π x).1 - (π (f 0)).1
  let β : E → ℝ := fun x => (π x).2 - (π (f 0)).2
  have hα : α ∈ polyFunctions E 1 := Submodule.sub_mem _
    (polyFunctions.linear_mem ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp π))
    (polyFunctions.const_mem _ 1)
  have hβ : β ∈ polyFunctions E 1 := Submodule.sub_mem _
    (polyFunctions.linear_mem ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp π))
    (polyFunctions.const_mem _ 1)
  let A : ℝ × ℝ → ℝ := fun y => α (f y)
  let B : ℝ × ℝ → ℝ := fun y => β (f y)
  let W : ℝ × ℝ → ℝ := fun y => w (f y)
  have hA : ContDiffAt ℝ ∞ A 0 := (polyFunctions.contDiff hα).contDiffAt.comp 0 hf
  have hB : ContDiffAt ℝ ∞ B 0 := (polyFunctions.contDiff hβ).contDiffAt.comp 0 hf
  have hW : ContDiffAt ℝ ∞ W 0 := hw.comp 0 hf
  have hA0 : A 0 = 0 := sub_self _
  have hB0 : B 0 = 0 := sub_self _
  have hd : DifferentiableAt ℝ f 0 := hf.differentiableAt (by simp)
  have hAd : ∀ z, fderiv ℝ A 0 z = z.1 := fun z => by
    have h := ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp π).hasFDerivAt.comp (0 : ℝ × ℝ)
      hd.hasFDerivAt).sub_const ((π (f 0)).1)).fderiv
    exact (DFunLike.congr_fun h z).trans (congrArg Prod.fst (hπ z))
  have hBd : ∀ z, fderiv ℝ B 0 z = z.2 := fun z => by
    have h := ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp π).hasFDerivAt.comp (0 : ℝ × ℝ)
      hd.hasFDerivAt).sub_const ((π (f 0)).2)).fderiv
    exact (DFunLike.congr_fun h z).trans (congrArg Prod.snd (hπ z))
  have hA1 : partialParam A 0 = 0 := hAd _
  have hA2 : partialTime A 0 = 1 := hAd _
  have hB1 : partialParam B 0 = 1 := hBd _
  have hB2 : partialTime B 0 = 0 := hBd _
  -- the jets of the seven weighted monomials
  have hb1 : surfaceJet (fun y => W y * B y) 0 = 0 ∧ surfaceJet (fun y => W y * B y) 1 = W 0 ∧
      surfaceJet (fun y => W y * B y) 2 = 0 := by
    simp [surfaceJet, partialParam_mul hW hB, partialTime_mul hW hB, hB0, hB1, hB2]
  have ha1 : surfaceJet (fun y => W y * A y) 0 = 0 ∧ surfaceJet (fun y => W y * A y) 1 = 0 ∧
      surfaceJet (fun y => W y * A y) 2 = W 0 := by
    simp [surfaceJet, partialParam_mul hW hA, partialTime_mul hW hA, hA0, hA1, hA2]
  have hbb := surfaceJet_mul_mul hW hB hB hB0 hB0
  have hab := surfaceJet_mul_mul hW hA hB hA0 hB0
  have haa := surfaceJet_mul_mul hW hA hA hA0 hA0
  have hbbb := surfaceJet_mul_mul hW hB (hB.mul hB) hB0 (by simp [hB0])
  have h6 := surfaceJet_mul_cube hW hB hB0
  simp only [hA1, hA2, hB1, hB2, hB0, mul_zero, mul_one, add_zero,
    one_pow, partialParam_mul hB hB, partialTime_mul hB hB] at hbb hab haa hbbb h6
  obtain ⟨hb10, hb11, hb12⟩ := hb1
  obtain ⟨ha10, ha11, ha12⟩ := ha1
  obtain ⟨hbb0, hbb1, hbb2, hbb3, hbb4, hbb5⟩ := hbb
  obtain ⟨hab0, hab1, hab2, hab3, hab4, hab5⟩ := hab
  obtain ⟨haa0, haa1, haa2, haa3, haa4, haa5⟩ := haa
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩ := hbbb
  -- the coefficients, level by level
  set M₀ := surfaceJet W
  set M₁ := surfaceJet fun y => W y * B y
  set M₂ := surfaceJet fun y => W y * A y
  set M₃ := surfaceJet fun y => W y * (B y * B y)
  set M₄ := surfaceJet fun y => W y * (A y * B y)
  set M₅ := surfaceJet fun y => W y * (A y * A y)
  set M₆ := surfaceJet fun y => W y * (B y * (B y * B y))
  let k₀ := c 0 / W 0
  let k₁ := (c 1 - k₀ * M₀ 1) / W 0
  let k₂ := (c 2 - k₀ * M₀ 2) / W 0
  let r : Fin 7 → ℝ := fun i => c i - k₀ * M₀ i - k₁ * M₁ i - k₂ * M₂ i
  let k₃ := r 3 / (2 * W 0)
  let k₄ := r 4 / W 0
  let k₅ := r 5 / (2 * W 0)
  let k₆ := (r 6 - k₃ * M₃ 6 - k₄ * M₄ 6 - k₅ * M₅ 6) / (6 * W 0)
  refine ⟨(fun _ : E => k₀) + k₁ • β + k₂ • α + k₃ • (β * β) + k₄ • (α * β) + k₅ • (α * α) +
    k₆ • (β * (β * β)), ?_, ?_⟩
  · have h2 : 1 + 1 ≤ 3 := by norm_num
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (polyFunctions.const_mem _ 3) ?_) ?_) ?_) ?_) ?_) ?_
    all_goals refine Submodule.smul_mem _ _ ?_
    exacts [polyFunctions.mono (by norm_num) hβ, polyFunctions.mono (by norm_num) hα,
      polyFunctions.mono h2 (polyFunctions.mul_mem hβ hβ),
      polyFunctions.mono h2 (polyFunctions.mul_mem hα hβ),
      polyFunctions.mono h2 (polyFunctions.mul_mem hα hα),
      polyFunctions.mul_mem hβ (polyFunctions.mul_mem hβ hβ)]
  have hfun : (fun y => w (f y) * ((fun _ : E => k₀) + k₁ • β + k₂ • α + k₃ • (β * β) + k₄ •
    (α * β) +
      k₅ • (α * α) + k₆ • (β * (β * β))) (f y)) = fun y => k₀ * W y + k₁ * (W y * B y) +
        k₂ * (W y * A y) + k₃ * (W y * (B y * B y)) + k₄ * (W y * (A y * B y)) +
        k₅ * (W y * (A y * A y)) + k₆ * (W y * (B y * (B y * B y))) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, W, A, B]
    ring
  have s₁ := hW.mul hB
  have s₂ := hW.mul hA
  have s₃ := hW.mul (hB.mul hB)
  have s₄ := hW.mul (hA.mul hB)
  have s₅ := hW.mul (hA.mul hA)
  have s₆ := hW.mul (hB.mul (hB.mul hB))
  have t : ∀ {g : ℝ × ℝ → ℝ} (k : ℝ), ContDiffAt ℝ ∞ g 0 → ContDiffAt ℝ ∞ (fun y => k * g y) 0 :=
    fun k h => contDiffAt_const.mul h
  have u₁ := (t k₀ hW).add (t k₁ s₁)
  have u₂ := u₁.add (t k₂ s₂)
  have u₃ := u₂.add (t k₃ s₃)
  have u₄ := u₃.add (t k₄ s₄)
  have u₅ := u₄.add (t k₅ s₅)
  rw [hfun, surfaceJet_add u₅ (t k₆ s₆), surfaceJet_add u₄ (t k₅ s₅), surfaceJet_add u₃ (t k₄ s₄),
    surfaceJet_add u₂ (t k₃ s₃), surfaceJet_add u₁ (t k₂ s₂), surfaceJet_add (t k₀ hW) (t k₁ s₁)]
  simp only [surfaceJet_const_mul _ hW, surfaceJet_const_mul _ s₁, surfaceJet_const_mul _ s₂,
    surfaceJet_const_mul _ s₃, surfaceJet_const_mul _ s₄, surfaceJet_const_mul _ s₅,
    surfaceJet_const_mul _ s₆]
  change k₀ • M₀ + k₁ • M₁ + k₂ • M₂ + k₃ • M₃ + k₄ • M₄ + k₅ • M₅ + k₆ • M₆ = c
  have hM₀ : M₀ 0 = W 0 := rfl
  have hW0 : W 0 ≠ 0 := hw0
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp [k₀, k₁, k₂, k₃, k₄, k₅, k₆, r, hM₀, hb10, hb11, hb12, ha10,
      ha11, ha12, hbb0, hbb1, hbb2, hbb3, hbb4, hbb5, hab0, hab1, hab2, hab3, hab4, hab5, haa0,
      haa1, haa2, haa3, haa4, haa5, hc0, hc1, hc2, hc3, hc4, hc5, h6] <;>
    field_simp <;> ring

end SurfaceJet

end Canon

end
