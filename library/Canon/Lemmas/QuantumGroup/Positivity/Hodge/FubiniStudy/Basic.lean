/-
The Fubini–Study form of a holomorphic family of lines.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Levi
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The form `dd^c log ‖v‖²`

A holomorphic map `v` from `ℂ^d` to `ℂ^m` without zero has the form `dd^c log ‖v‖²`.  It depends
on the lines only, it is pulled back by holomorphic maps, it is invariant under `i`, it is
nonnegative on every complex line, and it vanishes on the line of `a` only if the derivative of
`v` along `a` is a multiple of the value of `v`.

* `HodgeRiemann.fsForm`: the form.
* `HodgeRiemann.fsForm_smul`: invariance under rescaling by a function without zero.
* `HodgeRiemann.top_pullback_fsForm`: the value on a line, a Lagrange identity.
-/

open Module Filter
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace HodgeRiemann

open Form

variable {d e : ℕ} {m : Type*} [Fintype m] {z : Fin d → ℂ}

/-- The square of the Hermitian norm. -/
def sumNormSq (w : m → ℂ) : ℝ := ∑ i, Complex.normSq (w i)

/-- The Hermitian product. -/
def hermitianPair (w u : m → ℂ) : ℂ := ∑ i, conj (w i) * u i

theorem sumNormSq_nonneg (w : m → ℂ) : 0 ≤ sumNormSq w :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem sumNormSq_pos {w : m → ℂ} (h : w ≠ 0) : 0 < sumNormSq w := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩

theorem sumNormSq_smul (c : ℂ) (w : m → ℂ) :
    sumNormSq (c • w) = Complex.normSq c * sumNormSq w := by
  simp [sumNormSq, Finset.mul_sum]

/-- The real part of the Hermitian product, a continuous bilinear map. -/
def rePair : (m → ℂ) →L[ℝ] (m → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap :
        ((m → ℂ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (m → ℂ) →L[ℝ] ℝ).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun w u => (hermitianPair w u).re)
        (fun w w' u => by simp [hermitianPair, add_mul, Finset.sum_add_distrib])
        (fun r w u => by
          simp only [hermitianPair, Complex.re_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Complex.real_smul]
          ring)
        (fun w u u' => by simp [hermitianPair, mul_add, Finset.sum_add_distrib])
        (fun r w u => by
          simp only [hermitianPair, Complex.re_sum, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Complex.real_smul]
          ring))

theorem rePair_apply (w u : m → ℂ) : rePair w u = (hermitianPair w u).re := rfl

theorem hermitianPair_self (w : m → ℂ) : hermitianPair w w = sumNormSq w := by
  simp [hermitianPair, sumNormSq, Complex.normSq_eq_conj_mul_self]

theorem conj_hermitianPair (w u : m → ℂ) : conj (hermitianPair w u) = hermitianPair u w := by
  simp [hermitianPair, mul_comm]

theorem rePair_comm (w u : m → ℂ) : rePair w u = rePair u w := by
  rw [rePair_apply, rePair_apply, ← conj_hermitianPair w u, Complex.conj_re]

theorem rePair_self (w : m → ℂ) : rePair w w = sumNormSq w := by
  simp [rePair_apply, hermitianPair_self]

theorem contDiff_sumNormSq {n : ℕ∞ω} : ContDiff ℝ n (sumNormSq : (m → ℂ) → ℝ) := by
  have h : (sumNormSq : (m → ℂ) → ℝ) = fun w => rePair w w :=
    funext fun w => (rePair_self w).symm
  rw [h]
  exact (rePair (m := m)).contDiff.clm_apply contDiff_id

theorem hasFDerivAt_sumNormSq (w : m → ℂ) :
    HasFDerivAt sumNormSq ((2 : ℝ) • rePair w) w := by
  have h : (sumNormSq : (m → ℂ) → ℝ) = fun w => rePair w w :=
    funext fun w => (rePair_self w).symm
  rw [h]
  refine ((rePair (m := m)).hasFDerivAt.clm_apply (hasFDerivAt_id w)).congr_fderiv ?_
  ext u
  simp [rePair_comm u w]
  ring

theorem fderiv_fderiv_log_sumNormSq {w : m → ℂ} (h : w ≠ 0) (u : m → ℂ) :
    fderiv ℝ (fderiv ℝ fun y : m → ℂ => Real.log (sumNormSq y)) w u u =
      2 * sumNormSq u / sumNormSq w - 4 * rePair w u ^ 2 / sumNormSq w ^ 2 := by
  have e : fderiv ℝ (fun y : m → ℂ => Real.log (sumNormSq y)) =ᶠ[𝓝 w]
      fun y => (sumNormSq y)⁻¹ • (2 : ℝ) • rePair y := by
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact ((hasFDerivAt_sumNormSq y).log (sumNormSq_pos hy).ne').fderiv
  have hq := (sumNormSq_pos h).ne'
  have hd : HasFDerivAt (fun y => (sumNormSq y)⁻¹ • (2 : ℝ) • rePair y) _ w :=
    ((hasDerivAt_inv hq).comp_hasFDerivAt w (hasFDerivAt_sumNormSq w)).fun_smul
      ((rePair (m := m)).hasFDerivAt.fun_const_smul (2 : ℝ))
  rw [e.fderiv_eq, hd.fderiv]
  simp [rePair_self]
  field_simp
  ring

/-- The Fubini–Study form of the lines of `v`. -/
def fsForm (v : (Fin d → ℂ) → (m → ℂ)) : (Fin d → ℂ) → Form d :=
  ddForm fun z => Real.log (sumNormSq (v z))

theorem contDiffAt_log_sumNormSq {n : ℕ∞ω} {w : m → ℂ} (h : w ≠ 0) :
    ContDiffAt ℝ n (fun y : m → ℂ => Real.log (sumNormSq y)) w :=
  contDiff_sumNormSq.contDiffAt.log (sumNormSq_pos h).ne'

theorem contDiffAt_potential {n : ℕ∞ω} {v : (Fin d → ℂ) → (m → ℂ)}
    (hv : ContDiffAt ℝ n v z) (h0 : v z ≠ 0) :
    ContDiffAt ℝ n (fun y => Real.log (sumNormSq (v y))) z :=
  ContDiffAt.comp z (g := fun w : m → ℂ => Real.log (sumNormSq w))
    (contDiffAt_log_sumNormSq h0) hv

theorem contDiffAt_fsForm {n : ℕ∞ω} {v : (Fin d → ℂ) → (m → ℂ)}
    (hv : ContDiffAt ℝ (n + 1 + 1) v z) (h0 : v z ≠ 0) : ContDiffAt ℝ n (fsForm v) z :=
  contDiffAt_ddForm (contDiffAt_potential hv h0)

theorem contDiff_fsForm {v : (Fin d → ℂ) → (m → ℂ)} (hv : ContDiff ℂ ∞ v)
    (h0 : ∀ y, v y ≠ 0) : ContDiff ℝ ∞ (fsForm v) :=
  contDiff_iff_contDiffAt.2 fun y =>
    contDiffAt_fsForm (by exact (hv.restrict_scalars ℝ).contDiffAt) (h0 y)

theorem fsForm_congr {v v' : (Fin d → ℂ) → (m → ℂ)} (h : v =ᶠ[𝓝 z] v') :
    fsForm v z = fsForm v' z :=
  ddForm_congr (h.mono fun y hy => by simp only [hy])

theorem fsForm_comp {v : (Fin e → ℂ) → (m → ℂ)} {f : (Fin d → ℂ) → (Fin e → ℂ)}
    (hv : ContDiffAt ℂ 2 v (f z)) (h0 : v (f z) ≠ 0) (hf : ContDiffAt ℂ 2 f z) :
    fsForm (v ∘ f) z = pullback (fderiv ℝ f z).toLinearMap (fsForm v (f z)) :=
  ddForm_comp (χ := fun y => Real.log (sumNormSq (v y)))
    (contDiffAt_potential (hv.restrict_scalars ℝ) h0) hf

theorem fsForm_smul {v : (Fin d → ℂ) → (m → ℂ)} {g : (Fin d → ℂ) → ℂ}
    (hv : ContDiffAt ℂ 2 v z) (h0 : v z ≠ 0) (hg : ContDiffAt ℂ 2 g z) (hg0 : g z ≠ 0) :
    fsForm (fun y => g y • v y) z = fsForm v z := by
  have hl : ContDiffAt ℝ 2 (fun y => Real.log (Complex.normSq (g y))) z := by
    have hn : ContDiff ℝ 2 Complex.normSq := by
      simp only [funext Complex.normSq_apply]
      exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
        (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
    exact (hn.contDiffAt.comp z (hg.restrict_scalars ℝ)).log (Complex.normSq_pos.2 hg0).ne'
  have e : (fun y => Real.log (sumNormSq (g y • v y))) =ᶠ[𝓝 z]
      fun y => Real.log (Complex.normSq (g y)) + Real.log (sumNormSq (v y)) := by
    filter_upwards [hg.continuousAt.eventually_ne hg0, hv.continuousAt.eventually_ne h0]
      with y hy hy'
    rw [sumNormSq_smul, Real.log_mul (Complex.normSq_pos.2 hy).ne' (sumNormSq_pos hy').ne']
  rw [fsForm, ddForm_congr e, ddForm_add hl (contDiffAt_potential (hv.restrict_scalars ℝ) h0),
    ddForm_log_normSq_eq_zero hg hg0, zero_add]
  rfl

theorem J_fsForm {v : (Fin d → ℂ) → (m → ℂ)} (hv : ContDiffAt ℝ 2 v z) (h0 : v z ≠ 0) :
    Form.J d (fsForm v z) = fsForm v z :=
  J_ddForm (contDiffAt_potential hv h0)

theorem fsForm_mem_gr {v : (Fin d → ℂ) → (m → ℂ)} (hv : ContDiffAt ℝ 2 v z) (h0 : v z ≠ 0) :
    fsForm v z ∈ gr d 2 :=
  ddForm_mem_gr (contDiffAt_potential hv h0)

/-- The Lagrange identity for the component of `u` orthogonal to `w`. -/
theorem sumNormSq_smul_sub (w u : m → ℂ) :
    sumNormSq ((sumNormSq w : ℂ) • u - hermitianPair w u • w) =
      sumNormSq w * (sumNormSq w * sumNormSq u - Complex.normSq (hermitianPair w u)) := by
  apply Complex.ofReal_injective
  have hq : conj (sumNormSq w : ℂ) = sumNormSq w := Complex.conj_ofReal _
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, ← hermitianPair_self ((sumNormSq w : ℂ) • u -
    hermitianPair w u • w), conj_hermitianPair, ← hermitianPair_self u]
  set q : ℂ := (sumNormSq w : ℂ) with hqdef
  set H := hermitianPair w u with hH
  have hK : conj H = hermitianPair u w := conj_hermitianPair w u
  have e : ∀ i, conj ((q • u - H • w) i) * (q • u - H • w) i =
      q * q * (conj (u i) * u i) - q * H * (conj (u i) * w i) -
        q * conj H * (conj (w i) * u i) + conj H * H * (conj (w i) * w i) := fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hq]
    ring
  rw [hermitianPair, Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hK]
  change q * q * hermitianPair u u - q * H * hermitianPair u w -
    q * hermitianPair u w * H + hermitianPair u w * H * hermitianPair w w = _
  rw [hermitianPair_self w, ← hqdef]
  ring

/-- The value on a complex line, for lines in `ℂ^e`. -/
theorem top_pullback_fsForm_fin {v : (Fin d → ℂ) → (Fin e → ℂ)} (hv : ContDiffAt ℂ 2 v z)
    (h0 : v z ≠ 0) (a : Fin d → ℂ) :
    top 1 (pullback ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) a ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (fsForm v z)) =
      4 * sumNormSq ((sumNormSq (v z) : ℂ) • fderiv ℝ v z a -
        hermitianPair (v z) (fderiv ℝ v z a) • v z) / sumNormSq (v z) ^ 3 := by
  have hχ : ContDiffAt ℝ 2 (fun y : Fin e → ℂ => Real.log (sumNormSq y)) (v z) :=
    contDiffAt_log_sumNormSq h0
  rw [show fsForm v z = ddForm ((fun y : Fin e → ℂ => Real.log (sumNormSq y)) ∘ v) z from rfl,
    ddForm_comp hχ hv, ddForm_eq_twoForm hχ, pullback_twoForm, pullback_twoForm, top_twoForm]
  have hI := fderiv_smul_I (hv.differentiableAt (by norm_num)) a
  simp only [LinearMap.compl₁₂_apply, leviBilin_apply, LinearMap.coe_restrictScalars,
    LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply, Function.eval,
    LinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.coe_coe, hI]
  set u := fderiv ℝ v z a with hu
  have hIu : Complex.I • Complex.I • u = -u := by simp [smul_smul]
  rw [hIu, map_neg, sumNormSq_smul_sub]
  simp only [neg_neg, sub_neg_eq_add, fderiv_fderiv_log_sumNormSq h0, Complex.normSq_apply,
    rePair_apply]
  have h1 : (hermitianPair (v z) (Complex.I • u)).re = -(hermitianPair (v z) u).im := by
    simp [hermitianPair, mul_left_comm _ Complex.I, ← Finset.mul_sum]
  have h2 : sumNormSq (Complex.I • u) = sumNormSq u := by simp [sumNormSq_smul]
  have hq := (sumNormSq_pos h0).ne'
  rw [h1, h2]
  field_simp
  ring

/-- The value on a complex line. -/
theorem top_pullback_fsForm {v : (Fin d → ℂ) → (m → ℂ)} (hv : ContDiffAt ℂ 2 v z)
    (h0 : v z ≠ 0) (a : Fin d → ℂ) :
    top 1 (pullback ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) a ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (fsForm v z)) =
      4 * sumNormSq ((sumNormSq (v z) : ℂ) • fderiv ℝ v z a -
        hermitianPair (v z) (fderiv ℝ v z a) • v z) / sumNormSq (v z) ^ 3 := by
  let E := Fintype.equivFin m
  let P : (m → ℂ) →L[ℂ] (Fin (Fintype.card m) → ℂ) :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (E.symm k)
  have hs : ∀ w, sumNormSq (P w) = sumNormSq w := fun w =>
    E.symm.sum_comp fun i => Complex.normSq (w i)
  have hh : ∀ w u, hermitianPair (P w) (P u) = hermitianPair w u := fun w u =>
    E.symm.sum_comp fun i => conj (w i) * u i
  have hP : fsForm v = fsForm (fun y => P (v y)) := by
    simp only [fsForm, hs]
  have h0' : P (v z) ≠ 0 := fun h => h0 <| by
    funext i
    simpa [P] using congrFun h (E i)
  have hd : fderiv ℝ (fun y => P (v y)) z a = P (fderiv ℝ v z a) := by
    rw [show fderiv ℝ (fun y => P (v y)) z = _ from ((P.restrictScalars ℝ).hasFDerivAt.comp z
      ((hv.restrict_scalars ℝ).differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  have hv' : ContDiffAt ℂ 2 (fun y => P (v y)) z := P.contDiff.contDiffAt.comp z hv
  rw [hP, top_pullback_fsForm_fin hv' h0', hd, hs, hh, ← map_smul P, ← map_smul P, ← map_sub P, hs]

theorem top_pullback_fsForm_nonneg {v : (Fin d → ℂ) → (m → ℂ)} (hv : ContDiffAt ℂ 2 v z)
    (h0 : v z ≠ 0) (a : Fin d → ℂ) :
    0 ≤ top 1 (pullback ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) a ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (fsForm v z)) := by
  rw [top_pullback_fsForm hv h0]
  exact div_nonneg (mul_nonneg (by norm_num) (sumNormSq_nonneg _))
    (pow_nonneg (sumNormSq_nonneg _) _)

theorem top_pullback_fsForm_pos {v : (Fin d → ℂ) → (m → ℂ)} (hv : ContDiffAt ℂ 2 v z)
    (h0 : v z ≠ 0) {a : Fin d → ℂ} (ha : ∀ c : ℂ, fderiv ℝ v z a ≠ c • v z) :
    0 < top 1 (pullback ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) a ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (fsForm v z)) := by
  rw [top_pullback_fsForm hv h0]
  refine div_pos (mul_pos (by norm_num) (sumNormSq_pos fun h => ?_))
    (pow_pos (sumNormSq_pos h0) _)
  refine ha ((sumNormSq (v z) : ℂ)⁻¹ * hermitianPair (v z) (fderiv ℝ v z a)) ?_
  rw [mul_smul, ← sub_eq_zero.1 h, inv_smul_smul₀]
  exact_mod_cast (sumNormSq_pos h0).ne'

end HodgeRiemann
