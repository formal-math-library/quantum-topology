/-
Smaller spaces of residual fields hold the same fields up to gauge.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.HedgehogReduction

/-!
# Smaller spaces of residual fields and gauge

Two spaces of residual fields are two choices of backgrounds in one space of fields, the forms on
the manifold.  A matrix exhibits one of them as a smaller space inside the other exactly if it is
the orthogonal section of a hedgehog fibration and changes the fields, as forms, by a gauge
variation only.

## Main definitions

* `QuantisationTheory.BVBFV.gaugeVariation`: the variation `d (h a) + h (D a)` of the form of `a`.
* `QuantisationTheory.BVBFV.AgreeUpToGauge`: residual fields and their images are the same fields.

## Main results

* `QuantisationTheory.BVBFV.isResidualReduction_iff_agreeUpToGauge`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Every linear map has a linear map back that it undoes on its image. -/
theorem exists_apply_apply_apply {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (f : V →ₗ[ℝ] V') : ∃ g : V' →ₗ[ℝ] V, ∀ v, f (g (f v)) = f v := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g, hg⟩ := LinearMap.exists_extend s
  refine ⟨g, fun v => ?_⟩
  have h : g (f v) = s (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [h]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v))

variable {n : ℕ} {P : PolarisedManifold n}

section Gauge

variable {R : Type} {t : Set P.N}

/-- The **gauge variation** of the form of degree `q` with the coefficients `a`, for the gauge
parameter `h`: it is `d (h a) + h (D a)`, with `D` the differential on coefficients.

See more: standard textbooks -/
def gaugeVariation (D : (R → ℝ) →ₗ[ℝ] R → ℝ)
    (h : ∀ q, (R → ℝ) →ₗ[ℝ] Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q) :
    ∀ q, (R → ℝ) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ
  | 0, a => (h 0 (D a)).1
  | q + 1, a => Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q (h q a) +
      (h (q + 1) (D a)).1

variable {D : (R → ℝ) →ₗ[ℝ] R → ℝ} (hD : ∀ a, D (D a) = 0)
  {g : ∀ q, (R → ℝ) →ₗ[ℝ] Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q}
include hD

/-- A map of complexes to forms that sends cycles to exact forms is a gauge variation. -/
theorem exists_gaugeVariation_eq
    (hd : ∀ q a, Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q (g q a) =
      (g (q + 1) (D a)).1)
    (hex : ∀ q a, D a = 0 →
      (g q a).1 ∈ Manifold.relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q) :
    ∃ h : ∀ q, (R → ℝ) →ₗ[ℝ] Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q,
      ∀ q a, (g q a).1 = gaugeVariation D h q a := by
  obtain ⟨c, hc⟩ := exists_apply_apply_apply D
  choose e he using fun q => exists_apply_apply_apply
    (Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q)
  let p : (R → ℝ) →ₗ[ℝ] R → ℝ := LinearMap.id - D ∘ₗ c - c ∘ₗ D
  have hp : ∀ a, D (p a) = 0 := fun a => by simp [p, hD, hc]
  have hp' : ∀ a, p (D a) = 0 := fun a => by simp [p, hD, hc]
  have hsum : ∀ a, D (c a) + p a + c (D a) = a := fun a => by
    simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    abel
  let h : ∀ q, (R → ℝ) →ₗ[ℝ] Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q :=
    fun q => g q ∘ₗ c + e q ∘ₗ Submodule.subtype _ ∘ₗ g (q + 1) ∘ₗ p
  have hh : ∀ q a, h q a = g q (c a) + e q (g (q + 1) (p a)).1 := fun _ _ => rfl
  have hhD : ∀ q a, h q (D a) = g q (c (D a)) := fun q a => by
    rw [hh, hp', map_zero (g (q + 1)), Submodule.coe_zero, map_zero, add_zero]
  refine ⟨h, fun q a => ?_⟩
  cases q with
  | zero =>
    have h0 : ∀ b, D b = 0 → g 0 b = 0 := fun b hb =>
      Subtype.ext ((Submodule.mem_bot ℝ).1 (hex 0 b hb))
    show _ = (h 0 (D a)).1
    rw [hhD]
    conv_lhs => rw [← hsum a, map_add, map_add, h0 _ (hD _), h0 _ (hp a), zero_add, zero_add]
  | succ q =>
    show _ = Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q (h q a) +
      (h (q + 1) (D a)).1
    obtain ⟨η, hη⟩ := hex (q + 1) (p a) (hp a)
    rw [hhD, hh, map_add, hd, ← hη, he, hη]
    conv_lhs => rw [← hsum a, map_add, map_add]
    rfl

variable {h : ∀ q, (R → ℝ) →ₗ[ℝ] Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q}
  (hg : ∀ q a, (g q a).1 = gaugeVariation D h q a)
include hg

/-- A gauge variation is a map of complexes. -/
theorem extDeriv_of_eq_gaugeVariation (q : ℕ) (a : R → ℝ) :
    Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q (g q a) =
      (g (q + 1) (D a)).1 := by
  have h1 : (g (q + 1) (D a)).1 =
      Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q (h q (D a)) := by
    rw [hg]
    show _ + (h (q + 1) (D (D a))).1 = _
    rw [hD, map_zero (h (q + 1)), Submodule.coe_zero, add_zero]
  rw [h1]
  cases q with
  | zero => exact congrArg _ (Subtype.ext (hg 0 a))
  | succ q =>
    rw [← sub_eq_zero, ← map_sub]
    have h2 : (g (q + 1) a - h (q + 1) (D a)).1 = Manifold.extDeriv (𝓡∂ (n + 1)) (h q a).1 :=
      sub_eq_iff_eq_add.2 (hg (q + 1) a)
    show Manifold.extDeriv (𝓡∂ (n + 1)) (g (q + 1) a - h (q + 1) (D a)).1 = 0
    rw [h2]
    exact Manifold.extDeriv_extDeriv (h q a).2.1

omit hD in
/-- A gauge variation sends cycles to exact forms. -/
theorem mem_relativeExactForms_of_eq_gaugeVariation (q : ℕ) {a : R → ℝ} (ha : D a = 0) :
    (g q a).1 ∈ Manifold.relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t q := by
  rw [hg]
  cases q with
  | zero =>
    refine (Submodule.mem_bot ℝ).2 ?_
    show (h 0 (D a)).1 = 0
    rw [ha, map_zero (h 0), Submodule.coe_zero]
  | succ q =>
    refine ⟨h q a, ?_⟩
    show _ = _ + (h (q + 1) (D a)).1
    rw [ha, map_zero (h (q + 1)), Submodule.coe_zero, add_zero]

end Gauge

section Coefficients

variable (W : ResidualSpace P)

/-- The form of degree `q` sees only the coefficients of degree `q`. -/
theorem formA_congr {q : ℕ} {a b : W.Res → ℝ} (h : ∀ r, W.deg r = q → a r = b r) :
    formA W q a = formA W q b := relativeForms_ext fun x w => by
  rw [formA_apply, formA_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : W.deg r = q
  · rw [h r hr]
  · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).trans
      (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).symm

/-- The same for the forms of the `B`-fields. -/
theorem formB_congr {q : ℕ} {a b : W.Res → ℝ} (h : ∀ r, n + 1 - W.deg r = q → a r = b r) :
    formB W q a = formB W q b := relativeForms_ext fun x w => by
  rw [formB_apply, formB_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : n + 1 - W.deg r = q
  · rw [h r hr]
  · exact (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).trans
      (mul_eq_zero_of_right _ (wedgeValue_singleton_of_ne hr _ w)).symm

/-- The differential on the coefficients of the forms of the `B`-fields, with its signs.

See more: standard textbooks -/
def signedDifferentialB : (W.Res → ℝ) →ₗ[ℝ] W.Res → ℝ :=
  LinearMap.pi fun r => (-1 : ℝ) ^ (n + 1 + W.deg r) • LinearMap.proj r ∘ₗ differentialB W

theorem signedDifferentialB_apply (b : W.Res → ℝ) (r : W.Res) :
    signedDifferentialB W b r = (-1) ^ (n + 1 + W.deg r) * ∑ s, W.differential r s * b s :=
  congrArg (_ * ·) (differentialB_apply W b r)

theorem signedDifferentialB_signedDifferentialB (b : W.Res → ℝ) :
    signedDifferentialB W (signedDifferentialB W b) = 0 := by
  funext r
  rw [signedDifferentialB_apply, Pi.zero_apply]
  refine mul_eq_zero_of_right _ ?_
  have h : ∀ s, W.differential r s * signedDifferentialB W b s =
      (-1) ^ (n + 1 + (W.deg r + 1)) * ∑ u, W.differential r s * W.differential s u * b u :=
    fun s => by
      rw [signedDifferentialB_apply]
      by_cases hs : W.deg s = W.deg r + 1
      · rw [hs, mul_left_comm, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun u _ => by ring)
      · simp [W.differential_eq_zero r s hs]
  simp only [h]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, differential_comp, zero_mul, Finset.sum_const_zero, mul_zero]

/-- The exterior derivative of the forms of the `A`-fields, for any coefficients. -/
theorem relativeExtDeriv_formA (q : ℕ) (a : W.Res → ℝ) :
    Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q (formA W q a) =
      (formA W (q + 1) (differentialA W a)).1 := by
  rw [formA_congr W (q := q) (b := fun r => if W.deg r = q then a r else 0)
      fun r hr => (if_pos hr).symm, extDeriv_formA W q _ fun r hr => if_neg hr]
  refine congrArg Subtype.val (formA_congr W fun s hs => ?_)
  rw [differentialA_apply, differentialA_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · rfl
  · rw [W.differential_eq_zero r s (by omega), mul_zero, mul_zero]

/-- The exterior derivative of the forms of the `B`-fields, for any coefficients. -/
theorem relativeExtDeriv_formB (q : ℕ) (b : W.Res → ℝ) :
    Manifold.relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q (formB W q b) =
      (formB W (q + 1) (signedDifferentialB W b)).1 := by
  rw [formB_congr W (q := q) (b := fun r => if n + 1 - W.deg r = q then b r else 0)
      fun r hr => (if_pos hr).symm, extDeriv_formB W q fun r hr => if_neg hr]
  refine congrArg Subtype.val (formB_congr W fun r hr => ?_)
  rw [signedDifferentialB_apply, differentialB_apply]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  split_ifs with hs
  · rfl
  · rw [W.differential_eq_zero r s (by have := W.deg_le s; omega), zero_mul, zero_mul]

/-- A homogeneous vector whose dual form vanishes is zero. -/
theorem eq_zero_of_formB_eq_zero {q : ℕ} {b : W.Res → ℝ} (hb : ∀ r, n + 1 - W.deg r ≠ q → b r = 0)
    (h : formB W q b = 0) : b = 0 := by
  funext r
  by_cases hr : n + 1 - W.deg r = q
  · subst hr
    have h1 := wedgeIntegral_form W (W.deg_le r) (Pi.single r 1) b fun s hs =>
      Pi.single_eq_of_ne (fun e : s = r => hs (e ▸ rfl)) _
    rw [h] at h1
    have h2 : ∑ s, b s * (Pi.single r (1 : ℝ) : W.Res → ℝ) s = b r := by simp [Pi.single_apply]
    rw [h2] at h1
    exact h1.symm.trans (LinearMap.map_zero₂ (integralForm (W.deg r) (n + 1 - W.deg r)) _)
  · exact hb r hr

end Coefficients

variable {ι : Type} {W W' : ResidualSpace P} {M : Bool → W'.Res → W.Res → ℝ}

/-- The residual fields of `W'` and their images under `s` in those of `W` **agree up to gauge**:
as forms on the manifold, each `A`-field and each `B`-field of `x` is that of `s x` plus a gauge
variation, with parameters that are linear in `x` and vanish where the fields do.

Equality of the forms would be too much to ask: the harmonic forms of two metrics are two spaces of
residual fields that represent the same classes by different forms, and each of them may replace
the other.

See more: cmr-perturbative-quantum-gauge p.28 -/
def AgreeUpToGauge (W W' : ResidualSpace P)
    (s : (Bool × ι × W'.Res → ℝ) → Bool × ι × W.Res → ℝ) : Prop :=
  ∃ (h : ∀ q, (W'.Res → ℝ) →ₗ[ℝ]
      Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q)
    (k : ∀ q, (W'.Res → ℝ) →ₗ[ℝ]
      Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q),
    ∀ x q i,
      (formA W' q fun t => x (true, i, t)).1 = (formA W q fun r => s x (true, i, r)).1 +
        gaugeVariation (differentialA W') h q (fun t => x (true, i, t)) ∧
      (formB W' q fun t => x (false, i, t)).1 = (formB W q fun r => s x (false, i, r)).1 +
        gaugeVariation (signedDifferentialB W') k q (fun t => x (false, i, t))

/-- The difference of the forms of an `A`-field and of its image. -/
def differenceA (M : Bool → W'.Res → W.Res → ℝ) (q : ℕ) : (W'.Res → ℝ) →ₗ[ℝ]
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q :=
  formA W' q - formA W q ∘ₗ (Matrix.of (M true)).vecMulLinear

/-- The difference of the forms of a `B`-field and of its image. -/
def differenceB (M : Bool → W'.Res → W.Res → ℝ) (q : ℕ) : (W'.Res → ℝ) →ₗ[ℝ]
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q :=
  formB W' q - formB W q ∘ₗ (Matrix.of (M false)).vecMulLinear

theorem differenceA_apply (q : ℕ) (a : W'.Res → ℝ) :
    differenceA M q a = formA W' q a - formA W q fun r => ∑ t, a t * M true t r := rfl

theorem differenceB_apply (q : ℕ) (a : W'.Res → ℝ) :
    differenceB M q a = formB W' q a - formB W q fun r => ∑ t, a t * M false t r := rfl

/-- Agreement up to gauge, for the map that a matrix gives. -/
theorem agreeUpToGauge_iff [Fintype ι] [Nonempty ι] :
    AgreeUpToGauge W W' (fun x : Bool × ι × W'.Res → ℝ => x ᵥ* reductionMatrix W W' ι M) ↔
      (∃ h, ∀ q a, (differenceA M q a).1 = gaugeVariation (t := P.aPart) (differentialA W') h q a) ∧
        ∃ k, ∀ q a, (differenceB M q a).1 =
          gaugeVariation (t := P.bPart) (signedDifferentialB W') k q a := by
  have hv : ∀ (x : Bool × ι × W'.Res → ℝ) k i,
      (fun r => (x ᵥ* reductionMatrix W W' ι M) (k, i, r)) = fun r => ∑ t, x (k, i, t) * M k t r :=
    fun x k i => funext fun r => vecMul_reductionMatrix_apply x k i r
  obtain ⟨i₀⟩ := id ‹Nonempty ι›
  constructor
  · rintro ⟨h, k, hk⟩
    refine ⟨⟨h, fun q a => ?_⟩, k, fun q a => ?_⟩
    · have h1 := (hk (fun y => a y.2.2) q i₀).1
      rw [hv] at h1
      exact sub_eq_iff_eq_add'.2 h1
    · have h1 := (hk (fun y => a y.2.2) q i₀).2
      rw [hv] at h1
      exact sub_eq_iff_eq_add'.2 h1
  · rintro ⟨⟨h, hh⟩, k, hk⟩
    refine ⟨h, k, fun x q i => ⟨?_, ?_⟩⟩
    · rw [hv]
      exact sub_eq_iff_eq_add'.1 (hh q _)
    · rw [hv]
      exact sub_eq_iff_eq_add'.1 (hk q _)

section Reduction

variable (hM : IsResidualReduction W W' M)
include hM

/-- The `A`-fields of a smaller space change by a gauge variation. -/
theorem exists_differenceA_eq :
    ∃ h, ∀ q a, (differenceA M q a).1 =
      gaugeVariation (t := P.aPart) (differentialA W') h q a := by
  have hc : ∀ a : W'.Res → ℝ, (differentialA W fun r => ∑ t, a t * M true t r) =
      fun s => ∑ u, differentialA W' a u * M true u s := fun a => funext fun s => by
    have h1 : differentialA W (fun r => ∑ t, a t * M true t r) s =
        ∑ t, a t * ∑ r, M true t r * W.differential r s := by
      simp only [differentialA_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have h2 : ∑ u, differentialA W' a u * M true u s =
        ∑ t, a t * ∑ u, W'.differential t u * M true u s := by
      simp only [differentialA_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    rw [h1, h2]
    exact Finset.sum_congr rfl fun t _ => congrArg _ (hM.2.2.1 t s)
  refine exists_gaugeVariation_eq (differentialA_differentialA W') (fun q a => ?_) fun q a ha => ?_
  · rw [differenceA_apply, map_sub, relativeExtDeriv_formA, relativeExtDeriv_formA, hc]
    rfl
  · have h0 : (formA W' q a) ∈ P.closedA q := LinearMap.mem_ker.2 (by
      rw [relativeExtDeriv_formA, ha, map_zero]; rfl)
    have h1 : (formA W q fun r => ∑ t, a t * M true t r) ∈ P.closedA q := LinearMap.mem_ker.2 (by
      rw [relativeExtDeriv_formA, hc, ha]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact congrArg Subtype.val (map_zero (formA W (q + 1))))
    have h2 := hM.2.2.2.2.1 q (fun t => if W'.deg t = q then a t else 0) ⟨_, h0⟩ ⟨_, h1⟩
      (fun t ht => if_neg ht) fun x w => ⟨?_, ?_⟩
    · have h3 := (Submodule.Quotient.eq _).1 h2.symm
      exact h3
    · rw [← formA_apply]
      exact congrArg (fun η => η.1 x w) (formA_congr W' fun t ht => (if_pos ht).symm)
    · refine Eq.trans (congrArg (fun η => η.1 x w) (formA_congr W fun r hr => ?_))
        (formA_apply W q _ x w)
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rfl
      · rw [hM.1 true t r (by omega), mul_zero, mul_zero]

/-- The `B`-fields of a smaller space change by a gauge variation. -/
theorem exists_differenceB_eq :
    ∃ k, ∀ q a, (differenceB M q a).1 =
      gaugeVariation (t := P.bPart) (signedDifferentialB W') k q a := by
  have hc : ∀ a : W'.Res → ℝ, (signedDifferentialB W fun r => ∑ t, a t * M false t r) =
      fun s => ∑ u, signedDifferentialB W' a u * M false u s := fun a => funext fun s => by
    have h1 : ∀ u, signedDifferentialB W' a u * M false u s =
        (-1) ^ (n + 1 + W.deg s) * ∑ t, a t * (W'.differential u t * M false u s) := fun u => by
      rw [signedDifferentialB_apply]
      by_cases hu : W.deg s = W'.deg u
      · rw [hu, mul_assoc, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun t _ => by ring)
      · simp [hM.1 false u s hu]
    simp only [h1]
    rw [signedDifferentialB_apply, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum (s := Finset.univ (α := W'.Res))]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← hM.2.2.2.1]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => by ring
  refine exists_gaugeVariation_eq (signedDifferentialB_signedDifferentialB W') (fun q a => ?_)
    fun q a ha => ?_
  · rw [differenceB_apply, map_sub, relativeExtDeriv_formB, relativeExtDeriv_formB, hc]
    rfl
  · have h0 : (formB W' q a) ∈ P.closedB q := LinearMap.mem_ker.2 (by
      rw [relativeExtDeriv_formB, ha, map_zero]; rfl)
    have h1 : (formB W q fun r => ∑ t, a t * M false t r) ∈ P.closedB q := LinearMap.mem_ker.2 (by
      rw [relativeExtDeriv_formB, hc, ha]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact congrArg Subtype.val (map_zero (formB W (q + 1))))
    have h2 := hM.2.2.2.2.2 q (fun t => if n + 1 - W'.deg t = q then a t else 0) ⟨_, h0⟩ ⟨_, h1⟩
      (fun t ht => if_neg ht) fun x w => ⟨?_, ?_⟩
    · have h3 := (Submodule.Quotient.eq _).1 h2.symm
      exact h3
    · rw [← formB_apply]
      exact congrArg (fun η => η.1 x w) (formB_congr W' fun t ht => (if_pos ht).symm)
    · refine Eq.trans (congrArg (fun η => η.1 x w) (formB_congr W fun r hr => ?_))
        (formB_apply W q _ x w)
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with ht
      · rfl
      · rw [hM.1 false t r fun e => ht (e ▸ hr), mul_zero, mul_zero]

end Reduction

section Converse

variable (hdeg : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0)
include hdeg

/-- A matrix that changes the `A`-fields by a gauge variation commutes with the differentials. -/
theorem sum_mul_differential_of_gauge
    {h : ∀ q, (W'.Res → ℝ) →ₗ[ℝ]
      Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q}
    (hh : ∀ q a, (differenceA M q a).1 = gaugeVariation (differentialA W') h q a) (t : W'.Res)
    (s : W.Res) :
    ∑ r, M true t r * W.differential r s = ∑ u, W'.differential t u * M true u s := by
  have h1 := extDeriv_of_eq_gaugeVariation (differentialA_differentialA W') hh (W'.deg t)
    (Pi.single t 1)
  rw [differenceA_apply, map_sub, relativeExtDeriv_formA, relativeExtDeriv_formA] at h1
  have h2 : formA W (W'.deg t + 1)
        (differentialA W fun r => ∑ u, (Pi.single t 1 : W'.Res → ℝ) u * M true u r) =
      formA W (W'.deg t + 1) fun r => ∑ u, differentialA W' (Pi.single t 1) u * M true u r :=
    Subtype.ext (sub_right_injective h1)
  rw [← sub_eq_zero, ← map_sub] at h2
  have h3 := congrFun (eq_zero_of_formA_eq_zero W (fun r hr => ?_) h2) s
  · simpa [differentialA_apply, Pi.single_apply, sub_eq_zero] using h3
  · simp only [Pi.sub_apply, differentialA_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_zero fun x _ => ?_, Finset.sum_eq_zero fun u _ => ?_, sub_zero]
    · by_cases hu : W'.deg u = W'.deg t + 1
      · rw [hdeg true u r (by omega), mul_zero]
      · rw [W'.differential_eq_zero t u hu, zero_mul]
    · by_cases hx : W.deg x = W'.deg t
      · rw [W.differential_eq_zero x r (by omega), mul_zero]
      · rw [hdeg true t x hx, zero_mul]

/-- A matrix that changes the `B`-fields by a gauge variation commutes with the differentials. -/
theorem sum_mul_differential_of_gauge'
    {k : ∀ q, (W'.Res → ℝ) →ₗ[ℝ]
      Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q}
    (hk : ∀ q a, (differenceB M q a).1 = gaugeVariation (signedDifferentialB W') k q a)
    (u : W'.Res) (s : W.Res) :
    ∑ r, M false u r * W.differential s r = ∑ t, W'.differential t u * M false t s := by
  have h1 := extDeriv_of_eq_gaugeVariation (signedDifferentialB_signedDifferentialB W') hk
    (n + 1 - W'.deg u) (Pi.single u 1)
  rw [differenceB_apply, map_sub, relativeExtDeriv_formB, relativeExtDeriv_formB] at h1
  have h2 : formB W (n + 1 - W'.deg u + 1)
        (signedDifferentialB W fun r => ∑ t, (Pi.single u 1 : W'.Res → ℝ) t * M false t r) =
      formB W (n + 1 - W'.deg u + 1) fun r =>
        ∑ t, signedDifferentialB W' (Pi.single u 1) t * M false t r :=
    Subtype.ext (sub_right_injective h1)
  rw [← sub_eq_zero, ← map_sub] at h2
  have hu := W'.deg_le u
  have h3 := congrFun (eq_zero_of_formB_eq_zero W (fun r hr => ?_) h2) s
  · have h4 : ∑ t, signedDifferentialB W' (Pi.single u 1) t * M false t s =
        (-1) ^ (n + 1 + W.deg s) * ∑ t, W'.differential t u * M false t s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : W.deg s = W'.deg t
      · rw [signedDifferentialB_apply, ht]
        simp [Pi.single_apply, mul_assoc]
      · simp [hdeg false t s ht]
    rw [Pi.sub_apply, h4, signedDifferentialB_apply, ← mul_sub] at h3
    have h5 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    simpa [Pi.single_apply, sub_eq_zero, mul_comm] using h5
  · have hr' := W.deg_le r
    simp only [Pi.sub_apply, signedDifferentialB_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_zero fun x _ => ?_, Finset.sum_eq_zero fun t _ => ?_, mul_zero, sub_zero]
    · by_cases ht : W'.deg u = W'.deg t + 1
      · rw [hdeg false t r (by omega), mul_zero]
      · rw [W'.differential_eq_zero t u ht, mul_zero, zero_mul]
    · by_cases hx : W.deg x = W'.deg u
      · rw [W.differential_eq_zero r x (by omega), zero_mul]
      · rw [hdeg false u x hx, mul_zero]

end Converse

/-- **A smaller space of residual fields is the base of a hedgehog fibration, with the same fields
up to gauge.**  `M` exhibits `W'` inside `W` if and only if it is the section, orthogonal to the
fibres, of a hedgehog fibration of the odd symplectic spaces of residual fields, and the residual
fields of `W'` agree with their images up to gauge.

That the section commutes with the differentials, that the action is a sum along the fibration and
that closed fields keep their classes is not assumed: it follows
(`QuantisationTheory.BVBFV.isResidualReduction_iff_isHedgehog`). -/
theorem isResidualReduction_iff_agreeUpToGauge [Fintype ι] [Nonempty ι] :
    IsResidualReduction W W' M ↔ ∃ π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g,
      IsHedgehog (residualForm W ι) (residualForm W' ι) π ∧
      (∀ g x, ∃ v, v.1 = x.1 ᵥ* reductionMatrix W W' ι M ∧ π g v = x ∧
        ∀ h u, π h u = 0 → residualForm W ι g h v u = 0) ∧
      AgreeUpToGauge W W' fun x : Bool × ι × W'.Res → ℝ => x ᵥ* reductionMatrix W W' ι M := by
  constructor
  · intro hM
    obtain ⟨π, h1, h2, -⟩ := (isResidualReduction_iff_isHedgehog (ι := ι)).1 hM
    exact ⟨π, h1, h2, agreeUpToGauge_iff.2 ⟨exists_differenceA_eq hM, exists_differenceB_eq hM⟩⟩
  · rintro ⟨π, hπ, hs, hg⟩
    obtain ⟨⟨h, hh⟩, k, hk⟩ := agreeUpToGauge_iff.1 hg
    obtain ⟨hdeg, -, hs'⟩ := exists_fibration_eq_of_section hπ hs
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hpair : ∀ t t', ∑ r, M true t r * M false t' r = if t = t' then 1 else 0 := fun t t' => by
      have h1 : (reductionMatrix W W' ι (fun k => M (!k)) *ᵥ (componentVector true i
          (Pi.single t 1) ᵥ* reductionMatrix W W' ι M)) (true, i, t') =
        componentVector true i (Pi.single t 1) (true, i, t') :=
        congrArg (fun v => v.1 (true, i, t')) (hs' (1 - W'.deg t) ⟨_, fun y hy =>
          componentVector_eq_zero true i (p := W'.deg t) (a := Pi.single t 1)
            (fun s hs => Pi.single_eq_of_ne (fun e : s = t => hs (e ▸ rfl)) _) y hy⟩)
      rw [componentVector_vecMul, mulVec_componentVector] at h1
      simpa [componentVector_apply, Pi.single_apply, mul_comm, eq_comm] using h1
    have hD := sum_mul_differential_of_gauge hdeg hh
    have hclass : ∀ (q : ℕ) (a : W'.Res → ℝ) (β' β : P.closedA q), (∀ t, W'.deg t ≠ q → a t = 0) →
        (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
          β'.1.1 x w = ∑ t, a t * wedgeValue [⟨W'.deg t, (W'.chi t).1 x⟩] w ∧
          β.1.1 x w = ∑ r, (∑ t, a t * M true t r) * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
        P.classA q β = P.classA q β' := fun q a β' β ha hβ => by
      have h1 : β'.1 = formA W' q a :=
        relativeForms_ext fun x w => (hβ x w).1.trans (formA_apply W' q a x w).symm
      have h2 : β.1 = formA W q fun r => ∑ t, a t * M true t r :=
        relativeForms_ext fun x w => (hβ x w).2.trans (formA_apply W q _ x w).symm
      have h3 := mem_relativeExactForms_of_eq_gaugeVariation hh q
        (differentialA_eq_zero_of_closed ha β' fun x w => (hβ x w).1)
      rw [differenceA_apply, ← h1, ← h2] at h3
      refine Eq.symm ((Submodule.Quotient.eq _).2 ?_)
      exact h3
    exact ⟨hdeg, hpair, hD, sum_mul_differential_of_gauge' hdeg hk, hclass, fun q b β' β _ hβ =>
      classB_eq_of_classA_eq M (hdeg true) hpair hD hclass q b β' β hβ⟩

end QuantisationTheory.BVBFV
