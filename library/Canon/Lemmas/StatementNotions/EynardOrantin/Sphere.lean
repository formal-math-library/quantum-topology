/-
The topological recursion on the sphere in its affine coordinate.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking
import Canon.Lemmas.FurtherTheory.LogCurve.Sphere
import Canon.Lemmas.FurtherTheory.SphereForms
import Canon.Lemmas.FurtherNotions.TopologicalRecursion.Meromorphic
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder
import Canon.Lemmas.StatementNotions.EynardOrantin.Plane
import Canon.Lemmas.TopologicalRecursion.Existence
import Canon.Lemmas.TopologicalRecursion.Reparametrise
import Canon.Lemmas.TopologicalRecursion.Uniqueness

/-!
# Spectral curves of genus zero

On the sphere a spectral curve has no cycles, and its Bergman kernel is `ds dt / (s - t)²`.  If `u`
is not ramified at infinity, its forms are, in the affine coordinate `s`, the invariants of a
spectral curve of genus zero.

## Main results

* `EynardOrantin.Sphere.bergman_eq`: the Bergman kernel.
* `EynardOrantin.Sphere.isGenusZeroInvariants_form`: the forms.
* `EynardOrantin.Sphere.exists_genusZeroCurve`: the same curve as a spectral curve of genus zero.
-/

noncomputable section

open Filter TopologicalRecursion
open scoped Topology Manifold OnePoint

namespace EynardOrantin.Sphere

/-- The invariants for a multiple of `dx`. -/
theorem isGenusZeroInvariants_const_mul {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ}
    {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} (h : IsGenusZeroInvariants dx dy R σ ω) {c : ℂ}
    (hc : c ≠ 0) : IsGenusZeroInvariants (fun s => c * dx s) dy R σ
      fun g m q => c ^ (2 - 2 * (g : ℤ) - m) * ω g m q := by
  have h1 := h.rescale one_ne_zero hc 0
  have hR : R.map (Equiv.divRight₀ (1 : ℂ) one_ne_zero).toEmbedding = R := by
    ext a
    simp
  have hk : kernel dx (fun s => c * dy s) = kernel (fun s => c * dx s) dy := by
    ext p z w
    rw [kernel, kernel, valueDiff, intervalIntegral.integral_const_mul, valueDiff]
    ring
  have han : ∀ a, AnalyticAt ℂ (fun s => c * dx s) a ↔ AnalyticAt ℂ dx a := fun a =>
    ⟨fun h2 => (analyticAt_const (v := c⁻¹).fun_mul h2).congr
      (.of_forall fun s => inv_mul_cancel_left₀ hc _), fun h2 => analyticAt_const.fun_mul h2⟩
  simp only [one_mul, zero_mul, add_zero, one_pow, div_one, hR] at h1
  refine ⟨⟨fun a => ?_, h.1.2.1, fun h2 => h.1.2.2 ?_⟩, fun a ha => ?_, h1.2.2.1, hk ▸ h1.2.2.2⟩
  · rw [han, mul_eq_zero, or_iff_right hc]
    exact h.1.1 a
  · have h3 := h2.const_mul c⁻¹
    rw [mul_zero] at h3
    exact h3.congr fun s => by field_simp
  · obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := h.2.1 a ha
    refine ⟨h2, h3, h4, h5.mono fun z hz => by rw [mul_assoc, hz], (han a).2 h6, by simp [h7], ?_⟩
    rw [deriv_const_mul_field]
    exact mul_ne_zero hc h8

open Canon.Models.RiemannSphereOnePoint FurtherTheory.SphereForms FurtherNotions.TopologicalRecursion

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {x ℓ : OnePoint ℂ → ℂ} {m d : ℕ} {A B : Fin m → ℝ → OnePoint ℂ}
  (S : SpectralCurve x ℓ A B d)

/-- The Bergman kernel of the sphere. -/
theorem bergman_eq {s t : ℂ} (h : s ≠ t) : S.bergman s t = 1 / (s - t) ^ 2 := by
  obtain rfl := FurtherTheory.Sphere.eq_zero_of_isMarking S.isMarking
  exact FurtherTheory.Marking.eq_of_isNormalised (isNormalised S.isMarking) S.isNormalised
    fun e => h (OnePoint.coe_injective e)

/-- The ramification points in the affine coordinate. -/
def ramification : Finset ℂ := S.ramification.preimage (↑) OnePoint.coe_injective.injOn

/-- The forms in the affine coordinate. -/
def form (h n : ℕ) (p : Fin n → ℂ) : ℂ := S.form h n fun i => (p i : OnePoint ℂ)

/-- Integrals in the affine coordinate. -/
theorem chartIntegral_coe (η : OnePoint ℂ → ℂ) (a w z : ℂ) :
    chartIntegral η (a : OnePoint ℂ) w z = valueDiff (fun s => η s) z w := by
  rw [chartIntegral, funext (chartCoeff_coe η a), valueDiff]

/-- A form in two points in the affine coordinate. -/
theorem chartCoeff₂_coe (η : OnePoint ℂ → OnePoint ℂ → ℂ) (a w z : ℂ) :
    chartCoeff₂ η (a : OnePoint ℂ) w z = η w z := by
  rw [chartCoeff₂, chartCoeff_coe, chartCoeff_coe]

/-- A function that is meromorphic on the sphere is so in the affine coordinate. -/
theorem isMeromorphic {f : OnePoint ℂ → ℂ}
    (hf : ∀ p, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    IsMeromorphic fun s : ℂ => f s := by
  refine isMeromorphic_iff.2 ⟨fun s => ?_, ?_⟩
  · have h := hf s
    rwa [extChartAt_coe] at h
  · have h := hf ∞
    rw [extChartAt_infty] at h
    refine h.congr ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact congrArg f (sphereInv_coe_of_ne hw)

variable {S} (hS : ∞ ∉ S.ramification)
include hS

/-- The recursion in the affine coordinate. -/
theorem form_succ {h n : ℕ} (hn : 2 ≤ 2 * h + n) (p : Fin (n + 1) → ℂ) :
    form S h (n + 1) p = ∑ a ∈ ramification S, residue (fun z =>
      S.kernel a (p 0) z * deriv (S.conj a) z *
        bracket (form S) h (Fin.tail p) z (S.conj a z)) a := by
  classical
  rw [form, SpectralCurve.form.eq_4 _ _ _ _ (fun _ h1 _ h2 => by omega)
    (fun _ h1 _ h2 => by omega), ramification]
  refine (Finset.sum_preimage (f := ((↑) : ℂ → OnePoint ℂ)) S.ramification
    OnePoint.coe_injective.injOn _ fun a ha h => ?_).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  · rw [OnePoint.notMem_range_coe_iff] at h
    exact absurd (h ▸ ha) hS
  have hcons : ∀ {k : ℕ} (z : ℂ) (q : Fin k → ℂ),
      (Fin.cons (z : OnePoint ℂ) fun i => (q i : OnePoint ℂ)) =
        fun i => ((Fin.cons z q : Fin (k + 1) → ℂ) i : OnePoint ℂ) := fun z q =>
    (Fin.comp_cons (g := ((↑) : ℂ → OnePoint ℂ)) z q).symm
  simp only [chartCoeff₂_coe, extChartAt_coe, bracket, Finset.sum_range, Finset.card_eq_zero,
    dite_eq_ite]
  congr! 8 with z k - J
  · exact congrArg (S.form (h - 1) (n + 2)) ((congrArg (Fin.cons _) (hcons _ _)).trans (hcons _ _))
  · rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  · exact congrArg (S.form _ _) (hcons _ _)
  · exact congrArg (S.form _ _) (hcons _ _)

omit hS in
/-- The involution at a ramification point in the affine coordinate. -/
theorem isDeckInvolution {a : ℂ} (ha : a ∈ ramification S) :
    IsDeckInvolution (fun s => S.du s) a (S.conj a) := by
  have h := S.isDeckInvolution_conj a (Finset.mem_preimage.1 ha)
  rwa [funext (chartCoeff_coe _ a), extChartAt_coe] at h

omit hS in
/-- The ramification points are the zeros of `du`. -/
theorem mem_ramification {a : ℂ} :
    a ∈ ramification S ↔ AnalyticAt ℂ (fun s : ℂ => S.du s) a ∧ S.du a = 0 := by
  refine ⟨fun ha => ?_, fun h => ?_⟩
  · obtain ⟨-, -, -, -, h1, h2, -⟩ := isDeckInvolution ha
    exact ⟨h1, h2⟩
  · rw [ramification, Finset.mem_preimage, S.mem_ramification, funext (chartCoeff_coe _ a),
      extChartAt_coe]
    exact (meromorphicOrderAt_pos_iff h.1).2 h.2

omit hS in
/-- The differential of `v` is holomorphic at the ramification points. -/
theorem analyticAt_dv {a : ℂ} (ha : a ∈ ramification S) : AnalyticAt ℂ (fun s : ℂ => S.dv s) a := by
  have h := SpectralCurve.analyticAt_dv (Finset.mem_preimage.1 ha)
  rwa [funext (chartCoeff_coe _ a), extChartAt_coe] at h

omit hS in
/-- The kernel of the recursion in the affine coordinate. -/
theorem eventually_kernel_eq {a : ℂ} (ha : a ∈ ramification S) {p : ℂ} (hp : p ≠ a) :
    ∀ᶠ z in 𝓝 a, S.kernel a p z =
      TopologicalRecursion.kernel (fun s => S.du s) (fun s => S.dv s) p z (S.conj a z) := by
  have hσ := isDeckInvolution ha
  have hlim : Tendsto (S.conj a) (𝓝 a) (𝓝 a) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  filter_upwards [(tendsto_id.prodMk_nhds hlim).eventually
    (eventually_valueDiff_kernel hp fun u hu => bergman_eq S hu.symm)] with z hz
  rw [SpectralCurve.kernel, chartIntegral_coe, chartIntegral_coe, chartCoeff_coe,
    TopologicalRecursion.kernel]
  simp only [id] at hz
  rw [hz]
  simp only [div_eq_mul_inv, mul_inv]
  ring

omit hS in
/-- The integrand of the recursion sees only the lower levels. -/
theorem eventually_integrand_eq {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ} {h n : ℕ}
    (H : ∀ g' n', 1 ≤ 2 * g' + n' → 2 * g' + n' + 1 ≤ 2 * h + n → ∀ q : Fin (n' + 1) → ℂ,
      (∀ i, q i ∉ ramification S) → (∀ i : Fin n', q 0 ≠ q i.succ) →
        form S g' (n' + 1) q = ω g' (n' + 1) q)
    {p : Fin (n + 1) → ℂ} (hp : ∀ i, p i ∉ ramification S) {a : ℂ} (ha : a ∈ ramification S) :
    ∀ᶠ z in 𝓝[≠] a, S.kernel a (p 0) z =
        TopologicalRecursion.kernel (fun s => S.du s) (fun s => S.dv s) (p 0) z (S.conj a z) ∧
      bracket (form S) h (Fin.tail p) z (S.conj a z) = bracket ω h (Fin.tail p) z (S.conj a z) := by
  have hσ := isDeckInvolution ha
  have hlim : Tendsto (S.conj a) (𝓝 a) (𝓝 a) := by
    have := hσ.2.1.continuousAt.tendsto
    rwa [hσ.1] at this
  have hne : ∀ᶠ z in 𝓝 a, ∀ i, z ≠ Fin.tail p i :=
    eventually_all.2 fun i => eventually_ne_nhds fun e =>
      hp i.succ (show Fin.tail p i ∈ ramification S from e ▸ ha)
  filter_upwards [
    IsDeckInvolution.eventually_notMem (σ := fun a : ℂ => S.conj a) hσ (ramification S),
    hσ.eventually_ne, mem_nhdsWithin_of_mem_nhds (hne.and (hlim.eventually hne)),
    mem_nhdsWithin_of_mem_nhds (eventually_kernel_eq ha (p := p 0) fun e => hp 0 (by rwa [e]))]
    with z hz hne' hzp hk
  exact ⟨hk, bracket_eq_bracket (R := (ramification S : Set ℂ)) H (p := Fin.tail p)
    (fun i => hp i.succ) hz.1 hz.2 hne'.1.symm hzp.1 hzp.2⟩

/-- Off the ramification points the forms are the invariants built in the existence proof. -/
theorem form_eq_pointInvariant : ∀ h n, 1 ≤ 2 * h + n → ∀ p : Fin (n + 1) → ℂ,
    (∀ i, p i ∉ ramification S) → (2 * h + n = 1 → ∀ i : Fin n, p 0 ≠ p i.succ) →
      form S h (n + 1) p = pointInvariant (fun s => S.du s) (fun s => S.dv s) (ramification S)
        (fun a => S.conj a) h (n + 1) p := by
  intro h n
  induction hL : 2 * h + n using Nat.strong_induction_on generalizing h n with
  | _ L ih =>
  intro hpos p hp hd
  rcases Nat.lt_or_ge L 2 with hlt | hge
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ n = 1 := by omega
    rw [form, SpectralCurve.form.eq_3, bergman_eq S (show p 0 ≠ p 1 from hd (by omega) 0)]
    rfl
  rw [form_succ hS (by omega), pointInvariant_eq_testInvariant (by omega),
    testInvariant_eq_sum_residue (by omega)]
  refine Finset.sum_congr rfl fun a ha => residue_congr ?_
  filter_upwards [eventually_integrand_eq (h := h) (fun g' n' h1 h2 q hq hq' =>
    ih (2 * g' + n') (by omega) g' n' rfl h1 q hq fun _ => hq') hp ha] with z hz
  have htail : Fin.tail (pointTest ∘ p) = pointTest ∘ Fin.tail p := rfl
  rw [hz.1, hz.2]
  simp only [testIntegrand, TopologicalRecursion.kernel, Function.comp_apply,
    bracket_pointInvariant, htail]
  simp [pointTest]

/-- Near infinity `du` has no zero. -/
theorem not_tendsto_sq_mul_du :
    ¬ Tendsto (fun s : ℂ => s ^ 2 * S.du s) (Bornology.cobounded ℂ) (𝓝 0) := fun h => by
  refine hS ((S.mem_ramification ∞).2 ?_)
  have h1 : MeromorphicAt (chartCoeff S.du (∞ : OnePoint ℂ)) (extChartAt 𝓘(ℂ) (∞ : OnePoint ℂ) ∞) :=
    meromorphicAt_du (S.meromorphic ∞).1
  refine (tendsto_zero_iff_meromorphicOrderAt_pos h1).1 ?_
  rw [extChartAt_infty]
  have h2 := (h.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))).neg
  rw [neg_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [chartCoeff_infty _ hw, Function.comp_apply, inv_pow, neg_div, div_eq_inv_mul]

/-- The forms of a spectral curve on the sphere are invariants in the affine coordinate. -/
theorem isGenusZeroInvariants_form (hy : ∀ a ∈ S.ramification, S.dv a ≠ 0) :
    IsGenusZeroInvariants (fun s => S.du s) (fun s => S.dv s) (ramification S) (fun a => S.conj a)
      (form S) := by
  have h := isGenusZeroInvariants_pointInvariant (σ := fun a : ℂ => S.conj a)
    (fun a ha => (mem_ramification.1 ha).1) (fun a ha => analyticAt_dv ha)
    (fun a ha => isDeckInvolution ha) (fun a => mem_ramification (S := S))
    (fun a ha => hy a (Finset.mem_preimage.1 ha)) (not_tendsto_sq_mul_du hS)
  refine ⟨h.1, h.2.1, fun p hp => by rw [form, SpectralCurve.form.eq_3, bergman_eq S hp],
    fun g n hgn p hp => ?_⟩
  obtain ⟨v, hv, hval⟩ := h.2.2.2 g n hgn p hp
  refine ⟨v, fun a ha => (hv a ha).congr ?_,
    by rw [form_eq_pointInvariant hS g n (by omega) p hp (fun e => absurd e (by omega)), hval]⟩
  filter_upwards [eventually_integrand_eq (h := g) (fun g' n' h1 _ q hq hq' =>
    form_eq_pointInvariant hS g' n' h1 q hq fun _ => hq') hp ha] with z hz
  rw [hz.2]

/-- On the sphere the forms are those of a spectral curve of genus zero, up to the factors that come
from `u = (log x) / d`. -/
theorem exists_genusZeroCurve (hy : ∀ a ∈ S.ramification, S.dv a ≠ 0) :
    ∃ C : GenusZeroCurve, C.X = (fun s : ℂ => x s) ∧ C.Y = (fun s : ℂ => ℓ s) ∧
      ∀ h n (p : Fin n → ℂ),
        C.form h n p = d ^ (2 - 2 * (h : ℤ) - n) * S.form h n fun i => (p i : OnePoint ℂ) := by
  have hd : (d : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Supplements.ExponentialCurve.exponent_ne_zero S)
  have h := isGenusZeroInvariants_const_mul (isGenusZeroInvariants_form hS hy) hd
  have h1 : ∀ f : OnePoint ℂ → ℂ, (fun s : ℂ => dlog f s) = logDeriv fun s : ℂ => f s := fun f =>
    funext fun s => congrArg (logDeriv _) (extChartAt_coe s)
  have h2 : (fun s : ℂ => d * S.du s) = logDeriv fun s : ℂ => x s := by
    rw [← h1]
    exact funext fun s => mul_div_cancel₀ _ hd
  rw [h2, show (fun s : ℂ => S.dv s) = logDeriv fun s : ℂ => ℓ s from h1 ℓ] at h
  exact ⟨⟨_, _, _, _, _, _, _, isMeromorphic fun p => (S.meromorphic p).1,
    isMeromorphic fun p => (S.meromorphic p).2, rfl, rfl, h⟩, rfl, rfl, fun g n p => rfl⟩

end EynardOrantin.Sphere

end
