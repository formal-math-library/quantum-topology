import Canon.Lemmas.Published5.SchwartzAction.Carries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Analytic continuation in a positive parameter, and symmetry

## Main results

* `Published5.SchwartzAction.eq_of_forall_lt`: real analytic functions on the positive half line are
  determined by their small values.
* `Published5.SchwartzAction.inner_torusValue`: Laurent polynomials with conjugate coefficients have
  adjoint operators.
* `Published5.SchwartzAction.Carries.inner_eq`: from small scales to all.
-/

open Complex Filter Topology FurtherTheory.WeylOrbit Skein Skein.QuantumTorus
open scoped InnerProductSpace Real

noncomputable section

namespace Published5.SchwartzAction

/-- A holomorphic function on the right half plane is real analytic on the positive half line. -/
theorem analyticAt_comp_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Φ : ℂ → E} (h : DifferentiableOn ℂ Φ {s | 0 < s.re}) {s : ℝ} (hs : 0 < s) :
    AnalyticAt ℝ (fun s : ℝ => Φ s) s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact ((h.analyticAt (hU.mem_nhds (by simpa using hs))).restrictScalars (𝕜 := ℝ)).comp
    (ofRealCLM.analyticAt s)

/-- Real analytic functions on the positive half line that agree at small values are equal. -/
theorem eq_of_forall_lt {f g : ℝ → ℂ} (hf : ∀ s, 0 < s → AnalyticAt ℝ f s)
    (hg : ∀ s, 0 < s → AnalyticAt ℝ g s) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (h : ∀ s, 0 < s → s < s₀ → f s = g s) {s : ℝ} (hs : 0 < s) : f s = g s := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := Set.Ioi 0) (z₀ := s₀ / 2)
    (fun s hs => hf s hs) (fun s hs => hg s hs) isPreconnected_Ioi (half_pos hs₀) ?_ hs
  filter_upwards [Ioo_mem_nhds (half_pos hs₀) (half_lt_self hs₀)] with s hs using h s hs.1 hs.2

/-- Products of real analytic functions. -/
theorem analyticAt_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {f g : ℝ → E} {s : ℝ} (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) :
    AnalyticAt ℝ (fun s => ⟪f s, g s⟫_ℂ) s :=
  (hf.contDiffAt (n := ⊤).inner ℂ (hg.contDiffAt (n := ⊤))).analyticAt

section Symmetry

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : (ι → ℝ) → H →L[ℂ] H} {r : ℝ} {x y : H} {F G : (ι → ℂ) → H}

/-- The exponentials of the generators are symmetric. -/
theorem IsTubeOrbit.inner_eq (hr : 0 < r) (hW : ∀ v x y, ⟪W (-v) x, y⟫_ℂ = ⟪x, W v y⟫_ℂ)
    (hF : IsTubeOrbit W r x F) (hG : IsTubeOrbit W r y G) {m : ι → ℤ}
    (hm : (fun i => -(I * m i)) ∈ tube ι r) :
    ⟪F fun i => -(I * m i), y⟫_ℂ = ⟪x, G fun i => -(I * m i)⟫_ℂ := by
  have hmem : ∀ {z : ℂ}, z ∈ tubeLine r 0 (fun i => (m i : ℝ)) ↔ (fun i => z * m i) ∈ tube ι r :=
    fun {z} => by simp [tubeLine]
  have hU := isOpen_tube (ι := ι) r
  have hB : ∀ z : ℂ, (fun i => -z * m i) ∈ tube ι r →
      DifferentiableAt ℂ (fun z : ℂ => ⟪y, F fun i => -z * m i⟫_ℂ) z := fun z hz =>
    (innerSL ℂ y).differentiableAt.comp z
      (DifferentiableAt.comp z (hF.1.differentiableAt (hU.mem_nhds hz)) (by fun_prop))
  have h1 := eqOn_tubeLine hr 0 (fun i => (m i : ℝ))
    (f := fun z => (starRingEnd ℂ) ⟪y, F fun i => -(starRingEnd ℂ z) * m i⟫_ℂ)
    (g := fun z => ⟪x, G fun i => z * m i⟫_ℂ) (fun z hz => ?_) (fun z hz => ?_) (fun t => ?_)
    (x := -I) (hmem.2 (by simpa only [neg_mul] using hm))
  · simpa using h1
  · have h2 := (hB (starRingEnd ℂ z) fun i => by simpa using hmem.1 hz i).conj_conj
    refine DifferentiableAt.differentiableWithinAt ?_
    simpa [Function.comp_def] using h2
  · exact ((innerSL ℂ x).differentiableAt.comp z (DifferentiableAt.comp z
      (hG.1.differentiableAt (hU.mem_nhds (hmem.1 hz))) (by fun_prop))).differentiableWithinAt
  · have h1 := hF.2 (-fun i => t * (m i : ℝ))
    have h2 := hG.2 fun i => t * (m i : ℝ)
    simp only [Pi.neg_apply, ofReal_neg, ofReal_mul, ofReal_intCast] at h1 h2
    simp only [conj_ofReal, neg_mul, inner_conj_symm]
    rw [h1, h2, hW]

/-- Laurent polynomials with conjugate coefficients have adjoint operators. -/
theorem inner_torusValue {R : Type*} [CommRing R] {q : Rˣ} {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ}
    {χ : R →+* ℂ} (hr : 0 < r) (hW : ∀ v x y, ⟪W (-v) x, y⟫_ℂ = ⟪x, W v y⟫_ℂ)
    (hF : IsTubeOrbit W r x F) (hG : IsTubeOrbit W r y G) {A B : Skein.QuantumTorus R q ω}
    (hm : ∀ m ∈ ((basis q ω).repr A).support, (fun i => -(I * m i)) ∈ tube ι r) {τ : R →+* R}
    (hτ : ∀ a, χ (τ a) = (starRingEnd ℂ) (χ a))
    (hB : ∀ m, (basis q ω).repr B m = τ ((basis q ω).repr A m)) :
    ⟪torusValue χ F B, y⟫_ℂ = ⟪x, torusValue χ G A⟫_ℂ := by
  have h1 : torusValue χ F B = ∑ m ∈ ((basis q ω).repr A).support,
      (starRingEnd ℂ) (χ ((basis q ω).repr A m)) • F fun i => -(I * m i) := by
    simp only [← hτ, ← hB]
    show (((basis q ω).repr B).sum fun m a => χ a • F fun i => -(I * m i)) = _
    refine Finsupp.sum_of_support_subset _ (fun m hm => ?_) _ fun m _ => by simp
    rw [Finsupp.mem_support_iff] at hm ⊢
    exact fun h => hm (by rw [hB, h, map_zero])
  rw [h1, show torusValue χ G A = ∑ m ∈ ((basis q ω).repr A).support,
      χ ((basis q ω).repr A m) • G fun i => -(I * m i) from rfl, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun m h => ?_
  rw [inner_smul_left, inner_smul_right, hF.inner_eq hr hW hG (hm m h),
    RingHomCompTriple.comp_apply, RingHom.id_apply]

end Symmetry

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {W : (ι → ℝ) → H →L[ℂ] H} {x : H} {F : (ι → ℂ) → H}

/-- The extended orbit of an entire vector under the scaled operators. -/
theorem isTubeOrbit_of_isEntireOrbit (hF : IsEntireOrbit W x F) (s r : ℝ) :
    IsTubeOrbit (fun v => W (s • v)) r x fun v => F fun i => s * v i :=
  ⟨((hF.contDiff.differentiable (by simp)).comp (by fun_prop)).differentiableOn, fun v => by
    rw [← hF.apply_real]
    simp⟩

variable {R : Type*} [CommRing R] {q : Rˣ} {ω : (ι → ℤ) →+ (ι → ℤ) →+ ℤ} {χ : ℂ → R →+* ℂ}

/-- The action of a Laurent polynomial depends holomorphically on the parameter. -/
theorem differentiable_torusValue (hχ : ∀ a, Differentiable ℂ fun s => χ s a)
    (hF : IsEntireOrbit W x F) (A : Skein.QuantumTorus R q ω) :
    Differentiable ℂ fun s => torusValue (χ s) (fun v => F fun i => s * v i) A := by
  show Differentiable ℂ fun s => ∑ m ∈ ((basis q ω).repr A).support,
    χ s ((basis q ω).repr A m) • F fun i => s * -(I * m i)
  refine Differentiable.fun_sum fun m _ => (hχ _).smul ?_
  exact (hF.contDiff.differentiable (by simp)).comp (by fun_prop)

variable {κ : Type*} [Fintype κ] {ω' : (κ → ℤ) →+ (κ → ℤ) →+ ℤ} {H' : Type*}
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {ħ : ℝ} [CompleteSpace H]
  {W' : (κ → ℝ) → H' →L[ℂ] H'} {A : Skein.QuantumTorus R q ω}
  {A' : Skein.QuantumTorus R q ω'}

/-- **Analytic continuation in the scale.** If the operators of an analytic family carry a Laurent
polynomial to another one for small scales, then they do so for every scale, in the weak sense: as
forms on the entire vectors. -/
theorem Carries.inner_eq {Z : ℂ → H' →L[ℂ] H} (h : Carries ħ W W' (fun s => Z s) A A')
    (hZ : DifferentiableOn ℂ Z {s | 0 < s.re}) (hW : ∀ v x y, ⟪W (-v) x, y⟫_ℂ = ⟪x, W v y⟫_ℂ)
    {χ : ℂ → R →+* ℂ} (hχ : ∀ s : ℝ, χ s q = cexp (π * (s ^ 2 * ħ : ℝ) * I))
    (hχd : ∀ a, Differentiable ℂ fun s => χ s a) {τ : R →+* R}
    (hτ : ∀ (s : ℝ) a, χ s (τ a) = (starRingEnd ℂ) (χ s a)) {B : Skein.QuantumTorus R q ω}
    (hB : ∀ m, (basis q ω).repr B m = τ ((basis q ω).repr A m))
    (hF : IsEntireOrbit W x F) {y : H'} {F' : (κ → ℂ) → H'} (hF' : IsEntireOrbit W' y F') {s : ℝ}
    (hs : 0 < s) :
    ⟪torusValue (χ s) (fun v => F fun i => s * v i) B, Z s y⟫_ℂ =
      ⟪x, Z s (torusValue (χ s) (fun v => F' fun i => s * v i) A')⟫_ℂ := by
  obtain ⟨N, hN⟩ := exists_forall_mem_support 0 A A
  obtain ⟨r, s₀, hs₀, hr⟩ := h (N + 1)
  refine eq_of_forall_lt
    (f := fun s => ⟪torusValue (χ s) (fun v => F fun i => s * v i) B, Z s y⟫_ℂ)
    (g := fun s => ⟪x, Z s (torusValue (χ s) (fun v => F' fun i => s * v i) A')⟫_ℂ)
    (fun s hs => ?_) (fun s hs => ?_) hs₀ (fun s hs hss => ?_) hs
  · exact analyticAt_inner
      (analyticAt_comp_ofReal (differentiable_torusValue hχd hF B).differentiableOn hs)
      (analyticAt_comp_ofReal (hZ.clm_apply (differentiableOn_const y)) hs)
  · exact analyticAt_inner analyticAt_const (analyticAt_comp_ofReal (hZ.clm_apply
      (differentiable_torusValue hχd hF' A').differentiableOn) hs)
  · obtain ⟨F'', hF'', hA'⟩ := hr s hs hss y _ (isTubeOrbit_of_isEntireOrbit hF' s r)
    rw [← hA' _ (hχ s)]
    exact inner_torusValue (by positivity) (fun v x y => by rw [smul_neg, hW])
      (isTubeOrbit_of_isEntireOrbit hF s _) hF''
      (fun m hm => (hN m (Finset.mem_union_left _ hm)).1) (hτ s) hB

end Published5.SchwartzAction
