/-
Turning a band about its core: the twist function of a slice of a thickening.
-/
import Canon.Lemmas.Skein.Fibred.ThickeningFamily

/-!
# Turning a band about its core

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface.  A band germ is
turned about its core by passing to the slice `(s, t) ↦ Φ (s, t, θ₀ lam(s) t)` of a thickening
`Φ (s, t, r)` of it, where `lam` is a function on the core and `θ₀` a real number.  This file
shows that almost every `θ₀` gives a regular band germ, and a simple zero of the twist function
at a given cusp of the shadow of the core.

In a fibre chart the twist function of the slice is `a + θ₀ lam b`, where the coefficients `a`,
`b` of the thickening have no common zero while the shadow of the core is immersed.  Hence for
almost every `θ₀` its zeros are simple where `a` or `lam b` does not vanish
(`MeasureTheory.volume_setOf_exists_double_zero`); where both vanish the zero is a zero of the
twist function of the given germ at a parameter where `lam` vanishes, which is simple by
assumption (`Skein.Fibred.exists_null_forall_isRegularGerm`).  At a cusp the shadow of the core
has zero velocity and nonzero acceleration; there `a` and `b` vanish, but their derivatives do
not vanish together, so that all `θ₀` but one give a simple zero
(`Skein.Fibred.IsFibreChart.exists_null_forall_deriv_twistDet_ne_zero`).

## Main results

* `Skein.Fibred.IsFibreChart.deriv_twistDet_eq_of_shear`: the twist function of a slice of a
  thickening with variable slope, and its derivative.
* `Skein.Fibred.IsFibreChart.deriv_twistCoeff_ne_zero_or`: at a cusp the derivatives of the two
  coefficients of the twist function do not vanish together.
* `Skein.Fibred.exists_null_forall_isRegularGerm`: almost every slope gives a regular band germ.
* `Skein.Fibred.IsFibreChart.exists_null_forall_deriv_twistDet_ne_zero`: all slopes but one
  give a simple zero of the twist function at a cusp.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

/-! ### Auxiliary facts -/

/-- A smooth function on the line with values in `[0, 1]` which is `1` on `[a₂, b₂]` and vanishes
on `(-∞, a₁]` and on `[b₁, ∞)`. -/
theorem exists_contDiff_cutoff {a₁ a₂ b₂ b₁ : ℝ} (ha : a₁ < a₂) (hb : b₂ < b₁) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ u, 0 ≤ f u) ∧ (∀ u, f u ≤ 1) ∧
      (∀ u, a₂ ≤ u → u ≤ b₂ → f u = 1) ∧ (∀ u, u ≤ a₁ → f u = 0) ∧ ∀ u, b₁ ≤ u → f u = 0 := by
  have ha' : 0 < a₂ - a₁ := sub_pos.2 ha
  have hb' : 0 < b₁ - b₂ := sub_pos.2 hb
  refine ⟨fun u => Real.smoothTransition ((u - a₁) / (a₂ - a₁)) *
    Real.smoothTransition ((b₁ - u) / (b₁ - b₂)), ?_, fun u => ?_, fun u => ?_, fun u h1 h2 => ?_,
    fun u h1 => ?_, fun u h1 => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · show Real.smoothTransition ((u - a₁) / (a₂ - a₁)) *
      Real.smoothTransition ((b₁ - u) / (b₁ - b₂)) = 1
    rw [Real.smoothTransition.one_of_one_le ((one_le_div ha').2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hb').2 (by linarith)), mul_one]
  · show Real.smoothTransition ((u - a₁) / (a₂ - a₁)) *
      Real.smoothTransition ((b₁ - u) / (b₁ - b₂)) = 0
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) ha'.le), zero_mul]
  · show Real.smoothTransition ((u - a₁) / (a₂ - a₁)) *
      Real.smoothTransition ((b₁ - u) / (b₁ - b₂)) = 0
    rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hb'.le), mul_zero]

/-- A vector of the plane which is parallel to two linearly independent vectors vanishes. -/
theorem eq_zero_of_planeDet_eq_zero {W N₁ N₂ : EuclideanSpace ℝ (Fin 2)}
    (h1 : planeDet W N₁ = 0) (h2 : planeDet W N₂ = 0) (h : planeDet N₁ N₂ ≠ 0) : W = 0 := by
  simp only [planeDet] at h1 h2 h
  have e0 : W 0 * (N₁ 0 * N₂ 1 - N₁ 1 * N₂ 0) = 0 := by
    linear_combination N₁ 0 * h2 - N₂ 0 * h1
  have e1 : W 1 * (N₁ 0 * N₂ 1 - N₁ 1 * N₂ 0) = 0 := by
    linear_combination N₁ 1 * h2 - N₂ 1 * h1
  ext i
  fin_cases i
  · simpa using (mul_eq_zero.1 e0).resolve_right h
  · simpa using (mul_eq_zero.1 e1).resolve_right h

/-- Three vectors of space with nonzero determinant, the first of which is vertical: the
horizontal parts of the second and the third are linearly independent. -/
theorem planeDet_ne_zero_of_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 3)}
    (hdet : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![A, B, C] ≠ 0)
    (hA : shadowL A = 0) : planeDet (shadowL B) (shadowL C) ≠ 0 := by
  intro hcon
  simp only [planeDet, shadowL_apply_zero, shadowL_apply_one] at hcon
  have hA0 : A 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hA
    simpa [shadowL_apply_zero] using this
  have hA1 : A 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hA
    simpa [shadowL_apply_one] using this
  apply hdet
  rw [basisFun_det_eq_inner_cross, Knot.inner_eq_three]
  simp only [Knot.cross]
  simp
  rw [hA0, hA1]
  linear_combination A 2 * hcon

/-- The determinant of two differentiable plane curves is differentiable, with the derivative
given by the product rule. -/
theorem hasDerivAt_planeDet {V N : ℝ → EuclideanSpace ℝ (Fin 2)} {V' N' : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hV : HasDerivAt V V' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t => planeDet (V t) (N t)) (planeDet V' (N s) + planeDet (V s) N') s := by
  have hc : ∀ (k : Fin 2) {X : ℝ → EuclideanSpace ℝ (Fin 2)} {X' : EuclideanSpace ℝ (Fin 2)},
      HasDerivAt X X' s → HasDerivAt (fun t => X t k) (X' k) s := fun k X X' hX => by
    have h := ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      (x := X s)).comp_hasDerivAt s hX
    exact h
  have h := ((hc 0 hV).mul (hc 1 hN)).sub ((hc 1 hV).mul (hc 0 hN))
  simp only [planeDet]
  exact h.congr_deriv (by ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ ψ' : EuclideanSpace ℝ (Fin 3) → M}

/-! ### The twist function of a turned band -/

/-- **The twist function of a turned band and its derivative.**  If near every point of its
`i`-th core close to the parameter `s` the band germ `g` is the slice
`(s, t) ↦ Φ (s, t, ϑ s * t)` of a map of three variables, then at `s` its twist function is
`a + ϑ b` for the two coefficients `a`, `b` of `Φ`, with the derivative given by the product
rule. -/
theorem IsFibreChart.deriv_twistDet_eq_of_shear (h : IsFibreChart o p e ψ) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g i)) (i : Fin n)
    {Φ : ℝ × ℝ × ℝ → M} {ϑ : ℝ → ℝ} {s : ℝ}
    (hΦ : ∀ᶠ s' in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s', 0, 0) ∧
      Φ (s', 0, 0) ∈ range ψ ∧ DifferentiableAt ℝ ϑ s' ∧
      g i =ᶠ[𝓝 (s', 0)] fun q => Φ (q.1, q.2, ϑ q.1 * q.2)) :
    twistDet p e g i s = twistCoeff ψ Φ (0, 1, 0) s + ϑ s * twistCoeff ψ Φ (0, 0, 1) s ∧
      deriv (twistDet p e g i) s = deriv (twistCoeff ψ Φ (0, 1, 0)) s +
        (deriv ϑ s * twistCoeff ψ Φ (0, 0, 1) s + ϑ s * deriv (twistCoeff ψ Φ (0, 0, 1)) s) := by
  have hev : twistDet p e g i =ᶠ[𝓝 s]
      fun s' => twistCoeff ψ Φ (0, 1, 0) s' + ϑ s' * twistCoeff ψ Φ (0, 0, 1) s' := by
    filter_upwards [hΦ] with s' hs'
    exact h.twistDet_eq_twistCoeff hg i hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2
  obtain ⟨h1, h2, h3, -⟩ := hΦ.self_of_nhds
  have hA := (h.differentiableAt_twistCoeff h1 h2 (0, 1, 0)).hasDerivAt
  have hB := (h.differentiableAt_twistCoeff h1 h2 (0, 0, 1)).hasDerivAt
  refine ⟨hev.self_of_nhds, ?_⟩
  rw [hev.deriv_eq]
  exact (hA.add (h3.hasDerivAt.mul hB)).deriv

/-- **The coefficients of the twist function at a cusp.**  At a point of the core of a
thickening with nonzero determinant where the shadow of the core has zero velocity and nonzero
acceleration, the derivatives of the two coefficients of the twist function do not vanish
together. -/
theorem IsFibreChart.deriv_twistCoeff_ne_zero_or (h : IsFibreChart o p e ψ)
    {Φ : ℝ × ℝ × ℝ → M} {s : ℝ} (hΦ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0))
    (hs : Φ (s, 0, 0) ∈ range ψ)
    (hdet : tripleDet (fun x => fibreInv ψ (Φ x)) (s, 0, 0) ≠ 0)
    (hV : shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s, 0, 0) (1, 0, 0)) = 0)
    (hacc : deriv (fun s' : ℝ =>
      shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s', 0, 0) (1, 0, 0))) s ≠ 0) :
    deriv (twistCoeff ψ Φ (0, 1, 0)) s ≠ 0 ∨ deriv (twistCoeff ψ Φ (0, 0, 1)) s ≠ 0 := by
  set X : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => fibreInv ψ (Φ x) with hX
  have hXsm : ContDiffAt ℝ ∞ X (s, 0, 0) :=
    contMDiffAt_iff_contDiffAt.1 ((h.contMDiffAt_fibreInv hs).comp _ hΦ)
  have hfd : DifferentiableAt ℝ (fun s' : ℝ => fderiv ℝ X (s', 0, 0)) s := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ X) ((s, 0, 0) : ℝ × ℝ × ℝ) :=
      (hXsm.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun s' : ℝ => ((s', 0, 0) : ℝ × ℝ × ℝ)) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact DifferentiableAt.comp (g := fderiv ℝ X) s h1 h2
  have hcurve : ∀ w : ℝ × ℝ × ℝ,
      DifferentiableAt ℝ (fun s' : ℝ => shadowL (fderiv ℝ X (s', 0, 0) w)) s := fun w =>
    shadowL.differentiableAt.comp s (hfd.clm_apply (differentiableAt_const w))
  have hderiv : ∀ w : ℝ × ℝ × ℝ, deriv (twistCoeff ψ Φ w) s =
      planeDet (deriv (fun s' : ℝ => shadowL (fderiv ℝ X (s', 0, 0) (1, 0, 0))) s)
        (shadowL (fderiv ℝ X (s, 0, 0) w)) := by
    intro w
    have h1 := hasDerivAt_planeDet (hcurve (1, 0, 0)).hasDerivAt (hcurve w).hasDerivAt
    have h2 : twistCoeff ψ Φ w = fun t => planeDet (shadowL (fderiv ℝ X (t, 0, 0) (1, 0, 0)))
        (shadowL (fderiv ℝ X (t, 0, 0) w)) := rfl
    rw [h2, h1.deriv, hV]
    simp [planeDet]
  by_contra hcon
  push Not at hcon
  rw [hderiv, hderiv] at hcon
  exact hacc (eq_zero_of_planeDet_eq_zero hcon.1 hcon.2 (planeDet_ne_zero_of_det_ne_zero hdet hV))

/-! ### Almost every slope is good -/

/-- **Almost every slope makes a turned band germ regular.**  Let `b` be a band germ whose cores
have regular shadows, with thickenings `Φ i` of its bands, and let `lam i` be nonnegative smooth
functions on the cores such that at the parameters where `lam i` vanishes the zeros of the
twist function of `b` are simple.  Then for almost every `θ₀` every band germ which along its
cores is the slice `(s, t) ↦ Φ i (s, t, θ₀ * lam i s * t)` of the thickenings is regular. -/
theorem exists_null_forall_isRegularGerm [T2Space F] (hp : IsFibred o p) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (hreg : IsRegularOver o p (fun i s => b i (s, 0)) univ)
    {Φ : Fin n → ℝ × ℝ × ℝ → M} {δ : Fin n → ℝ} (hδ : ∀ i, 0 < δ i)
    (hΦsm : ∀ i s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Φ i) (s, 0, 0))
    (hΦzero : ∀ i s t, |t| < δ i → Φ i (s, t, 0) = b i (s, t))
    (hΦdet : ∀ i s e ψ, IsFibreChart o p e ψ → b i (s, 0) ∈ range ψ →
      0 < tripleDet (fun x => fibreInv ψ (Φ i x)) (s, 0, 0))
    {lam : Fin n → ℝ → ℝ} (hlam : ∀ i, ContDiff ℝ ∞ (lam i)) (hlam0 : ∀ i s, 0 ≤ lam i s)
    (hout : ∀ i s, lam i s = 0 → ∀ e ψ, IsFibreChart o p e ψ → p (b i (s, 0)) ∈ e.source →
      twistDet p e b i s = 0 → deriv (twistDet p e b i) s ≠ 0) :
    ∃ N : Set ℝ, MeasureTheory.volume N = 0 ∧ ∀ θ₀ ∉ N, ∀ g : Fin n → ℝ × ℝ → M,
      IsBandGerm I g →
      (∀ i s, g i =ᶠ[𝓝 (s, 0)] fun q => Φ i (q.1, q.2, θ₀ * lam i q.1 * q.2)) →
      IsRegularGerm o p g := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hb
  have h0δ : ∀ i, |(0 : ℝ)| < δ i := fun i => by simpa using hδ i
  have hΦcore : ∀ i s, Φ i (s, 0, 0) = b i (s, 0) := fun i s => hΦzero i s 0 (h0δ i)
  have hbshear : ∀ i s, b i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ i (q.1, q.2, 0 * q.2) := by
    intro i s
    have hmem : {q : ℝ × ℝ | |q.2| < δ i} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using hδ i)
    filter_upwards [hmem] with q hq
    rw [zero_mul, hΦzero i q.1 q.2 hq]
  -- fibre charts along the cores
  choose e ψ hch hsrc using fun (i : Fin n) (a : ℝ) => hp (b i (a, 0)) (hint i a)
  have hι : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  set U : Fin n → ℝ → Set ℝ := fun i a => {s | b i (s, 0) ∈ range (ψ i a)} with hU
  have hUopen : ∀ i a, IsOpen (U i a) := fun i a =>
    (hch i a).isOpen_range.preimage ((hsm i).continuous.comp hι)
  have hUmem : ∀ i a, a ∈ U i a := fun i a => (hch i a).mem_range _ (hint i a) (hsrc i a)
  choose S hScount hScover using fun i =>
    TopologicalSpace.countable_cover_nhds fun a => (hUopen i a).mem_nhds (hUmem i a)
  have hΦU : ∀ i a s, s ∈ U i a → Φ i (s, 0, 0) ∈ range (ψ i a) := fun i a s hs => by
    rw [hΦcore]
    exact hs
  have hdA : ∀ i a s, s ∈ U i a → ∀ w, DifferentiableAt ℝ (twistCoeff (ψ i a) (Φ i) w) s :=
    fun i a s hs w => (hch i a).differentiableAt_twistCoeff (hΦsm i s) (hΦU i a s hs) w
  have hdlam : ∀ i s, DifferentiableAt ℝ (lam i) s := fun i s =>
    ((hlam i).differentiable (by simp)).differentiableAt
  -- the slopes for which some zero of the twist function is not simple
  set Bad : Fin n → ℝ → Set ℝ := fun i a => {θ | ∃ s ∈ {s | s ∈ U i a ∧
      (twistCoeff (ψ i a) (Φ i) (0, 1, 0) s ≠ 0 ∨
        lam i s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s ≠ 0)},
    twistCoeff (ψ i a) (Φ i) (0, 1, 0) s +
      θ * (lam i s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s) = 0 ∧
    deriv (twistCoeff (ψ i a) (Φ i) (0, 1, 0)) s +
      θ * deriv (fun s => lam i s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s) s = 0} with hBad
  have hBad0 : ∀ i a, MeasureTheory.volume (Bad i a) = 0 := fun i a =>
    MeasureTheory.volume_setOf_exists_double_zero
      (a := twistCoeff (ψ i a) (Φ i) (0, 1, 0))
      (b := fun s => lam i s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s)
      (fun s hs => hdA i a s hs.1 _) (fun s hs => (hdlam i s).mul (hdA i a s hs.1 _))
      (fun s hs => hs.2)
  refine ⟨⋃ i, ⋃ a ∈ S i, Bad i a, MeasureTheory.measure_iUnion_null fun i =>
    (MeasureTheory.measure_biUnion_null_iff (hScount i)).2 fun a _ => hBad0 i a,
    fun θ₀ hθ₀ g hg hgs => ?_⟩
  have hgcore : ∀ i s, g i (s, 0) = b i (s, 0) := by
    intro i s
    have h1 : g i (s, 0) = Φ i (s, 0, θ₀ * lam i s * 0) := (hgs i s).self_of_nhds
    rw [h1, mul_zero, hΦcore]
  refine ⟨hg, ?_, fun e' ψ' h' i s hsrc' h0' => ?_⟩
  · have hfun : (fun i s => g i (s, 0)) = fun i s => b i (s, 0) :=
      funext fun i => funext fun s => hgcore i s
    rw [hfun]
    exact hreg
  have hs' : g i (s, 0) ∈ range ψ' := h'.mem_range _ (by rw [hgcore]; exact hint i s) hsrc'
  obtain ⟨a, haS, hsU⟩ : ∃ a ∈ S i, s ∈ U i a := by
    have h1 : s ∈ ⋃ a ∈ S i, U i a := by
      rw [hScover i]
      exact mem_univ s
    simpa only [mem_iUnion, exists_prop] using h1
  have hs : g i (s, 0) ∈ range (ψ i a) := by
    rw [hgcore]
    exact hsU
  refine (hch i a).deriv_twistDet_ne_zero_of_isFibreChart h' hg.1 i hs hs' (fun hz hd => ?_) h0'
  have hshear : ∀ᶠ s' in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (Φ i) (s', 0, 0) ∧
      Φ i (s', 0, 0) ∈ range (ψ i a) ∧ DifferentiableAt ℝ (fun s => θ₀ * lam i s) s' ∧
      g i =ᶠ[𝓝 (s', 0)] fun q => Φ i (q.1, q.2, (fun s => θ₀ * lam i s) q.1 * q.2) := by
    filter_upwards [(hUopen i a).mem_nhds hsU] with s' hs'U
    exact ⟨hΦsm i s', hΦU i a s' hs'U, (hdlam i s').const_mul θ₀, hgs i s'⟩
  obtain ⟨hval, hder⟩ := (hch i a).deriv_twistDet_eq_of_shear hg.1 i hshear
  have hdl : deriv (fun s => θ₀ * lam i s) s = θ₀ * deriv (lam i) s :=
    ((hdlam i s).hasDerivAt.const_mul θ₀).deriv
  rw [hz] at hval
  rw [hder, hdl] at hd
  by_cases hcase : twistCoeff (ψ i a) (Φ i) (0, 1, 0) s ≠ 0 ∨
      lam i s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s ≠ 0
  · apply hθ₀
    refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨a, haS, s, ⟨hsU, hcase⟩, ?_, ?_⟩⟩
    · linear_combination -hval
    · have hprod : deriv (fun s => lam i s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s) s =
          deriv (lam i) s * twistCoeff (ψ i a) (Φ i) (0, 0, 1) s +
            lam i s * deriv (twistCoeff (ψ i a) (Φ i) (0, 0, 1)) s :=
        ((hdlam i s).hasDerivAt.mul (hdA i a s hsU _).hasDerivAt).deriv
      rw [hprod]
      linear_combination hd
  · push Not at hcase
    obtain ⟨hA0, hlB⟩ := hcase
    have hvel : shadowL (fderiv ℝ (fun x => fibreInv (ψ i a) (Φ i x)) (s, 0, 0) (1, 0, 0)) ≠ 0 := by
      rw [(hch i a).shadowL_fderiv_thickening (hsm i) (hδ i) (hΦzero i) (hΦsm i s) hsU]
      exact hreg.1 (e i a) (ψ i a) (hch i a) i s (mem_univ _)
        (((hch i a).mem_range_iff (hint i s)).1 hsU)
    have hB : twistCoeff (ψ i a) (Φ i) (0, 0, 1) s ≠ 0 := by
      rcases twistCoeff_ne_zero_or (hΦdet i s _ _ (hch i a) hsU).ne' hvel with h | h
      · exact absurd hA0 h
      · exact h
    have hl0 : lam i s = 0 := (mul_eq_zero.1 hlB).resolve_right hB
    have hdl0 : deriv (lam i) s = 0 :=
      IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by rw [hl0]; exact hlam0 i t)
    have hA' : deriv (twistCoeff (ψ i a) (Φ i) (0, 1, 0)) s = 0 := by
      rw [hdl0, hl0] at hd
      linear_combination hd
    have hAb : twistCoeff (ψ i a) (Φ i) (0, 1, 0) =ᶠ[𝓝 s] twistDet p (e i a) b i := by
      filter_upwards [(hUopen i a).mem_nhds hsU] with s' hs'U
      have h1 := (hch i a).twistDet_eq_twistCoeff hsm i (hΦsm i s') (hΦU i a s' hs'U)
        (ϑ := fun _ => 0) (differentiableAt_const _) (hbshear i s')
      rw [h1]
      simp
    refine hout i s hl0 (e i a) (ψ i a) (hch i a)
      (((hch i a).mem_range_iff (hint i s)).1 hsU) ?_ ?_
    · rw [← hAb.self_of_nhds]
      exact hA0
    · rw [← hAb.deriv_eq]
      exact hA'

/-- **All but one slope give a simple zero of the twist function at a cusp.**  Let `b` be a band
with a thickening `Φ` whose determinant does not vanish at a parameter `s₀` of the core where
the shadow of the core, read in the base chart of a fibre chart, has zero velocity and nonzero
acceleration, and let `lam ≤ 1` be a smooth function with `lam s₀ = 1`.  Then for all `θ₀`
outside a null set the twist function of every band germ which along its `i`-th core is the
slice `(s, t) ↦ Φ (s, t, θ₀ * lam s * t)` has nonzero derivative at `s₀`. -/
theorem IsFibreChart.exists_null_forall_deriv_twistDet_ne_zero (h : IsFibreChart o p e ψ)
    {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) {Φ : ℝ × ℝ × ℝ → M} {δ : ℝ}
    (hδ : 0 < δ) (hΦsm : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0))
    (hΦzero : ∀ s t, |t| < δ → Φ (s, t, 0) = b (s, t)) {s₀ : ℝ} (hs₀ : b (s₀, 0) ∈ range ψ)
    (hdet : tripleDet (fun x => fibreInv ψ (Φ x)) (s₀, 0, 0) ≠ 0)
    (hvel : deriv (fun s => e (p (b (s, 0)))) s₀ = 0)
    (hacc : iteratedDeriv 2 (fun s => e (p (b (s, 0)))) s₀ ≠ 0)
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hlam1 : ∀ s, lam s ≤ 1) (hlams : lam s₀ = 1) :
    ∃ N : Set ℝ, MeasureTheory.volume N = 0 ∧ ∀ θ₀ ∉ N, ∀ {n : ℕ} (g : Fin n → ℝ × ℝ → M)
      (i : Fin n), (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (g j)) →
      (∀ s, g i =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, θ₀ * lam q.1 * q.2)) →
      deriv (twistDet p e g i) s₀ ≠ 0 := by
  have h0δ : |(0 : ℝ)| < δ := by simpa using hδ
  have hΦcore : ∀ s, Φ (s, 0, 0) = b (s, 0) := fun s => hΦzero s 0 h0δ
  have hι : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  have hUopen : IsOpen {s : ℝ | b (s, 0) ∈ range ψ} :=
    h.isOpen_range.preimage (hb.continuous.comp hι)
  have hΦs₀ : Φ (s₀, 0, 0) ∈ range ψ := by
    rw [hΦcore]
    exact hs₀
  have hV : shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s₀, 0, 0) (1, 0, 0)) = 0 := by
    rw [h.shadowL_fderiv_thickening hb hδ hΦzero (hΦsm s₀) hs₀]
    exact hvel
  have hVev : (fun s' : ℝ => shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s', 0, 0) (1, 0, 0)))
      =ᶠ[𝓝 s₀] deriv (fun s => e (p (b (s, 0)))) := by
    filter_upwards [hUopen.mem_nhds hs₀] with s' hs'
    exact h.shadowL_fderiv_thickening hb hδ hΦzero (hΦsm s') hs'
  have hacc' : deriv (fun s' : ℝ =>
      shadowL (fderiv ℝ (fun x => fibreInv ψ (Φ x)) (s', 0, 0) (1, 0, 0))) s₀ ≠ 0 := by
    rw [hVev.deriv_eq]
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at hacc
  have hor := h.deriv_twistCoeff_ne_zero_or (hΦsm s₀) hΦs₀ hdet hV hacc'
  refine ⟨{θ | deriv (twistCoeff ψ Φ (0, 1, 0)) s₀ + θ * deriv (twistCoeff ψ Φ (0, 0, 1)) s₀ = 0},
    ?_, fun θ₀ hθ₀ n g i hg hgs => ?_⟩
  · refine MeasureTheory.measure_mono_null (t := {-deriv (twistCoeff ψ Φ (0, 1, 0)) s₀ /
      deriv (twistCoeff ψ Φ (0, 0, 1)) s₀}) (fun θ hθ => ?_) (MeasureTheory.measure_singleton _)
    have hθ' : deriv (twistCoeff ψ Φ (0, 1, 0)) s₀ +
        θ * deriv (twistCoeff ψ Φ (0, 0, 1)) s₀ = 0 := hθ
    have hB : deriv (twistCoeff ψ Φ (0, 0, 1)) s₀ ≠ 0 := by
      intro hB0
      rw [hB0, mul_zero, add_zero] at hθ'
      rcases hor with h1 | h1
      · exact h1 hθ'
      · exact h1 hB0
    rw [mem_singleton_iff]
    field_simp
    linear_combination hθ'
  · have hdlam : ∀ s, DifferentiableAt ℝ lam s := fun s =>
      (hlam.differentiable (by simp)).differentiableAt
    have hshear : ∀ᶠ s' in 𝓝 s₀, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s', 0, 0) ∧
        Φ (s', 0, 0) ∈ range ψ ∧ DifferentiableAt ℝ (fun s => θ₀ * lam s) s' ∧
        g i =ᶠ[𝓝 (s', 0)] fun q => Φ (q.1, q.2, (fun s => θ₀ * lam s) q.1 * q.2) := by
      filter_upwards [hUopen.mem_nhds hs₀] with s' hs'
      exact ⟨hΦsm s', by rw [hΦcore]; exact hs', (hdlam s').const_mul θ₀, hgs s'⟩
    obtain ⟨-, hder⟩ := h.deriv_twistDet_eq_of_shear hg i hshear
    have hdl : deriv (fun s => θ₀ * lam s) s₀ = θ₀ * deriv lam s₀ :=
      ((hdlam s₀).hasDerivAt.const_mul θ₀).deriv
    have hdl0 : deriv lam s₀ = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => by rw [hlams]; exact hlam1 t)
    rw [hder, hdl, hdl0, hlams]
    intro hcon
    apply hθ₀
    show deriv (twistCoeff ψ Φ (0, 1, 0)) s₀ + θ₀ * deriv (twistCoeff ψ Φ (0, 0, 1)) s₀ = 0
    linear_combination hcon

end Skein.Fibred
