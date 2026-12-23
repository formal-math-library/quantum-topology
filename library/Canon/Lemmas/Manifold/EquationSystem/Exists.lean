/-
Existence of systems of local equations of submanifolds of codimension two.
-/
import Canon.Lemmas.Manifold.EquationFactor
import Canon.Lemmas.Manifold.EquationSystem

/-!
# Existence of systems of local equations

A closed submanifold of codimension two which is given by finitely many local equations has a system
of local equations, in which they agree up to factors and conjugation.  The system may be prescribed
near a closed set.  If the submanifold has one equation then one function is enough.

## Main results

* `Manifold.IsConformalAt.surjective_mfderiv`: a factor keeps derivatives surjective at zeros.
* `Manifold.IsEquation.mul_add_mul_conj`: combinations of an equation and its conjugate.
* `Manifold.exists_eq_mul_add_mul_conj_of_surjective`: two equations near a zero.
* `Manifold.exists_isEquationSystem`.
* `Manifold.IsEquationSystem.exists_mul_add_mul_conj`, `Manifold.IsEquation.exists_isConformalAt`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter

noncomputable section

namespace Manifold

private theorem norm_ne_of_surjective {a b : ℂ} (h : Surjective fun z => a * z + b * conj z) :
    ‖a‖ ≠ ‖b‖ := by
  intro hab
  obtain ⟨z, hz⟩ := h 1
  obtain ⟨w, hw⟩ := h Complex.I
  have h1 : a * conj a = b * conj b := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hab,
      Complex.normSq_eq_norm_sq]
  have hz' := congrArg conj hz
  have hw' := congrArg conj hw
  simp only [map_add, map_mul, Complex.conj_conj, map_one, Complex.conj_I] at hz hw hz' hw'
  have h2 : (2 : ℂ) * Complex.I = 0 := by
    linear_combination (conj z * w - z * conj w) * h1 - (a * w + b * conj w) * hz' +
      (conj a * conj w + conj b * w) * hz - hw + hw'
  simp at h2

private theorem surjective_of_norm_lt {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    Surjective fun z => a * z + b * conj z := by
  have h1 : a * conj a - b * conj b ≠ 0 := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have : ‖b‖ ^ 2 < ‖a‖ ^ 2 := by gcongr
    exact_mod_cast (sub_pos.2 this).ne'
  intro w
  refine ⟨(conj a * w - b * conj w) / (a * conj a - b * conj b), ?_⟩
  have h2 : conj (a * conj a - b * conj b) = a * conj a - b * conj b := by
    simp [mul_comm]
  simp only [map_div₀, h2]
  field_simp
  simp only [map_sub, map_mul, Complex.conj_conj]
  ring

private theorem eq_and_eq_of_forall {a b a' b' : ℂ}
    (h : ∀ z, a * z + b * conj z = a' * z + b' * conj z) : a = a' ∧ b = b' := by
  have h1 := h 1
  have h2 := h Complex.I
  simp only [map_one, Complex.conj_I] at h1 h2
  constructor
  · linear_combination h1 / 2 - Complex.I * h2 / 2 + (a - b - a' + b') / 2 * Complex.I_sq
  · linear_combination h1 / 2 + Complex.I * h2 / 2 - (a - b - a' + b') / 2 * Complex.I_sq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An equation of the submanifold is a system of local equations. -/
theorem IsEquation.isEquationSystem {S : Set M} {f : M → ℂ} (hf : IsEquation I S f) {ι : Type*}
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) : IsEquationSystem I S U fun _ => f where
  isOpen := hU
  contMDiffOn _ := hf.contMDiff.contMDiffOn
  eq_zero_iff _ := hf.eq_zero_iff _
  surjective _ := hf.surjective _
  isConformalAt _ _ := .refl f _

/-- The derivative of a complex function as a map to the complex numbers. -/
private def der (I : ModelWithCorners ℝ E H) (f : M → ℂ) (x : M) : E →L[ℝ] ℂ :=
  mfderiv I 𝓘(ℝ, ℂ) f x

/-- The derivative of a combination of a function and its conjugate at a zero. -/
private theorem der_apply {f g α β : M → ℂ} {x : M} (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x)
    (hα : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α x) (hβ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ β x) (h0 : g x = 0)
    (h : ∀ᶠ y in 𝓝 x, f y = α y * g y + β y * conj (g y)) (v : E) :
    der I f x v = α x * der I g x v + β x * conj (der I g x v) := by
  have hd {u : M → ℂ} (hu : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ u x) :
      ∃ D : E →L[ℝ] ℂ, D = der I u x ∧ HasMFDerivAt I 𝓘(ℝ, ℂ) u x D :=
    ⟨_, rfl, (hu.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  obtain ⟨D, hD, h1⟩ := hd hg
  obtain ⟨a, -, ha⟩ := hd hα
  obtain ⟨b, -, hb⟩ := hd hβ
  let D' : E →L[ℝ] ℂ := (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘L D
  have h2 : HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => conj (g y)) x D' :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasMFDerivAt.comp x h1
  have h3 : der I f x = α x • D + g x • a + (β x • D' + conj (g x) • b) :=
    (((ha.mul h1).add (hb.mul h2)).congr_of_eventuallyEq h).mfderiv
  simp [h3, h0, hD, D']

/-- Functions which agree up to a factor have surjective derivatives at the same zeros. -/
theorem IsConformalAt.surjective_mfderiv {f g : M → ℂ} {x : M} (h : IsConformalAt I f g x)
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (h0 : g x = 0)
    (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x) := by
  obtain ⟨a, ha, ha0, h⟩ := h
  have hs' : ∀ z : ℂ, ∃ v, der I g x v = z := hs
  intro (w : ℂ)
  rcases h with h | h
  · obtain ⟨v, hv⟩ := hs' (w / a x)
    refine ⟨v, (der_apply hg ha.self_of_nhds contMDiffAt_const h0 (β := fun _ => 0)
      (h.mono fun y hy => by rw [hy, zero_mul, add_zero]) v).trans ?_⟩
    rw [hv, mul_div_cancel₀ _ ha0, zero_mul, add_zero]
  · obtain ⟨v, hv⟩ := hs' (conj (w / a x))
    refine ⟨v, (der_apply hg (α := fun _ => 0) contMDiffAt_const ha.self_of_nhds h0
      (h.mono fun y hy => by rw [hy, zero_mul, zero_add]) v).trans ?_⟩
    rw [hv, Complex.conj_conj, mul_div_cancel₀ _ ha0, zero_mul, zero_add]

/-- A combination of a number and its conjugate vanishes only for zero if the first coefficient is
greater. -/
private theorem mul_add_mul_conj_eq_zero_iff {a b w : ℂ} (h : ‖b‖ < ‖a‖) :
    a * w + b * conj w = 0 ↔ w = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => by simp [h1]⟩
  have h2 : ‖a‖ * ‖w‖ = ‖b‖ * ‖w‖ := by
    rw [← norm_mul, eq_neg_of_add_eq_zero_left h1, norm_neg, norm_mul, RCLike.norm_conj]
  by_contra h3
  exact h.ne' (mul_right_cancel₀ (norm_ne_zero_iff.2 h3) h2)

/-- The derivative of a combination whose first coefficient is greater. -/
private theorem surjective_mul_add_mul_conj {g α β : M → ℂ} {x : M}
    (hg : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g x) (hs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x))
    (hα : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α x) (hβ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ β x) (h0 : g x = 0)
    (h : ‖β x‖ < ‖α x‖) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun y => α y * g y + β y * conj (g y)) x) := fun w => by
  obtain ⟨z, hz⟩ := surjective_of_norm_lt h w
  obtain ⟨v, rfl⟩ := hs z
  exact ⟨v, (der_apply hg hα hβ h0 (.of_forall fun _ => rfl) v).trans hz⟩

/-- **A combination of an equation and its conjugate** is an equation of the same submanifold if the
first coefficient is greater. -/
theorem IsEquation.mul_add_mul_conj {S : Set M} {g a b : M → ℂ} (hg : IsEquation I S g)
    (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b) (h : ∀ x, ‖b x‖ < ‖a x‖) :
    IsEquation I S fun x => a x * g x + b x * conj (g x) where
  contMDiff x := (contMDiffAt_complex_mul (ha x) (hg.contMDiff x)).add
    (contMDiffAt_complex_mul (hb x) (contMDiffAt_complex_conj (hg.contMDiff x)))
  eq_zero_iff x := (mul_add_mul_conj_eq_zero_iff (h x)).trans (hg.eq_zero_iff x)
  surjective x hx := surjective_mul_add_mul_conj (hg.contMDiff x) (hg.surjective x hx) (ha x) (hb x)
    ((hg.eq_zero_iff x).2 hx) (h x)

/-- A combination of an equation on an open set and its conjugate. -/
theorem IsEquationSystem.mul_add_mul_conj {S U : Set M} {g a b : M → ℂ}
    (hg : IsEquationSystem I S (fun _ : Unit => U) fun _ => g) (ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a)
    (hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b) (h : ∀ x ∈ U, ‖b x‖ < ‖a x‖) :
    IsEquationSystem I S (fun _ : Unit => U) fun _ x => a x * g x + b x * conj (g x) where
  isOpen := hg.isOpen
  contMDiffOn i x hx := by
    have h1 := (hg.contMDiffOn i).contMDiffAt ((hg.isOpen i).mem_nhds hx)
    exact ((contMDiffAt_complex_mul (ha x) h1).add
      (contMDiffAt_complex_mul (hb x) (contMDiffAt_complex_conj h1))).contMDiffWithinAt
  eq_zero_iff {i x} hx := (mul_add_mul_conj_eq_zero_iff (h x hx)).trans (hg.eq_zero_iff (i := i) hx)
  surjective {i x} hx hS := surjective_mul_add_mul_conj
    ((hg.contMDiffOn i).contMDiffAt ((hg.isOpen i).mem_nhds hx)) (hg.surjective (i := i) hx hS)
    (ha x) (hb x) ((hg.eq_zero_iff (i := i) hx).2 hS) (h x hx)
  isConformalAt _ _ := .refl _ _

/-- A factor makes the first coefficient positive. -/
private theorem exists_norm_lt_re {f g α β : M → ℂ} {x : M}
    (hα : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α y ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ β y)
    (h : ∀ᶠ y in 𝓝 x, f y = α y * g y + β y * conj (g y)) (hlt : ‖β x‖ < ‖α x‖) :
    ∃ a b : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ b y ∧
      ‖b y‖ < (a y).re ∧ IsConformalAt I (fun z => a z * g z + b z * conj (g z)) f y := by
  set c := conj (α x)
  have hα0 : 0 < ‖α x‖ := (norm_nonneg _).trans_lt hlt
  have hc : c ≠ 0 := by simpa [c] using norm_pos_iff.1 hα0
  have h1 : ∀ᶠ y in 𝓝 x, ‖c * β y‖ < (c * α y).re := by
    have h2 := hα.self_of_nhds
    refine Tendsto.eventually_lt (continuousAt_const.mul h2.2.continuousAt).norm
      (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul h2.1.continuousAt)) ?_
    have h3 : (c * α x).re = ‖α x‖ * ‖α x‖ := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, sq]
    have h4 : ‖c * β x‖ = ‖α x‖ * ‖β x‖ := by rw [norm_mul, RCLike.norm_conj]
    exact (h4.trans_lt (by gcongr)).trans_eq h3.symm
  refine ⟨fun y => c * α y, fun y => c * β y, ?_⟩
  filter_upwards [hα, h1, h.eventually_nhds] with y hy hy1 hy2
  exact ⟨contMDiffAt_complex_mul contMDiffAt_const hy.1,
    contMDiffAt_complex_mul contMDiffAt_const hy.2, hy1, fun _ => c,
    .of_forall fun _ => contMDiffAt_const, hc, .inl (hy2.mono fun z hz => by rw [hz]; ring)⟩

/-- A sum of equations which have the same orientation and are conformal to `f`. -/
private theorem isConformalAt_sum {ι : Type*} {A : Finset ι} (hA : A.Nonempty) {y : M}
    {g f e : M → ℂ} {α β : ι → M → ℂ} {r : ι → M → ℝ}
    (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g z) (hgy : g y = 0)
    (hgs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g y))
    (hα : ∀ i ∈ A, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (α i) y ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (β i) y ∧
      ‖β i y‖ < (α i y).re)
    (hr : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (r i))
    (he : ∀ᶠ z in 𝓝 y, e z = ∑ i ∈ A, r i z • (α i z * g z + β i z * conj (g z)))
    (hes : Surjective (mfderiv I 𝓘(ℝ, ℂ) e y))
    (hf : ∀ i ∈ A, IsConformalAt I (fun z => α i z * g z + β i z * conj (g z)) f y) :
    IsConformalAt I e f y := by
  obtain ⟨j, hj⟩ := hA
  set u : ι → M → ℂ := fun i z => α i z * g z + β i z * conj (g z)
  have h1 (i) (hi : i ∈ A) : ∃ c : M → ℂ, (∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ c z) ∧
      ∀ᶠ z in 𝓝 y, u i z = c z * u j z := by
    obtain ⟨c, hc, hc0, h1 | h1⟩ := (hf i hi).trans (hf j hj).symm
    · exact ⟨c, hc, h1⟩
    · have h2 := der_apply hg.self_of_nhds (hα i hi).1 (hα i hi).2.1 hgy (.of_forall fun _ => rfl)
      have h3 := der_apply (f := u i) (α := fun z => c z * conj (β j z))
        (β := fun z => c z * conj (α j z)) hg.self_of_nhds
        (contMDiffAt_complex_mul hc.self_of_nhds (contMDiffAt_complex_conj (hα j hj).2.1))
        (contMDiffAt_complex_mul hc.self_of_nhds (contMDiffAt_complex_conj (hα j hj).1)) hgy
        (h1.mono fun z hz => hz.trans (by simp only [map_add, map_mul, Complex.conj_conj]; ring))
      obtain ⟨h4, h5⟩ := eq_and_eq_of_forall fun z => by
        obtain ⟨v, rfl⟩ := hgs z
        exact (h2 v).symm.trans (h3 v)
      have h6 : ‖α i y‖ = ‖c y‖ * ‖β j y‖ := by rw [h4, norm_mul, RCLike.norm_conj]
      have h7 : ‖β i y‖ = ‖c y‖ * ‖α j y‖ := by rw [h5, norm_mul, RCLike.norm_conj]
      have h8 : ‖β j y‖ ≤ ‖α j y‖ := (hα j hj).2.2.le.trans (Complex.re_le_norm _)
      have h9 : ‖β i y‖ < ‖α i y‖ := (hα i hi).2.2.trans_le (Complex.re_le_norm _)
      rw [h6, h7] at h9
      exact absurd h9 (not_lt.2 (by gcongr))
  choose! c hc hcu using h1
  set b : M → ℂ := fun z => ∑ i ∈ A, r i z • c i z
  have hb : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ b z := by
    filter_upwards [(Finset.eventually_all A).2 hc] with z hz
    exact contMDiffAt_finsetSum fun i hi => (hr i).contMDiffAt.smul (hz i hi)
  have heb : ∀ᶠ z in 𝓝 y, e z = b z * u j z := by
    filter_upwards [he, (Finset.eventually_all A).2 hcu] with z hz hz'
    rw [hz, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [smul_mul_assoc, ← hz' i hi]
  refine IsConformalAt.trans ⟨b, hb, fun hb0 => ?_, .inl heb⟩ (hf j hj)
  obtain ⟨v, hv⟩ := hes (1 : ℂ)
  have hu : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (u j) y :=
    (contMDiffAt_complex_mul (hα j hj).1 hg.self_of_nhds).add
      (contMDiffAt_complex_mul (hα j hj).2.1 (contMDiffAt_complex_conj hg.self_of_nhds))
  have h2 := der_apply (f := e) (g := u j) (β := fun _ => 0) hu hb.self_of_nhds contMDiffAt_const
    (by simp [u, hgy]) (by simpa using heb) v
  rw [hb0, zero_mul, zero_mul, add_zero] at h2
  exact one_ne_zero (α := ℂ) (hv.symm.trans h2)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- **Two equations near a zero.**  One of them is a combination of the other one and its conjugate,
and the coefficients do not have the same size. -/
theorem exists_eq_mul_add_mul_conj_of_surjective {f g : M → ℂ} {x : M}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y) (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y)
    (hfs : Surjective (mfderiv I 𝓘(ℝ, ℂ) f x)) (hgs : Surjective (mfderiv I 𝓘(ℝ, ℂ) g x))
    (h0 : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) (hx : g x = 0) :
    ∃ α β : M → ℂ, (∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α y ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ β y) ∧
      (∀ᶠ y in 𝓝 x, f y = α y * g y + β y * conj (g y)) ∧ ‖α x‖ ≠ ‖β x‖ := by
  obtain ⟨α, β, hα, h⟩ := exists_eq_mul_add_mul_conj hf hg hgs h0
  refine ⟨α, β, hα, h, norm_ne_of_surjective fun w => ?_⟩
  obtain ⟨v, hv⟩ := hfs w
  exact ⟨der I g x v,
    (der_apply hg.self_of_nhds hα.self_of_nhds.1 hα.self_of_nhds.2 hx h v).symm.trans hv⟩

variable {S C K U : Set M} {g : M → ℂ} {κ : Type*} {V : κ → Set M} {f : κ → M → ℂ}

/-- The new equation near a point. -/
private theorem exists_nhds_equation (hS : IsClosed S) (hC : IsClosed C) (hU : IsOpen U)
    (hg : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ g U) (h0 : ∀ x ∈ U, g x = 0 ↔ x ∈ S)
    (hs : ∀ x ∈ U ∩ S, Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) (h : IsEquationSystem I S V f)
    (hCV : S ∩ C ⊆ ⋃ k, V k) {x : M} (hxU : x ∈ U) :
    ∃ (N : Set M) (α β : M → ℂ), IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
      (∀ y ∈ N, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α y ∧ ContMDiffAt I 𝓘(ℝ, ℂ) ∞ β y ∧ ‖β y‖ < (α y).re) ∧
      (Disjoint N C ∨ ∀ k, ∀ y ∈ N ∩ V k,
        IsConformalAt I (fun z => α z * g z + β z * conj (g z)) (f k) y) := by
  by_cases hxS : x ∈ S
  swap
  · refine ⟨U ∩ Sᶜ, fun _ => 1, fun _ => 0, hU.inter hS.isOpen_compl, ⟨hxU, hxS⟩,
      inter_subset_left, fun y _ => ⟨contMDiffAt_const, contMDiffAt_const, by simp⟩,
      .inr fun k y hy => .of_ne_zero ?_ ?_ ?_ ?_⟩
    · filter_upwards [hU.mem_nhds hy.1.1] with z hz
      simpa using hg.contMDiffAt (hU.mem_nhds hz)
    · filter_upwards [(h.isOpen k).mem_nhds hy.2] with z hz
        using (h.contMDiffOn k).contMDiffAt ((h.isOpen k).mem_nhds hz)
    · simpa using mt (h0 y hy.1.1).1 hy.1.2
    · exact mt (h.eq_zero_iff hy.2).1 hy.1.2
  have hx : x ∈ U ∩ S := ⟨hxU, hxS⟩
  by_cases hxC : x ∈ C
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hCV ⟨hx.2, hxC⟩)
    have hUx := hU.mem_nhds hx.1
    have hVx := (h.isOpen k).mem_nhds hk
    have hg' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y := by
      filter_upwards [hU.mem_nhds hx.1] with y hy using hg.contMDiffAt (hU.mem_nhds hy)
    have hf' : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f k) y := by
      filter_upwards [hVx] with y hy using (h.contMDiffOn k).contMDiffAt ((h.isOpen k).mem_nhds hy)
    have hfg0 : ∀ᶠ y in 𝓝 x, g y = 0 → f k y = 0 := by
      filter_upwards [hUx, hVx] with y hy hy' hgy using (h.eq_zero_iff hy').2 ((h0 y hy).1 hgy)
    obtain ⟨α, β, hα, hfg, hne⟩ := exists_eq_mul_add_mul_conj_of_surjective hf' hg'
      (h.surjective hk hx.2) (hs x hx) hfg0 ((h0 x hx.1).2 hx.2)
    obtain ⟨a, b, hab⟩ : ∃ a b : M → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ a y ∧
        ContMDiffAt I 𝓘(ℝ, ℂ) ∞ b y ∧ ‖b y‖ < (a y).re ∧
          IsConformalAt I (fun z => a z * g z + b z * conj (g z)) (f k) y := by
      rcases hne.lt_or_gt with hlt | hlt
      · obtain ⟨a, b, hab⟩ := exists_norm_lt_re (f := fun y => conj (f k y)) (g := g)
          (α := fun y => conj (β y)) (β := fun y => conj (α y))
          (hα.mono fun y hy => ⟨contMDiffAt_complex_conj hy.2, contMDiffAt_complex_conj hy.1⟩)
          (hfg.mono fun y hy => by
            simp only [hy, map_add, map_mul, Complex.conj_conj]; ring) (by simpa using hlt)
        refine ⟨a, b, hab.mono fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.trans ?_⟩⟩
        exact ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero,
          .inr (.of_forall fun _ => (one_mul _).symm)⟩
      · exact exists_norm_lt_re hα hfg hlt
    obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hUx hVx) hab)
    exact ⟨N, a, b, hNo, hxN, fun y hy => (hN hy).1.1, fun y hy => ⟨(hN hy).2.1, (hN hy).2.2.1,
      (hN hy).2.2.2.1⟩, .inr fun l y hy => (hN hy.1).2.2.2.2.trans
        (h.isConformalAt (hN hy.1).1.2 hy.2)⟩
  · exact ⟨U ∩ Cᶜ, fun _ => 1, fun _ => 0, hU.inter hC.isOpen_compl, ⟨hx.1, hxC⟩,
      inter_subset_left, fun y _ => ⟨contMDiffAt_const, contMDiffAt_const, by simp⟩,
      .inl (disjoint_compl_left.mono_left inter_subset_right)⟩

/-- A new equation near a closed set. -/
private theorem exists_equation [T2Space M] [SigmaCompactSpace M] (hS : IsClosed S)
    (hC : IsClosed C) (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hg : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ g U) (h0 : ∀ x ∈ U, g x = 0 ↔ x ∈ S)
    (hs : ∀ x ∈ U ∩ S, Surjective (mfderiv I 𝓘(ℝ, ℂ) g x)) (h : IsEquationSystem I S V f)
    (hCV : S ∩ C ⊆ ⋃ k, V k) :
    ∃ (O D : Set M) (a b : M → ℂ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ IsClosed D ∧ Disjoint D C ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ a ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ b ∧ (∀ x ∈ O, ‖b x‖ < (a x).re) ∧
      ∀ k, ∀ x ∈ O ∩ V k, x ∉ D →
        IsConformalAt I (fun y => a y * g y + b y * conj (g y)) (f k) x := by
  choose N α β hN hxN hNU hα hc using fun x : K =>
    exists_nhds_equation hS hC hU hg h0 hs h hCV (x := x) (hKU x.2)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK N hN
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxN _⟩
  set a : M → ℂ := fun y => ∑ᶠ i, ρ i y • α i y
  set b : M → ℂ := fun y => ∑ᶠ i, ρ i y • β i y
  set e : M → ℂ := fun y => a y * g y + b y * conj (g y)
  have ha : ContMDiff I 𝓘(ℝ, ℂ) ∞ a := ρ.contMDiff_finsum_smul fun i y hy => (hα i y (hρ i hy)).1
  have hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ b :=
    ρ.contMDiff_finsum_smul fun i y hy => (hα i y (hρ i hy)).2.1
  have hOU : ⋃ i, support (ρ i) ⊆ U :=
    iUnion_subset fun i => (subset_tsupport _).trans ((hρ i).trans (hNU i))
  have hlt {y : M} (hy : y ∈ ⋃ i, support (ρ i)) : ‖b y‖ < (a y).re := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    have h1 (j) (hj : j ∈ ρ.finsupport y) : ‖β j y‖ < (α j y).re :=
      (hα j y (hρ j (subset_tsupport _ ((ρ.mem_finsupport y).1 hj)))).2.2
    simp only [a, b, ← ρ.sum_finsupport_smul_eq_finsum y, Complex.re_sum, Complex.smul_re]
    refine (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨i, (ρ.mem_finsupport y).2 hi⟩
      fun j hj => ?_)
    rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg j y), smul_eq_mul]
    exact mul_lt_mul_of_pos_left (h1 j hj) ((ρ.nonneg j y).lt_of_ne' ((ρ.mem_finsupport y).1 hj))
  have hgU {y : M} (hy : y ∈ U) : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g z := by
    filter_upwards [hU.mem_nhds hy] with z hz using hg.contMDiffAt (hU.mem_nhds hz)
  have he {y : M} (hy : y ∈ U) : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ e z :=
    (hgU hy).mono fun z hz => (contMDiffAt_complex_mul ha.contMDiffAt hz).add
      (contMDiffAt_complex_mul hb.contMDiffAt (contMDiffAt_complex_conj hz))
  have hlt' {y : M} (hy : y ∈ ⋃ i, support (ρ i)) : ‖b y‖ < ‖a y‖ :=
    (hlt hy).trans_le (Complex.re_le_norm _)
  refine ⟨⋃ i, support (ρ i), ⋃ i : {i // Disjoint (N i) C}, tsupport (ρ i), a, b,
    isOpen_iUnion fun i => (ρ i).contMDiff.continuous.isOpen_support, fun x hx => ?_, hOU, ?_, ?_,
    ha, hb, fun y => hlt, fun k y hy hyD => ?_⟩
  · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem hx
    exact mem_iUnion.2 ⟨i, hi.ne'⟩
  · exact (ρ.locallyFinite.closure.comp_injective Subtype.val_injective).isClosed_iUnion
      fun i => isClosed_tsupport _
  · exact disjoint_iUnion_left.2 fun i => i.2.mono_left (hρ i)
  · by_cases hyS : y ∈ S
    · refine isConformalAt_sum (A := ρ.fintsupport y) ?_ (hgU (hOU hy.1)) ((h0 y (hOU hy.1)).2 hyS)
        (hs y ⟨hOU hy.1, hyS⟩) (fun i hi => hα i y (hρ i ((ρ.mem_fintsupport_iff y i).1 hi)))
        (fun i => (ρ i).contMDiff) ?_ (surjective_mul_add_mul_conj (hgU (hOU hy.1)).self_of_nhds
          (hs y ⟨hOU hy.1, hyS⟩) ha.contMDiffAt hb.contMDiffAt ((h0 y (hOU hy.1)).2 hyS)
          (hlt' hy.1)) fun i hi => ?_
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy.1
        exact ⟨i, (ρ.mem_fintsupport_iff y i).2 (subset_tsupport _ hi)⟩
      · filter_upwards [ρ.eventually_finsupport_subset y] with z hz
        have h1 (φ : K → M → ℂ) :
            ∑ᶠ i, ρ i z • φ i z = ∑ i ∈ ρ.fintsupport y, ρ i z • φ i z := by
          rw [← ρ.sum_finsupport_smul_eq_finsum]
          exact Finset.sum_subset hz fun i _ hi => by
            rw [notMem_support.1 fun h2 => hi ((ρ.mem_finsupport z).2 h2), zero_smul]
        simp only [a, b, h1, Finset.sum_mul, ← Finset.sum_add_distrib, smul_add, smul_mul_assoc]
      · have h1 := (ρ.mem_fintsupport_iff y i).1 hi
        exact (hc i).resolve_left (fun h2 => hyD (mem_iUnion.2 ⟨⟨i, h2⟩, h1⟩)) k y ⟨hρ i h1, hy.2⟩
    · refine .of_ne_zero (he (hOU hy.1)) ?_ (fun h1 => hyS ((h0 y (hOU hy.1)).1
        ((mul_add_mul_conj_eq_zero_iff (hlt' hy.1)).1 h1)))
          fun h1 => hyS ((h.eq_zero_iff hy.2).1 h1)
      filter_upwards [(h.isOpen k).mem_nhds hy.2] with z hz
        using (h.contMDiffOn k).contMDiffAt ((h.isOpen k).mem_nhds hz)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Replace one equation, and take a closed set away from the domains of the others. -/
private theorem IsEquationSystem.update [DecidableEq κ] (h : IsEquationSystem I S V f) (j : κ)
    {O D : Set M} {e : M → ℂ} (hO : IsOpen O) (hD : IsClosed D)
    (he : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ e O) (he0 : ∀ x ∈ O, e x = 0 ↔ x ∈ S)
    (hes : ∀ x ∈ O, x ∈ S → Surjective (mfderiv I 𝓘(ℝ, ℂ) e x))
    (hc : ∀ k, ∀ x ∈ O ∩ V k, x ∉ D → IsConformalAt I e (f k) x) :
    IsEquationSystem I S (Function.update (fun k => V k \ D) j O) (Function.update f j e) where
  isOpen k := by
    rcases eq_or_ne k j with rfl | hk
    · simpa using hO
    · simpa [hk] using (h.isOpen k).sdiff hD
  contMDiffOn k := by
    rcases eq_or_ne k j with rfl | hk
    · simpa using he
    · simpa [hk] using (h.contMDiffOn k).mono sdiff_subset
  eq_zero_iff {k x} hx := by
    rcases eq_or_ne k j with rfl | hk
    · rw [update_self] at hx ⊢
      exact he0 x hx
    · rw [update_of_ne hk] at hx ⊢
      exact h.eq_zero_iff hx.1
  surjective {k x} hx := by
    rcases eq_or_ne k j with rfl | hk
    · rw [update_self] at hx ⊢
      exact hes x hx
    · rw [update_of_ne hk] at hx ⊢
      exact h.surjective hx.1
  isConformalAt {k l x} hx hx' := by
    rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne j l with rfl | hl
    · exact .refl _ x
    · rw [update_self] at hx ⊢
      rw [update_of_ne hl.symm] at hx' ⊢
      exact hc l x ⟨hx, hx'.1⟩ hx'.2
    · rw [update_self] at hx' ⊢
      rw [update_of_ne hk.symm] at hx ⊢
      exact (hc k x ⟨hx', hx.1⟩ hx.2).symm
    · rw [update_of_ne hk.symm] at hx ⊢
      rw [update_of_ne hl.symm] at hx' ⊢
      exact h.isConformalAt hx.1 hx'.1

/-- **Systems of local equations.**  A closed submanifold of codimension two with finitely many
local equations `g i` off `C` has a system of local equations, which contains a given one near
`C`. -/
theorem exists_isEquationSystem [T2Space M] [SigmaCompactSpace M] (hS : IsClosed S)
    (hC : IsClosed C) {ι : Type*} [Finite ι] {U : ι → Set M} {g : ι → M → ℂ}
    (hU : ∀ i, IsOpen (U i)) (hg : ∀ i, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (g i) (U i))
    (hSU : S \ interior C ⊆ ⋃ i, U i) (h0 : ∀ i, ∀ x ∈ U i, g i x = 0 ↔ x ∈ S)
    (hs : ∀ i, ∀ x ∈ U i ∩ S, Surjective (mfderiv I 𝓘(ℝ, ℂ) (g i) x))
    (h : IsEquationSystem I S V f) (hCV : S ∩ C ⊆ ⋃ k, V k) :
    ∃ (W : κ ⊕ ι → Set M) (e : κ ⊕ ι → M → ℂ), IsEquationSystem I S W e ∧ S ⊆ ⋃ n, W n ∧
      ∀ k, e (.inl k) = f k ∧ W (.inl k) ⊆ V k ∧ S ∩ C ∩ V k ⊆ W (.inl k) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨K, hSK, hK, hKU⟩ := exists_subset_iUnion_closed_subset (hS.sdiff isOpen_interior) hU
    (fun _ _ => toFinite _) hSU
  have hind (A : Finset ι) : ∃ (W : κ ⊕ ι → Set M) (e : κ ⊕ ι → M → ℂ), IsEquationSystem I S W e ∧
      S ∩ (C ∪ ⋃ i ∈ A, K i) ⊆ ⋃ n, W n ∧ (∀ i ∉ A, W (.inr i) = ∅) ∧
      ∀ k, e (.inl k) = f k ∧ W (.inl k) ⊆ V k ∧ S ∩ C ∩ V k ⊆ W (.inl k) := by
    induction A using Finset.induction_on with
    | empty =>
      refine ⟨Sum.elim V fun _ => ∅, Sum.elim f fun _ => 0, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_,
        fun _ _ => rfl, fun k => ⟨rfl, subset_rfl, inter_subset_right⟩⟩
      · exact Sum.rec h.isOpen fun _ => isOpen_empty
      · exact Sum.rec h.contMDiffOn fun _ => contMDiffOn_const
      · rintro (k | i) x hx
        exacts [h.eq_zero_iff hx, hx.elim]
      · rintro (k | i) x hx
        exacts [h.surjective hx, hx.elim]
      · rintro (k | i) (l | j) x hx hx'
        exacts [h.isConformalAt hx hx', hx'.elim, hx.elim, hx.elim]
      · simpa [iUnion_sum] using hCV
    | insert j A hj ih =>
      obtain ⟨W, e, he, hW, hWA, hk⟩ := ih
      obtain ⟨O, D, a, b, hO, hSO, hOU, hD, hDC, ha, hb, hab, hc⟩ := exists_equation hS
        (hC.union (isClosed_biUnion_finset fun i _ => hK i)) (hK j) (hU j) (hKU j) (hg j) (h0 j)
        (hs j) he hW
      have hab' (x) (hx : x ∈ O) : ‖b x‖ < ‖a x‖ := (hab x hx).trans_le (Complex.re_le_norm _)
      have hgO {x} (hx : x ∈ O) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g j) x :=
        (hg j).contMDiffAt ((hU j).mem_nhds (hOU hx))
      refine ⟨_, _, he.update (.inr j) hO hD (fun x hx => ((contMDiffAt_complex_mul (ha x)
        (hgO hx)).add (contMDiffAt_complex_mul (hb x) (contMDiffAt_complex_conj
          (hgO hx)))).contMDiffWithinAt) (fun x hx => (mul_add_mul_conj_eq_zero_iff
        (hab' x hx)).trans (h0 j x (hOU hx))) (fun x hx hxS => surjective_mul_add_mul_conj (hgO hx)
          (hs j x ⟨hOU hx, hxS⟩) (ha x) (hb x) ((h0 j x (hOU hx)).2 hxS) (hab' x hx)) hc, ?_,
        fun i hi => ?_, fun k => ?_⟩
      · rintro x ⟨hxS, hx⟩
        by_cases hxO : x ∈ O
        · exact mem_iUnion.2 ⟨.inr j, by rwa [update_self]⟩
        · rw [Finset.set_biUnion_insert, union_left_comm] at hx
          have hx' := hx.resolve_left fun h1 => hxO (hSO h1)
          obtain ⟨n, hn⟩ := mem_iUnion.1 (hW ⟨hxS, hx'⟩)
          have hnj : n ≠ .inr j := by
            rintro rfl
            rwa [hWA j hj] at hn
          refine mem_iUnion.2 ⟨n, ?_⟩
          rw [update_of_ne hnj]
          exact ⟨hn, fun hxD => disjoint_left.1 hDC hxD hx'⟩
      · rw [Finset.mem_insert, not_or] at hi
        rw [update_of_ne fun h1 => hi.1 (Sum.inr_injective h1), hWA i hi.2, empty_sdiff]
      · rw [update_of_ne Sum.inl_ne_inr, update_of_ne Sum.inl_ne_inr]
        exact ⟨(hk k).1, sdiff_subset.trans (hk k).2.1, fun x hx => ⟨(hk k).2.2 hx, fun hxD =>
          disjoint_left.1 hDC hxD (.inl hx.1.2)⟩⟩
  have := Fintype.ofFinite ι
  obtain ⟨W, e, he, hW, -, hk⟩ := hind Finset.univ
  refine ⟨W, e, he, fun x hx => hW ⟨hx, or_iff_not_imp_left.2 fun hxC => ?_⟩, hk⟩
  simpa using hSK ⟨hx, mt (interior_subset ·) hxC⟩

/-- **Equations with given angles.**  Near a closed part of the domain of the equation `g` the
submanifold has another equation which is, near `C`, a given local equation up to factors and
conjugation.  It is a combination of `g` and its conjugate. -/
theorem IsEquationSystem.exists_mul_add_mul_conj [T2Space M] [SigmaCompactSpace M]
    (hg : IsEquationSystem I S (fun _ : Unit => U) fun _ => g) (hS : IsClosed S) (hK : IsClosed K)
    (hKU : K ⊆ U) (hC : IsClosed C) (h : IsEquationSystem I S V f) (hCV : S ∩ C ⊆ ⋃ k, V k) :
    ∃ (O : Set M) (a b : M → ℂ), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ a ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ b ∧ (∀ x ∈ O, ‖b x‖ < (a x).re) ∧ ∀ k, ∀ x ∈ O ∩ V k ∩ C,
        IsConformalAt I (fun y => a y * g y + b y * conj (g y)) (f k) x := by
  obtain ⟨O, D, a, b, hO, hKO, hOU, -, hDC, ha, hb, hab, hc⟩ := exists_equation hS hC hK
    (hg.isOpen ()) hKU (hg.contMDiffOn ()) (fun x hx => hg.eq_zero_iff (i := ()) hx)
    (fun x hx => hg.surjective (i := ()) hx.1 hx.2) h hCV
  exact ⟨O, a, b, hO, hKO, hOU, ha, hb, hab,
    fun k x hx => hc k x hx.1 (disjoint_right.1 hDC hx.2)⟩

/-- A submanifold with one equation has another one which is, near `C`, a given local equation up to
factors and conjugation. -/
theorem IsEquation.exists_isConformalAt [T2Space M] [SigmaCompactSpace M] (hg : IsEquation I S g)
    (hC : IsClosed C) (h : IsEquationSystem I S V f) (hCV : S ∩ C ⊆ ⋃ k, V k) :
    ∃ e, IsEquation I S e ∧ ∀ k, ∀ x ∈ V k ∩ C, IsConformalAt I e (f k) x := by
  obtain ⟨O, a, b, -, hO, -, ha, hb, hab, hc⟩ := (hg.isEquationSystem fun _ =>
    isOpen_univ).exists_mul_add_mul_conj hg.isClosed isClosed_univ subset_rfl hC h hCV
  obtain rfl := univ_subset_iff.1 hO
  exact ⟨_, hg.mul_add_mul_conj ha hb fun x => (hab x trivial).trans_le (Complex.re_le_norm _),
    fun k x hx => hc k x ⟨⟨trivial, hx.1⟩, hx.2⟩⟩

end Manifold
