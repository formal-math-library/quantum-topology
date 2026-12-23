/-
The non-perturbative root with its base point at a branchpoint, as in the examples of the source.
-/
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Kernel
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Root
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.EllipticRoot

/-!
# The base point at a branchpoint, as Borot and Eynard take it

On the elliptic curves of p.45 the integrals of a one-form from `o` to `p` and from `ι(o)` to `ι(p)`
have the sum `F(p) + C`, where `F` is a function on the curve that changes its sign with the sheets,
and the constant `C` depends only on `o`.  The kernel `ψ^[2|2](p, o; ι(p), ι(o))` is written here
with these constants.  In the examples of pp.47 to 50, with `o` at a branchpoint, they are zero.

## Main definitions

* `TopologicalRecursion.IsOddPrimitive`: the function `F`.
* `TopologicalRecursion.kernelOfConstants`: the kernel with the constants `C`.

## Main result

* `TopologicalRecursion.PalindromicCurve.isRamifiedRoot_iff_constants`
-/

noncomputable section

open Polynomial Filter Set FurtherTheory Published2.Hyperelliptic Supplements.RamifiedRoot
open TopologicalRecursion.Symmetry
open scoped Topology Manifold ContDiff

namespace TopologicalRecursion

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g : ℕ} {A B : Fin g → ℝ → X}

section Definitions

variable (S : EynardOrantin.SpectralCurve x ℓ A B) (σ : X → X) (y : X → ℂ)

/-- The function `F` of `p = (x, y)` that changes its sign with `y` and for which the integral of
the one-form `φ` from `o` and `σ o` to `p` and `σ p` is `F(p) - F(o)`.  So `F = 0` where `y = 0`, at
the branchpoints.

See more: borot-eynard-all-order-asymptotics p.45 -/
structure IsOddPrimitive (φ F : X → ℂ) : Prop where
  /-- Its differences are the integrals over a path and its image under `σ`. -/
  integral_add_integral : ∀ c : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c →
    (∀ t ∈ Icc (0 : ℝ) 1, x (c t) ≠ 0 ∧ c t ∉ S.ramification) →
      integralAlong φ c + integralAlong φ (σ ∘ c) = F (c 1) - F (c 0)
  /-- It changes its sign with the sheets. -/
  neg : ∀ p q, x p ≠ 0 → x q = x p → y q = -y p → F q = -F p

open Classical in
/-- The function `F` that belongs to the one-form `φ`. -/
def oddPrimitive (φ : X → ℂ) : X → ℂ :=
  if h : ∃ F, IsOddPrimitive S σ y φ F then h.choose else 0

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] [TopologicalSpace X]
  [ChartedSpace ℂ X] in
/-- The integral of a form in `n` points, where `I 0` integrates one-forms in the first point,
`I 1` in the second, … -/
def iteratedValue : (n : ℕ) → (Fin n → (X → ℂ) → ℂ) → ((Fin n → X) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | n + 1, I, f => I 0 fun p => iteratedValue n (Fin.tail I) fun q => f (Fin.cons p q)

/-- The exponential of the series `∑ X^(2h-2+n) / n! ∫ ⋯ ∫ ω^h_n` over all `h` and `n` with
`2h - 2 + n > 0`, where `∫ = ∑ j, w j • I j`. -/
def valueSeries {ι : Type} [Fintype ι] (w : ι → ℂ) (I : ι → (X → ℂ) → ℂ) : PowerSeries ℂ :=
  (PowerSeries.exp ℂ).subst (PowerSeries.mk fun χ => if χ = 0 then 0 else
    ∑ h ∈ Finset.range (χ + 2), ((χ + 2 - 2 * h).factorial : ℂ)⁻¹ *
      ∑ e : Fin (χ + 2 - 2 * h) → ι, (∏ i, w (e i)) *
        iteratedValue (χ + 2 - 2 * h) (I ∘ e) (S.form h (χ + 2 - 2 * h)))

/-- The kernel `ψ^[2|2](p, o; σ p, σ o)` of p.27 at `ħ`, with the primitives of p.45: the integral
of a one-form `φ` from `o`, `σ o` to `p`, `σ p` is `F(p) + C φ`.  The number `E` stands for the
factor made of prime forms, and the path `γ` leads from `o` to `p`.

See more: borot-eynard-all-order-asymptotics p.27
See more: borot-eynard-all-order-asymptotics p.45 -/
def kernelOfConstants (C : (X → ℂ) → ℂ) (E : ℂ) (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ) (ħ : ℂ)
    (γ : ℝ → X) (v : ℝ → ℂ) : ℂ × PowerSeries ℂ :=
  let τ := RiemannSurface.periodMatrix A B (normalisedForm S)
  let action (γ : ℝ → X) (v : ℝ → ℂ) : ℂ := ∫ t in (0 : ℝ)..1, v t * formAlong S.du γ t
  let ζ := thetaArgument τ (fun i => action (A i) (vA i)) (fun i => action (B i) (vB i)) ħ
  let a : Fin g → ℂ := fun i =>
    integralAlong (normalisedForm S i) γ + integralAlong (normalisedForm S i) (σ ∘ γ)
  let ϑ := RiemannSurface.thetaWithCharacteristic τ μ ν
  let chain (φ : X → ℂ) : ℂ := oddPrimitive S σ y φ (γ 1) + C φ
  let cycle (i : Fin g) (φ : X → ℂ) : ℂ := integralAlong φ (B i)
  (Complex.exp ((action γ v + action (σ ∘ γ) (-v)) / ħ) * E * (ϑ (ζ + a) / ϑ ζ),
    thetaMean τ μ ν (ζ + a) (fun p => valueSeries S (Sum.elim (fun _ : Unit => 1) p)
      (Sum.elim (fun _ => chain) cycle)) * (thetaMean τ μ ν ζ fun p => valueSeries S p cycle)⁻¹)

end Definitions

variable {S : EynardOrantin.SpectralCurve x ℓ A B} {σ : X → X} {y : X → ℂ}

/-- The integral of a linear combination of the one-forms of the recursion. -/
theorem integralAlong_eq_sum {K : Type*} [Fintype K] {k : K → ℂ} {i : K → S.ramification × ℕ}
    {f : X → ℂ} (hf : ∀ p ∉ S.ramification, f p = ∑ a, k a * evenForm S (i a) p) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) (h : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ S.ramification) :
    integralAlong f c = ∑ a, k a * integralAlong (evenForm S (i a)) c := by
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, formAlong f c t =
      ∑ a, k a * formAlong (evenForm S (i a)) c t := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simp only [formAlong, hf _ (h t ht), Finset.sum_mul, mul_assoc]
  refine (intervalIntegral.integral_congr h1).trans ?_
  rw [intervalIntegral.integral_finsetSum fun a _ => (ContinuousOn.intervalIntegrable
    (continuousOn_evenForm S (i a) hc (uIcc_of_le (zero_le_one' ℝ) ▸ h))).const_mul _]
  exact Finset.sum_congr rfl fun a _ => intervalIntegral.integral_const_mul _ _

/-- The rule `I` integrates linear combinations of the one-forms of the recursion, which have the
integrals `c`. -/
def IsLinearValue (S : EynardOrantin.SpectralCurve x ℓ A B) (I : (X → ℂ) → ℂ)
    (c : S.ramification × ℕ → ℂ) : Prop :=
  ∀ {K : Type u} [Fintype K] (k : K → ℂ) (i : K → S.ramification × ℕ) (f : X → ℂ),
    (∀ p ∉ S.ramification, f p = ∑ a, k a * evenForm S (i a) p) → I f = ∑ a, k a * c (i a)

/-- A sum of products of one-forms is integrated factor by factor. -/
theorem iteratedValue_eq_sum {n : ℕ} {I : Fin n → (X → ℂ) → ℂ}
    {c : Fin n → S.ramification × ℕ → ℂ} (hI : ∀ l, IsLinearValue S (I l) (c l)) {K : Type u}
    [Fintype K] {k : K → ℂ} {i : K → Fin n → S.ramification × ℕ} {f : (Fin n → X) → ℂ}
    (hf : ∀ q : Fin n → X, (∀ l, q l ∉ S.ramification) →
      f q = ∑ a, k a * ∏ l, evenForm S (i a l) (q l)) :
    iteratedValue n I f = ∑ a, k a * ∏ l, c l (i a l) := by
  induction n generalizing k with
  | zero =>
    rw [iteratedValue, hf _ fun l => l.elim0]
    simp
  | succ n ih =>
    rw [iteratedValue, hI 0 (fun a => k a * ∏ l : Fin n, c l.succ (i a l.succ)) (fun a => i a 0)]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.prod_univ_succ]
      ring
    · intro p hp
      rw [ih (I := Fin.tail I) (c := fun l => c l.succ) (k := fun a => k a * evenForm S (i a 0) p)
        (i := fun a l => i a l.succ) (fun l => hI _) fun q hq => ?_]
      · exact Finset.sum_congr rfl fun a _ => by ring
      · rw [hf _ (Fin.cases hp hq)]
        simp [Fin.prod_univ_succ, mul_assoc]

/-- **The series depends only on the integrals of the one-forms of the recursion**, so that it is
that of finite parts if these have the same sums. -/
theorem valueSeries_eq_finitePartSeries {z : ℝ → ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    {ι ι' : Type} [Fintype ι] [Fintype ι'] {w : ι → ℂ} {w' : ι' → ℂ} {I : ι → (X → ℂ) → ℂ}
    {c : ι → S.ramification × ℕ → ℂ} (hI : ∀ j, IsLinearValue S (I j) (c j)) {γ : ι' → ℝ → X}
    (hγ : ∀ j, ∀ t ∈ Ioc (0 : ℝ) 1, γ j t ∉ S.ramification) {c' : S.ramification × ℕ → ι' → ℂ}
    (hc' : ∀ i j, HasFinitePart z (formAlong (evenForm S i) (γ j)) (c' i j))
    (h : ∀ i, ∑ j, w j * c j i = ∑ j, w' j * c' i j) :
    valueSeries S w I = finitePartSeries S z w' γ := by
  rw [valueSeries, finitePartSeries]
  congr 3
  funext χ
  split_ifs with hχ
  · rfl
  refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
  have hn : 2 < 2 * l + (χ + 2 - 2 * l) := by omega
  rw [sum_iteratedFinitePart_form S hz hn w' hγ hc']
  have h1 (e : Fin (χ + 2 - 2 * l) → ι) := iteratedValue_eq_sum (I := I ∘ e) (c := c ∘ e)
    (fun j => hI (e j)) fun q hq => form_eq_numberSum S hn le_rfl q hq
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← h]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_mul_distrib, mul_left_comm]
  rfl

/-- A part of an integral with a finite part. -/
theorem eq_sub_of_hasFinitePart {z f z' f' : ℝ → ℂ} {c c' : ℂ} (h : HasFinitePart z f c)
    (h' : HasFinitePart z' f' c') {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) (hz : ∀ t, z' t = z (s * t))
    (hf : ∀ t, f' t = s * f (s * t)) : c' = c - ∫ t in s..1, f t := by
  obtain ⟨-, h1, P, hP, h2⟩ := h
  refine h'.unique ⟨h'.1, h'.2.1, P, hP, ?_⟩
  have h3 : Tendsto (fun t => s * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Continuous.tendsto' (by fun_prop) _ _ (mul_zero s)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hs.1 ht
  refine ((h2.comp h3).sub_const (∫ t in s..1, f t)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h4 : s * t ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hs.1 ht.1, mul_le_one₀ hs.2 ht.1.le ht.2⟩
  have h5 : ∫ u in t..1, f' u = ∫ u in s * t..s, f u := by
    have h6 := intervalIntegral.smul_integral_comp_mul_left f s (a := t) (b := 1)
    rw [mul_one, ← intervalIntegral.integral_smul] at h6
    rw [← h6]
    exact intervalIntegral.integral_congr fun u _ => hf u
  have h6 : IntervalIntegrable f MeasureTheory.volume (s * t) s := (h1 _ h4).mono_set (by
    rw [uIcc_of_le h4.2, uIcc_of_le (mul_le_of_le_one_right hs.1.le ht.2)]
    exact Icc_subset_Icc_right hs.2)
  rw [Function.comp_apply, h5, hz, ← intervalIntegral.integral_add_adjacent_intervals h6 (h1 s hs)]
  ring

namespace PalindromicCurve

variable {E : Equation 1} {U V : Set X} {u v : X → ℂ} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {γ : ℝ → X} {z : ℝ → ℂ}

/-- The exchange of the sheets, with its properties. -/
theorem exists_sheets (h : IsModel E U V x y u v) (S : EynardOrantin.SpectralCurve x ℓ A B)
    (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ) : ∃ j, IsSheetInvolution x j ∧
      ActsAsNeg η j ∧ (∀ a ∈ S.ramification, j a = a) ∧ (∀ p, x p ≠ 0 → y (j p) = -y p) ∧
        ∀ p q, x p ≠ 0 → x q = x p → y q = -y p → q = j p := by
  obtain ⟨j, hj, hjy⟩ := exists_isSheetInvolution h hσ
  have hU (p : X) (hp : x p ≠ 0) : p ∈ U := by_contra fun h1 => hp (x_eq_zero h hσ h1)
  refine ⟨j, hj, actsAsNeg_of_isSheetInvolution h hη hj hjy, fun a ha => ?_,
    fun p hp => (hjy p (hU p hp)).2, fun p q hp hx hy => ?_⟩
  · obtain ⟨h3, h4⟩ := mem_and_eq_zero_of_mem_ramification h S ha
    exact h.affine.bijOn.injOn (hjy a h3).1 h3
      (Prod.ext (hj.map_x a) (by rw [(hjy a h3).2, h4, neg_zero]))
  · exact h.affine.bijOn.injOn (hU q (hx ▸ hp)) (hjy p (hU p hp)).1
      (Prod.ext (hx.trans (hj.map_x p).symm) (hy.trans (hjy p (hU p hp)).2.symm))

/-- The one-forms of the recursion have odd primitives. -/
theorem exists_isOddPrimitive (h : IsModel E U V x y u v) (hη : IsPeriodData A B η τ)
    (hσ : IsInversion x ℓ σ) (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2)
    (i : S.ramification × ℕ) : ∃ F, IsOddPrimitive S σ y (evenForm S i) F := by
  obtain ⟨j, hj, hjη, hjS, -, hjq⟩ := exists_sheets h S hη hσ
  obtain ⟨Φ, hΦ⟩ := exists_chainPrimitive S hη hσ (actsAsNeg_of_isInversion h hη hσ hσy) i
  refine ⟨fun p => (Φ p - Φ (j p)) / 2, fun c hc hcS => ?_, fun p q hp hx hy => ?_⟩
  · have hcS' : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ S.ramification := fun t ht => (hcS t ht).2
    have e1 := hΦ c hc hcS'
    have e2 := hΦ (j ∘ c) (((contMDiff_real hj.contMDiff).of_le le_top).comp hc) fun t ht h =>
      hcS' t ht (by
        have := hjS _ h
        rw [Function.comp_apply, hj.involutive] at this
        exact this ▸ h)
    have e3 : σ ∘ j ∘ c = j ∘ σ ∘ c := congrArg (· ∘ c) (hj.comp_comm hσ hjS i.1)
    rw [e3, integralAlong_evenForm_comp hη hj hjη i (hjS _ i.1.2) hc hcS',
      integralAlong_evenForm_comp hη hj hjη i (hjS _ i.1.2)
        (((contMDiff_real hσ.contMDiff).of_le le_top).comp hc) fun t ht h =>
          hcS' t ht ((involution_mem_ramification hσ).1 h)] at e2
    simp only [Function.comp_apply] at e2
    linear_combination e1 / 2 - e2 / 2
  · rw [hjq p q hp hx hy, hj.involutive]
    ring

/-- Linear combinations of odd primitives. -/
theorem isOddPrimitive_sum (hσ : IsInversion x ℓ σ) {F : S.ramification × ℕ → X → ℂ}
    (hF : ∀ i, IsOddPrimitive S σ y (evenForm S i) (F i)) {K : Type*} [Fintype K] {k : K → ℂ}
    {i : K → S.ramification × ℕ} {f : X → ℂ}
    (hf : ∀ p ∉ S.ramification, f p = ∑ a, k a * evenForm S (i a) p) :
    IsOddPrimitive S σ y f fun p => ∑ a, k a * F (i a) p := by
  refine ⟨fun c hc hcS => ?_, fun p q hp hx hy => ?_⟩
  · rw [integralAlong_eq_sum hf hc fun t ht => (hcS t ht).2, integralAlong_eq_sum hf
      (((contMDiff_real hσ.contMDiff).of_le le_top).comp hc) fun t ht h =>
        (hcS t ht).2 ((involution_mem_ramification hσ).1 h), ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← mul_add, (hF (i a)).integral_add_integral c hc hcS, mul_sub]
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [(hF (i a)).neg p q hp hx hy, mul_neg]

/-- The part of a path from the time `s` on. -/
theorem integral_add_integral_part {φ F : X → ℂ} (hF : IsOddPrimitive S σ y φ F)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hx : ∀ s ∈ Icc (0 : ℝ) 1, x (γ s) ≠ 0)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫ t in s..1, formAlong φ γ t) + ∫ t in s..1, formAlong φ (σ ∘ γ) t = F (γ 1) - F (γ s) := by
  have h2 := hF.integral_add_integral (fun t => γ (s + (1 - s) * t))
    (hγ.comp (ContDiff.contMDiff (by fun_prop))) fun t ht => by
      have h3 : s + (1 - s) * t ∈ Ioc (0 : ℝ) 1 :=
        ⟨by nlinarith [hs.1, hs.2, ht.1], by nlinarith [hs.1, hs.2, ht.2]⟩
      exact ⟨hx _ (Ioc_subset_Icc_self h3), h1 _ h3⟩
  have h3 := integralAlong_comp_affine φ γ s
  have h4 := integralAlong_comp_affine φ (σ ∘ γ) s
  rw [← h3, ← h4]
  exact h2.trans (by simp)

/-- Near a branchpoint the two points over a value of `x` are joined by a path. -/
theorem exists_path_between_sheets (h : IsModel E U V x y u v) (hσ : IsInversion x ℓ σ) {j : X → X}
    (hj : IsSheetInvolution x j) (hjS : ∀ a ∈ S.ramification, j a = a)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification) (hx : x (γ 0) ≠ 0)
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) :
    ∃ s ∈ Ioc (0 : ℝ) 1, ∃ δ : ℝ → X, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ ∧ δ 0 = j (γ s) ∧ δ 1 = γ s ∧
      ∀ t, x (δ t) ≠ 0 ∧ δ t ∉ S.ramification := by
  have hU : γ 0 ∈ U := by_contra fun h1 => hx (x_eq_zero h hσ h1)
  have h2 : ∀ᶠ q in 𝓝[≠] (γ 0), x q ≠ 0 ∧ q ∉ S.ramification := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (((h.affine.mdifferentiableOn_x _
      hU).continuousWithinAt.continuousAt (h.affine.isOpen.mem_nhds hU)).eventually_ne hx),
      nhdsNE_le_cofinite _ S.ramification.finite_toSet.compl_mem_cofinite] with q e1 e2
    exact ⟨e1, e2⟩
  have h3 : Tendsto j (𝓝[≠] (γ 0)) (𝓝[≠] (γ 0)) := by
    have h4 := hj.contMDiff.continuous.tendsto (γ 0)
    rw [hjS _ h0] at h4
    refine tendsto_nhdsWithin_iff.2 ⟨h4.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq h5
    exact hq (hj.involutive.injective (h5.trans (hjS _ h0).symm))
  have h4 : Tendsto γ (𝓝[>] 0) (𝓝[≠] (γ 0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hγ.continuous.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs h5
    exact h1 s hs (h5 ▸ h0)
  obtain ⟨s, ⟨δ, e1, e2, e3, e4⟩, hs⟩ := ((((h3.comp h4).prodMk h4).eventually
    (eventually_exists_path (γ 0) h2)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact ⟨s, hs, δ, e1, e2, e3, e4⟩

/-- **The odd primitive is unique** at the points that are joined with a branchpoint. -/
theorem isOddPrimitive_unique (h : IsModel E U V x y u v) (hη : IsPeriodData A B η τ)
    (hσ : IsInversion x ℓ σ) (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, x (γ s) ≠ 0) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    {φ F F' : X → ℂ} (hF : IsOddPrimitive S σ y φ F) (hF' : IsOddPrimitive S σ y φ F') :
    F (γ 1) = F' (γ 1) := by
  obtain ⟨j, hj, -, hjS, hjy, -⟩ := exists_sheets h S hη hσ
  obtain ⟨s, hs, δ, e1, e2, e3, e4⟩ := exists_path_between_sheets h hσ hj hjS hγ h0
    (hx 0 (left_mem_Icc.2 zero_le_one)) h1
  have hxs := hx s (Ioc_subset_Icc_self hs)
  have e5 := (hF.integral_add_integral δ e1 fun t _ => e4 t).symm.trans
    (hF'.integral_add_integral δ e1 fun t _ => e4 t)
  rw [e2, e3, hF.neg _ _ hxs (hj.map_x _) (hjy _ hxs),
    hF'.neg _ _ hxs (hj.map_x _) (hjy _ hxs)] at e5
  have e6 := (integral_add_integral_part hF hγ hx h1 hs).symm.trans
    (integral_add_integral_part hF' hγ hx h1 hs)
  linear_combination e6 + e5 / 2

/-- The function `oddPrimitive` is an odd primitive if there is one. -/
theorem isOddPrimitive_oddPrimitive {φ F : X → ℂ} (hF : IsOddPrimitive S σ y φ F) :
    IsOddPrimitive S σ y φ (oddPrimitive S σ y φ) := by
  have h1 : ∃ F, IsOddPrimitive S σ y φ F := ⟨F, hF⟩
  rw [oddPrimitive, dif_pos h1]
  exact h1.choose_spec

/-- **The constants vanish at a branchpoint.**  The finite parts of the integrals of a one-form of
the recursion from `o` to `p` and from `σ o` to `σ p` have the sum `F(p)`. -/
theorem exists_hasFinitePart_evenForm (h : IsModel E U V x y u v) (hη : IsPeriodData A B η τ)
    (hσ : IsInversion x ℓ σ) (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (h0 : γ 0 ∈ S.ramification)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, x (γ s) ≠ 0) (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification)
    (hz : ContinuousOn z (Icc 0 1))
    (hz2 : ∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t)
    {i : S.ramification × ℕ} {F : X → ℂ} (hF : IsOddPrimitive S σ y (evenForm S i) F) :
    ∃ c₁ c₂, HasFinitePart z (formAlong (evenForm S i) γ) c₁ ∧
      HasFinitePart z (formAlong (evenForm S i) (σ ∘ γ)) c₂ ∧ c₁ + c₂ = F (γ 1) := by
  obtain ⟨j, hj, hjη, hjS, hjy, -⟩ := exists_sheets h S hη hσ
  obtain ⟨s, hs, δ, e1, e2, e3, e4⟩ := exists_path_between_sheets h hσ hj hjS hγ h0
    (hx 0 (left_mem_Icc.2 zero_le_one)) h1
  obtain ⟨Φ, hΦ⟩ := exists_chainPrimitive S hη hσ (actsAsNeg_of_isInversion h hη hσ hσy) i
  obtain ⟨c₁, -, hc₁⟩ := exists_hasBranchIntegral_evenForm i hγ h0 h1 hz one_ne_zero
    (by simpa only [one_mul] using hz2)
  obtain ⟨c₂, -, hc₂⟩ := exists_hasBranchIntegral_evenForm i (γ := σ ∘ γ)
    (((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ) ((involution_mem_ramification hσ).2 h0)
    (fun s hs h => h1 s hs ((involution_mem_ramification hσ).1 h)) hz (neg_ne_zero.2 one_ne_zero)
    fun s hs => by
      simp only [formAlong_du_comp hσ hγ, Pi.neg_apply, intervalIntegral.integral_neg, ← hz2 s hs,
        neg_one_mul]
  refine ⟨c₁, c₂, hc₁, hc₂, ?_⟩
  -- the first part of the path
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hs.1.le ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
  have hf (φ : X → ℂ) (γ : ℝ → X) (t : ℝ) :
      formAlong φ (fun t => γ (s * t)) t = s * formAlong φ γ (s * t) := by
    simpa only [zero_add] using formAlong_comp_affine φ γ 0 s t
  obtain ⟨d₁, d₂, hd₁, hd₂, hd⟩ := exists_hasFinitePart_chain (γ := fun t => γ (s * t))
    (z := fun t => z (s * t)) hη hσ hj hjη hjS (by rwa [mul_zero])
    (hγ.comp (ContDiff.contMDiff (by fun_prop)))
    (fun t ht => h1 _ ⟨mul_pos hs.1 ht.1, (hst t (Ioc_subset_Icc_self ht)).2⟩)
    (hz.comp (by fun_prop) hst) (fun t ht => by
      rw [hz2 _ (hst t ht)]
      have h6 := intervalIntegral.smul_integral_comp_mul_left (formAlong S.du γ) s (a := 0) (b := t)
      rw [mul_zero, ← intervalIntegral.integral_smul] at h6
      rw [← h6]
      exact intervalIntegral.integral_congr fun u _ => (hf _ _ u).symm)
    e1 (by rw [e2, mul_one]) (by rw [e3, mul_one]) (fun t _ => (e4 t).2) i hΦ
  have hxs := hx s (Ioc_subset_Icc_self hs)
  have e5 := hF.integral_add_integral δ e1 fun t _ => e4 t
  rw [e2, e3, hF.neg _ _ hxs (hj.map_x _) (hjy _ hxs)] at e5
  have e6 := integral_add_integral_part hF hγ hx h1 hs
  have e7 := eq_sub_of_hasFinitePart hc₁ hd₁ hs (fun _ => rfl) (hf _ _)
  have e8 := eq_sub_of_hasFinitePart hc₂ hd₂ hs (fun _ => rfl) (hf _ (σ ∘ γ))
  linear_combination hd + e5 / 2 + e6 - e7 - e8

variable {vA vB : Fin g → ℝ → ℂ} {μ ν : Fin g → ℂ} {ħ : ℂ} {w : ℝ → ℂ}

/-- The kernel with the constants `C`, through the finite parts of the integrals. -/
theorem kernelWith_eq_kernelOfConstants (hσ : IsInversion x ℓ σ)
    (hB : ∀ i s, B i s ∉ S.ramification) (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (h1 : ∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) {C : (X → ℂ) → ℂ}
    {c : S.ramification × ℕ → ℂ}
    (hC : IsLinearValue S (fun φ => oddPrimitive S σ y φ (γ 1) + C φ) c)
    (hc : ∀ i, ∃ c₁ c₂, HasFinitePart z (formAlong (evenForm S i) γ) c₁ ∧
      HasFinitePart z (formAlong (evenForm S i) (σ ∘ γ)) c₂ ∧ c₁ + c₂ = c i) (E : ℂ) :
    kernelWith S (iteratedFinitePart z) E vA vB μ ν ħ ![γ, σ ∘ γ] ![w, -w] =
      kernelOfConstants S σ y C E vA vB μ ν ħ γ w := by
  choose c₁ c₂ hc₁ hc₂ hc using hc
  have h2 (i : Fin g) : IsLinearValue S (fun φ => integralAlong φ (B i))
      fun e => integralAlong (evenForm S e) (B i) := fun _ _ _ hf =>
    integralAlong_eq_sum hf (S.isMarking.contMDiff i).2 fun t _ => hB i t
  have h3 (e : S.ramification × ℕ) (i : Fin g) :
      HasFinitePart z (formAlong (evenForm S e) (B i)) (integralAlong (evenForm S e) (B i)) :=
    hasFinitePart_of_intervalIntegrable hz (ContinuousOn.intervalIntegrable
      (continuousOn_evenForm S e (S.isMarking.contMDiff i).2 fun t _ => hB i t))
  have h4 (p : Fin g → ℂ) : valueSeries S p (fun i φ => integralAlong φ (B i)) =
      seriesWith S (iteratedFinitePart z) p B :=
    valueSeries_eq_finitePartSeries hz h2 (fun i t _ => hB i t) h3 fun _ => rfl
  have h5 (p : Fin g → ℂ) : valueSeries S (Sum.elim (fun _ : Unit => 1) p)
      (Sum.elim (fun _ φ => oddPrimitive S σ y φ (γ 1) + C φ) fun i φ => integralAlong φ (B i)) =
        seriesWith S (iteratedFinitePart z) (Sum.elim (fun _ => 1) p)
          (Sum.elim ![γ, σ ∘ γ] B) := by
    refine valueSeries_eq_finitePartSeries hz
      (c := Sum.elim (fun _ => c) fun i e => integralAlong (evenForm S e) (B i))
      (Sum.rec (fun _ => hC) h2) (c' := fun e => Sum.elim ![c₁ e, c₂ e] fun i =>
        integralAlong (evenForm S e) (B i)) ?_ ?_ fun e => ?_
    · rintro (i | i) t ht
      · fin_cases i
        exacts [h1 t ht, fun h => h1 t ht ((involution_mem_ramification hσ).1 h)]
      · exact hB i t
    · rintro e (i | i)
      · fin_cases i
        exacts [hc₁ e, hc₂ e]
      · exact h3 e i
    · simp [← hc]
  simp only [kernelWith, kernelOfConstants, h4, h5, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- **The Weierstrass forms.**  For a root `a` of the polynomial the odd primitive of the form with
its double pole over `a` is the function of p.45. -/
theorem isOddPrimitive_form (h : IsModel E U V x y u v) (hP : E.1.Monic) (h4 : E.1.natDegree = 4)
    (hr : E.1.reverse = E.1) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2) {a : ℂ} (ha : E.1.eval a = 0) :
    IsOddPrimitive S σ y (form E.1 a x y) fun p => primitive a (x p) (y p) := by
  have hU (p : X) (hp : x p ≠ 0) : p ∈ U := by_contra fun h1 => hp (x_eq_zero h hσ h1)
  refine ⟨fun c hc hcS => ?_, fun p q _ hx hy => ?_⟩
  · have h0 := hcS 0 (left_mem_Icc.2 zero_le_one)
    obtain ⟨e1, e2, -⟩ := ne_of_notMem_ramification S hr ha h.affine (hU _ h0.1) h0.1 h0.2
    exact (integralAlong_add_integralAlong_comp S hP h4 hr ha h.affine hσ
      hσy hc
        (fun t ht => ⟨hU _ (hcS t ht).1, (hcS t ht).1⟩)
          (fun t ht => (hcS t (Ioc_subset_Icc_self ht)).2) e1 e2).2.2
  · rw [hx, hy, primitive, primitive]
    ring

/-- **The base point at a branchpoint is that of Borot and Eynard.**  As on p.45, let the smooth
model of the curve of `x = m²` and `ℓ` be the elliptic curve `y² = P(x)`, for a palindromic
polynomial `P` of degree four with leading coefficient one, with the involution
`ι (x, y) = (1 / x, y / x²)`.  For a one-form `φ` let `F φ` be the function that changes its sign
with `y` and whose differences are the integrals of `φ` over paths and their images under `ι`.  For
the Weierstrass form with its double pole over a root `a` of `P` it is
`y (1 / a - a) / (2 (x - a) (x - 1 / a))`.

* For any other base point `o` the kernel `ψ^[2|2](p, o; ι(p), ι(o))` is made of the integrals
  `F φ p + C φ` with the constants `C φ = -F φ o`, which do not depend on `p`.
* For a base point at a branchpoint `J^np(p) = r T` is the square root of the same expression with
  the constants `C φ = 0`, as on p.47.  Its factor made of prime forms is infinite there, and the
  factor `z` by which it is multiplied depends neither on `p` nor on `ħ`.

See more: borot-eynard-all-order-asymptotics p.35
See more: borot-eynard-all-order-asymptotics p.45
See more: borot-eynard-all-order-asymptotics p.47 -/
theorem isRamifiedRoot_iff_constants (h : IsModel E U V x y u v) (hP : E.1.Monic)
    (h4 : E.1.natDegree = 4) (hr : E.1.reverse = E.1) (S : EynardOrantin.SpectralCurve x ℓ A B)
    (hη : IsPeriodData A B η τ) (hσ : IsInversion x ℓ σ)
    (hσy : ∀ p ∈ U, x p ≠ 0 → y (σ p) = y p / x p ^ 2) (hB : ∀ i s, B i s ∉ S.ramification)
    (vA vB : Fin g → ℝ → ℂ) (μ ν : Fin g → ℂ) (ħ : ℂ) (γ : ℝ → X) (w : ℝ → ℂ)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, x (γ s) ≠ 0) :
    let F : (X → ℂ) → X → ℂ := oddPrimitive S σ y
    let K (C : (X → ℂ) → ℂ) (E : ℂ) : ℂ × PowerSeries ℂ :=
      kernelOfConstants S σ y C E vA vB μ ν ħ γ w
    (ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ S.ramification) →
      ∀ (hAB : ∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i))
        (hw : IsLogBranch ℓ γ w),
        nonperturbativeKernel S (γ := ![γ, σ ∘ γ]) (v := ![w, -w]) hAB
          (Fin.forall_fin_two.2 ⟨hw, hw.neg hσ⟩) μ ν ħ =
            K (fun φ => -F φ (γ 0)) (primeFactor S ![γ, σ ∘ γ])) ∧
    (γ 0 ∈ S.ramification → ∀ (z : ℝ → ℂ) (r : ℂ) (T : PowerSeries ℂ),
      IsRamifiedRoot S hη hσ vA vB μ ν γ w z ħ r T ↔
        (∀ i, IsLogBranch ℓ (A i) (vA i) ∧ IsLogBranch ℓ (B i) (vB i)) ∧ IsLogBranch ℓ γ w ∧
        ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) ∧
        ContinuousOn z (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, z s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong S.du γ t) ∧
        r ≠ 0 ∧ PowerSeries.constantCoeff T = 1 ∧
        ∃ E, Tendsto (fun s => z s * primeFactor S ![cut s γ, σ ∘ cut s γ]) (𝓝[>] 0) (𝓝 E) ∧
          (r, T) ^ 2 = K 0 E) ∧
    (γ 0 ∈ S.ramification → ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ →
      (∀ s ∈ Ioc (0 : ℝ) 1, γ s ∉ S.ramification) → ∀ a, E.1.eval a = 0 →
        F (form E.1 a x y) (γ 1) =
          y (γ 1) * (1 / a - a) / (2 * (x (γ 1) - a) * (x (γ 1) - 1 / a))) := by
  intro F K
  choose G hG using exists_isOddPrimitive (S := S) h hη hσ hσy
  refine ⟨fun hγ h1 hAB hw => ?_, fun h0 z r T => ?_, fun h0 hγ h1 a ha => ?_⟩
  · have hz : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Continuous.tendsto' (by fun_prop) _ _ Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Complex.ofReal_ne_zero.2 (ne_of_gt hs)
    have hσγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (σ ∘ γ) :=
      ((contMDiff_real hσ.contMDiff).of_le le_top).comp hγ
    have h1' : ∀ s ∈ Icc (0 : ℝ) 1, (σ ∘ γ) s ∉ S.ramification := fun s hs h =>
      h1 s hs ((involution_mem_ramification hσ).1 h)
    have h2 (j : Fin 2 ⊕ Fin g) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (Sum.elim ![γ, σ ∘ γ] B j) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, Sum.elim ![γ, σ ∘ γ] B j t ∉ S.ramification := by
      rcases j with j | j
      · fin_cases j
        exacts [⟨hγ, h1⟩, ⟨hσγ, h1'⟩]
      · exact ⟨(S.isMarking.contMDiff j).2, fun t _ => hB j t⟩
    have h3 {φ Φ : X → ℂ} (hΦ : IsOddPrimitive S σ y φ Φ) :
        integralAlong φ γ + integralAlong φ (σ ∘ γ) = Φ (γ 1) - Φ (γ 0) :=
      hΦ.integral_add_integral γ hγ fun t ht => ⟨hx t ht, h1 t ht⟩
    rw [← kernelWith_iteratedIntegral hAB]
    refine Eq.trans ?_ (kernelWith_eq_kernelOfConstants (z := fun s => (s : ℂ)) hσ hB hz
      (fun s hs => h1 s (Ioc_subset_Icc_self hs)) (C := fun φ => -F φ (γ 0))
      (c := fun i => integralAlong (evenForm S i) γ + integralAlong (evenForm S i) (σ ∘ γ))
      (fun k i f hf => ?_) (fun i => ⟨_, _, hasFinitePart_of_intervalIntegrable hz
        (ContinuousOn.intervalIntegrable (continuousOn_evenForm S i hγ
          (uIcc_of_le (zero_le_one' ℝ) ▸ h1))), hasFinitePart_of_intervalIntegrable hz
        (ContinuousOn.intervalIntegrable (continuousOn_evenForm S i hσγ
          (uIcc_of_le (zero_le_one' ℝ) ▸ h1'))), rfl⟩) _)
    · exact kernelWith_congr (fun h n hn e => (iteratedFinitePart_form S hz hn
        (fun i => (h2 (e i)).1) fun i => (h2 (e i)).2).symm) _ _ _ _ _
    · beta_reduce
      rw [← sub_eq_add_neg, ← h3 (isOddPrimitive_oddPrimitive (isOddPrimitive_sum hσ hG hf)),
        integralAlong_eq_sum hf hγ h1, integralAlong_eq_sum hf hσγ h1', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => (mul_add _ _ _).symm
  · rw [isRamifiedRoot_iff_branchIntegral h0 hB]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hγ =>
      and_congr_right fun h1 => and_congr_right fun hz => and_congr_right fun hz2 => ?_
    have hγ1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ := hγ.of_le (by simp)
    have hz0 := (exists_hasFinitePart_of_mem_ramification hσ hγ1 h0 h1 (fun i s _ => hB i s) hz
      hz2).1
    have h2 (E : ℂ) : kernelWith S (iteratedBranchIntegral S) E vA vB μ ν ħ ![γ, σ ∘ γ] ![w, -w] =
        K 0 E := by
      rw [kernelWith_congr fun h n hn e => iteratedBranchIntegral_comp hσ hγ1 h0 h1 hB hz hz2 hn e]
      refine kernelWith_eq_kernelOfConstants hσ hB hz0 h1 (c := fun i => G i (γ 1))
        (fun k i f hf => ?_) (fun i => exists_hasFinitePart_evenForm h hη hσ hσy hγ1 h0 hx h1 hz hz2
          (hG i)) E
      have h3 := isOddPrimitive_sum hσ hG hf
      exact (add_zero _).trans (isOddPrimitive_unique h hη hσ hγ1 h0 hx h1
        (isOddPrimitive_oddPrimitive h3) h3)
    simp only [h2]
  · have h2 := isOddPrimitive_form (S := S) h hP h4 hr hσ hσy ha
    exact isOddPrimitive_unique h hη hσ hγ h0 hx h1 (isOddPrimitive_oddPrimitive h2) h2

end PalindromicCurve

/-- **The number of the root.**  Let two paths begin at the branchpoint `o` with the same part, and
let `r` and `r'` be the numbers of `J^np` at their end points, perhaps for two values of `ħ`.  Then
`(r / r')²` is the limit of the same quotient for base points on the paths that tend to `o`.  So the
factor `z` in `FurtherTheory.IsRamifiedRoot` is part of the factor that the conjecture of p.35
leaves open. -/
theorem tendsto_div_sq_of_isRamifiedRoot {η : Fin g → X → ℂ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {hη : IsPeriodData A B η τ} {hσ : IsInversion x ℓ σ} {vA vB : Fin g → ℝ → ℂ}
    {μ ν : Fin g → ℂ} {γ γ' : ℝ → X} {v v' z z' : ℝ → ℂ} {ħ ħ' r r' : ℂ} {T T' : PowerSeries ℂ}
    (h0 : γ 0 ∈ S.ramification) (h0' : γ' 0 ∈ S.ramification)
    (H : IsRamifiedRoot S hη hσ vA vB μ ν γ v z ħ r T)
    (H' : IsRamifiedRoot S hη hσ vA vB μ ν γ' v' z' ħ' r' T') (hz : ∀ᶠ s in 𝓝[>] 0, z' s = z s)
    {ρ ρ' : ℝ → ℂ} {U U' : ℝ → PowerSeries ℂ} (hρ : ∀ s ∈ Ioo (0 : ℝ) 1,
      IsNonperturbativeRoot S hσ vA vB μ ν (cut s γ) (cut s v) ħ (ρ s) (U s))
    (hρ' : ∀ s ∈ Ioo (0 : ℝ) 1,
      IsNonperturbativeRoot S hσ vA vB μ ν (cut s γ') (cut s v') ħ' (ρ' s) (U' s)) :
    Tendsto (fun s => (ρ s / ρ' s) ^ 2) (𝓝[>] 0) (𝓝 ((r / r') ^ 2)) := by
  obtain ⟨_, _, _, _, _, _, hr1, hr, _⟩ := isRamifiedRoot_and_mem_iff.1 ⟨H, h0⟩
  obtain ⟨_, _, _, _, _, _, hr0, hr', _⟩ := isRamifiedRoot_and_mem_iff.1 ⟨H', h0'⟩
  have h1 := hr.div hr' (pow_ne_zero 2 hr0)
  rw [← div_pow] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hz, hr.eventually_ne (pow_ne_zero 2 hr1)]
    with s hs e1 e2
  obtain ⟨_, _, _, h2, _⟩ := hρ s hs
  obtain ⟨_, _, _, h3, _⟩ := hρ' s hs
  rw [Pi.div_apply, e1, ← h2, ← h3, mul_div_mul_left _ _ (left_ne_zero_of_mul e2), div_pow]

end TopologicalRecursion

end
