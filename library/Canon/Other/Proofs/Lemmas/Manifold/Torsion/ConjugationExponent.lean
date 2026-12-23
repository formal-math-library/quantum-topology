import Canon.Other.Proofs.Lemmas.KnotPolynomial.PotentialInversion

/-!
# The exponent of a function pinned down by conjugation

Let a function of the logarithms `w` of variables `tⱼ` be, up to sign, a fixed monomial times a
function that inversion of the variables keeps up to sign. If inversion takes it, up to sign, to
itself times the monomial of exponent `-2k`, then the first monomial may be taken to be that of
exponent `k`. The Alexander–Conway function is one that inversion keeps up to sign.

## Main results

* `Canon.exists_sign_eq_exp_mul_of_conjugate`
* `Canon.Link.IsUnsignedAlexanderConwayFunction.exists_sign_eq_exp_mul`
-/

noncomputable section

open Complex

namespace Canon

variable {n : ℕ}

/-- A function that is, up to sign at each point, `exp (v ⬝ w)` times `f`, where `f` is even or
odd, and `exp (2 (k ⬝ w))` times its value at `-w`, is `exp (k ⬝ w)` times `f` up to sign. -/
theorem exists_sign_eq_exp_mul_of_conjugate {f rel : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hneg : ∀ w ∈ U, -w ∈ U) (hf : ContinuousOn f U) {c : ℂ} (hc : c ^ 2 = 1)
    (hsymm : ∀ w ∈ U, f (-w) = c * f w) {v k : Fin n → ℤ}
    (hrel : ∀ w ∈ U, ∃ ε : ℤˣ, rel w = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * w i) * f w)
    (hconj : ∀ w ∈ U, f w ≠ 0 →
      ∃ ε : ℤˣ, rel w = ((ε : ℤ) : ℂ) * exp (2 * ∑ i, (k i : ℂ) * w i) * rel (-w))
    {w : Fin n → ℂ} (hw : w ∈ U) :
    ∃ ε : ℤˣ, rel w = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * w i) * f w := by
  by_cases h0 : ∀ z ∈ U, f z = 0
  · obtain ⟨ε, h⟩ := hrel w hw
    exact ⟨ε, by rw [h, h0 w hw, mul_zero, mul_zero]⟩
  push Not at h0
  obtain ⟨z, hz, hfz⟩ := h0
  have hsq : ∀ ε : ℤˣ, ((ε : ℤ) : ℂ) ^ 2 = 1 := fun ε => by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  -- comparing the two descriptions at `x` and `-x`
  have key : ∀ x ∈ U, f x ≠ 0 → exp (4 * ∑ i, ((v i - k i : ℤ) : ℂ) * x i) = 1 := by
    intro x hx hfx
    obtain ⟨e₁, h₁⟩ := hrel x hx
    obtain ⟨e₂, h₂⟩ := hconj x hx hfx
    obtain ⟨e₃, h₃⟩ := hrel (-x) (hneg x hx)
    rw [h₁, h₃, hsymm x hx] at h₂
    set a := ∑ i, (v i : ℂ) * x i
    set b := ∑ i, (k i : ℂ) * x i
    have hab : exp (∑ i, (v i : ℂ) * (-x) i) = (exp a)⁻¹ := by
      simp [a, ← exp_neg]
    rw [hab] at h₂
    have h : ((e₁ : ℤ) : ℂ) * exp a ^ 2 = e₂ * e₃ * c * exp (2 * b) := by
      field_simp at h₂
      linear_combination h₂
    rw [show 4 * ∑ i, ((v i - k i : ℤ) : ℂ) * x i = 4 * a - 4 * b by
      simp only [a, b, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring,
      exp_sub, div_eq_one_iff_eq (exp_ne_zero _)]
    calc exp (4 * a) = (((e₁ : ℤ) : ℂ) * exp a ^ 2) ^ 2 := by
          rw [mul_pow, hsq, one_mul, ← pow_mul, ← exp_nat_mul]; norm_num
      _ = (exp (2 * b)) ^ 2 := by
          rw [h, mul_pow, mul_pow, mul_pow, hsq, hsq, hc, one_mul, one_mul, one_mul]
      _ = exp (4 * b) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  suffices hvk : v = k by
    subst hvk
    exact hrel w hw
  funext j
  by_contra hne
  -- a small real step in the coordinate `j` stays where `f` does not vanish
  have hg : Continuous fun s : ℝ => z + Pi.single (M := fun _ => ℂ) j (s : ℂ) :=
    continuous_const.add ((continuous_single j).comp continuous_ofReal)
  have hO : IsOpen {x | x ∈ U ∧ f x ≠ 0} := by
    convert hf.isOpen_inter_preimage hU (isOpen_ne (x := (0 : ℂ))) using 1
    rfl
  obtain ⟨s, hs, hs0⟩ : ∃ s : ℝ, z + Pi.single j (s : ℂ) ∈ {x | x ∈ U ∧ f x ≠ 0} ∧ s ≠ 0 := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hg) 0 (by simp [hz, hfz])
    exact ⟨r / 2, hball (Metric.mem_ball.2 (by simp [abs_of_pos hr]; linarith)), by positivity⟩
  have h1 := key _ hs.1 hs.2
  have hsum : ∑ i, ((v i - k i : ℤ) : ℂ) * (z + Pi.single j (s : ℂ) : Fin n → ℂ) i =
      ∑ i, ((v i - k i : ℤ) : ℂ) * z i + ((((v j - k j : ℤ) : ℝ) * s : ℝ) : ℂ) := by
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [hsum, mul_add, exp_add, key z hz hfz, one_mul,
    show (4 : ℂ) * ((((v j - k j : ℤ) : ℝ) * s : ℝ) : ℂ) =
      ((4 * (((v j - k j : ℤ) : ℝ) * s) : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp, ofReal_eq_one, Real.exp_eq_one_iff] at h1
  simp [hs0, sub_eq_zero, hne] at h1

/-- Inverting the variables keeps the Alexander–Conway function up to sign. -/
theorem Link.IsUnsignedAlexanderConwayFunction.exists_apply_neg {L : Link}
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ c : ℂ, c ^ 2 = 1 ∧ ∀ z, f (-z) = c * f z := by
  obtain ⟨-, p, ⟨x, φ, -, -, hs⟩, -, rfl⟩ := hf
  replace hs : negExponents p = p ∨ negExponents p = -p := hs
  rcases hs with hp | hp
  · exact ⟨if L.numComponents = 1 then -1 else 1, by split_ifs <;> simp, fun z => by
      rw [alexanderConwayValue_apply_neg, hp]⟩
  · exact ⟨-(if L.numComponents = 1 then -1 else 1), by split_ifs <;> simp, fun z => by
      rw [alexanderConwayValue_apply_neg, hp, alexanderConwayValue, alexanderConwayValue,
        ← squaresHom_apply, ← squaresHom_apply, map_neg]
      ring⟩

/-- The Alexander–Conway function is continuous where no `exp (2 wᵢ)` is one. -/
theorem Link.IsUnsignedAlexanderConwayFunction.continuousOn {L : Link}
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ContinuousOn f {w | ∀ i, exp (2 * w i) ≠ 1} := by
  obtain ⟨-, p, -, -, rfl⟩ := hf
  unfold alexanderConwayValue
  refine ContinuousOn.div (by simp only [Finsupp.sum]; fun_prop) (by split_ifs <;> fun_prop)
    fun z hz => ?_
  split_ifs with hm
  · exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 fun e => hz i <| by
      rw [two_mul, exp_add]; nth_rw 2 [e]; rw [← exp_add, add_neg_cancel, exp_zero]
  · exact one_ne_zero

/-- A function that is, up to sign, `exp (v ⬝ w)` times the Alexander–Conway function and
`exp (2 (k ⬝ w))` times its value at `-w` is `exp (k ⬝ w)` times that function up to sign. -/
theorem Link.IsUnsignedAlexanderConwayFunction.exists_sign_eq_exp_mul {L : Link}
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
    {rel : (Fin L.numComponents → ℂ) → ℂ} {v k : Fin L.numComponents → ℤ}
    (hrel : ∀ w : Fin L.numComponents → ℂ, (∀ i, exp (2 * w i) ≠ 1) →
      ∃ ε : ℤˣ, rel w = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * w i) * f w)
    (hconj : ∀ w : Fin L.numComponents → ℂ, (∀ i, exp (2 * w i) ≠ 1) → f w ≠ 0 →
      ∃ ε : ℤˣ, rel w = ((ε : ℤ) : ℂ) * exp (2 * ∑ i, (k i : ℂ) * w i) * rel (-w))
    {w : Fin L.numComponents → ℂ} (hw : ∀ i, exp (2 * w i) ≠ 1) :
    ∃ ε : ℤˣ, rel w = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * w i) * f w := by
  obtain ⟨c, hc, hsymm⟩ := hf.exists_apply_neg
  have hc' := hf.continuousOn
  have hopen : IsOpen {w : Fin L.numComponents → ℂ | ∀ i, exp (2 * w i) ≠ 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (by fun_prop) continuous_const
  refine exists_sign_eq_exp_mul_of_conjugate hopen (fun z hz i => ?_) ?_ hc
    (fun z _ => hsymm z) hrel hconj hw
  · simpa [exp_neg] using hz i
  · exact hc'

end Canon
