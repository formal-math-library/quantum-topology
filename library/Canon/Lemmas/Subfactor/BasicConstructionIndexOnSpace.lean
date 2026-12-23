import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.IndexBridge
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.VonNeumann.Basic

/-!
# The index of `M` in the basic construction, on the given Hilbert space

Let `N ≤ M ≤ M₁` be von Neumann algebras on `H`, `E` an expectation of `M` onto `N` with a finite
quasi-basis `b`, and `e` a projection of `M₁` in the commutant of `N` with `e x e = E x e` on `M`
and `∑ j, b j e (b j)⋆ = 1`, such that `M₁` is spanned by the products `x e y` with `x`, `y` in
`M`.  If `M₁` has a trace `τ₁` with the Markov property `τ₁ (x e) = r⁻¹ τ₁ x` on `M` for a real
number `r > 0`, then

* `Subfactor.traceExpectation_eq_smul_one_of_markov`: the `τ₁`-preserving expectation of `M₁`
  onto `M` sends `e` to `r⁻¹`;
* `Subfactor.isQuasiBasis_sqrt_smul_mul`: the family `√r • (b j * e)` is a quasi-basis of `M₁`
  for this expectation;
* `Subfactor.jonesIndex_eq_of_markov`: for a factor `M`, the Jones index of `M` in `M₁` is `r`.

The input of the construction is provided by `Subfactor.exists_isQuasiBasis_sum_mul_star_eq`: a
subfactor `N ≤ M` of finite Jones index has a finite Pimsner–Popa basis `b` for the
trace-preserving expectation with `∑ i, b i * star (b i) = r • 1`, where `r > 0` is the index.
-/

namespace Subfactor

open VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {N M M₁ : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
variable {ι : Type*} [Fintype ι] {b : ι → H →L[ℂ] H} {e : H →L[ℂ] H}
variable {τ₁ : (H →L[ℂ] H) → ℂ} {r : ℝ}

/-- Under the Markov property `τ₁ (x e) = r⁻¹ τ₁ x` on `M`, the `τ₁`-preserving expectation onto
`M` sends `e` to the scalar `r⁻¹`. -/
theorem traceExpectation_eq_smul_one_of_markov (hτ₁ : M₁.IsTrace τ₁) (hMM₁ : M ≤ M₁)
    (heM₁ : e ∈ M₁) (hmarkov : ∀ x ∈ M, τ₁ (x * e) = ((r⁻¹ : ℝ) : ℂ) * τ₁ x) :
    traceExpectation M τ₁ e = ((r⁻¹ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  refine hτ₁.traceExpectation_eq hMM₁ heM₁ (M.smul_one_mem _) fun a ha => ?_
  rw [smul_mul_assoc, one_mul, hτ₁.map_smul _ (hMM₁ ha), hτ₁.mul_comm heM₁ (hMM₁ ha),
    hmarkov a ha]

/-- Under the Markov property, the `τ₁`-preserving expectation onto `M` sends `x e y` to
`r⁻¹ x y` for `x`, `y` in `M`. -/
theorem traceExpectation_mul_mul_of_markov (hτ₁ : M₁.IsTrace τ₁) (hMM₁ : M ≤ M₁)
    (heM₁ : e ∈ M₁) (hmarkov : ∀ x ∈ M, τ₁ (x * e) = ((r⁻¹ : ℝ) : ℂ) * τ₁ x)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    traceExpectation M τ₁ (x * e * y) = ((r⁻¹ : ℝ) : ℂ) • (x * y) := by
  rw [(hτ₁.isExpectation_traceExpectation hMM₁).map_mul_mul hx heM₁ hy,
    traceExpectation_eq_smul_one_of_markov hτ₁ hMM₁ heM₁ hmarkov, mul_smul_comm, mul_one,
    smul_mul_assoc]

/-- Under the Markov property, the family `√r • (b j * e)` is a quasi-basis of `M₁` for the
`τ₁`-preserving expectation onto `M`. -/
theorem isQuasiBasis_sqrt_smul_mul (hMM₁ : M ≤ M₁) (hE : IsExpectation N M E)
    (hb : IsQuasiBasis M E b) (he : IsStarProjection e) (heN : e ∈ N.commutant) (heM₁ : e ∈ M₁)
    (hEe : ∀ x ∈ M, e * x * e = E x * e)
    (hspan : ∀ T ∈ M₁, T ∈ Submodule.span ℂ {z | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y})
    (hτ₁ : M₁.IsTrace τ₁) (hr : 0 < r)
    (hmarkov : ∀ x ∈ M, τ₁ (x * e) = ((r⁻¹ : ℝ) : ℂ) * τ₁ x) :
    IsQuasiBasis M₁ (traceExpectation M τ₁) (fun j => ((Real.sqrt r : ℝ) : ℂ) • (b j * e)) := by
  have hE₁ := hτ₁.isExpectation_traceExpectation hMM₁
  have hes : star e = e := he.isSelfAdjoint.star_eq
  have hcM₁ : ∀ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) ∈ M₁ := fun j =>
    M₁.smul_mem _ (mul_mem (hMM₁ (hb.mem j)) heM₁)
  have hss : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) * ((r⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le,
      mul_inv_cancel₀ hr.ne', Complex.ofReal_one]
  refine ⟨hcM₁, fun T hT => ?_⟩
  have key : T ∈ M₁ ∧ ∑ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
      traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * T) = T := by
    refine Submodule.span_induction (p := fun T _ => T ∈ M₁ ∧
      ∑ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
        traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * T) = T)
      ?_ ?_ ?_ ?_ (hspan T hT)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨mul_mem (mul_mem (hMM₁ hx) heM₁) (hMM₁ hy), ?_⟩
      have hterm : ∀ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
          traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * (x * e * y)) =
          b j * E (star (b j) * x) * e * y := by
        intro j
        have hEj : E (star (b j) * x) ∈ N := hE.map_mem (mul_mem (star_mem (hb.mem j)) hx)
        have h1 : star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * (x * e * y) =
            ((Real.sqrt r : ℝ) : ℂ) • (E (star (b j) * x) * e * y) := by
          rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_mul, hes, smul_mul_assoc,
            ← hEe _ (mul_mem (star_mem (hb.mem j)) hx)]
          simp only [mul_assoc]
        have h2 : E (star (b j) * x) * e = e * E (star (b j) * x) :=
          mem_commutant_iff.1 heN _ hEj
        rw [h1, hE₁.map_smul _ (mul_mem (mul_mem (hMM₁ (hE.le hEj)) heM₁) (hMM₁ hy)),
          traceExpectation_mul_mul_of_markov hτ₁ hMM₁ heM₁ hmarkov (hE.le hEj) hy,
          smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, hss, one_smul,
          mul_assoc (b j) e, ← mul_assoc e, ← h2]
        simp only [mul_assoc]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, ← Finset.sum_mul,
        hb.expansion hx]
    · refine ⟨zero_mem M₁, ?_⟩
      simp [hE₁.map_zero]
    · rintro S T _ _ ⟨hS, hS'⟩ ⟨hT, hT'⟩
      refine ⟨add_mem hS hT, ?_⟩
      have hterm : ∀ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
          traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * (S + T)) =
          ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
            traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * S) +
          ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
            traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * T) := by
        intro j
        rw [mul_add, hE₁.map_add (mul_mem (star_mem (hcM₁ j)) hS)
          (mul_mem (star_mem (hcM₁ j)) hT), mul_add]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib, hS', hT']
    · rintro c T _ ⟨hT, hT'⟩
      refine ⟨M₁.smul_mem c hT, ?_⟩
      have hterm : ∀ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
          traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * (c • T)) =
          c • (((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
            traceExpectation M τ₁ (star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) * T)) := by
        intro j
        rw [mul_smul_comm, hE₁.map_smul c (mul_mem (star_mem (hcM₁ j)) hT), mul_smul_comm]
      rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, hT']
  exact key.2

/-- **The index of `M` in the basic construction.**  Let `M` be a factor, `N ≤ M ≤ M₁`, `E` an
expectation of `M` onto `N` with a finite quasi-basis `b`, and `e` a projection of `M₁` in the
commutant of `N` with `e x e = E x e` on `M` and `∑ j, b j e (b j)⋆ = 1`, such that `M₁` is
spanned by the products `x e y`.  If `M₁` has a trace `τ₁` with `τ₁ (x e) = r⁻¹ τ₁ x` on `M`
for a real number `r > 0`, then the Jones index of `M` in `M₁` is `r`. -/
theorem jonesIndex_eq_of_markov {n : ℕ} {b : Fin n → H →L[ℂ] H} (hM : M.IsFactorB)
    (hMM₁ : M ≤ M₁) (hE : IsExpectation N M E)
    (hb : IsQuasiBasis M E b) (he : IsStarProjection e) (heN : e ∈ N.commutant) (heM₁ : e ∈ M₁)
    (hEe : ∀ x ∈ M, e * x * e = E x * e) (hsum : ∑ j, b j * e * star (b j) = 1)
    (hspan : ∀ T ∈ M₁, T ∈ Submodule.span ℂ {z | ∃ x ∈ M, ∃ y ∈ M, z = x * e * y})
    (hτ₁ : M₁.IsTrace τ₁) (hr : 0 < r)
    (hmarkov : ∀ x ∈ M, τ₁ (x * e) = ((r⁻¹ : ℝ) : ℂ) * τ₁ x) :
    VonNeumannAlgebra.jonesIndex M M₁ = ENNReal.ofReal r := by
  have hq := isQuasiBasis_sqrt_smul_mul hMM₁ hE hb he heN heM₁ hEe hspan hτ₁ hr hmarkov
  refine jonesIndex_eq_of_isQuasiBasis_of_isFactor hM
    (hτ₁.isExpectation_traceExpectation hMM₁) hτ₁
    (fun x hx => hτ₁.traceExpectation_trace hMM₁ hx) hq ?_
  have hterm : ∀ j, ((Real.sqrt r : ℝ) : ℂ) • (b j * e) *
      star (((Real.sqrt r : ℝ) : ℂ) • (b j * e)) = (r : ℂ) • (b j * e * star (b j)) := by
    intro j
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_mul,
      he.isSelfAdjoint.star_eq, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le, mul_assoc (b j) e, ← mul_assoc e e,
      he.isIdempotentElem.eq, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.smul_sum, hsum]

/-- **A basis computing the index.**  For factors `N ≤ M` of finite Jones index and a trace `τ`
of `M`, the trace-preserving conditional expectation of `M` onto `N` has a finite Pimsner–Popa
basis `b` with `∑ i, b i * star (b i) = r • 1` for a real number `r > 0`, and `r` is the Jones
index of `N` in `M`. -/
theorem exists_isQuasiBasis_sum_mul_star_eq {τ : (H →L[ℂ] H) → ℂ} (hN : N.IsFactorB)
    (hM : M.IsFactorB) (hNM : N ≤ M) (hτ : M.IsTrace τ)
    (h : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) :
    ∃ (n : ℕ) (b : Fin n → H →L[ℂ] H) (r : ℝ), 0 < r ∧
      IsQuasiBasis M (traceExpectation N τ) b ∧
      ∑ i, b i * star (b i) = (r : ℂ) • (1 : H →L[ℂ] H) ∧
      VonNeumannAlgebra.jonesIndex N M = ENNReal.ofReal r := by
  obtain ⟨n, b, hb⟩ := VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ h
  have hE := hτ.isExpectation_traceExpectation hNM
  have : Nontrivial H := nontrivial_of_isTrace hτ
  obtain ⟨r, hr⟩ := hb.exists_sum_eq_smul_one hM hE
  have hr' : ∑ i, b i * star (b i) = (((r : ℝ) : ℂ)) • (1 : H →L[ℂ] H) := hr
  have h1 : 1 ≤ (r : ℝ) := hb.one_le hE hr'
  exact ⟨n, b, r, lt_of_lt_of_le one_pos h1, hb, hr',
    jonesIndex_eq_of_isQuasiBasis_of_isFactor hN hE hτ
      (fun x hx => hτ.traceExpectation_trace hNM hx) hb hr'⟩

end Subfactor
