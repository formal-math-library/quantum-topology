import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Canon.RingTheory.PowerSeries.ExpExpansion

/-!
# The degree-filtered subring of `ℚ[ν]⟦h⟧` and its symbol map

The Melvin–Morton expansion concerns a family of power series `J N ∈ ℚ⟦h⟧`, one for each
positive integer `N`, whose coefficient of `h ^ n` is a polynomial of degree at most `n` in `N`.
Such a family is the family of the evaluations at `ν = N` of one series in `h` whose
coefficients are polynomials in a variable `ν`, the coefficient of `h ^ n` having degree at most
`n`.  These series form a subring of `ℚ[ν]⟦h⟧`, and taking the coefficient of `ν ^ n h ^ n` for
every `n` is a ring homomorphism to `ℚ⟦x⟧`: the symbol.

* `MelvinMorton.degreeFiltered`: the subring.
* `MelvinMorton.symbolHom`, `MelvinMorton.evalNu c`: the symbol and the evaluation at `ν = c`,
  ring homomorphisms to `ℚ⟦x⟧`.
* `MelvinMorton.expLin a`: the unit `e^{a h}` of the subring, for `a` of degree at most one in
  `ν`; `e^{ν h}` evaluates to `e^{N h}` and has symbol `e^x`, while `e^h` has symbol `1`.
* `MelvinMorton.exists_coeff_eq_sum_and_mk_mul_eq_one`: the assembly step, which extracts the
  coefficients `b n j` and the inverse of the series of the `b n n` from a stabilising sequence
  of degree-filtered series.
-/

namespace MelvinMorton

open PowerSeries

/-- The subring of `ℚ[ν]⟦h⟧` of the series whose coefficient of `h ^ n` is a polynomial of
degree at most `n` in `ν`, for every `n`. -/
def degreeFiltered : Subring (PowerSeries (Polynomial ℚ)) where
  carrier := {f | ∀ n, (coeff n f).natDegree ≤ n}
  mul_mem' := by
    intro f g hf hg n
    rw [coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 := hf p.1
    have h2 := hg p.2
    exact Polynomial.natDegree_mul_le.trans (by omega)
  one_mem' := by
    intro n
    rw [coeff_one]
    split_ifs <;> simp
  add_mem' := by
    intro f g hf hg n
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))
  zero_mem' := by
    intro n
    simp
  neg_mem' := by
    intro f hf n
    rw [map_neg, Polynomial.natDegree_neg]
    exact hf n

/-- The symbol of a degree-filtered series: the series in one variable whose `n`-th
coefficient is the coefficient of `ν ^ n` in the coefficient of `h ^ n`. -/
noncomputable def symbolHom : degreeFiltered →+* PowerSeries ℚ where
  toFun f := PowerSeries.mk fun n => (coeff n (f : PowerSeries (Polynomial ℚ))).coeff n
  map_one' := by
    ext n
    rw [coeff_mk, Subring.coe_one, coeff_one, coeff_one]
    split_ifs with h
    · subst h
      simp
    · simp
  map_mul' := by
    intro f g
    ext n
    rw [coeff_mk, Subring.coe_mul, coeff_mul, coeff_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_mk, coeff_mk, ← hp, Polynomial.coeff_mul_add_eq_of_natDegree_le (f.2 p.1) (g.2 p.2)]
  map_zero' := by
    ext n
    simp
  map_add' := by
    intro f g
    ext n
    simp

/-- The coefficients of the symbol. -/
theorem coeff_symbolHom (f : degreeFiltered) (n : ℕ) :
    coeff n (symbolHom f) = (coeff n (f : PowerSeries (Polynomial ℚ))).coeff n := by
  simp [symbolHom]

/-- Evaluation of the polynomial variable `ν` at a rational number. -/
noncomputable def evalNu (c : ℚ) : degreeFiltered →+* PowerSeries ℚ :=
  (PowerSeries.map (Polynomial.evalRingHom c)).comp degreeFiltered.subtype

/-- The coefficients of the evaluation at `ν = c`. -/
theorem coeff_evalNu (c : ℚ) (f : degreeFiltered) (n : ℕ) :
    coeff n (evalNu c f) = (coeff n (f : PowerSeries (Polynomial ℚ))).eval c := by
  simp [evalNu]

/-! ### Exponentials of linear forms -/

/-- For a polynomial `a` of degree at most one in `ν`, the series `e^{a h}` is degree-filtered. -/
theorem rescale_exp_mem_degreeFiltered (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    rescale a (exp (Polynomial ℚ)) ∈ degreeFiltered := by
  intro n
  rw [coeff_rescale, coeff_exp]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (a ^ n).natDegree ≤ n := Polynomial.natDegree_pow_le.trans (by nlinarith)
  have h2 : (algebraMap ℚ (Polynomial ℚ) (1 / (n.factorial : ℚ))).natDegree = 0 :=
    Polynomial.natDegree_C _
  omega

/-- The series `e^{a h}`, for a polynomial `a` of degree at most one in `ν`, as a unit of the
degree-filtered subring; its inverse is `e^{-a h}`. -/
noncomputable def expLin (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) : degreeFilteredˣ where
  val := ⟨rescale a (exp (Polynomial ℚ)), rescale_exp_mem_degreeFiltered a ha⟩
  inv := ⟨rescale (-a) (exp (Polynomial ℚ)),
    rescale_exp_mem_degreeFiltered (-a) (by rwa [Polynomial.natDegree_neg])⟩
  val_inv := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_one]
    change rescale a (exp (Polynomial ℚ)) * rescale (-a) (exp (Polynomial ℚ)) = 1
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
    simp
  inv_val := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_one]
    change rescale (-a) (exp (Polynomial ℚ)) * rescale a (exp (Polynomial ℚ)) = 1
    rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero]
    simp

/-- The underlying series of the unit `e^{a h}`. -/
theorem coe_expLin (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    ((expLin a ha : degreeFiltered) : PowerSeries (Polynomial ℚ))
      = rescale a (exp (Polynomial ℚ)) :=
  rfl

/-- Evaluating `ν = c` in `e^{a h}` gives `e^{a(c) h}`. -/
theorem evalNu_expLin (c : ℚ) (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    evalNu c (expLin a ha : degreeFiltered) = rescale (a.eval c) (exp ℚ) := by
  ext n
  rw [coeff_evalNu, coe_expLin, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp,
    Polynomial.eval_mul, Polynomial.eval_pow]
  simp

/-- The symbol of `e^{a h}` is `e^{a₁ x}`, with `a₁` the coefficient of `ν` in `a`. -/
theorem symbolHom_expLin (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    symbolHom (expLin a ha : degreeFiltered) = rescale (a.coeff 1) (exp ℚ) := by
  ext n
  rw [coeff_symbolHom, coe_expLin, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp]
  have h := Polynomial.coeff_pow_of_natDegree_le (m := n) ha
  rw [mul_one] at h
  have hC : algebraMap ℚ (Polynomial ℚ) (1 / (n.factorial : ℚ))
      = Polynomial.C (1 / (n.factorial : ℚ)) := rfl
  rw [hC, Polynomial.coeff_mul_C, h]
  simp

/-- Evaluating `ν = c` in the unit `e^{a h}` gives the unit `e^{a(c) h}` of `ℚ⟦h⟧`. -/
theorem map_evalNu_expLin (c : ℚ) (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    Units.map (evalNu c : degreeFiltered →* PowerSeries ℚ) (expLin a ha)
      = PowerSeries.expUnitB (a.eval c) :=
  Units.ext (evalNu_expLin c a ha)

/-- The symbol of the unit `e^{a h}` is the unit `e^{a₁ x}` of `ℚ⟦x⟧`. -/
theorem map_symbolHom_expLin (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    Units.map (symbolHom : degreeFiltered →* PowerSeries ℚ) (expLin a ha)
      = PowerSeries.expUnitB (a.coeff 1) :=
  Units.ext (symbolHom_expLin a ha)

/-- `e^{0 h} = 1` as units of `ℚ⟦h⟧`. -/
theorem expUnit_zero : PowerSeries.expUnitB 0 = 1 := by
  apply Units.ext
  change rescale (0 : ℚ) (exp ℚ) = 1
  rw [rescale_zero]
  simp

/-- `e^{N h} = (e^h)^N` as units of `ℚ⟦h⟧`. -/
theorem expUnit_natCast (N : ℕ) : PowerSeries.expUnitB (N : ℚ) = PowerSeries.expUnitB 1 ^ N := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change rescale (N : ℚ) (exp ℚ) = (rescale (1 : ℚ) (exp ℚ)) ^ N
  rw [rescale_one, RingHom.id_apply, exp_pow_eq_rescale_exp]

/-! ### Powers of `h` -/

/-- The ideal of the degree-filtered series that are divisible by `h`. -/
noncomputable def hIdeal : Ideal degreeFiltered :=
  Ideal.comap degreeFiltered.subtype (Ideal.span {(X : PowerSeries (Polynomial ℚ))})

/-- A degree-filtered series is divisible by `h` when its constant coefficient vanishes. -/
theorem mem_hIdeal {f : degreeFiltered} :
    f ∈ hIdeal ↔ constantCoeff (f : PowerSeries (Polynomial ℚ)) = 0 := by
  rw [hIdeal, Ideal.mem_comap, Ideal.mem_span_singleton, X_dvd_iff]
  rfl

/-- The elements of the `D`-th power of `hIdeal` are divisible by `h ^ D`. -/
theorem X_pow_dvd_of_mem_hIdeal_pow {f : degreeFiltered} {D : ℕ} (h : f ∈ hIdeal ^ D) :
    (X : PowerSeries (Polynomial ℚ)) ^ D ∣ (f : PowerSeries (Polynomial ℚ)) := by
  have h1 := Ideal.le_comap_pow degreeFiltered.subtype D h
  rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1

/-- `e^{a h} - 1` is divisible by `h`. -/
theorem expLin_sub_one_mem_hIdeal (a : Polynomial ℚ) (ha : a.natDegree ≤ 1) :
    (expLin a ha : degreeFiltered) - 1 ∈ hIdeal := by
  rw [mem_hIdeal, AddSubgroupClass.coe_sub, OneMemClass.coe_one, coe_expLin, map_sub,
    ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

/-- The elements of the `D`-th power of the ideal `(e^{a h} - 1, e^{b h} - 1)` are divisible by
`h ^ D`. -/
theorem X_pow_dvd_of_mem_span_expLin_pow (a b : Polynomial ℚ) (ha : a.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) {f : degreeFiltered} {D : ℕ}
    (h : f ∈ Ideal.span {(expLin a ha : degreeFiltered) - 1, (expLin b hb : degreeFiltered) - 1}
      ^ D) :
    (X : PowerSeries (Polynomial ℚ)) ^ D ∣ (f : PowerSeries (Polynomial ℚ)) := by
  refine X_pow_dvd_of_mem_hIdeal_pow (Ideal.pow_right_mono ?_ D h)
  rw [Ideal.span_le]
  intro g hg
  rcases hg with rfl | rfl
  · exact expLin_sub_one_mem_hIdeal a ha
  · exact expLin_sub_one_mem_hIdeal b hb

/-! ### Assembly -/

/-- The assembly step of the Melvin–Morton expansion.  Let `S M` be degree-filtered series that
stabilise `h`-adically (`S M ≡ S (μ n)` modulo `h ^ (n + 1)` for `M ≥ μ n`), whose evaluations at
`ν = N` are a given series `J N` as soon as `M + 1 ≥ N`, and whose symbols are inverse to a
series `Δ` up to higher and higher order.  Then the coefficient of `h ^ n` in `J N` is a
polynomial of degree at most `n` in `N`, with coefficients `b n j` that do not depend on `N`,
and the series of the top coefficients `b n n` is the inverse of `Δ`. -/
theorem exists_coeff_eq_sum_and_mk_mul_eq_one (S : ℕ → degreeFiltered) (μ : ℕ → ℕ)
    (hμ : Monotone μ)
    (hS : ∀ n M, μ n ≤ M → (X : PowerSeries (Polynomial ℚ)) ^ (n + 1) ∣
      ((S M : PowerSeries (Polynomial ℚ)) - S (μ n)))
    (J : ℕ → PowerSeries ℚ)
    (hJ : ∀ N M : ℕ, 1 ≤ N → N ≤ M + 1 → evalNu (N : ℚ) (S M) = J N)
    (Δ : PowerSeries ℚ) (hΔ : ∀ n, (X : PowerSeries ℚ) ^ (n + 1) ∣ symbolHom (S (μ n)) * Δ - 1) :
    ∃ b : ℕ → ℕ → ℚ,
      (∀ N, 1 ≤ N → ∀ n, coeff n (J N) = ∑ j ∈ Finset.range (n + 1), b n j * (N : ℚ) ^ j) ∧
        PowerSeries.mk (fun n => b n n) * Δ = 1 := by
  have hcoeff : ∀ n M, μ n ≤ M → ∀ i, i ≤ n →
      coeff i (S M : PowerSeries (Polynomial ℚ)) =
        coeff i (S (μ n) : PowerSeries (Polynomial ℚ)) := by
    intro n M hM i hi
    have h := (X_pow_dvd_iff.mp (hS n M hM)) i (Nat.lt_succ_of_le hi)
    rwa [map_sub, sub_eq_zero] at h
  refine ⟨fun n j => (coeff n (S (μ n) : PowerSeries (Polynomial ℚ))).coeff j, ?_, ?_⟩
  · intro N hN n
    have hM : μ n ≤ max (μ n) N := le_max_left _ _
    rw [← hJ N (max (μ n) N) hN (le_trans (le_max_right _ _) (Nat.le_succ _)), coeff_evalNu,
      hcoeff n _ hM n le_rfl]
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((S (μ n)).2 n)) _
  · ext k
    have h := (X_pow_dvd_iff.mp (hΔ k)) k (Nat.lt_succ_self k)
    rw [map_sub, sub_eq_zero] at h
    rw [← h, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp1 : p.1 ≤ k := by omega
    rw [coeff_mk, coeff_symbolHom, hcoeff p.1 (μ k) (hμ hp1) p.1 le_rfl]

end MelvinMorton
