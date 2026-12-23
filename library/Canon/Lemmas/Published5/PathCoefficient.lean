import Canon.Lemmas.KZ.ConfigurationTransport
import Canon.Lemmas.Published5.IteratedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.T5

/-!
# The Knizhnik–Zamolodchikov form along a path

The coefficients `KZ.pullbackCoeff` of the Knizhnik–Zamolodchikov form along a path of
configurations of points, and the series of its iterated integrals as a function of the end of the
path, when this moves along it.

## Main results

* `KZ.pullbackCoeff_comp_mul_left`, `KZ.seriesTerm_pullbackCoeff_comp_mul_left`: the path run at
  another speed.
* `KZ.hasDerivAt_seriesTerm_pullbackCoeff`: the derivative of the series in the end of the path.
* `KZ.pullbackCoeff_two`, `KZ.seriesTerm_pullbackCoeff_two`: the coefficient and the series for two
  points.
-/

namespace KZ

variable {n : ℕ}

/-- The coefficients of the form along a path that is run at another speed. -/
theorem pullbackCoeff_comp_mul_left (c : ℝ → Fin n → ℂ) (t : ℝ)
    (p : {p : Fin n × Fin n // p.1 < p.2}) (s : ℝ) :
    pullbackCoeff n (fun s => c (t * s)) p s = t * pullbackCoeff n c p (t * s) := by
  unfold pullbackCoeff
  rw [deriv_comp_mul_left]
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

/-- The series of iterated integrals along the part of a path up to the time `t` is the series up to
`t`. -/
theorem seriesTerm_pullbackCoeff_comp_mul_left {A : Type*} [Ring A] [Algebra ℂ A]
    (c : ℝ → Fin n → ℂ) (t : ℝ) (T : {p : Fin n × Fin n // p.1 < p.2} → A) (k : ℕ) :
    seriesTerm (pullbackCoeff n fun s => c (t * s)) T 0 1 k =
      seriesTerm (pullbackCoeff n c) T 0 t k := by
  rw [funext fun p => funext fun s => pullbackCoeff_comp_mul_left c t p s,
    seriesTerm_comp_mul_left, mul_one]

/-- The coefficients of the form along a smooth path are continuous where the points are
distinct. -/
theorem continuousOn_pullbackCoeff {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ 1 c) {S : Set ℝ}
    (hS : ∀ s ∈ S, Function.Injective (c s)) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    ContinuousOn (pullbackCoeff n c p) S := by
  have h1 : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have h2 : Continuous c := hc.continuous
  exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs =>
    sub_ne_zero.2 fun e => p.2.ne (hS s hs e))

/-- The derivative of a term of the series of iterated integrals along a smooth path on which the
points stay distinct, seen through a linear form. -/
theorem hasDerivAt_seriesTerm_pullbackCoeff {A : Type*} [Ring A] [Algebra ℂ A]
    {c : ℝ → Fin n → ℂ} (hc : ContDiff ℝ 1 c) {t : ℝ}
    (ht : ∀ s ∈ Set.uIcc 0 t, Function.Injective (c s))
    (T : {p : Fin n × Fin n // p.1 < p.2} → A) (φ : Module.Dual ℂ A) (k : ℕ) :
    HasDerivAt (fun t => φ (seriesTerm (pullbackCoeff n c) T 0 t (k + 1)))
      (∑ p, pullbackCoeff n c p t * φ (seriesTerm (pullbackCoeff n c) T 0 t k * T p)) t := by
  set R : Set ℝ := c ⁻¹' distinctTuples n
  have hR : IsOpen R := (isOpen_distinctTuples n).preimage hc.continuous
  have hS : IsOpen (R.ordConnectedComponent 0) := isOpen_iff_mem_nhds.2 fun x hx => by
    rw [Set.ordConnectedComponent_eq hx]
    exact Set.ordConnectedComponent_mem_nhds.2
      (hR.mem_nhds (Set.ordConnectedComponent_subset hx))
  exact hasDerivAt_seriesTerm hS (Set.self_mem_ordConnectedComponent.2 (ht 0 Set.left_mem_uIcc))
    (continuousOn_pullbackCoeff hc fun s hs => Set.ordConnectedComponent_subset hs) T φ k ht

/-- The coefficient of the form for two points, one of which rests at `0`. -/
theorem pullbackCoeff_two {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    pullbackCoeff 2 (fun t => ![f t, 0]) ⟨(0, 1), by decide⟩ s =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (f' / f s) := by
  have h1 : HasDerivAt (fun t => ![f t, 0]) ![f', 0] s := hasDerivAt_pi.2 fun i => by
    fin_cases i
    · exact h
    · exact hasDerivAt_const s 0
  rw [pullbackCoeff, h1.deriv]
  simp

/-- The series of iterated integrals for two points, from a primitive of the coefficient. -/
theorem seriesTerm_pullbackCoeff_two {A : Type*} [Ring A] [Algebra ℂ A] {c : ℝ → Fin 2 → ℂ}
    {G : ℝ → ℂ}
    (hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (pullbackCoeff 2 c ⟨(0, 1), by decide⟩ s) s)
    (hc : ContinuousOn (pullbackCoeff 2 c ⟨(0, 1), by decide⟩) (Set.Icc 0 1))
    (T : {p : Fin 2 × Fin 2 // p.1 < p.2} → A) (k : ℕ) :
    seriesTerm (pullbackCoeff 2 c) T 0 1 k =
      ((G 1 - G 0) ^ k / k.factorial) • T ⟨(0, 1), by decide⟩ ^ k := by
  have hp : ∀ q : {p : Fin 2 × Fin 2 // p.1 < p.2}, q = ⟨(0, 1), by decide⟩ := by decide
  have hu : (Finset.univ : Finset (Fin k → {p : Fin 2 × Fin 2 // p.1 < p.2})) =
      {fun _ => ⟨(0, 1), by decide⟩} := Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ _, fun v _ => funext fun i => hp (v i)⟩
  rw [← Set.uIcc_of_le zero_le_one] at hG hc
  rw [seriesTerm, hu, Finset.sum_singleton, List.ofFn_const, List.prod_replicate,
    iteratedIntegral_const_of_hasDerivAt hG hc k 1 Set.right_mem_uIcc]

end KZ
