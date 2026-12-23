/-
The recursion on the Airy curve, in the variable `s` and against `dx`.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Airy
import Canon.Lemmas.TopologicalRecursion.Reparametrise
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# The invariants of the Airy curve and its correlation functions

The correlation functions `TopologicalRecursion.SpectralCurve.correlator` are the coefficients of
the invariants against `dx`.

## Main result

* `EynardOrantin.eq_airyCorrelator`: the invariants of the curve `x = s²`, `y = s` are its correlation
  functions times the differentials `dx`.
-/

noncomputable section

namespace EynardOrantin

open Filter TopologicalRecursion
open scoped Topology

variable (κ : Matrix (Fin airySpectralCurve.genus) (Fin airySpectralCurve.genus) ℂ)

/-- The propagator of the Airy curve. -/
theorem airy_arrowPropagator {z p : ℂ} (hz : z ≠ 0)
    (hzp : ‖z‖ < ‖p‖) :
    airySpectralCurve.arrowPropagator κ () z p = -(z / (2 * p * (p ^ 2 - z ^ 2))) := by
  have hne : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, (s : ℂ) * z - p ≠ 0 := fun s hs h => by
    rw [Set.uIcc_of_le (by norm_num)] at hs
    refine absurd (congrArg norm (sub_eq_zero.1 h)) (ne_of_lt ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg z) (abs_le.2 hs)).trans_lt hzp
  have hp : p ≠ 0 := fun h => by simpa [h] using hne 0 (by simp)
  have h1 : z - p ≠ 0 := by simpa using hne 1 (by simp)
  have h2 : -z - p ≠ 0 := by simpa using hne (-1) (by simp)
  have h3 : p ^ 2 - z ^ 2 ≠ 0 := by
    rw [show p ^ 2 - z ^ 2 = (z - p) * (-z - p) by ring]
    exact mul_ne_zero h1 h2
  have hae : ∫ s in (-1 : ℝ)..1, (s : ℂ) * airySpectralCurve.modifiedBergman κ
      ((airySpectralCurve.branchChart ()).chart.symm (s * z)) p =
      ∫ s in (-1 : ℝ)..1, 1 / (4 * z * p * ((s : ℂ) * z - p) ^ 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.volume.ae_ne (0 : ℝ)] with s hs _
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    show (s : ℂ) * ((((s : ℂ) * z - p) ^ 2 * (2 * (s * z)) * (2 * p))⁻¹ +
      2 * Real.pi * Complex.I * ∑ i : Fin 0, _) = _
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    field_simp
    norm_num
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun s : ℝ => -1 / (4 * z ^ 2 * p) * ((s : ℂ) * z - p)⁻¹)
      (1 / (4 * z * p * ((s : ℂ) * z - p) ^ 2)) s := by
    intro s hs
    have h := ((((hasDerivAt_id (s : ℂ)).mul_const z).sub_const p).inv (hne s hs)).const_mul
      (-1 / (4 * z ^ 2 * p))
    refine (h.comp_ofReal).congr_deriv ?_
    have := hne s hs
    simp only [id]
    field_simp
  have hint : IntervalIntegrable (fun s : ℝ => 1 / (4 * z * p * ((s : ℂ) * z - p) ^ 2))
      MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    have := hne s hs
    simp [hz, hp, this]
  refine (congrArg (fun t => -(z ^ 2 * t)) (hae.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint))).trans ?_
  push_cast
  field_simp
  ring

/-- The product of a function over a sub-tuple. -/
theorem prod_subTuple {n : ℕ} (f : ℂ → ℂ) (p : Fin n → ℂ) (J : Finset (Fin n)) :
    ∏ i, f (subTuple p J i) = ∏ i ∈ J, f (p i) :=
  (Equiv.prod_comp (J.orderIsoOfFin rfl).toEquiv fun i : J => f (p i)).trans
    (Finset.prod_coe_sort J fun i => f (p i))

/-- The products of differentials can be taken out of the bracket of the recursion. -/
theorem bracket_prod_mul (f : ℂ → ℂ) (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ) (g : ℕ) {n : ℕ}
    (p : Fin n → ℂ) (z w : ℂ) :
    bracket (fun g n q => (∏ i, f (q i)) * ω g n q) g p z w =
      f z * f w * (∏ i, f (p i)) * bracket ω g p z w := by
  classical
  unfold bracket
  rw [mul_add, Finset.mul_sum]
  congr 1
  · split_ifs
    · simp
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  split_ifs
  · simp
  · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, prod_subTuple]
    rw [← Finset.prod_mul_prod_compl J fun i => f (p i)]
    ring

/-- The correlation functions of the Airy curve, with the number of points as an argument. -/
def airyCorrelator (g : ℕ) : (n : ℕ) → (Fin n → ℂ) → ℂ
  | 0, _ => 0
  | n + 1, p => airySpectralCurve.correlator κ g n p

/-- The recursion for the correlation functions of the Airy curve. -/
theorem airyCorrelator_succ {g n : ℕ} (h : 2 ≤ 2 * g + n)
    (p : Fin (n + 1) → ℂ) : airyCorrelator κ g (n + 1) p = residue (fun z =>
      airySpectralCurve.arrowPropagator κ () z (p 0) * (2 * z) ^ 2 / airySpectralCurve.vertex () z *
        bracket (airyCorrelator κ) g (Fin.tail p) z (-z)) 0 := by
  classical
  rw [airyCorrelator, TopologicalRecursion.SpectralCurve.correlator.eq_3 _ _ _ _ _
    (fun h1 h2 => by omega) (fun h1 h2 => by omega)]
  have hsymm : ∀ z : ℂ, (airySpectralCurve.branchChart ()).chart.symm z = z := fun _ => rfl
  refine (Fintype.sum_unique _).trans (congrArg (residue · 0) (funext fun z => ?_))
  simp only [PUnit.default_eq_unit, hsymm]
  refine congrArg _ ((add_comm _ _).trans ?_)
  simp only [bracket, Finset.sum_range, Finset.card_eq_zero, dite_eq_ite]
  congr! 8 with k - J
  rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]

/-- The invariants of the curve `x = s²`, `y = s` are its correlation functions times the
differentials `dx`. -/
theorem eq_airyCorrelator {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}
    (h : IsGenusZeroInvariants (fun s => 2 * s) (fun _ => 1) {0} σ ω) :
    ∀ g n, 1 ≤ 2 * g + n → ∀ p : Fin (n + 1) → ℂ, (∀ i, p i ≠ 0) →
      (2 * g + n = 1 → ∀ i : Fin n, p 0 ≠ p i.succ) →
        ω g (n + 1) p = (∏ i, 2 * p i) * airyCorrelator κ g (n + 1) p := by
  have hσ : ∀ᶠ z in 𝓝 0, σ 0 z = -z := by
    have h1 : IsDeckInvolution (fun s => 2 * s) 0 fun s => -s :=
      ⟨neg_zero, analyticAt_id.neg, by simp, Eventually.of_forall fun z => by simp,
        by fun_prop, by simp, by simp⟩
    exact h1.eventually_eq (h.2.1 0 (Finset.mem_singleton_self 0))
  intro g n
  induction hL : 2 * g + n using Nat.strong_induction_on generalizing g n with
  | _ L ih =>
  intro hpos p hp hd
  rcases Nat.lt_or_ge L 2 with hlt | hge
  · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 1 := by omega
    have h0 : p 0 ≠ p 1 := hd (by omega) 0
    rw [h.2.2.1 _ h0, Fin.prod_univ_two, airyCorrelator,
      TopologicalRecursion.SpectralCurve.correlator.eq_2]
    show _ = _ * (((p 0 - p 1) ^ 2 * (2 * p 0) * (2 * p 1))⁻¹ +
      2 * Real.pi * Complex.I * ∑ i : Fin 0, _)
    rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    have := hp 0; have := hp 1; have := sub_ne_zero.2 h0
    field_simp
  obtain ⟨v, hv, hval⟩ := h.2.2.2 g n (by omega) p fun i h => hp i (Finset.mem_singleton.1 h)
  have hc : ∏ i, 2 * p i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero two_ne_zero (hp i)
  rw [hval, Finset.sum_singleton, airyCorrelator_succ κ (by omega),
    HasResidue.residue_eq (v := (∏ i, 2 * p i)⁻¹ * v 0), mul_inv_cancel_left₀ hc]
  refine (HasResidue.const_mul _ (hv 0 (Finset.mem_singleton_self 0))).congr ?_
  have hne : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i, ‖z‖ < ‖p i‖ := eventually_all.2 fun i =>
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hp i)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hne,
    mem_nhdsWithin_of_mem_nhds hσ, mem_nhdsWithin_of_mem_nhds hσ.eventually_nhds]
    with z (hz : z ≠ 0) hzp hσz hσz'
  have hzi : ∀ i, z ≠ p i := fun i h => (hzp i).ne (by rw [h])
  have hzi' : ∀ i, -z ≠ p i := fun i h => (hzp i).ne (by rw [← h, norm_neg])
  have hderiv : deriv (σ 0) z = -1 := by
    rw [EventuallyEq.deriv_eq hσz']
    simp
  have hb : bracket ω g (Fin.tail p) z (-z) = 2 * z * (2 * -z) * (∏ i, 2 * Fin.tail p i) *
      bracket (airyCorrelator κ) g (Fin.tail p) z (-z) :=
    (bracket_eq_bracket (R := {0}) (ω' := fun g n q => (∏ i, 2 * q i) * airyCorrelator κ g n q)
      (fun g' n' h1 h2 q hq hq' => ih (2 * g' + n') (by omega) g' n' rfl h1 q hq fun _ => hq')
      (fun i => hp i.succ) hz (neg_ne_zero.2 hz) (fun h => hz (self_eq_neg.1 h))
      (fun i => hzi i.succ) fun i => hzi' i.succ).trans (bracket_prod_mul (fun s => 2 * s) _ _ _ _ _)
  rw [hσz, hb, hderiv, airy_arrowPropagator κ hz (hzp 0), TopologicalRecursion.kernel,
    Fin.prod_univ_succ]
  show _ / ((z - -z) * (2 * z)) * _ = _
  have h1 : p 0 - z ≠ 0 := sub_ne_zero.2 (hzi 0).symm
  have h2 : p 0 + z ≠ 0 := fun h => hzi' 0 (by linear_combination -h)
  have h3 : p 0 ^ 2 - z ^ 2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero h2 h1
  have h4 := hp 0
  have h5 : ∏ i : Fin n, 2 * p i.succ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero two_ne_zero (hp _)
  simp only [valueDiff, intervalIntegral.integral_const, sub_zero, one_smul, mul_one, sub_neg_eq_add,
    Fin.tail]
  field_simp
  ring

end EynardOrantin
