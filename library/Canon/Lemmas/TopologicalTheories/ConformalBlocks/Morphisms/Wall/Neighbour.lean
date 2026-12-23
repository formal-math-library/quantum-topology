/-
The exponential of the frame exponent.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Wall.Argument

/-!
# The exponential of the frame exponent

If `k` of the eigenvalues of `R⁻¹ R̄` are not `1`, the exponential of the frame exponent of `R` is
`det R` after `k` quarter turns, up to sign, and the imaginary part of the exponent is at most
`k π / 2`.

## Main results

* `FarTopology.ConformalBlocks.FrameCocycle.exp_frameExponent_sq`: the square of the exponential.
* `FarTopology.ConformalBlocks.FrameCocycle.abs_im_frameExponent_le`: the imaginary part.
-/

noncomputable section

open Complex Polynomial

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}

/-- The eigenvalues other than `1`. -/
theorem card_filter_roots (hk : (conjRatio R).charpoly.rootMultiplicity 1 + k = n) :
    ((conjRatio R).charpoly.roots.filter (· ≠ 1)).card = k := by
  classical
  set m := (conjRatio R).charpoly.roots with hm
  have hcard : m.card = n := by
    rw [hm, (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hcount : m.count 1 + k = n := by rw [hm, count_roots, hk]
  have h := congrArg Multiset.card (Multiset.filter_add_not (· = 1) m)
  rw [Multiset.card_add, ← Multiset.countP_eq_card_filter, hcard] at h
  change m.countP (· = 1) + (m.filter (· ≠ 1)).card = n at h
  have h' : m.countP (· = 1) = m.count 1 := by
    rw [Multiset.count]
    exact Multiset.countP_congr rfl fun x _ => propext eq_comm
  omega

/-- **The square of the exponential of the frame exponent**, where `k` eigenvalues are not `1`. -/
theorem exp_frameExponent_sq (hR : R.det ≠ 0)
    (hroot : ∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1)
    (hk : (conjRatio R).charpoly.rootMultiplicity 1 + k = n) :
    exp (frameExponent R) ^ 2 = (-1) ^ k * R.det ^ 2 := by
  classical
  have hdet : (conjRatio R).det = R.det⁻¹ * starRingEnd ℂ R.det := by
    rw [conjRatio, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      RingHom.map_det, RingHom.mapMatrix_apply]
  have hexp (m : Multiset ℂ) : (∀ z ∈ m, ‖z‖ = 1) →
      exp ((((m.filter (· ≠ 1)).map fun z => arg (-z)).sum : ℂ) * I) =
        (-1) ^ (m.filter (· ≠ 1)).card * m.prod := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro h
      have hs := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
      by_cases h1 : z = 1
      · simpa [h1] using hs
      · have hz : exp ((arg (-z) : ℂ) * I) = -z := by
          have := norm_mul_exp_arg_mul_I (-z)
          rwa [norm_neg, h z (Multiset.mem_cons_self z s), ofReal_one, one_mul] at this
        rw [Multiset.filter_cons_of_pos (p := (· ≠ 1)) _ h1, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Multiset.prod_cons, ofReal_add, add_mul, exp_add, hz, hs, pow_succ]
        ring
  set t := (((conjRatio R).charpoly.roots.filter (· ≠ 1)).map fun z => arg (-z)).sum with ht
  have e : frameArgument R = -(1 / 2 : ℝ) * t :=
    congrArg (-(1 / 2 : ℝ) * ·) (sum_filter_ne_one _ fun z => arg (-z))
  have h := hexp _ hroot
  rw [card_filter_roots hk, ← Matrix.det_eq_prod_roots_charpoly, hdet, ← ht] at h
  have hlog : exp (Real.log ‖R.det‖ : ℂ) ^ 2 = R.det * starRingEnd ℂ R.det := by
    rw [← ofReal_exp, Real.exp_log (norm_pos_iff.2 hR), mul_conj']
  have harg : exp ((frameArgument R : ℂ) * I) ^ 2 = (exp ((t : ℂ) * I))⁻¹ := by
    rw [e, ← exp_nat_mul, ← exp_neg]
    push_cast
    ring_nf
  have hc : starRingEnd ℂ R.det ≠ 0 := (_root_.map_ne_zero _).2 hR
  rw [frameExponent, exp_add, mul_pow, hlog, harg, h]
  field_simp
  rw [← pow_mul, pow_mul', neg_one_sq, one_pow]

/-- **The imaginary part of the frame exponent** is at most `π / 2` for each eigenvalue other than
`1`, and less if there is one. -/
theorem abs_im_frameExponent_le (hroot : ∀ z ∈ (conjRatio R).charpoly.roots, ‖z‖ = 1)
    (hk : (conjRatio R).charpoly.rootMultiplicity 1 + k = n) :
    |(frameExponent R).im| ≤ k * (Real.pi / 2) ∧
      (k ≠ 0 → |(frameExponent R).im| < k * (Real.pi / 2)) := by
  have him : (frameExponent R).im = frameArgument R := by simp [frameExponent]
  have e : frameArgument R =
      -(1 / 2 : ℝ) * (((conjRatio R).charpoly.roots.filter (· ≠ 1)).map fun z => arg (-z)).sum :=
    congrArg (-(1 / 2 : ℝ) * ·) (sum_filter_ne_one _ fun z => arg (-z))
  have hsum (m : Multiset ℂ) : (∀ z ∈ m, ‖z‖ = 1 ∧ z ≠ 1) →
      |(m.map fun z => arg (-z)).sum| ≤ m.card * Real.pi ∧
        (m.card ≠ 0 → |(m.map fun z => arg (-z)).sum| < m.card * Real.pi) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z s ih =>
      intro h
      have hz : |arg (-z)| < Real.pi := by
        obtain ⟨h1, h2⟩ := h z (Multiset.mem_cons_self z s)
        refine abs_lt.2 ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) fun hpi => h2 ?_⟩
        have h3 := norm_mul_exp_arg_mul_I (-z)
        rw [hpi, norm_neg, h1, exp_pi_mul_I, ofReal_one, one_mul] at h3
        exact (neg_injective h3).symm
      have hs := (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)).1
      have hadd := abs_add_le (arg (-z)) (s.map fun z => arg (-z)).sum
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      push_cast
      exact ⟨by linarith, fun _ => by linarith⟩
  have h := hsum _ fun z hz => ⟨hroot z (Multiset.mem_filter.1 hz).1, (Multiset.mem_filter.1 hz).2⟩
  rw [card_filter_roots hk] at h
  rw [him, e, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact ⟨by linarith, fun h0 => by linarith [h.2 h0]⟩

end FarTopology.ConformalBlocks.FrameCocycle
