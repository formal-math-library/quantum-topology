/-
Principal parts of the logarithmic derivatives of a family of functions.
-/
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Principal parts of logarithmic derivatives

At finitely many points let functions `f` with `f' = ∑ k, N k h k` be given.  If the sums over the
points of the residues of `N j / f * h k` are those of the unit matrix, then there are as many zeros
as indices `k`, and the values of the functions `h k` at a simple zero are the coefficients of a
combination of the `N k / f` without a pole at the other points.

## Main result

* `TopologicalRecursion.exists_analyticAt_of_sum_residue`.
-/

noncomputable section

open Filter
open scoped Topology

namespace TopologicalRecursion

/-- The logarithmic derivative at a zero of the order `n`. -/
theorem exists_deriv_div_eq {f u : ℂ → ℂ} {a : ℂ} {n : ℕ} (hu : AnalyticAt ℂ u a) (hua : u a ≠ 0)
    (hf : ∀ᶠ z in 𝓝 a, f z = (z - a) ^ n * u z) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a = n ∧
      ∀ᶠ z in 𝓝[≠] a, deriv f z / f z = g z / (z - a) := by
  refine ⟨fun z => n + (z - a) * (deriv u z / u z), analyticAt_const.add
    ((analyticAt_id.sub analyticAt_const).mul (hu.deriv.div hu hua)), by simp, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hf.eventually_nhds,
    mem_nhdsWithin_of_mem_nhds hu.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds (hu.continuousAt.eventually_ne hua)] with z hz h2 h3 h4
  have h5 : z - a ≠ 0 := sub_ne_zero.2 hz
  have h6 := ((((hasDerivAt_id z).sub_const a).pow n).mul h3.differentiableAt.hasDerivAt)
  have h7 : deriv f z = n * (z - a) ^ (n - 1) * u z + (z - a) ^ n * deriv u z := by
    rw [EventuallyEq.deriv_eq h2]
    refine h6.deriv.trans ?_
    simp
  rw [h7, h2.self_of_nhds]
  cases n with
  | zero => field_simp; simp
  | succ n => field_simp; simp [pow_succ]; ring

/-- The residue of the logarithmic derivative is the order of the zero. -/
theorem residue_deriv_div {f u : ℂ → ℂ} {a : ℂ} {n : ℕ} (hu : AnalyticAt ℂ u a) (hua : u a ≠ 0)
    (hf : ∀ᶠ z in 𝓝 a, f z = (z - a) ^ n * u z) : residue (fun z => deriv f z / f z) a = n := by
  obtain ⟨g, hg, hga, h⟩ := exists_deriv_div_eq hu hua hf
  exact (hasCircleResidue_simplePole hg h).residue_eq.trans hga

/-- The logarithmic derivative is not bounded at an isolated zero. -/
theorem not_eventually_norm_le {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) (h0 : f a = 0)
    (hne : ∀ᶠ z in 𝓝[≠] a, f z ≠ 0) (M : ℝ) : ¬∀ᶠ z in 𝓝[≠] a, ‖deriv f z / f z‖ ≤ M := by
  intro hM
  obtain ⟨n, u, hu, hua, hfu⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h =>
    (hne.and (mem_nhdsWithin_of_mem_nhds h)).exists.elim fun z hz => hz.1 hz.2
  obtain ⟨g, hg, hga, h⟩ := exists_deriv_div_eq hu hua hfu
  have h1 : Tendsto (fun z => (z - a) * (deriv f z / f z)) (𝓝[≠] a) (𝓝 n) := by
    rw [← hga]
    refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with z hz hza
    rw [hz, mul_div_cancel₀ _ (sub_ne_zero.2 hza)]
  have h2 : Tendsto (fun z => (z - a) * (deriv f z / f z)) (𝓝[≠] a) (𝓝 0) := by
    have h3 : Tendsto (fun z => z - a) (𝓝[≠] a) (𝓝 0) :=
      ((continuous_sub_right a).tendsto' a 0 (sub_self a)).mono_left nhdsWithin_le_nhds
    exact h3.zero_mul_isBoundedUnder_le ⟨M, hM⟩
  have h3 : n = 0 := by exact_mod_cast tendsto_nhds_unique h1 h2
  have h4 := hfu.self_of_nhds
  rw [h0, h3, pow_zero, one_smul] at h4
  exact hua h4.symm

/-- The residue of a product through the coefficients of one principal part. -/
theorem residue_mul_eq_sum {L h : ℂ → ℂ} {a : ℂ} {n : ℕ} (hL : MeromorphicAt L a)
    (hn : ∀ i ≥ n, residue (fun z => L z * (z - a) ^ i) a = 0) (hh : AnalyticAt ℂ h a) :
    residue (fun z => L z * h z) a = ∑ i : Fin n,
      residue (fun z => L z * (z - a) ^ (i : ℕ)) a *
        residue (fun z => h z / (z - a) ^ ((i : ℕ) + 1)) a := by
  obtain ⟨b, hb, hLb⟩ := exists_eq_principalPart_add hL
  have h1 : ∀ i : ℕ, MeromorphicAt (fun z => h z / (z - a) ^ (i + 1)) a := fun i =>
    hh.meromorphicAt.fun_div (AnalyticAt.meromorphicAt (by fun_prop))
  have h2 := ((hasCircleResidue_sum (Finset.univ : Finset (Fin n)) fun i _ =>
    (hasCircleResidue_residue (h1 i)).const_mul
      (residue (fun z => L z * (z - a) ^ (i : ℕ)) a)).add
        (hasCircleResidue_analytic (hb.fun_mul hh))).congr (g := fun z => L z * h z) (by
          filter_upwards [hLb] with z hz
          rw [hz, principalPart_eq_sum hn, add_mul, Finset.sum_mul,
            ← Fin.sum_univ_eq_sum_range (fun i =>
              residue (fun z => L z * (z - a) ^ i) a / (z - a) ^ (i + 1) * h z)]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring)
  rw [h2.residue_eq, add_zero]

/-- **Combinations without poles.** -/
theorem exists_analyticAt_of_sum_residue {ι : Type*} {g : ℕ} {Z : Finset ι} {p : ι → ℂ}
    {f : ι → ℂ → ℂ} {N h : ι → Fin g → ℂ → ℂ} (hf : ∀ y ∈ Z, AnalyticAt ℂ (f y) (p y))
    (hf0 : ∀ y ∈ Z, ∀ᶠ z in 𝓝[≠] (p y), f y z ≠ 0)
    (hN : ∀ y ∈ Z, ∀ k, AnalyticAt ℂ (N y k) (p y)) (hh : ∀ y ∈ Z, ∀ k, AnalyticAt ℂ (h y k) (p y))
    (hd : ∀ y ∈ Z, ∀ᶠ z in 𝓝 (p y), deriv (f y) z = ∑ k, N y k z * h y k z)
    (hres : ∀ j k, ∑ y ∈ Z, residue (fun z => N y j z / f y z * h y k z) (p y) =
      if j = k then 1 else 0)
    [DecidableEq ι] {q : ι} (hq : q ∈ Z) (hfq : f q (p q) = 0) {y : ι} (hy : y ∈ Z) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (p y) ∧ ∀ᶠ z in 𝓝[≠] (p y),
      (∑ k, h q k (p q) * N y k z) / f y z = (if y = q then (z - p y)⁻¹ else 0) + u z := by
  have h1 : ∀ y : Z, ∃ (n : ℕ) (u : ℂ → ℂ), AnalyticAt ℂ u (p y) ∧ u (p y) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (p y), f y z = (z - p y) ^ n * u z := fun y =>
    (hf y y.2).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h =>
      ((hf0 y y.2).and (mem_nhdsWithin_of_mem_nhds h)).exists.elim fun z hz => hz.1 hz.2
  choose n u hu hu0 hfu using h1
  have hL : ∀ (y : Z) k, MeromorphicAt (fun z => N y k z / f y z) (p y) := fun y k =>
    (hN y y.2 k).meromorphicAt.fun_div (hf y y.2).meromorphicAt
  have hn : ∀ (y : Z) k, ∀ i ≥ n y,
      residue (fun z => N y k z / f y z * (z - p y) ^ i) (p y) = 0 := fun y k i hi => by
    rw [residue_congr (g := fun z => N y k z / u y z * (z - p y) ^ (i - n y))]
    · exact residue_eq_zero_of_analyticAt (((hN y y.2 k).fun_div (hu y) (hu0 y)).fun_mul
        (by fun_prop))
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hfu y), self_mem_nhdsWithin] with z hz hz'
      have h2 : z - p y ≠ 0 := sub_ne_zero.2 hz'
      rw [hz, pow_sub₀ _ h2 hi]
      field_simp
  let P : Matrix (Fin g) (Σ y : Z, Fin (n y)) ℂ := fun k i =>
    residue (fun z => N i.1 k z / f i.1 z * (z - p i.1) ^ (i.2 : ℕ)) (p i.1)
  let Q : Matrix (Σ y : Z, Fin (n y)) (Fin g) ℂ := fun i k =>
    residue (fun z => h i.1 k z / (z - p i.1) ^ ((i.2 : ℕ) + 1)) (p i.1)
  have hPQ : P * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply, ← hres j k, Fintype.sum_sigma, ← Finset.sum_coe_sort Z]
    exact Finset.sum_congr rfl fun y _ => (residue_mul_eq_sum (hL y j) (hn y j) (hh y y.2 k)).symm
  have hcard : Fintype.card (Fin g) = Fintype.card (Σ y : Z, Fin (n y)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h2 : ∀ y : Z, (n y : ℂ) = ∑ k, residue (fun z => N y k z / f y z * h y k z) (p y) :=
      fun y => by
        rw [← residue_deriv_div (hu y) (hu0 y) (hfu y), ← residue_sum _ fun k _ =>
          (hL y k).fun_mul (hh y y.2 k).meromorphicAt]
        refine residue_congr ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hd y y.2)] with z hz
        rw [hz, Finset.sum_div]
        exact Finset.sum_congr rfl fun k _ => by ring
    have h3 : (g : ℂ) = ((∑ y : Z, n y : ℕ) : ℂ) := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_comm]
      have h4 : ∀ k, ∑ y : Z, residue (fun z => N y k z / f y z * h y k z) (p y) = 1 := fun k => by
        rw [Finset.sum_coe_sort Z fun y => residue (fun z => N y k z / f y z * h y k z) (p y),
          hres, if_pos rfl]
      simp only [Finset.univ_eq_attach] at h4 ⊢
      rw [Finset.sum_congr rfl fun k _ => h4 k]
      simp
    exact_mod_cast h3
  have hQP := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ hcard).1 hPQ
  have hq0 : 0 < n ⟨q, hq⟩ := Nat.pos_of_ne_zero fun h0 => hu0 ⟨q, hq⟩ (by
    have h2 := (hfu ⟨q, hq⟩).self_of_nhds
    rw [h0, pow_zero, one_mul] at h2
    exact h2.symm.trans hfq)
  set F : ℂ → ℂ := fun z => (∑ k, h q k (p q) * N y k z) / f y z with hF
  have hFm : MeromorphicAt F (p y) := (Finset.analyticAt_fun_sum _ fun k _ =>
    analyticAt_const.fun_mul (hN y hy k)).meromorphicAt.fun_div (hf y hy).meromorphicAt
  have hFr : ∀ i, residue (fun z => F z * (z - p y) ^ i) (p y) =
      if y = q ∧ i = 0 then 1 else 0 := fun i => by
    have h2 : (fun z => F z * (z - p y) ^ i) = fun z =>
        ∑ k, h q k (p q) * (N y k z / f y z * (z - p y) ^ i) := funext fun z => by
      rw [show F z = (∑ k, h q k (p q) * N y k z) / f y z from rfl, Finset.sum_div, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 : ∀ k, MeromorphicAt (fun z => N y k z / f y z * (z - p y) ^ i) (p y) := fun k =>
      (hL ⟨y, hy⟩ k).fun_mul (AnalyticAt.meromorphicAt (by fun_prop))
    rw [h2, residue_sum _ fun k _ => (MeromorphicAt.const _ _).fun_mul (h3 k)]
    simp only [fun k => residue_const_mul (h3 k) (h q k (p q))]
    obtain hi | hi := lt_or_ge i (n ⟨y, hy⟩)
    · have h4 := congrFun (congrFun hQP ⟨⟨q, hq⟩, ⟨0, hq0⟩⟩) ⟨⟨y, hy⟩, ⟨i, hi⟩⟩
      have h5 : ∀ k, Q ⟨⟨q, hq⟩, ⟨0, hq0⟩⟩ k = h q k (p q) := fun k => by
        simpa [Q] using residue_div_sub (hh q hq k)
      rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_congr rfl fun k _ => by rw [h5 k]] at h4
      refine h4.trans ?_
      obtain rfl | hyq := eq_or_ne y q
      · simp [eq_comm]
      · rw [if_neg fun h6 => hyq (congrArg (fun i => (i.1 : ι)) h6).symm, if_neg fun h6 => hyq h6.1]
    · rw [if_neg, Finset.sum_eq_zero fun k _ => by rw [hn ⟨y, hy⟩ k i hi, mul_zero]]
      rintro ⟨rfl, rfl⟩
      exact (hq0.trans_le hi).false
  obtain ⟨b, hb, hFb⟩ := exists_eq_principalPart_add hFm
  refine ⟨b, hb, ?_⟩
  filter_upwards [hFb] with z hz
  refine hz.trans (congrArg (· + b z) ?_)
  rw [principalPart_eq_sum (N := 1) fun k hk => by rw [hFr, if_neg (by omega)]]
  rw [Finset.sum_range_one, hFr]
  split_ifs <;> simp_all

end TopologicalRecursion

end
