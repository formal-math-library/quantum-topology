/-
Maps to the circle whose real combination has a global logarithm have dependent classes.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Real periods of independent classes

Let `u k` be finitely many maps of a compact space to the circle with no null monomial except the
empty one, and `r k` real numbers such that `∑ r k · (phase of u k)` is, up to local constants, a
continuous function.  Then `r = 0`.  Indeed, if `q r` is close to integers `p`, the monomial
`∏ u k ^ p k` times an exponential has image in a few short arcs, so it misses a point and is
null.

## Main results

* `StableMappingClass.Moduli.isNull_of_notMem_range`
* `StableMappingClass.Moduli.eq_zero_of_locally_sum_phase_eq`
-/

open Set Filter Topology Bruschlinsky

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]

/-- A map to the circle that misses a point is null. -/
theorem isNull_of_notMem_range {v : C(X, Circle)} {c : Circle} (hc : c ∉ range v) : IsNull v := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective c
  let w : X → Circle := fun x => v x / Circle.exp (t + Real.pi)
  have hw : ∀ x, (w x : ℂ) ∈ Complex.slitPlane := fun x => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => hc ⟨x, ?_⟩, Circle.coe_ne_zero _⟩
    have h1 : w x = Circle.exp Real.pi := by rw [← h, Circle.exp_arg]
    have h2 : v x = w x * Circle.exp (t + Real.pi) := (div_mul_cancel _ _).symm
    rw [h2, h1, ← Circle.exp_add, ← ht]
    exact Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hwc : Continuous w := v.continuous.div' continuous_const
  refine ⟨⟨fun x => Complex.arg (w x) + (t + Real.pi), ?_⟩, fun x => ?_⟩
  · refine Continuous.add ?_ continuous_const
    exact continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (f := fun x => (w x : ℂ)) (Complex.continuousAt_arg (hw x))
        (continuous_subtype_val.comp hwc).continuousAt
  · show v x = Circle.exp (_ + _)
    rw [Circle.exp_add, Circle.exp_arg]
    exact (div_mul_cancel _ _).symm

/-- Some positive multiple of a finite family of reals is as close as desired to integers. -/
theorem exists_mul_near_int (r : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (q : ℕ) (p : ι → ℤ), 1 ≤ q ∧ ∀ k, |q * r k - p k| ≤ δ := by
  let f : ℕ → ι → ℝ := fun n k => Int.fract ((n : ℝ) * r k)
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun _ : ι =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).isSeqCompact (x := f)
      fun n k _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq δ hδ
  refine ⟨φ (N + 1) - φ N, fun k => ⌊(φ (N + 1) : ℝ) * r k⌋ - ⌊(φ N : ℝ) * r k⌋,
    Nat.le_sub_of_add_le (by rw [add_comm]; exact hφ (Nat.lt_succ_self N)), fun k => ?_⟩
  have h := (dist_le_pi_dist (f (φ (N + 1))) (f (φ N)) k).trans
    (hN (N + 1) (Nat.le_succ N) N le_rfl).le
  rw [Real.dist_eq] at h
  simp only [f, Int.fract] at h
  rw [Nat.cast_sub (hφ (Nat.lt_succ_self N)).le]
  push_cast
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  ring

/-- Finitely many short arcs do not cover the circle. -/
theorem exists_notMem_arcs {κ : Type*} (s : Finset κ) (c : κ → ℝ) :
    ∃ t : ℝ, ∀ i ∈ s, ∀ a : ℝ, |a| ≤ ((s.card : ℝ) + 1)⁻¹ →
      Circle.exp (c i + a) ≠ Circle.exp t := by
  classical
  by_contra hcon
  push Not at hcon
  set M := s.card
  have hM : (0 : ℝ) < M + 1 := by positivity
  let P : Fin (M + 1) → ℝ := fun l => 2 * Real.pi * (l : ℕ) / (M + 1)
  choose i hi a ha he using fun l => hcon (P l)
  obtain ⟨l, -, l', -, hne, hll⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := s) (f := i) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    fun l _ => hi l
  have h : Circle.exp (P l - a l) = Circle.exp (P l' - a l') := by
    rw [Circle.exp_sub, Circle.exp_sub, ← he l, ← he l', ← Circle.exp_sub, ← Circle.exp_sub,
      add_sub_cancel_right, add_sub_cancel_right, hll]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  -- the difference is a small integral multiple of `2π / (M + 1)`
  set k : ℤ := ((l : ℕ) : ℤ) - (l' : ℕ) - m * (M + 1) with hk
  have hkey : (k : ℝ) * (2 * Real.pi) = (a l - a l') * (M + 1) := by
    simp only [P] at hm
    field_simp at hm
    rw [hk]
    push_cast
    linarith [hm]
  have hk0 : k = 0 := by
    refine Int.abs_lt_one_iff.1 ?_
    have h1 : |(a l - a l') * ((M : ℝ) + 1)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hM]
      have h2 := (abs_sub (a l) (a l')).trans (add_le_add (ha l) (ha l'))
      calc |a l - a l'| * ((M : ℝ) + 1) ≤ (((M : ℝ) + 1)⁻¹ + ((M : ℝ) + 1)⁻¹) * (M + 1) :=
            mul_le_mul_of_nonneg_right h2 hM.le
        _ = 2 := by rw [add_mul, inv_mul_cancel₀ hM.ne']; norm_num
    rw [← hkey, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    have h3 : |(k : ℝ)| < 1 := by nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]
    exact_mod_cast h3
  have hl : ((l : ℕ) : ℤ) - (l' : ℕ) = m * (M + 1) := by rw [hk] at hk0; linarith
  refine hne (Fin.ext ?_)
  have hlt := l.isLt
  have hlt' := l'.isLt
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h0 | h0 | h0
    · nlinarith
    · exact h0
    · nlinarith
  rw [hm0, zero_mul] at hl
  omega

variable [CompactSpace X]

/-- **Independent classes have independent real periods.**  If no non-trivial monomial of the
`u k` is null and `∑ r k` times the phases of the `u k` differs from a continuous function `H`
by local constants, then every `r k` is zero. -/
theorem eq_zero_of_locally_sum_phase_eq (u : ι → C(X, Circle))
    (hind : ∀ p : ι → ℤ, IsNull (∏ k, u k ^ p k) → p = 0) (r : ι → ℝ) (H : C(X, ℝ))
    (hloc : ∀ x, ∃ W ∈ 𝓝 x, ∃ F : ι → X → ℝ, (∀ k, ContinuousAt (F k) x) ∧
      (∀ k, ∀ y ∈ W, u k y = Circle.exp (F k y)) ∧
      ∀ y ∈ W, ∑ k, r k * F k y - H y = ∑ k, r k * F k x - H x) : r = 0 := by
  classical
  choose W hW F hFc hFu hFr using hloc
  let V : X → Set X := fun x => W x ∩ {y | ∀ k, |F x k y - F x k x| ≤ 1}
  have hV : ∀ x, V x ∈ 𝓝 x := fun x => by
    refine inter_mem (hW x) (eventually_all.2 fun k => ?_)
    filter_upwards [(hFc x k).eventually (Metric.ball_mem_nhds _ one_pos)] with y hy
    rw [Real.dist_eq] at hy
    exact hy.le
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover V hV
  funext k₀
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun η hη => ?_) (abs_nonneg _))
  set δ : ℝ := min η (((s.card : ℝ) + 1)⁻¹ / (Fintype.card ι + 1)) with hδ
  have hδ0 : 0 < δ := lt_min hη (by positivity)
  obtain ⟨q, p, hq, hp⟩ := exists_mul_near_int r hδ0
  let E : C(X, Circle) := ⟨fun x => Circle.exp (-(q * H x)), by fun_prop⟩
  let v : C(X, Circle) := (∏ k, u k ^ p k) * E
  have hnull : IsNull v := by
    let c : X → ℝ := fun x =>
      (∑ k, ((p k : ℝ) - q * r k) * F x k x) + q * (∑ k, r k * F x k x - H x)
    obtain ⟨t, ht⟩ := exists_notMem_arcs s c
    refine isNull_of_notMem_range (c := Circle.exp t) ?_
    rintro ⟨y, hy⟩
    obtain ⟨x, hxs, hyx⟩ : ∃ x ∈ s, y ∈ V x := by
      have := mem_univ y
      rw [← Set.top_eq_univ, ← hs] at this
      simpa using this
    refine ht x hxs (∑ k, ((p k : ℝ) - q * r k) * (F x k y - F x k x)) ?_ (Eq.trans ?_ hy)
    · calc |∑ k, ((p k : ℝ) - q * r k) * (F x k y - F x k x)|
          ≤ ∑ k, |((p k : ℝ) - q * r k) * (F x k y - F x k x)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : ι, δ := Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_sub_comm]
            exact (mul_le_mul (hp k) (hyx.2 k) (abs_nonneg _) hδ0.le).trans (mul_one δ).le
        _ = Fintype.card ι * δ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((Fintype.card ι : ℝ) + 1) * (((s.card : ℝ) + 1)⁻¹ / (Fintype.card ι + 1)) :=
            mul_le_mul (by linarith) (min_le_right _ _) hδ0.le (by positivity)
        _ = ((s.card : ℝ) + 1)⁻¹ := mul_div_cancel₀ _ (by positivity)
    · have hval : v y = Circle.exp ((∑ k, (p k : ℝ) * F x k y) - q * H y) := by
        show (∏ k, u k ^ p k) y * Circle.exp (-(q * H y)) = _
        rw [sub_eq_add_neg, Circle.exp_add, ContinuousMap.prod_apply]
        congr 1
        have h : ∀ k, (u k ^ p k) y = Circle.exp ((p k : ℝ) * F x k y) := fun k => by
          rw [ContinuousMap.zpow_apply, hFu x k y hyx.1, ← zsmul_eq_mul, Circle.exp_zsmul]
        simp_rw [h]
        exact (map_sum Circle.expHom (fun k => (p k : ℝ) * F x k y) Finset.univ).symm
      rw [hval]
      congr 1
      have h := hFr x y hyx.1
      simp only [c, sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      linear_combination -(q : ℝ) * h
  have hE : IsNull E := ⟨⟨fun x => -(q * H x), by fun_prop⟩, fun _ => rfl⟩
  have hpk := congrFun (hind p (by simpa [v] using hnull.mul hE.inv)) k₀
  have h1 := hp k₀
  rw [hpk, Pi.zero_apply, Int.cast_zero, sub_zero, abs_mul, Nat.abs_cast] at h1
  refine le_trans ?_ (h1.trans (min_le_left _ _))
  exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 hq)

end StableMappingClass.Moduli
