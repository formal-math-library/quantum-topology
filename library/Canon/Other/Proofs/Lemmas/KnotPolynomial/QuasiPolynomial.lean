import Canon.Other.Proofs.KnotPolynomial.QuasiPolynomial
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Elementary lemmas on eventual quadratic quasi-polynomials

Uniqueness of the coefficients, the slopes of a quasi-polynomial as the values of four times its
leading coefficient, and invariance of slopes under linear perturbations and index shifts.
-/

namespace Canon

open Filter Topology

variable {δ δ' a b c a' b' c' : ℕ → ℚ}

/-- A periodic function takes only finitely many values. -/
theorem periodic_finite_range {α : Type*} {f : ℕ → α} {π : ℕ}
    (h : Function.Periodic f π) (hπ : 0 < π) : (Set.range f).Finite := by
  classical
  exact
    ((Finset.range π).image f).finite_toSet.subset <| by
      rintro _ ⟨n, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2
        ⟨n % π, Finset.mem_range.2 (Nat.mod_lt n hπ), h.map_mod_nat n⟩)

/-- A periodic rational function is bounded. -/
theorem periodic_exists_abs_le {f : ℕ → ℚ} {π : ℕ}
    (h : Function.Periodic f π) (hπ : 0 < π) : ∃ M : ℚ, ∀ n, |f n| ≤ M := by
  refine ⟨∑ i ∈ Finset.range π, |f i|, fun n ↦ ?_⟩
  rw [← h.map_mod_nat n]
  exact Finset.single_le_sum (f := fun i ↦ |f i|) (fun i _ ↦ abs_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt n hπ))

/-- The coefficients of an eventual quadratic quasi-polynomial are determined by the sequence. -/
theorem IsEventuallyQuadraticQuasiPolynomial.unique
    (h : IsEventuallyQuadraticQuasiPolynomial δ a b c)
    (h' : IsEventuallyQuadraticQuasiPolynomial δ a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨p, hp, pa, pb, pc⟩ := h.periodic
  obtain ⟨p', hp', pa', pb', pc'⟩ := h'.periodic
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_eq.and h'.eventually_eq)
  suffices ∀ r, a r = a' r ∧ b r = b' r ∧ c r = c' r from
    ⟨funext fun r ↦ (this r).1, funext fun r ↦ (this r).2.1, funext fun r ↦ (this r).2.2⟩
  intro r
  set P := p * p' with hP
  have e1 : ∀ {f : ℕ → ℚ}, Function.Periodic f p → ∀ k, f (r + k * P) = f r := by
    intro f hf k; rw [show k * P = (k * p') * p by rw [hP]; ring]; exact hf.nat_mul (k * p') r
  have e2 : ∀ {f : ℕ → ℚ}, Function.Periodic f p' → ∀ k, f (r + k * P) = f r := by
    intro f hf k; rw [show k * P = (k * p) * p' by rw [hP]; ring]; exact hf.nat_mul (k * p) r
  have key : ∀ k, N ≤ k → (a r - a' r) * ((r : ℚ) + k * P) ^ 2
      + (b r - b' r) * ((r : ℚ) + k * P) + (c r - c' r) = 0 := by
    intro k hk
    have hle : N ≤ r + k * P :=
      hk.trans ((Nat.le_mul_of_pos_right k (Nat.mul_pos hp hp')).trans (Nat.le_add_left _ _))
    obtain ⟨hn, hn'⟩ := hN _ hle
    rw [hn', e1 pa, e1 pb, e1 pc, e2 pa', e2 pb', e2 pc'] at hn
    push_cast at hn ⊢
    linarith
  have hPq : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hp hp').ne'
  have k0 := key N le_rfl
  have k1 := key (N + 1) (Nat.le_succ _)
  have k2 := key (N + 2) (Nat.le_add_right _ _)
  push_cast at k0 k1 k2
  have ha : a r - a' r = 0 := by
    have h2 : (a r - a' r) * (2 * (P : ℚ) ^ 2) = 0 := by linear_combination k0 - 2 * k1 + k2
    exact (mul_eq_zero.1 h2).resolve_right (by positivity)
  rw [ha] at k0 k1
  have hb : b r - b' r = 0 := by
    have h2 : (b r - b' r) * (P : ℚ) = 0 := by linear_combination k1 - k0
    exact (mul_eq_zero.1 h2).resolve_right hPq
  rw [hb] at k0
  exact ⟨sub_eq_zero.1 ha, sub_eq_zero.1 hb, by linarith⟩

/-- The linear terms are read off from any representation. -/
theorem IsEventuallyQuadraticQuasiPolynomial.degreeLinearTerms_eq
    (h : IsEventuallyQuadraticQuasiPolynomial δ a b c) :
    degreeLinearTerms δ = Set.range fun n ↦ 2 * b n := by
  ext x
  constructor
  · rintro ⟨a', b', c', h', n, rfl⟩
    exact ⟨n, by rw [(h.unique h').2.1]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨a, b, c, h, n, rfl⟩

/-- A cluster point of a sequence stays one after a perturbation that tends to zero. -/
theorem mapClusterPt_of_tendsto_sub {u v : ℕ → ℝ} {x : ℝ}
    (hx : MapClusterPt x atTop u) (h : Tendsto (fun n ↦ v n - u n) atTop (𝓝 0)) :
    MapClusterPt x atTop v := by
  rw [mapClusterPt_iff_frequently] at hx ⊢
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have h1 := hx (Metric.ball x (ε / 2)) (Metric.ball_mem_nhds x (half_pos hε))
  have h2 := Metric.tendsto_nhds.1 h (ε / 2) (half_pos hε)
  refine (h1.and_eventually h2).mono fun n hn ↦ hball ?_
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hn ⊢
  obtain ⟨ha, hb⟩ := hn
  calc |v n - x| = |(v n - u n) + (u n - x)| := by ring_nf
    _ ≤ |v n - u n| + |u n - x| := abs_add_le _ _
    _ < ε := by linarith

/-- Sequences that differ by at most a linear function have the same slopes. -/
theorem degreeSlopes_congr {C : ℚ} (h : ∀ᶠ n : ℕ in atTop, |δ n - δ' n| ≤ C * n) :
    degreeSlopes δ = degreeSlopes δ' := by
  suffices ∀ {e e' : ℕ → ℚ}, (∀ᶠ n : ℕ in atTop, |e n - e' n| ≤ C * n) →
      degreeSlopes e ⊆ degreeSlopes e' from
    Set.Subset.antisymm (this h) (this (h.mono fun n hn ↦ by rwa [abs_sub_comm]))
  intro e e' he x hx
  refine mapClusterPt_of_tendsto_sub hx ?_
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (4 * (C : ℝ)))
  filter_upwards [he, eventually_ge_atTop 1] with n hn h1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h1
  have hn' : |(e n : ℝ) - e' n| ≤ C * n := by exact_mod_cast hn
  rw [Real.norm_eq_abs]
  push_cast
  rw [div_sub_div_same, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
    div_le_div_iff₀ (by positivity) hn0, ← mul_sub, abs_mul, abs_sub_comm]
  simp only [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith [hn', mul_nonneg hn0.le (abs_nonneg ((e n : ℝ) - e' n))]

/-- The slopes of `n ↦ a(n) n²`, for periodic `a`, are the values of `4 a`. -/
theorem degreeSlopes_mul_sq {π : ℕ} (hπ : 0 < π) (ha : Function.Periodic a π) :
    degreeSlopes (fun n ↦ a n * (n : ℚ) ^ 2) = Set.range fun n ↦ (4 * a n : ℝ) := by
  have hu : ∀ᶠ n : ℕ in atTop,
      ((4 * (a n * (n : ℚ) ^ 2) / (n : ℚ) ^ 2 : ℚ) : ℝ) = 4 * a n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero 2 this)]
    simp
  ext x
  constructor
  · intro hx
    by_contra hnot
    have hfin : (Set.range fun n ↦ (4 * a n : ℝ)).Finite :=
      ((periodic_finite_range ha hπ).image fun q : ℚ ↦ (4 * q : ℝ)).subset <| by
        rintro _ ⟨n, rfl⟩; exact ⟨a n, ⟨n, rfl⟩, rfl⟩
    have hs := (mapClusterPt_iff_frequently.1 hx) _ (hfin.isClosed.isOpen_compl.mem_nhds hnot)
    obtain ⟨n, hn, hn'⟩ := (hs.and_eventually hu).exists
    exact hn ⟨n, hn'.symm⟩
  · rintro ⟨r, rfl⟩
    have hφ : Tendsto (fun k : ℕ ↦ r + k * π) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (Nat.le_mul_of_pos_right k hπ).trans (Nat.le_add_left _ _))
        tendsto_id
    refine MapClusterPt.of_comp hφ (Tendsto.mapClusterPt ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ.eventually hu] with k hk
    rw [Function.comp_apply, hk]
    simp only [(show a (r + k * π) = a r from ha.nat_mul k r)]

/-- The slopes of an eventual quadratic quasi-polynomial are the values of four times its
leading coefficient. -/
theorem IsEventuallyQuadraticQuasiPolynomial.degreeSlopes_eq
    (h : IsEventuallyQuadraticQuasiPolynomial δ a b c) :
    degreeSlopes δ = Set.range fun n ↦ (4 * a n : ℝ) := by
  obtain ⟨p, hp, pa, pb, pc⟩ := h.periodic
  obtain ⟨B, hB⟩ := periodic_exists_abs_le pb hp
  obtain ⟨C, hC⟩ := periodic_exists_abs_le pc hp
  rw [← degreeSlopes_mul_sq hp pa]
  refine degreeSlopes_congr (C := B + C) ?_
  filter_upwards [h.eventually_eq, eventually_ge_atTop 1] with n hn h1
  have h1' : (1 : ℚ) ≤ n := by exact_mod_cast h1
  rw [hn, show a n * (n : ℚ) ^ 2 + b n * n + c n - a n * (n : ℚ) ^ 2 = b n * n + c n by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, Nat.abs_cast, add_mul]
  have hC0 : (0 : ℚ) ≤ C := (abs_nonneg _).trans (hC n)
  gcongr
  · exact hB n
  · exact (hC n).trans (by nlinarith)

/-- A sequence within a linear distance of `q n²` has `4 δ(n) / n²` tending to `4 q`. -/
theorem tendsto_four_mul_div_sq_of_linear {q C : ℚ}
    (h : ∀ᶠ n : ℕ in atTop, |δ n - q * (n : ℚ) ^ 2| ≤ C * n) :
    Tendsto (fun n : ℕ ↦ ((4 * δ n / (n : ℚ) ^ 2 : ℚ) : ℝ)) atTop (𝓝 (4 * q : ℝ)) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((4 * δ n / (n : ℚ) ^ 2 : ℚ) : ℝ) - 4 * q) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (4 * (C : ℝ)))
    filter_upwards [h, eventually_ge_atTop 1] with n hn h1
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 h1
    have hn' : |(δ n : ℝ) - q * (n : ℝ) ^ 2| ≤ C * n := by exact_mod_cast hn
    rw [Real.norm_eq_abs]
    push_cast
    rw [div_sub' (by positivity), abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2),
      div_le_div_iff₀ (by positivity) hn0,
      show 4 * (δ n : ℝ) - (n : ℝ) ^ 2 * (4 * q) = 4 * (δ n - q * (n : ℝ) ^ 2) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith [hn', mul_nonneg hn0.le (abs_nonneg ((δ n : ℝ) - q * (n : ℝ) ^ 2))]
  simpa using h0.add_const (4 * q : ℝ)

/-- A limit of `4 δ(n) / n²` is the only slope. -/
theorem degreeSlopes_eq_singleton {x : ℝ}
    (h : Tendsto (fun n : ℕ ↦ ((4 * δ n / (n : ℚ) ^ 2 : ℚ) : ℝ)) atTop (𝓝 x)) :
    degreeSlopes δ = {x} := by
  ext y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · by_contra hxy
    obtain ⟨U, V, hU, hV, hyU, hxV, hUV⟩ := t2_separation (show y ≠ x from hxy)
    obtain ⟨n, hn, hn'⟩ := (((mapClusterPt_iff_frequently.1 hy) U (hU.mem_nhds hyU)).and_eventually
      (h.eventually (hV.mem_nhds hxV))).exists
    exact Set.disjoint_left.1 hUV hn hn'
  · rintro rfl
    exact h.mapClusterPt

/-- Moving the index by one does not change the slopes. -/
theorem degreeSlopes_shift (δ : ℕ → ℚ) :
    degreeSlopes (fun n ↦ δ (n + 1)) = degreeSlopes δ := by
  set u : ℕ → ℝ := fun n ↦ ((4 * δ n / (n : ℚ) ^ 2 : ℚ) : ℝ)
  set v : ℕ → ℝ := fun n ↦ ((4 * δ (n + 1) / (n : ℚ) ^ 2 : ℚ) : ℝ)
  have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) / (n + 1)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_natCast_div_add_atTop (1 : ℝ)).pow 2
  have huv : ∀ᶠ n : ℕ in atTop, u (n + 1) = v n * ((n : ℝ) / (n + 1)) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp only [u, v]
    push_cast
    field_simp
  have hs : ∀ x, MapClusterPt x atTop u ↔ MapClusterPt x atTop fun n ↦ u (n + 1) := fun x ↦ by
    unfold MapClusterPt
    conv_lhs => rw [← map_add_atTop_eq_nat 1, Filter.map_map]
    rfl
  have scale : ∀ {x : ℝ} {f g r : ℕ → ℝ}, MapClusterPt x atTop f → Tendsto r atTop (𝓝 1) →
      (∀ᶠ n in atTop, g n = f n * r n) → MapClusterPt x atTop g := by
    intro x f g r hf hr hg
    obtain ⟨φ, hφ, hlim⟩ := MapClusterPt.tendsto_subseq hf
    refine MapClusterPt.of_comp hφ.tendsto_atTop (Tendsto.mapClusterPt ?_)
    simpa [Function.comp_def] using (hlim.mul (hr.comp hφ.tendsto_atTop)).congr'
      ((hφ.tendsto_atTop.eventually hg).mono fun k hk ↦ hk.symm)
  ext x
  constructor
  · intro hx
    exact (hs x).2 (scale hx hr huv)
  · intro hx
    refine scale ((hs x).1 hx) (by simpa using hr.inv₀ one_ne_zero) ?_
    filter_upwards [huv, eventually_ge_atTop 1] with n hn h1
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    show v n = _
    rw [hn]
    field_simp

end Canon
