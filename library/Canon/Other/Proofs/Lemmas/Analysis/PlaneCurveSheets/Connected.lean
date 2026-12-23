import Canon.Other.Proofs.Lemmas.Analysis.EntirePolynomialGrowth
import Canon.Other.Proofs.Lemmas.Analysis.PlaneCurveSheets.Roots
import Mathlib.Analysis.Normed.Module.Connected

/-!
# An irreducible plane curve is connected away from finitely many vertical lines

The sheets in an open and closed part of the curve over the regular values have elementary
symmetric functions that are holomorphic and, times a power of the leading coefficient, of
polynomial growth. So they give a factor of the equation, which has to be the equation itself.

## Main results

* `Canon.PlaneCurve.isPreconnected_zeros`
* `Canon.PlaneCurve.exists_finset_isPreconnected`
-/

noncomputable section

open Polynomial Metric Filter
open scoped Topology

namespace Canon.PlaneCurve

variable {P : ℂ[X][X]} {S : Finset ℂ}

theorem isPreconnected_compl_finset (S : Finset ℂ) : IsPreconnected (↑S : Set ℂ)ᶜ :=
  (S.countable_toSet.isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isPreconnected

theorem norm_coeff_prod_le (s : Multiset ℂ) (k : ℕ) :
    ‖((s.map fun θ => X - C θ).prod).coeff k‖ ≤ (s.map fun θ => 1 + ‖θ‖).prod := by
  induction s using Multiset.induction generalizing k with
  | empty => simp [coeff_one]; split <;> simp
  | cons θ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    set B := (s.map fun θ => 1 + ‖θ‖).prod
    have h₁ : ‖(X * (s.map fun θ => X - C θ).prod).coeff k‖ ≤ B := by
      rcases k with _ | k
      · rw [coeff_X_mul_zero, norm_zero]; exact (norm_nonneg _).trans (ih 0)
      · rw [coeff_X_mul]; exact ih k
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_mul, one_mul]
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left (ih k) (norm_nonneg θ))

theorem differentiableAt_coeff_prod {ι : Type*} (s : Multiset ι) (g : ι → ℂ → ℂ) {z : ℂ}
    (hg : ∀ i ∈ s, DifferentiableAt ℂ (g i) z) (k : ℕ) :
    DifferentiableAt ℂ (fun m => ((s.map fun i => X - C (g i m)).prod).coeff k) z := by
  induction s using Multiset.induction generalizing k with
  | empty => simp
  | cons i s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
    have hs := fun j => ih (fun i hi => hg i (Multiset.mem_cons_of_mem hi)) j
    refine DifferentiableAt.fun_sub ?_ ((hg i (Multiset.mem_cons_self _ _)).fun_mul (hs k))
    rcases k with _ | k
    · simp
    · simpa only [coeff_X_mul] using hs k

theorem norm_eval_le (p : ℂ[X]) {N : ℕ} (hN : p.natDegree ≤ N) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖) * (1 + ‖z‖) ^ N := by
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) i).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg z])
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans hN))

/-- The sum of the sizes of the coefficients bounds the roots times the leading coefficient. -/
theorem norm_leadingCoeff_mul_root_le {p : ℂ[X]} {θ : ℂ} (h : p.IsRoot θ) :
    ‖p.leadingCoeff‖ * ‖θ‖ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖ := by
  rcases le_or_gt ‖θ‖ 1 with hθ | hθ
  · exact (mul_le_of_le_one_right (norm_nonneg _) hθ).trans
      (Finset.single_le_sum (f := fun i => ‖p.coeff i‖) (fun i _ => norm_nonneg _)
        (Finset.self_mem_range_succ _))
  rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ] at h
  have h1 : ‖p.leadingCoeff‖ * ‖θ‖ ^ p.natDegree * ‖θ‖ ≤
      (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖θ‖ ^ p.natDegree := by
    rw [leadingCoeff, ← norm_pow, ← norm_mul, eq_neg_of_add_eq_zero_right h, norm_neg,
      Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg θ)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, norm_pow, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hθ.le (Finset.mem_range.1 hi))
      (norm_nonneg _)
  rw [Finset.sum_range_succ]
  nlinarith [norm_nonneg (p.coeff p.natDegree), pow_pos (one_pos.trans hθ) p.natDegree]

/-- A part of the sheets that moves with them is the zero set of a polynomial of its degree, up
to a factor in the first variable. -/
theorem exists_factor
    (hS : ∀ m ∉ S, P.leadingCoeff.eval m ≠ 0 ∧
      ∀ y, P.evalEval m y = 0 → P.derivative.evalEval m y ≠ 0)
    (A : ℂ → Multiset ℂ) (hA : ∀ m ∉ S, A m ≤ (P.map (evalRingHom m)).roots)
    (hloc : ∀ m₀ ∉ S, ∃ φ : ℂ → ℂ → ℂ, ∀ᶠ m in 𝓝 m₀,
      (∀ θ ∈ A m₀, DifferentiableAt ℂ (φ θ) m) ∧ A m = (A m₀).map (φ · m)) :
    ∃ (a : ℕ) (Q : ℂ[X][X]), Q.natDegree ≤ a ∧ ∀ m ∉ S, Multiset.card (A m) = a ∧
      Q.map (evalRingHom m) = C ((∏ s ∈ S, (m - s)) * P.leadingCoeff.eval m ^ a) *
        ((A m).map fun θ => X - C θ).prod := by
  classical
  obtain ⟨m₁, hm₁⟩ := S.finite_toSet.infinite_compl.nonempty
  have hconst : ∀ m ∉ S, Multiset.card (A m) = Multiset.card (A m₁) := fun m hm =>
    (isPreconnected_compl_finset S).constant (f := fun m => Multiset.card (A m))
      (fun m₀ hm₀ => by
        obtain ⟨φ, hφ⟩ := hloc m₀ hm₀
        refine ContinuousAt.continuousWithinAt ?_
        refine (continuousAt_const (y := Multiset.card (A m₀))).congr ?_
        filter_upwards [hφ] with m hm
        rw [hm.2, Multiset.card_map]) hm hm₁
  set a := Multiset.card (A m₁)
  set W : ℂ[X] := ∏ s ∈ S, (X - C s)
  have hW : ∀ m, W.eval m = ∏ s ∈ S, (m - s) := fun m => by simp [W, eval_prod]
  let g : ℕ → ℂ → ℂ := fun k m => if m ∈ S then 0 else
    W.eval m * P.leadingCoeff.eval m ^ a * ((A m).map fun θ => X - C θ).prod.coeff k
  let H : ℂ → ℝ := fun m => ∑ i ∈ Finset.range (P.natDegree + 1), ‖(P.coeff i).eval m‖
  have hH : ∀ m, 0 ≤ H m := fun m => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hbound : ∀ k m, ‖g k m‖ ≤ ‖W.eval m‖ * (2 * H m) ^ a := fun k m => by
    by_cases hm : m ∈ S
    · simp only [g, if_pos hm, norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg (by linarith [hH m]) _)
    simp only [g, if_neg hm, norm_mul, norm_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (norm_coeff_prod_le _ k)
      (by positivity)).trans ?_) (norm_nonneg _)
    have hl : ‖P.leadingCoeff.eval m‖ ≤ H m := Finset.single_le_sum
      (f := fun i => ‖(P.coeff i).eval m‖) (fun i _ => norm_nonneg _)
      (Finset.self_mem_range_succ _)
    have hroot : ∀ θ ∈ A m, ‖P.leadingCoeff.eval m‖ * (1 + ‖θ‖) ≤ 2 * H m := fun θ hθ => by
      have h := norm_leadingCoeff_mul_root_le
        ((mem_roots (map_evalRingHom_ne_zero (hS m hm).1)).1 (Multiset.mem_of_le (hA m hm) hθ))
      rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (hS m hm).1,
        natDegree_map_of_leadingCoeff_ne_zero _ (hS m hm).1] at h
      simp only [coe_evalRingHom, coeff_map] at h
      rw [mul_add, mul_one]
      linarith
    rw [← hconst m hm]
    calc ‖P.leadingCoeff.eval m‖ ^ Multiset.card (A m) * ((A m).map fun θ => 1 + ‖θ‖).prod
        = ((A m).map fun θ => ‖P.leadingCoeff.eval m‖ * (1 + ‖θ‖)).prod := by
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
      _ ≤ ((A m).map fun _ => 2 * H m).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun θ _ => by positivity) hroot
      _ = (2 * H m) ^ Multiset.card (A m) := by simp
  have hdiff : ∀ k z, z ∉ S → DifferentiableAt ℂ (g k) z := fun k z hz => by
    obtain ⟨φ, hφ⟩ := hloc z hz
    refine DifferentiableAt.congr_of_eventuallyEq
      ((W.differentiableAt.fun_mul (P.leadingCoeff.differentiableAt.pow a)).fun_mul
        (differentiableAt_coeff_prod (A z) φ hφ.self_of_nhds.1 k)) ?_
    filter_upwards [hφ, S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz] with m hm hmS
    simp only [g, if_neg (show m ∉ S from fun h => hmS h), hm.2, Multiset.map_map,
      Function.comp_def, Pi.pow_apply]
  have hentire : ∀ k, Differentiable ℂ (g k) := fun k z => by
    by_cases hz : z ∈ S
    · refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        ?_).differentiableAt
      · have : ((↑(S.erase z) : Set ℂ)ᶜ) ∈ 𝓝 z :=
          (S.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with m hm hne
        exact hdiff k m fun h => hm (Finset.mem_erase.2 ⟨hne, h⟩)
      · have h0 : W.eval z = 0 := by
          rw [hW, Finset.prod_eq_zero hz (sub_self z)]
        rw [ContinuousAt, show g k z = 0 from if_pos hz]
        refine squeeze_zero_norm (hbound k) ?_
        have hc : Continuous fun m => ‖W.eval m‖ * (2 * H m) ^ a :=
          W.continuous.norm.mul ((continuous_const.mul (continuous_finsetSum _ fun i _ =>
            (P.coeff i).continuous.norm)).pow a)
        simpa [h0] using hc.tendsto z
    · exact hdiff k z hz
  have hgrowth : ∀ k, ∃ c : ℂ[X], ∀ m, g k m = c.eval m := fun k => by
    set D := ∑ i ∈ Finset.range (P.natDegree + 1), (P.coeff i).natDegree
    set B := fun p : ℂ[X] => ∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i‖
    refine exists_polynomial_eval_eq_of_growth (hentire k)
      (C := B W * (2 * ∑ i ∈ Finset.range (P.natDegree + 1), B (P.coeff i)) ^ a)
      (N := W.natDegree + D * a) fun m => (hbound k m).trans ?_
    have h₁ : H m ≤ (∑ i ∈ Finset.range (P.natDegree + 1), B (P.coeff i)) * (1 + ‖m‖) ^ D := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => norm_eval_le _
        (Finset.single_le_sum (f := fun i => (P.coeff i).natDegree) (fun _ _ => Nat.zero_le _) hi) m
    refine (mul_le_mul (norm_eval_le W le_rfl m) (pow_le_pow_left₀ (by linarith [hH m])
      (mul_le_mul_of_nonneg_left h₁ zero_le_two) a) (pow_nonneg (by linarith [hH m]) _)
      (by positivity)).trans_eq ?_
    simp only [B, mul_pow, pow_add, pow_mul]
    ring
  choose c hc using hgrowth
  refine ⟨a, ∑ k ∈ Finset.range (a + 1), C (c k) * X ^ k, ?_, fun m hm => ⟨hconst m hm, ?_⟩⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  · simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      coe_evalRingHom, ← hc, ← hW]
    simp only [g, if_neg hm, map_mul, mul_assoc, ← Finset.mul_sum]
    congr 2
    refine (as_sum_range_C_mul_X_pow' _ ?_).symm
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hconst m hm]
    exact Nat.lt_succ_self a

/-- The zeros of an irreducible polynomial over the complement of a finite set outside of which
it is regular form a preconnected set. -/
theorem isPreconnected_zeros (hP : Irreducible P)
    (hS : ∀ m ∉ S, P.leadingCoeff.eval m ≠ 0 ∧
      ∀ y, P.evalEval m y = 0 → P.derivative.evalEval m y ≠ 0) :
    IsPreconnected {x : ℂ × ℂ | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S} := by
  classical
  intro u v hu hv huv hnu hnv
  by_contra hdis
  set R := fun m => (P.map (evalRingHom m)).roots
  have hmem : ∀ {m θ}, m ∉ S →
      (θ ∈ R m ↔ (θ, m) ∈ {x : ℂ × ℂ | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S}) := fun {m θ} hm => by
    simp [R, mem_roots (map_evalRingHom_ne_zero (hS m hm).1), IsRoot, evalEval_eq_eval_map, hm]
  have hiff : ∀ {m θ}, m ∉ S → θ ∈ R m → ((θ, m) ∈ v ↔ (θ, m) ∉ u) := fun {m θ} hm hθ =>
    ⟨fun h₂ h₁ => hdis ⟨_, (hmem hm).1 hθ, h₁, h₂⟩,
      fun h => (huv ((hmem hm).1 hθ)).resolve_left h⟩
  have hloc : ∀ (w w' : Set (ℂ × ℂ)), IsOpen w → IsOpen w' →
      (∀ {m θ}, m ∉ S → θ ∈ R m → ((θ, m) ∈ w' ↔ (θ, m) ∉ w)) →
      ∀ m₀ ∉ S, ∃ φ : ℂ → ℂ → ℂ, ∀ᶠ m in 𝓝 m₀,
        (∀ θ ∈ (R m₀).filter fun θ => (θ, m₀) ∈ w, DifferentiableAt ℂ (φ θ) m) ∧
          (R m).filter (fun θ => (θ, m) ∈ w) =
            ((R m₀).filter fun θ => (θ, m₀) ∈ w).map (φ · m) := by
    intro w w' hw hw' hww' m₀ hm₀
    obtain ⟨φ, r, hr, hφ, hall⟩ := exists_sheets (hS m₀ hm₀).1 (hS m₀ hm₀).2
    have hev : ∀ θ ∈ (R m₀).toFinset, ∀ᶠ m in 𝓝 m₀, ((φ θ m, m) ∈ w ↔ (θ, m₀) ∈ w) := by
      intro θ hθ
      rw [Multiset.mem_toFinset] at hθ
      obtain ⟨h0, hd⟩ := hφ θ hθ
      have hc : Tendsto (fun m => (φ θ m, m)) (𝓝 m₀) (𝓝 (θ, m₀)) := by
        have := ((hd.differentiableAt (ball_mem_nhds _ hr)).continuousAt).prodMk continuousAt_id
        simpa [ContinuousAt, h0] using this
      by_cases h : (θ, m₀) ∈ w
      · filter_upwards [hc.eventually_mem (hw.mem_nhds h)] with m hm
        simp [h, hm]
      · filter_upwards [hc.eventually_mem (hw'.mem_nhds ((hww' hm₀ hθ).2 h)), ball_mem_nhds m₀ hr,
          S.finite_toSet.isClosed.isOpen_compl.mem_nhds hm₀] with m hm hmb hmS
        have : φ θ m ∈ R m := by
          simp only [R, (hall m hmb).2.1]
          exact Multiset.mem_map_of_mem _ hθ
        simp [h, (hww' (fun hh => hmS hh) this).1 hm]
    refine ⟨φ, ?_⟩
    filter_upwards [(eventually_all_finset _).2 hev, ball_mem_nhds m₀ hr] with m hm hmb
    refine ⟨fun θ hθ => (hφ θ (Multiset.mem_filter.1 hθ).1).2.differentiableAt
      (isOpen_ball.mem_nhds hmb), ?_⟩
    simp only [R, (hall m hmb).2.1, Multiset.filter_map, Function.comp_def]
    exact congrArg _ (Multiset.filter_congr fun θ hθ => hm θ (Multiset.mem_toFinset.2 hθ))
  obtain ⟨a, QA, hdA, hA⟩ := exists_factor hS _ (fun m _ => Multiset.filter_le _ (R m))
    (hloc u v hu hv fun hm hθ => hiff hm hθ)
  obtain ⟨b, QB, hdB, hB⟩ := exists_factor hS _ (fun m _ => Multiset.filter_le _ (R m))
    (hloc v u hv hu fun hm hθ => by rw [hiff hm hθ, not_not])
  have hsplit : ∀ m ∉ S, (R m).filter (fun θ => (θ, m) ∈ v) =
      (R m).filter fun θ => ¬(θ, m) ∈ u := fun m hm =>
    Multiset.filter_congr fun θ hθ => hiff hm hθ
  have hab : a + b = P.natDegree := by
    obtain ⟨m, hm⟩ := S.finite_toSet.infinite_compl.nonempty
    rw [← (hA m hm).1, ← (hB m hm).1, hsplit m hm, ← Multiset.card_add,
      Multiset.filter_add_not, card_roots_map (hS m hm).1]
  have ha : 0 < a := by
    obtain ⟨⟨θ, m⟩, hx, hxu⟩ := hnu
    rw [← (hA m hx.2).1]
    exact Multiset.card_pos_iff_exists_mem.2 ⟨θ, Multiset.mem_filter.2 ⟨(hmem hx.2).2 hx, hxu⟩⟩
  have hb : 0 < b := by
    obtain ⟨⟨θ, m⟩, hx, hxv⟩ := hnv
    rw [← (hB m hx.2).1]
    exact Multiset.card_pos_iff_exists_mem.2 ⟨θ, Multiset.mem_filter.2 ⟨(hmem hx.2).2 hx, hxv⟩⟩
  set W : ℂ[X] := ∏ s ∈ S, (X - C s)
  have hid : QA * QB = C (W * W * P.leadingCoeff ^ (a + b - 1)) * P := by
    refine Polynomial.ext fun k => eq_of_infinite_eval_eq _ _ (S.finite_toSet.infinite_compl.mono
      fun m (hm : m ∉ S) => ?_)
    have h := congrArg (fun q => coeff q k) (show (QA * QB).map (evalRingHom m) =
        (C (W * W * P.leadingCoeff ^ (a + b - 1)) * P).map (evalRingHom m) from ?_)
    · simpa only [coeff_map, coe_evalRingHom, Set.mem_ofPred_eq] using h
    rw [Polynomial.map_mul, (hA m hm).2, (hB m hm).2, Polynomial.map_mul, map_C, hsplit m hm]
    conv_rhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
      (p := P.map (evalRingHom m)) IsAlgClosed.card_roots_eq_natDegree,
      leadingCoeff_map_of_leadingCoeff_ne_zero _ (hS m hm).1,
      ← Multiset.filter_add_not (fun θ => (θ, m) ∈ u) (P.map (evalRingHom m)).roots,
      Multiset.map_add, Multiset.prod_add]
    obtain ⟨n, hn⟩ : ∃ n, a + b = n + 1 := ⟨a + b - 1, by omega⟩
    have hpow : C (P.leadingCoeff.eval m) ^ a * C (P.leadingCoeff.eval m) ^ b =
        C (P.leadingCoeff.eval m) ^ n * C (P.leadingCoeff.eval m) := by rw [← pow_add, hn, pow_succ]
    simp only [W, coe_evalRingHom, eval_prod, eval_sub, eval_X, eval_C, map_mul, map_pow, R,
      show a + b - 1 = n by omega]
    linear_combination (C (∏ s ∈ S, (m - s)) * C (∏ s ∈ S, (m - s)) *
      ((((P.map (evalRingHom m)).roots.filter fun θ => (θ, m) ∈ u).map fun θ => X - C θ).prod *
      (((P.map (evalRingHom m)).roots.filter fun θ => (θ, m) ∉ u).map fun θ => X - C θ).prod)) *
      hpow
  have hdvd : P ∣ QA * QB := hid ▸ dvd_mul_left _ _
  have hne : ∀ {Q : ℂ[X][X]} {A : ℂ → Multiset ℂ} {c : ℕ}, (∀ m ∉ S, Multiset.card (A m) = c ∧
      Q.map (evalRingHom m) = C ((∏ s ∈ S, (m - s)) * P.leadingCoeff.eval m ^ c) *
        ((A m).map fun θ => X - C θ).prod) → Q ≠ 0 := by
    intro Q A c hQ h0
    obtain ⟨m, hm⟩ := S.finite_toSet.infinite_compl.nonempty
    have := (hQ m hm).2
    rw [h0, Polynomial.map_zero] at this
    refine mul_ne_zero ?_ (monic_multiset_prod_of_monic _ _ fun θ _ => monic_X_sub_C θ).ne_zero
      this.symm
    exact C_ne_zero.2 (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s hs =>
      sub_ne_zero.2 fun h => hm (by simpa [h] using hs)) (pow_ne_zero _ (hS m hm).1))
  rcases hP.prime.dvd_or_dvd hdvd with h | h
  · have := natDegree_le_of_dvd h (hne hA); omega
  · have := natDegree_le_of_dvd h (hne hB); omega

/-- Off finitely many vertical lines, and off any larger finite number of them, an irreducible
plane curve is connected. -/
theorem exists_finset_isPreconnected (hP : Irreducible P) (hd : 0 < P.natDegree) :
    ∃ S₀ : Finset ℂ, ∀ S : Finset ℂ, S₀ ⊆ S →
      IsPreconnected {x : ℂ × ℂ | P.evalEval x.2 x.1 = 0 ∧ x.2 ∉ S} := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_regular hP hd
  exact ⟨S₀, fun S hS => isPreconnected_zeros hP fun m hm => hS₀ m fun h => hm (hS h)⟩

end Canon.PlaneCurve

end
