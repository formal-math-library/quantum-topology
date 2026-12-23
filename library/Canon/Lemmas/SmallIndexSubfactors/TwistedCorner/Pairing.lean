import Canon.Lemmas.SmallIndexSubfactors.TwistedCorner.Typed

/-!
# Degrees under pairings with the algebra

For a twisted corner of `N` in `M`, a pairing of an `N`-`N` bimodule with `M`, such as the
multiplication of a tensor power by `M` or the map into the tensor power with one more factor,
moves the degree of a vector by `0` along `p` and `1 - p`, by `1` along `v` and by `-1` along
`vs`. These four elements decide whether the pairing vanishes at the vector.

## Main results

* `SmallIndexSubfactors.TwistedCorner.Pairing.hasDegree_v`, `exists_hasDegree_vs`
* `SmallIndexSubfactors.TwistedCorner.Pairing.eq_zero`, `exists_hasDegree`
-/

open scoped TensorProduct
open MulOpposite

namespace SmallIndexSubfactors

namespace TwistedCorner

universe u v w

variable {M : Type u} [Ring M] [Algebra ℂ M]

/-- A pairing of an `N`-`N` bimodule with `M` into another one, balanced over `N` and compatible
with both actions. -/
structure Pairing (N : Subalgebra ℂ M) (X : Type v) (Y : Type w) [AddCommGroup X]
    [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] [AddCommGroup Y] [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y] where
  /-- the pairing -/
  toFun : X → M → Y
  add_right : ∀ x m m', toFun x (m + m') = toFun x m + toFun x m'
  left : ∀ (a : N) x m, toFun (lAct a x) m = lAct a (toFun x m)
  balanced : ∀ x (a : N) m, toFun (rAct x a) m = toFun x ((a : M) * m)
  right : ∀ x m (a : N), toFun x (m * (a : M)) = rAct (toFun x m) a

variable {N : Subalgebra ℂ M} {X : Type v} {Y : Type w} [AddCommGroup X]
  [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] [AddCommGroup Y] [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) Y]
  {D : TwistedCorner N} (F : Pairing N X Y) {n : ℤ} {ξ : X}

/-- Pairing with an element that commutes with `N` keeps the degree. -/
theorem Pairing.hasDegree_comm (h : D.HasDegree n ξ) {w : M}
    (hw : ∀ a : N, (a : M) * w = w * (a : M)) (h0 : F.toFun ξ w ≠ 0) :
    D.HasDegree n (F.toFun ξ w) := by
  cases n with
  | ofNat n =>
    exact ⟨h0, by rw [← F.left, h.2.1], fun a => by
      rw [← F.right, ← hw, ← F.balanced, h.2.2, F.left]⟩
  | negSucc n =>
    exact ⟨h0, by rw [← F.right, ← hw, ← F.balanced, h.2.1], fun a => by
      rw [← F.left, h.2.2, F.balanced, hw, F.right]⟩

/-- Pairing with `v` raises the degree by one. -/
theorem Pairing.hasDegree_v (h : D.HasDegree n ξ) (h0 : F.toFun ξ D.v ≠ 0) :
    D.HasDegree (n + 1) (F.toFun ξ D.v) := by
  cases n with
  | ofNat n =>
    show D.IsPos (n + 1) _
    refine ⟨h0, ?_, fun a => ?_⟩
    · rw [D.e_succ, ← F.left, ← h.2.2 (D.e 1), F.balanced, D.e_one, D.v_one]
    · rw [← F.right, D.v_mul, ← F.balanced, h.2.2, F.left, D.pow_succ_apply]
  | negSucc n =>
    rw [show (Int.negSucc n + 1 : ℤ) = -(n : ℤ) by rw [Int.negSucc_eq]; omega,
      hasDegree_neg_natCast]
    refine ⟨h0, ?_, fun a => ?_⟩
    · rw [← F.right, D.v_mul, ← F.balanced, e, ← D.pow_succ_apply', ← e, h.2.1]
    · rw [← F.left, h.2.2 a, F.balanced, D.pow_succ_apply', ← D.v_mul, F.right]

/-- Pairing with `vs` gives a vector of degree one less in the bimodule it generates. -/
theorem Pairing.exists_hasDegree_vs (h : D.HasDegree n ξ) (h0 : F.toFun ξ D.vs ≠ 0) :
    ∃ η ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {F.toFun ξ D.vs}, D.HasDegree (n - 1) η := by
  have := D.simple
  by_cases hn : n ≤ 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    rw [hasDegree_neg_natCast] at h
    refine ⟨_, Submodule.mem_span_singleton_self _, ?_⟩
    rw [show (-(m : ℤ) - 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, hasDegree_neg_natCast]
    refine ⟨h0, ?_, fun a => ?_⟩
    · rw [← F.right, e, D.pow_succ_apply', ← D.mul_vs, ← F.balanced, ← e, h.2.1]
    · rw [← F.left, h.2.2 a, F.balanced, D.mul_vs, ← D.pow_succ_apply', F.right]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = ((m + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
  rw [hasDegree_natCast] at h
  set η := F.toFun ξ D.vs with hη
  have hright : ∀ a, rAct η (D.θ a) = lAct (D.pow (m + 1) a) η := fun a => by
    rw [hη, ← F.right, ← D.mul_vs, ← F.balanced, h.2.2, F.left]
  have he : rAct η (D.e 1) = η := by rw [hη, ← F.right, D.e_one, D.vs_one]
  have hel : lAct (D.e (m + 1)) η = η := by rw [hη, ← F.left, h.2.1]
  -- elements of `N` between two copies of `e 1` move to the left
  have hmove : ∀ z : N, D.e 1 * z * D.e 1 = z → rAct η z = lAct (D.pow m z) η := fun z hz => by
    obtain ⟨c, rfl⟩ := D.surj z (by rwa [← e_one])
    rw [hright, D.pow_succ_apply]
  have hfaith : ∀ z : N, D.e 1 * z * D.e 1 = z → rAct η z = 0 → z = 0 := fun z hz hz0 => by
    obtain ⟨c, rfl⟩ := D.surj z (by rwa [← e_one])
    rw [hright] at hz0
    by_contra hne
    have hc0 : c ≠ 0 := fun hc => hne (by rw [hc, map_zero])
    obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one hc0
    apply h0
    rw [← hel, e, ← hxy, map_sum]
    have hs : ∀ s : Finset (Fin k), lAct (∑ i ∈ s, D.pow (m + 1) (x i * c * y i)) η = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact lAct_zero_left η
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, lAct_add, ih, add_zero, D.pow_mul, D.pow_mul, ← lAct_lAct,
          ← hright, ← lAct_lAct, ← rAct_lAct, hz0, rAct_zero, lAct_zero]
    exact hs _
  obtain ⟨k, x, y, hxy⟩ := exists_sum_mul_mul_eq_one (D.e_ne_zero 1)
  set η' : Y := ∑ i, lAct (D.pow m (x i)) (rAct η (y i)) with hη'
  refine ⟨η', Submodule.sum_mem _ fun i _ => ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  rw [show (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring, hasDegree_natCast]
  have hterm : ∀ (i j : Fin k) (a : N),
      lAct (D.pow m (x i)) (rAct η (y i * a * (x j * D.e 1 * y j))) =
        lAct (D.pow m (x i * D.e 1 * y i * (a * x j * D.e 1))) (rAct η (y j)) := by
    intro i j a
    have hz : D.e 1 * (D.e 1 * y i * a * x j * D.e 1) * D.e 1 = D.e 1 * y i * a * x j * D.e 1 := by
      simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul]
    have h1 : rAct η (y i * a * (x j * D.e 1 * y j)) =
        lAct (D.pow m (D.e 1 * y i * a * x j * D.e 1)) (rAct η (y j)) := by
      conv_lhs => rw [← he, rAct_rAct]
      rw [← rAct_lAct, ← hmove _ hz, rAct_rAct]
      simp only [mul_assoc]
    rw [h1, lAct_lAct, ← D.pow_mul]
    simp only [mul_assoc]
  have hsum : ∀ a, rAct η' a = lAct (D.pow m a) η' := fun a => by
    have h1 : rAct η' a =
        ∑ i, ∑ j, lAct (D.pow m (x i)) (rAct η (y i * a * (x j * D.e 1 * y j))) := by
      rw [hη', rAct, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change rAct (lAct (D.pow m (x i)) (rAct η (y i))) a = _
      rw [rAct_lAct, rAct_rAct]
      conv_lhs => rw [← mul_one (y i * a), ← hxy, Finset.mul_sum]
      generalize (Finset.univ : Finset (Fin k)) = s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, rAct_add, ← ih, lAct, smul_add]
        rfl
    rw [h1, Finset.sum_comm, hη', lAct, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ∑ i, lAct (D.pow m (x i)) (rAct η (y i * a * (x j * D.e 1 * y j))) =
      lAct (D.pow m a) (lAct (D.pow m (x j)) (rAct η (y j)))
    simp only [hterm, lAct_lAct, ← D.pow_mul]
    have h2 : ∀ s : Finset (Fin k),
        ∑ i ∈ s, lAct (D.pow m (x i * D.e 1 * y i * (a * x j * D.e 1))) (rAct η (y j)) =
        lAct (D.pow m ((∑ i ∈ s, x i * D.e 1 * y i) * (a * x j * D.e 1))) (rAct η (y j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, add_mul, map_add, lAct_add]
    rw [h2, hxy, one_mul]
    conv_rhs => rw [← hel, rAct_lAct, e_succ, lAct_lAct, ← D.pow_mul]
  refine ⟨fun hzero => ?_, ?_, hsum⟩
  · -- if it vanished, so would `η`
    have hk : ∀ l, rAct η (D.e 1 * y l) = 0 := fun l => by
      have h1 : lAct (D.pow m (D.e 1 * y l)) η' = rAct η (D.e 1 * y l) := by
        conv_rhs => rw [← mul_one (D.e 1 * y l), ← hxy, Finset.mul_sum]
        rw [hη', lAct, Finset.smul_sum]
        generalize (Finset.univ : Finset (Fin k)) = s
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, rAct_add, ← ih]
          congr 1
          change lAct (D.pow m (D.e 1 * y l)) (lAct (D.pow m (x i)) (rAct η (y i))) = _
          rw [lAct_lAct, ← D.pow_mul, show D.e 1 * y l * (x i * D.e 1 * y i) =
            D.e 1 * (D.e 1 * y l * x i) * D.e 1 * y i by
              simp only [mul_assoc, D.e_mul_e_mul], ← rAct_rAct,
            hmove (D.e 1 * (D.e 1 * y l * x i) * D.e 1) (by
              simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul]), rAct_lAct,
            D.pow_mul m _ (D.e 1), ← lAct_lAct, ← rAct_lAct (D.pow m (D.e 1)), ← e_succ, hel]
          simp only [mul_assoc, D.e_mul_e_mul]
      rw [← h1, hzero, lAct_zero]
    have hz : ∀ l j, D.e 1 * y l * x j * D.e 1 = 0 := fun l j =>
      hfaith _ (by simp only [mul_assoc, D.e_mul_e, D.e_mul_e_mul]) (by
        rw [mul_assoc (D.e 1 * y l), ← rAct_rAct, hk l, rAct_zero])
    apply D.e_ne_zero 1
    calc D.e 1 = D.e 1 * 1 * 1 := by rw [mul_one, mul_one]
      _ = D.e 1 * (∑ l, x l * D.e 1 * y l) * ∑ j, x j * D.e 1 * y j := by rw [hxy]
      _ = 0 := by
        rw [Finset.mul_sum (a := D.e 1), Finset.sum_mul]
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [show D.e 1 * (x l * D.e 1 * y l) * (x j * D.e 1 * y j) =
          D.e 1 * x l * (D.e 1 * y l * x j * D.e 1) * y j by simp only [mul_assoc], hz, mul_zero,
          zero_mul]
  · rw [hη', lAct, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change lAct (D.e m) (lAct (D.pow m (x i)) (rAct η (y i))) = _
    rw [lAct_lAct, D.e_mul_pow]

/-- A pairing vanishes at a vector with a degree as soon as it vanishes at the four elements. -/
theorem Pairing.eq_zero (h : D.HasDegree n ξ) (hp : F.toFun ξ D.p = 0)
    (hq : F.toFun ξ (1 - D.p) = 0) (hv : F.toFun ξ D.v = 0) (hvs : F.toFun ξ D.vs = 0) (a : N)
    (m : M) : F.toFun (orbit n ξ a) m = 0 := by
  have hcomm : ∀ b : N, (b : M) * (1 - D.p) = (1 - D.p) * (b : M) := fun b => by
    rw [mul_sub, sub_mul, D.p_comm, one_mul, mul_one]
  have hall : ∀ m, F.toFun ξ m = 0 := fun m => by
    obtain ⟨b₁, b₂, b₃, b₄, rfl⟩ := D.decomp m
    rw [F.add_right, F.add_right, F.add_right, D.p_comm, hcomm, F.right, F.right, F.right, hp,
      hvs, hq, rAct_zero, rAct_zero, rAct_zero, zero_add, add_zero, add_zero, ← F.balanced]
    cases n with
    | ofNat n => rw [h.2.2, F.left, hv, lAct_zero]
    | negSucc n =>
      obtain ⟨c, hc⟩ := D.surj (D.e (n + 1) * b₂ * D.e 1) (by
        rw [← e_one, ← mul_assoc, ← mul_assoc, D.e_one_mul_e_succ, mul_assoc _ (D.e 1), D.e_mul_e])
      rw [← h.2.1, rAct_rAct, F.balanced, ← D.v_one, ← mul_assoc, ← MulMemClass.coe_mul,
        ← e_one, ← hc, ← D.v_mul, F.right, hv, rAct_zero]
  cases n with
  | ofNat n => rw [orbit, F.left, hall, lAct_zero]
  | negSucc n => rw [orbit, F.balanced, hall]

/-- A pairing that does not vanish at the orbit of a vector with a degree produces a vector with
a degree. -/
theorem Pairing.exists_hasDegree (h : D.HasDegree n ξ) {a : N} {m : M}
    (h0 : F.toFun (orbit n ξ a) m ≠ 0) : ∃ (l : ℤ) (η : Y), D.HasDegree l η := by
  have hcomm : ∀ b : N, (b : M) * (1 - D.p) = (1 - D.p) * (b : M) := fun b => by
    rw [mul_sub, sub_mul, D.p_comm, one_mul, mul_one]
  by_cases hp : F.toFun ξ D.p = 0
  swap
  · exact ⟨n, _, F.hasDegree_comm h D.p_comm hp⟩
  by_cases hq : F.toFun ξ (1 - D.p) = 0
  swap
  · exact ⟨n, _, F.hasDegree_comm h hcomm hq⟩
  by_cases hv : F.toFun ξ D.v = 0
  swap
  · exact ⟨n + 1, _, F.hasDegree_v h hv⟩
  by_cases hvs : F.toFun ξ D.vs = 0
  swap
  · obtain ⟨η, -, hη⟩ := F.exists_hasDegree_vs h hvs
    exact ⟨n - 1, η, hη⟩
  exact absurd (F.eq_zero h hp hq hv hvs a m) h0

/-- The pairing of a vector of a degree with `v` lies in the orbit of the pairing with `v`. -/
theorem Pairing.mem_span_v (h : D.HasDegree n ξ) (a : N) :
    F.toFun (orbit n ξ a) D.v ∈ Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {F.toFun ξ D.v} := by
  cases n with
  | ofNat n =>
    rw [orbit, F.left]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  | negSucc n =>
    obtain ⟨c, hc⟩ := D.surj (D.e (n + 1) * a * D.e 1) (by
      rw [← e_one, ← mul_assoc, ← mul_assoc, D.e_one_mul_e_succ, mul_assoc _ (D.e 1), D.e_mul_e])
    have h1 : F.toFun (rAct ξ a) D.v = rAct (F.toFun ξ D.v) c := by
      conv_lhs => rw [← h.2.1, rAct_rAct, F.balanced, ← D.v_one, ← mul_assoc,
        ← MulMemClass.coe_mul, ← e_one, ← hc, ← D.v_mul, F.right]
    rw [orbit, h1]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end TwistedCorner

end SmallIndexSubfactors
