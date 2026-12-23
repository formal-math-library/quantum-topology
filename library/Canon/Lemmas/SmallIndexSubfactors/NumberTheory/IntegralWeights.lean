import Canon.Lemmas.LambdaLattice.PrincipalGraph
import Canon.Lemmas.SmallIndexSubfactors.Duality.Classes
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The trace weights of a finite depth lattice are algebraic integers

In a standard λ-lattice the product of a projection of `A 0 i` and one of `A i (i + k)` is a
projection of `A 0 (i + k)` whose trace is the product of the traces, and a projection of a level
is a sum of minimal ones, whose weights `d ^ k * tr` are weights of vertices. So the integer
combinations of the weights form a ring graded by the parity of the depth. When the graph is
finite it is finitely generated, so the weights are algebraic integers.

## Main results

* `SmallIndexSubfactors.traceWeight_mul_traceWeight_mem`: the product of two weights.
* `SmallIndexSubfactors.isIntegral_traceWeight`.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The integer combinations of the trace weights at the depths of one parity. -/
noncomputable def weightSpan (j : ℕ) : Submodule ℤ ℝ :=
  Submodule.span ℤ (L.traceWeight '' {v | v.1 % 2 = j % 2})

/-- The weight of a vertex is in the span of its parity. -/
theorem traceWeight_mem_weightSpan (v : L.PrincipalVertex) :
    L.traceWeight v ∈ weightSpan L v.1 :=
  Submodule.subset_span ⟨v, rfl, rfl⟩

/-- The weight of a minimal projection is in the span. -/
theorem weight_mem_weightSpan_of_isMinimalProjection :
    ∀ (k : ℕ) {r : 𝔄}, IsMinimalProjection (L.alg 0 k) r →
      L.modulus ^ k * (L.tr r).re ∈ weightSpan L k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r hr
    by_cases hb : r ∈ L.basicIdeal k
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := by
        rcases k with _ | _ | m
        · refine absurd ((Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_ : L.basicIdeal 0 ≤ ⊥) hb))
            hr.2.2.1
          rintro a ⟨x, -, y, -, rfl⟩
          simp [L.e_zero]
        · exact absurd ((Submodule.mem_bot ℂ).1 (L.basicIdeal_zero_add_one ▸ hb)) hr.2.2.1
        · exact ⟨m, rfl⟩
      obtain ⟨s, hs, hequiv⟩ := L.exists_projectionEquiv_mul_e m hr hb
      rw [hequiv.tr_eq L, LambdaLattice.tr_mul_e (L := L) (Nat.succ_pos m)
        (L.mem_alg_zero_of_le m.le_succ hs.1)]
      have h := ih m (by omega) hs
      rw [weightSpan, show (m + 2) % 2 = m % 2 by omega]
      change _ ∈ weightSpan L m
      convert h using 1
      obtain ⟨t, -, ht⟩ := L.exists_tr_eq_pos hs.2.1 hs.2.2.1
      rw [ht, ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.ofReal_re, pow_add]
      field_simp [L.modulus_pos.ne']
    · obtain ⟨w, rfl, hw⟩ := L.exists_vertex_projectionEquiv hr hb
      rw [hw.tr_eq L]
      exact traceWeight_mem_weightSpan w

/-- The weight of a projection is in the span. -/
theorem weight_mem_weightSpan (k : ℕ) {p : 𝔄} (hp : p ∈ L.alg 0 k) (hpp : IsStarProjection p) :
    L.modulus ^ k * (L.tr p).re ∈ weightSpan L k := by
  have := L.alg_finite 0 k
  suffices H : ∀ n : ℕ, ∀ p : 𝔄, p ∈ L.alg 0 k → IsStarProjection p →
      Module.finrank ℂ ((L.alg 0 k).toSubalgebra.toSubmodule.map (LinearMap.mulLeft ℂ p)) = n →
      L.modulus ^ k * (L.tr p).re ∈ weightSpan L k from H _ p hp hpp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp hpp hn
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    obtain ⟨q, hq, hpq⟩ := L.exists_isMinimalProjection_mul_eq (L.alg 0 k) hp hpp hp0
    obtain ⟨hqB, hqq, hq0, -⟩ := id hq
    have hqp : q * p = q := by
      have := congrArg star hpq
      rwa [star_mul, hqq.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this
    have hp' : IsStarProjection (p - q) := hqq.sub_of_mul_eq_left hpp hqp
    have h1 : p * (p - q) = p - q := by rw [mul_sub, hpp.isIdempotentElem.eq, hpq]
    have h2 : (p - q) * p = p - q := by rw [sub_mul, hpp.isIdempotentElem.eq, hqp]
    have hlt := LambdaLattice.finrank_map_mulLeft_lt (L.alg 0 k) (sub_mem hp hqB)
      hp'.isIdempotentElem h1 h2 (fun h => hq0 (by simpa using h))
    have hsum := add_mem (ih _ (hn ▸ hlt) (p - q) (sub_mem hp hqB) hp' rfl)
      (weight_mem_weightSpan_of_isMinimalProjection k hq)
    rwa [← mul_add, ← Complex.add_re, ← map_add, sub_add_cancel] at hsum

/-- The product of a projection of `A 0 i` and one of `A i (i + k)` gives the product of their
weights. -/
theorem weight_mul_weight_mem (hst : L.IsStandard) {i k : ℕ} {p q : 𝔄} (hp : p ∈ L.alg 0 i)
    (hpp : IsStarProjection p) (hq : q ∈ L.alg i (i + k)) (hqq : IsStarProjection q) :
    L.modulus ^ i * (L.tr p).re * (L.modulus ^ k * (L.tr q).re) ∈ weightSpan L (i + k) := by
  have hcond : L.cond 0 i q = algebraMap ℂ 𝔄 (L.tr q) := by
    rw [← L.cond_eq_algebraMap_tr (le_refl i) q,
      ← L.cond_cond 0 i i (i + k) (Nat.zero_le _) le_rfl (by omega) q, L.cond_of_mem hq]
  have htr : L.tr (p * q) = L.tr p * L.tr q := by
    rw [← L.tr_cond 0 i, L.cond_mul_of_mem_left hp, hcond, Algebra.algebraMap_eq_smul_one,
      mul_smul_comm, mul_one, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨s, -, hs⟩ := L.exists_tr_eq_of_isStarProjection hpp
  obtain ⟨t, -, ht⟩ := L.exists_tr_eq_of_isStarProjection hqq
  have h := weight_mem_weightSpan (i + k) (p := p * q)
    (mul_mem (L.mem_alg_zero_of_le (by omega) hp) (L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl hq))
    (hpp.mul hqq (hst 0 i i (i + k) le_rfl (Nat.zero_le _) (by omega) p hp q hq))
  rw [htr, hs, ht, ← Complex.ofReal_mul, Complex.ofReal_re, pow_add] at h
  rw [hs, ht, Complex.ofReal_re, Complex.ofReal_re]
  convert h using 1
  ring

/-- A shifted projection is a projection. -/
theorem isStarProjection_iterate_shift {p : 𝔄} (hp : IsStarProjection p) (i : ℕ) :
    IsStarProjection (L.shift^[i] p) :=
  ⟨show _ * _ = _ by rw [← iterate_shift_mul, hp.isIdempotentElem.eq],
    show star _ = _ by rw [← iterate_shift_star, hp.isSelfAdjoint.star_eq]⟩

/-- A projection of `A 0 k` has a copy of the same trace from every level `i` to `i + k`, unless
`i` is odd and `k` is even. -/
theorem exists_projection_above (hst : L.IsStandard) {i k : ℕ} (hik : Even i ∨ Odd k) {p : 𝔄}
    (hp : p ∈ L.alg 0 k) (hpp : IsStarProjection p) :
    ∃ q ∈ L.alg i (i + k), IsStarProjection q ∧ L.tr q = L.tr p := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · refine ⟨L.shift^[m] p, ?_, isStarProjection_iterate_shift hpp m, tr_iterate_shift m p⟩
    have := (iterate_shift_mem_iff (L := L) m).2 hp
    rwa [Nat.zero_add, add_comm k] at this
  · have hk : Odd k := hik.resolve_left (by simp)
    refine ⟨L.shift^[m] (rotation L k p), ?_,
      isStarProjection_iterate_shift (isStarProjection_rotation hst hp hpp) m,
      (tr_iterate_shift m _).trans (tr_rotation hp)⟩
    have := (iterate_shift_mem_iff (L := L) m).2 (rotation_mem_of_odd hk p)
    rwa [show 1 + 2 * m = 2 * m + 1 by omega, show k + 1 + 2 * m = 2 * m + 1 + k by omega] at this

/-- **The product of two weights** is an integer combination of weights. -/
theorem traceWeight_mul_traceWeight_mem (hst : L.IsStandard) (v w : L.PrincipalVertex) :
    L.traceWeight v * L.traceWeight w ∈ weightSpan L (v.1 + w.1) := by
  have hv := (L.isMinimalProjection_out v rfl).1
  have hw := (L.isMinimalProjection_out w rfl).1
  by_cases h : Even v.1 ∨ Odd w.1
  · obtain ⟨q, hq, hqq, hqtr⟩ := exists_projection_above hst h hw.1 hw.2.1
    have := weight_mul_weight_mem hst hv.1 hv.2.1 hq hqq
    rwa [hqtr] at this
  · simp only [not_or, Nat.not_even_iff_odd, Nat.not_odd_iff_even] at h
    obtain ⟨q, hq, hqq, hqtr⟩ := exists_projection_above hst (Or.inl h.2) hv.1 hv.2.1
    have := weight_mul_weight_mem hst hw.1 hw.2.1 hq hqq
    rw [hqtr, add_comm] at this
    rwa [mul_comm]

/-- The spans of the two parities multiply. -/
theorem mul_mem_weightSpan (hst : L.IsStandard) {i j : ℕ} {x y : ℝ} (hx : x ∈ weightSpan L i)
    (hy : y ∈ weightSpan L j) : x * y ∈ weightSpan L (i + j) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, hw, rfl⟩ := hy
      have h := traceWeight_mul_traceWeight_mem hst v w
      rwa [weightSpan, show (v.1 + w.1) % 2 = (i + j) % 2 by
        change v.1 % 2 = i % 2 at hv
        change w.1 % 2 = j % 2 at hw
        omega] at h
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- In finite depth every integer combination of even weights is an algebraic integer. -/
theorem isIntegral_of_mem_weightSpan_zero (hst : L.IsStandard) (hfin : L.HasFiniteDepth) {x : ℝ}
    (hx : x ∈ weightSpan L 0) : IsIntegral ℤ x := by
  have : Finite L.PrincipalVertex := hfin
  have hne : weightSpan L 0 ≠ ⊥ := fun h => one_ne_zero ((Submodule.mem_bot ℤ).1 (h ▸ (show
      (1 : ℝ) ∈ weightSpan L 0 by
    have h1 := weight_mem_weightSpan (L := L) 0 (one_mem _) (IsStarProjection.one 𝔄)
    rwa [L.tr_one, Complex.one_re, mul_one, pow_zero] at h1)))
  refine isIntegral_of_smul_mem_submodule (weightSpan L 0) hne (Submodule.fg_span ?_) x
    fun y hy => ?_
  · exact (Set.toFinite _).image _
  · simpa using mul_mem_weightSpan hst hx hy

/-- **The weights are algebraic integers.** -/
theorem isIntegral_traceWeight (hst : L.IsStandard) (hfin : L.HasFiniteDepth)
    (v : L.PrincipalVertex) : IsIntegral ℤ (L.traceWeight v) := by
  refine IsIntegral.of_pow (n := 2) two_pos (isIntegral_of_mem_weightSpan_zero hst hfin ?_)
  have h := mul_mem_weightSpan hst (traceWeight_mem_weightSpan v) (traceWeight_mem_weightSpan v)
  rwa [sq, weightSpan, show 0 % 2 = (v.1 + v.1) % 2 by omega]

end SmallIndexSubfactors
