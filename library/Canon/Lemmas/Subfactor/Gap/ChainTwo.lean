import Canon.Lemmas.Subfactor.Gap.Lattice
import Canon.Lemmas.LambdaLattice.Shift
import Mathlib.Analysis.Real.Sqrt

/-!
# The first level of a standard λ-lattice of small modulus

In a standard λ-lattice with `4 < d² < (5 + √13) / 2` the algebra `A 0 1` is `ℂ`, so that the
principal graph is a chain up to depth `2` (one vertex of depth `0`, one of depth `1`, one edge).

The proof is a count of traces. A projection `p` of `A i (i + 1)` has a conjugate `q` in
`A (i + 1) (i + 2)`: the projection with `q e = p e` for `e = e (i + 1)`; it commutes with `p`
and has the trace of `p`. The product `p q` dominates the projection `(tr p)⁻¹ p e p`, of trace
`d⁻²`, hence `d tr p ≥ 1`. If `p` is minimal, the difference of the two is zero or has trace at
least `d⁻²` (conjugate once more and compress by `e (i + 2)`), hence `d tr p = 1` or
`(d tr p)² ≥ 2`. Three minimal projections with sum at most `1` cannot all have `d tr p ≥ 1` when
`d < 3`, and two of them force `d tr p = 1` for both and `d = 2` when `d < 1 + √2`.

## Main results

* `LambdaLattice.exists_conj_of_isStarProjection`: the conjugate of a projection of
  `A i (i + 1)`.
* `LambdaLattice.modulus_mul_tr_of_isMinimalProjection`: `d tr p = 1` or `(d tr p)² ≥ 2` for a
  minimal projection `p` of `A i (i + 1)`.
* `LambdaLattice.alg_succ_eq_bot`: `A i (i + 1) = ℂ` for `2 < d < 1 + √2`.
* `LambdaLattice.isChain_two_wgraph`: the principal graph is a chain up to depth `2`.
-/

open Module

namespace LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄)

/-! ### Traces and expectations on adjacent algebras -/

/-- The expectation onto `A i i = ℂ` is the trace. -/
theorem cond_self (i : ℕ) (x : 𝔄) : L.cond i i x = L.tr x • (1 : 𝔄) := by
  have h := L.cond_mem i i x
  rw [L.alg_eq_bot i i le_rfl, StarSubalgebra.mem_bot] at h
  obtain ⟨c, hc⟩ := h
  have h2 := L.tr_cond i i x
  rw [← hc, L.tr_algebraMap] at h2
  rw [← hc, h2, Algebra.algebraMap_eq_smul_one]

/-- The trace is multiplicative on two algebras `A i j` and `A j l` with a common index. -/
theorem tr_mul_of_mem_of_mem {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) {x y : 𝔄}
    (hx : x ∈ L.alg i j) (hy : y ∈ L.alg j l) : L.tr (x * y) = L.tr x * L.tr y := by
  have h1 : L.cond i j y = L.tr y • (1 : 𝔄) :=
    calc L.cond i j y = L.cond i j (L.cond j l y) := by rw [L.cond_of_mem hy]
      _ = L.cond j j y := L.cond_cond i j j l hij le_rfl hjl y
      _ = L.tr y • (1 : 𝔄) := L.cond_self j y
  have h2 := L.tr_cond_mul i j y x hx
  rw [h1, smul_mul_assoc, one_mul, map_smul, smul_eq_mul] at h2
  rw [L.tr_mul_comm, ← h2, mul_comm]

/-- `e (i + 1) x e (i + 1) = tr x • e (i + 1)` for `x` in `A i (i + 1)`. -/
theorem e_succ_mul_mul_e_succ (i : ℕ) {x : 𝔄} (hx : x ∈ L.alg i (i + 1)) :
    L.e (i + 1) * x * L.e (i + 1) = L.tr x • L.e (i + 1) := by
  rw [L.e_mul_mul_e i (i + 1) le_rfl x hx, Nat.add_sub_cancel, L.cond_self, smul_mul_assoc,
    one_mul]

/-- `e k y e k = tr y • e k` for `y` in `A k (k + 1)`. -/
theorem e_mul_mul_e_of_mem_succ {k : ℕ} (hk : 1 ≤ k) {y : 𝔄} (hy : y ∈ L.alg k (k + 1)) :
    L.e k * y * L.e k = L.tr y • L.e k := by
  rw [L.e_mul_mul_e' k (k + 1) hk le_rfl y hy, L.cond_self, smul_mul_assoc, one_mul]

/-- The Markov property of the trace on `A i j`: `tr (x * e j) = d⁻² * tr x`. -/
theorem tr_mul_e_of_mem {i j : ℕ} (hij : i + 1 ≤ j) {x : 𝔄} (hx : x ∈ L.alg i j) :
    L.tr (x * L.e j) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr x := by
  rw [← L.tr_cond i j, L.cond_mul_of_mem_left hx, L.cond_e i j hij, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul]

/-- The Markov property of the trace on `A j k`: `tr (x * e j) = d⁻² * tr x`. -/
theorem tr_mul_e_of_mem' {j k : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) {x : 𝔄}
    (hx : x ∈ L.alg j k) : L.tr (x * L.e j) = (L.modulus : ℂ)⁻¹ ^ 2 * L.tr x := by
  rw [← L.tr_cond j k, L.cond_mul_of_mem_left hx, L.cond_e' j k hj hjk, mul_smul_comm, mul_one,
    map_smul, smul_eq_mul]

/-- A self-adjoint element `x` with `x * x = c • x` for a nonzero real `c` is `c` times a
projection. -/
theorem isStarProjection_inv_smul {x : 𝔄} {c : ℝ} (hc : c ≠ 0) (hx : star x = x)
    (h : x * x = (c : ℂ) • x) : IsStarProjection ((c : ℂ)⁻¹ • x) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  refine ⟨?_, ?_⟩
  · show (c : ℂ)⁻¹ • x * (c : ℂ)⁻¹ • x = (c : ℂ)⁻¹ • x
    rw [smul_mul_smul_comm, h, smul_smul, mul_assoc, inv_mul_cancel₀ hc', mul_one]
  · show star ((c : ℂ)⁻¹ • x) = (c : ℂ)⁻¹ • x
    rw [star_smul, hx, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]

/-! ### The conjugate of a projection of `A i (i + 1)` -/

/-- In a standard λ-lattice every projection `p` of `A i (i + 1)` has a conjugate in
`A (i + 1) (i + 2)`: a projection `q` with `q * e (i + 1) = p * e (i + 1)`. It has the trace of
`p`. -/
theorem exists_conj_of_isStarProjection (hst : L.IsStandard) (i : ℕ) {p : 𝔄}
    (hp : p ∈ L.alg i (i + 1)) (hpp : IsStarProjection p) :
    ∃ q ∈ L.alg (i + 1) (i + 2), IsStarProjection q ∧ q * L.e (i + 1) = p * L.e (i + 1) ∧
      L.tr q = L.tr p := by
  obtain ⟨q, hq, hqe⟩ := L.exists_mem_mul_e_eq' (i := i) (m := i + 1) le_rfl
    (L.alg_mono i (i + 1) i (i + 1 + 1) le_rfl (by omega) hp)
  have hcomm : ∀ z ∈ L.alg (i + 1) (i + 2), p * z = z * p := fun z hz =>
    hst i (i + 1) (i + 1) (i + 2) le_rfl (by omega) (by omega) p hp z hz
  have he := L.e_isStarProjection (i + 1) (by omega)
  have hidem : q * q = q := by
    have h0 : (q * q - q) * L.e (i + 1) = 0 := by
      have h1 : q * q * L.e (i + 1) = q * L.e (i + 1) :=
        calc q * q * L.e (i + 1) = q * (p * L.e (i + 1)) := by rw [mul_assoc, hqe]
          _ = p * (q * L.e (i + 1)) := by rw [← mul_assoc, ← hcomm q hq, mul_assoc]
          _ = p * p * L.e (i + 1) := by rw [hqe, mul_assoc]
          _ = q * L.e (i + 1) := by rw [hpp.isIdempotentElem.eq, hqe]
      rw [sub_mul, h1, sub_self]
    exact sub_eq_zero.1
      (L.eq_zero_of_mul_e_eq_zero' (by omega) (sub_mem (mul_mem hq hq) hq) h0)
  have htr : L.tr q = L.tr p := by
    have h1 := L.e_mul_mul_e_of_mem_succ (k := i + 1) (by omega) hq
    have h2 := L.e_succ_mul_mul_e_succ i hp
    rw [mul_assoc, hqe, ← mul_assoc, h2] at h1
    have h3 : (L.tr p - L.tr q) • L.e (i + 1) = 0 := by rw [sub_smul, h1, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (L.e_ne_zero (by omega)))).symm
  have hstar : star q = q := by
    have hep : L.e (i + 1) * star q = L.e (i + 1) * p := by
      have := congrArg star hqe
      rwa [star_mul, star_mul, he.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this
    refine L.eq_of_tr_mul_eq (star_mem hq) hq fun z hz => ?_
    have h1 : L.tr (z * q * L.e (i + 1)) = L.tr (star q * z * L.e (i + 1)) :=
      calc L.tr (z * q * L.e (i + 1)) = L.tr (z * (p * L.e (i + 1))) := by rw [mul_assoc, hqe]
        _ = L.tr (p * (z * L.e (i + 1))) := by rw [← mul_assoc, ← hcomm z hz, mul_assoc]
        _ = L.tr (z * L.e (i + 1) * p) := L.tr_mul_comm _ _
        _ = L.tr (z * (L.e (i + 1) * star q)) := by rw [mul_assoc, hep]
        _ = L.tr (star q * (z * L.e (i + 1))) := by rw [← mul_assoc, L.tr_mul_comm]
        _ = L.tr (star q * z * L.e (i + 1)) := by rw [mul_assoc]
    rw [L.tr_mul_e_of_mem' (by omega) le_rfl (mul_mem hz hq),
      L.tr_mul_e_of_mem' (by omega) le_rfl (mul_mem (star_mem hq) hz)] at h1
    rw [← mul_left_cancel₀ L.inv_modulus_sq_ne_zero h1, L.tr_mul_comm]
  exact ⟨q, hq, ⟨hidem, hstar⟩, hqe, htr⟩

/-! ### The trace of a minimal projection of `A i (i + 1)` -/

/-- Below the product of a nonzero projection `p` of `A i (i + 1)` and its conjugate `q` lies the
projection `(tr p)⁻¹ p e (i + 1) p`, of trace `d⁻²`. The difference `g` is a projection of
`A i (i + 2)` below `p` and `q`, of trace `(tr p)² - d⁻²`. -/
theorem exists_isStarProjection_sub_conj (hst : L.IsStandard) (i : ℕ) {p q : 𝔄} {t : ℝ}
    (hp : p ∈ L.alg i (i + 1)) (hpp : IsStarProjection p) (ht : 0 < t) (htr : L.tr p = t)
    (hq : q ∈ L.alg (i + 1) (i + 2)) (hqq : IsStarProjection q)
    (hqe : q * L.e (i + 1) = p * L.e (i + 1)) (hqtr : L.tr q = L.tr p) :
    ∃ g ∈ L.alg i (i + 2), IsStarProjection g ∧ p * g = g ∧ g * p = g ∧ g * q = g ∧
      L.tr g = ((t * t - L.modulus⁻¹ ^ 2 : ℝ) : ℂ) := by
  have hpq : p * q = q * p :=
    hst i (i + 1) (i + 1) (i + 2) le_rfl (by omega) (by omega) p hp q hq
  have he := L.e_isStarProjection (i + 1) (by omega)
  have hpA : p ∈ L.alg i (i + 2) := L.alg_mono i (i + 1) i (i + 2) le_rfl (by omega) hp
  have hqA : q ∈ L.alg i (i + 2) := L.alg_mono (i + 1) (i + 2) i (i + 2) (by omega) le_rfl hq
  have heA : L.e (i + 1) ∈ L.alg i (i + 2) := L.e_mem (i + 1) (by omega)
  have pp : ∀ y, p * (p * y) = p * y := fun y => by rw [← mul_assoc, hpp.isIdempotentElem.eq]
  have qq : ∀ y, q * (q * y) = q * y := fun y => by rw [← mul_assoc, hqq.isIdempotentElem.eq]
  have qp : ∀ y, q * (p * y) = p * (q * y) := fun y => by rw [← mul_assoc, ← hpq, mul_assoc]
  have qe : ∀ y, q * (L.e (i + 1) * y) = p * (L.e (i + 1) * y) := fun y => by
    rw [← mul_assoc, hqe, mul_assoc]
  have epe : ∀ y, L.e (i + 1) * (p * (L.e (i + 1) * y)) = (t : ℂ) • (L.e (i + 1) * y) :=
    fun y => by
      rw [← mul_assoc, ← mul_assoc, L.e_succ_mul_mul_e_succ i hp, htr, smul_mul_assoc]
  have hxs : star (p * L.e (i + 1) * p) = p * L.e (i + 1) * p := by
    rw [star_mul, star_mul, hpp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq, mul_assoc]
  have hxx : p * L.e (i + 1) * p * (p * L.e (i + 1) * p) = (t : ℂ) • (p * L.e (i + 1) * p) := by
    simp only [mul_assoc]
    rw [pp, epe, mul_smul_comm]
  have hf := isStarProjection_inv_smul ht.ne' hxs hxx
  have hpqp : IsStarProjection (p * q) := hpp.mul hqq hpq
  have hpqf : p * q * ((t : ℂ)⁻¹ • (p * L.e (i + 1) * p)) =
      (t : ℂ)⁻¹ • (p * L.e (i + 1) * p) := by
    rw [mul_smul_comm]
    congr 1
    simp only [mul_assoc]
    rw [qp, pp, qe, pp]
  have hfpq : (t : ℂ)⁻¹ • (p * L.e (i + 1) * p) * (p * q) =
      (t : ℂ)⁻¹ • (p * L.e (i + 1) * p) := by
    have := congrArg star hpqf
    rwa [star_mul, hf.isSelfAdjoint.star_eq, hpqp.isSelfAdjoint.star_eq] at this
  have hg := hf.sub_of_mul_eq_right hpqp hpqf
  have hgpq : (p * q - (t : ℂ)⁻¹ • (p * L.e (i + 1) * p)) * (p * q) =
      p * q - (t : ℂ)⁻¹ • (p * L.e (i + 1) * p) := by
    rw [sub_mul, hfpq, hpqp.isIdempotentElem.eq]
  have hpqg : p * q * (p * q - (t : ℂ)⁻¹ • (p * L.e (i + 1) * p)) =
      p * q - (t : ℂ)⁻¹ • (p * L.e (i + 1) * p) := by
    rw [mul_sub, hpqf, hpqp.isIdempotentElem.eq]
  have htrx : L.tr (p * L.e (i + 1) * p) = (L.modulus : ℂ)⁻¹ ^ 2 * t := by
    rw [L.tr_mul_comm, ← mul_assoc, hpp.isIdempotentElem.eq, L.tr_mul_e_of_mem le_rfl hp, htr]
  refine ⟨p * q - (t : ℂ)⁻¹ • (p * L.e (i + 1) * p),
    sub_mem (mul_mem hpA hqA) ((L.alg i (i + 2)).smul_mem (mul_mem (mul_mem hpA heA) hpA) _),
    hg, ?_, ?_, ?_, ?_⟩
  · rw [← hpqg, ← mul_assoc, ← mul_assoc, hpp.isIdempotentElem.eq]
  · have h1 : p * q * p = p * q := by
      rw [mul_assoc, ← hpq, ← mul_assoc, hpp.isIdempotentElem.eq]
    conv_lhs => rw [← hgpq]
    rw [mul_assoc, h1, hgpq]
  · have h2 : p * q * q = p * q := by rw [mul_assoc, hqq.isIdempotentElem.eq]
    conv_lhs => rw [← hgpq]
    rw [mul_assoc, h2, hgpq]
  · rw [map_sub, L.tr_mul_of_mem_of_mem (Nat.le_succ i) (Nat.le_succ (i + 1)) hp hq, hqtr, htr,
      map_smul, smul_eq_mul, htrx, L.inv_modulus_sq_eq_ofReal]
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    push_cast
    field_simp

/-- A nonzero projection `g` of `A i (i + 2)` below a minimal projection `p` of `A i (i + 1)`
and below a projection `q` of `A (i + 1) (i + 2)` with the trace of `p` has trace at least
`d⁻²`. -/
theorem inv_modulus_sq_le_tr_of_mul_conj (hst : L.IsStandard) (i : ℕ) {p q g : 𝔄}
    (hp : IsMinimalProjection (L.alg i (i + 1)) p) (hq : q ∈ L.alg (i + 1) (i + 2))
    (hqq : IsStarProjection q) (hqtr : L.tr q = L.tr p) (hg : g ∈ L.alg i (i + 2))
    (hgg : IsStarProjection g) (hg0 : g ≠ 0) (hpg : p * g = g) (hgp : g * p = g)
    (hgq : g * q = g) : ∃ u : ℝ, L.tr g = u ∧ L.modulus⁻¹ ^ 2 ≤ u := by
  obtain ⟨hpB, hpp, hp0, hpmin⟩ := hp
  obtain ⟨t, ht, htr⟩ := L.exists_tr_eq_pos hpp hp0
  obtain ⟨u, hu, hutr⟩ := L.exists_tr_eq_pos hgg hg0
  obtain ⟨s, hs, hss, hse, hstr⟩ := L.exists_conj_of_isStarProjection hst (i + 1) hq hqq
  have he := L.e_isStarProjection (i + 2) (by omega)
  -- the expectation of `g` in `A i (i + 1)` is a multiple of `p`
  obtain ⟨c, hc⟩ := hpmin (L.cond i (i + 1) g) (L.cond_mem _ _ _)
  have hcond : L.cond i (i + 1) g = c • p := by
    rw [← hc, ← L.cond_mul_of_mem_left hpB, ← L.cond_mul_of_mem_right _ hpB, hpg, hgp]
  have hct : c = ((u / t : ℝ) : ℂ) := by
    have h1 := L.tr_cond i (i + 1) g
    rw [hcond, map_smul, smul_eq_mul, htr, hutr] at h1
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 ht.ne')]
    exact h1
  have hege : L.e (i + 2) * g * L.e (i + 2) = L.cond i (i + 1) g * L.e (i + 2) :=
    L.e_mul_mul_e i (i + 2) (by omega) g hg
  have gg : ∀ y, g * (g * y) = g * y := fun y => by rw [← mul_assoc, hgg.isIdempotentElem.eq]
  have ege : ∀ y, L.e (i + 2) * (g * (L.e (i + 2) * y)) = c • (p * (L.e (i + 2) * y)) :=
    fun y => by
      rw [← mul_assoc, ← mul_assoc, hege, hcond, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  have hys : star (g * L.e (i + 2) * g) = g * L.e (i + 2) * g := by
    rw [star_mul, star_mul, hgg.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq, mul_assoc]
  have hyy : g * L.e (i + 2) * g * (g * L.e (i + 2) * g) =
      ((u / t : ℝ) : ℂ) • (g * L.e (i + 2) * g) := by
    rw [← hct]
    simp only [mul_assoc]
    rw [gg, ege, mul_smul_comm, ← mul_assoc g p, hgp]
  have hf := isStarProjection_inv_smul (div_pos hu ht).ne' hys hyy
  have hgs : g * s = s * g :=
    hst i (i + 2) (i + 2) (i + 3) le_rfl (by omega) (by omega) g hg s hs
  have hgsp : IsStarProjection (g * s) := hgg.mul hss hgs
  have hgsf : g * s * (((u / t : ℝ) : ℂ)⁻¹ • (g * L.e (i + 2) * g)) =
      ((u / t : ℝ) : ℂ)⁻¹ • (g * L.e (i + 2) * g) := by
    rw [mul_smul_comm]
    congr 1
    calc g * s * (g * L.e (i + 2) * g) = g * (s * g) * (L.e (i + 2) * g) := by
          simp only [mul_assoc]
      _ = g * g * (s * L.e (i + 2)) * g := by rw [← hgs]; simp only [mul_assoc]
      _ = g * q * L.e (i + 2) * g := by
          rw [hgg.isIdempotentElem.eq, hse]; simp only [mul_assoc]
      _ = g * L.e (i + 2) * g := by rw [hgq]
  have hw := hf.sub_of_mul_eq_right hgsp hgsf
  obtain ⟨r, hr, hrtr⟩ := L.exists_tr_eq_of_isStarProjection hw
  have htry : L.tr (g * L.e (i + 2) * g) = (L.modulus : ℂ)⁻¹ ^ 2 * u := by
    rw [L.tr_mul_comm, ← mul_assoc, hgg.isIdempotentElem.eq,
      L.tr_mul_e_of_mem (by omega) hg, hutr]
  rw [map_sub, L.tr_mul_of_mem_of_mem (by omega) (by omega) hg hs, hstr, hqtr, htr, hutr,
    map_smul, smul_eq_mul, htry, L.inv_modulus_sq_eq_ofReal] at hrtr
  have hreal : u * t - (u / t)⁻¹ * (L.modulus⁻¹ ^ 2 * u) = r := by
    exact_mod_cast hrtr
  refine ⟨u, hutr, ?_⟩
  have h1 : (u / t)⁻¹ * (L.modulus⁻¹ ^ 2 * u) = L.modulus⁻¹ ^ 2 * t := by
    field_simp
  rw [h1] at hreal
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- In a standard λ-lattice a minimal projection `p` of `A i (i + 1)` has `d * tr p = 1` or
`2 ≤ (d * tr p) ^ 2`. -/
theorem modulus_mul_tr_of_isMinimalProjection (hst : L.IsStandard) (i : ℕ) {p : 𝔄}
    (hp : IsMinimalProjection (L.alg i (i + 1)) p) :
    ∃ t : ℝ, 0 < t ∧ L.tr p = t ∧ (L.modulus * t = 1 ∨ 2 ≤ (L.modulus * t) ^ 2) := by
  obtain ⟨t, ht, htr⟩ := L.exists_tr_eq_pos hp.2.1 hp.2.2.1
  obtain ⟨q, hq, hqq, hqe, hqtr⟩ := L.exists_conj_of_isStarProjection hst i hp.1 hp.2.1
  obtain ⟨g, hg, hgg, hpg, hgp, hgq, hgtr⟩ :=
    L.exists_isStarProjection_sub_conj hst i hp.1 hp.2.1 ht htr hq hqq hqe hqtr
  have hd := L.modulus_pos
  have hdd : L.modulus ^ 2 * L.modulus⁻¹ ^ 2 = 1 := by
    field_simp
  refine ⟨t, ht, htr, ?_⟩
  by_cases hg0 : g = 0
  · left
    rw [hg0, map_zero] at hgtr
    have h0 : t * t - L.modulus⁻¹ ^ 2 = 0 := by exact_mod_cast hgtr.symm
    have h1 : (L.modulus * t) ^ 2 = 1 := by nlinarith
    have h2 : 0 < L.modulus * t := mul_pos hd ht
    nlinarith
  · right
    obtain ⟨u, hu, hule⟩ := L.inv_modulus_sq_le_tr_of_mul_conj hst i hp hq hqq hqtr hg hgg hg0
      hpg hgp hgq
    rw [hu] at hgtr
    have h0 : u = t * t - L.modulus⁻¹ ^ 2 := by exact_mod_cast hgtr
    nlinarith

/-! ### The algebras `A i (i + 1)` -/

/-- A minimal projection of the algebra of scalars is `1`. -/
theorem eq_one_of_isMinimalProjection_bot {B : StarSubalgebra ℂ 𝔄} (hB : B = ⊥) {p : 𝔄}
    (hp : IsMinimalProjection B p) : p = 1 := by
  obtain ⟨hpB, hpp, hp0, -⟩ := hp
  rw [hB, StarSubalgebra.mem_bot] at hpB
  obtain ⟨c, rfl⟩ := hpB
  have h := hpp.isIdempotentElem.eq
  rw [← map_mul] at h
  have h10 : (1 : 𝔄) ≠ 0 := fun h10 =>
    hp0 (by rw [Algebra.algebraMap_eq_smul_one, h10, smul_zero])
  have h1 : (c * c - c) • (1 : 𝔄) = 0 := by
    rw [sub_smul, ← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, h, sub_self]
  have h2 : c * c - c = 0 := (smul_eq_zero.1 h1).resolve_right h10
  have hc0 : c ≠ 0 := fun hc => hp0 (by rw [hc, map_zero])
  have h3 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h2
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hc0), map_one]

/-- A star-subalgebra in which `1` is a minimal projection is the algebra of scalars. -/
theorem eq_bot_of_isMinimalProjection_one {B : StarSubalgebra ℂ 𝔄}
    (h : IsMinimalProjection B (1 : 𝔄)) : B = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨c, hc⟩ := h.2.2.2 x hx
  rw [one_mul, mul_one] at hc
  exact StarSubalgebra.mem_bot.2 ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩

/-- In a standard λ-lattice with `2 < d < 1 + √2` the algebras `A i (i + 1)` are `ℂ`. -/
theorem alg_succ_eq_bot (hst : L.IsStandard) (h2 : 2 < L.modulus) (h3 : L.modulus < 1 + √2)
    (i : ℕ) : L.alg i (i + 1) = ⊥ := by
  have := L.alg_finite i (i + 1)
  have h10 : (1 : 𝔄) ≠ 0 := fun h => by
    have := L.tr_one
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨p₁, hp₁, -⟩ := L.exists_isMinimalProjection_mul_eq (L.alg i (i + 1)) (one_mem _)
    (IsStarProjection.one 𝔄) h10
  by_contra hne
  have hp₁1 : p₁ ≠ 1 := fun h => hne (eq_bot_of_isMinimalProjection_one (h ▸ hp₁))
  obtain ⟨t₁, ht₁, htr₁, hc₁⟩ := L.modulus_mul_tr_of_isMinimalProjection hst i hp₁
  have hq₁ : IsStarProjection (1 - p₁) := hp₁.2.1.one_sub
  obtain ⟨p₂, hp₂, h12⟩ := L.exists_isMinimalProjection_mul_eq (L.alg i (i + 1))
    (sub_mem (one_mem _) hp₁.1) hq₁ (sub_ne_zero.2 (Ne.symm hp₁1))
  obtain ⟨t₂, ht₂, htr₂, hc₂⟩ := L.modulus_mul_tr_of_isMinimalProjection hst i hp₂
  have hq₂ : IsStarProjection (1 - p₁ - p₂) := hp₂.2.1.sub_of_mul_eq_right hq₁ h12
  obtain ⟨r, hr, hrtr⟩ := L.exists_tr_eq_of_isStarProjection hq₂
  have hrtr' := hrtr
  rw [map_sub, map_sub, L.tr_one, htr₁, htr₂] at hrtr'
  have hreal : 1 - t₁ - t₂ = r := by exact_mod_cast hrtr'
  have hd := L.modulus_pos
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : √2 < 2 := by nlinarith
  have ha0 : 0 < L.modulus * t₁ := mul_pos hd ht₁
  have hb0 : 0 < L.modulus * t₂ := mul_pos hd ht₂
  have ha1 : 1 ≤ L.modulus * t₁ := by
    rcases hc₁ with h | h
    · exact h.ge
    · nlinarith
  have hb1 : 1 ≤ L.modulus * t₂ := by
    rcases hc₂ with h | h
    · exact h.ge
    · nlinarith
  have hdr : 0 ≤ L.modulus * r := mul_nonneg hd.le hr
  have hab : L.modulus * t₁ + L.modulus * t₂ + L.modulus * r = L.modulus := by
    rw [← hreal]
    ring
  have ha : L.modulus * t₁ = 1 := by
    rcases hc₁ with h | h
    · exact h
    · have hlt : L.modulus * t₁ < √2 := by linarith
      nlinarith
  have hb : L.modulus * t₂ = 1 := by
    rcases hc₂ with h | h
    · exact h
    · have hlt : L.modulus * t₂ < √2 := by linarith
      nlinarith
  have hr0 : r ≠ 0 := fun h => by
    rw [h, mul_zero] at hab
    linarith
  have hq₂0 : 1 - p₁ - p₂ ≠ 0 := fun h => by
    rw [h, map_zero] at hrtr
    exact hr0 (by exact_mod_cast hrtr.symm)
  obtain ⟨p₃, hp₃, h123⟩ := L.exists_isMinimalProjection_mul_eq (L.alg i (i + 1))
    (sub_mem (sub_mem (one_mem _) hp₁.1) hp₂.1) hq₂ hq₂0
  obtain ⟨t₃, ht₃, htr₃, hc₃⟩ := L.modulus_mul_tr_of_isMinimalProjection hst i hp₃
  have hq₃ : IsStarProjection (1 - p₁ - p₂ - p₃) := hp₃.2.1.sub_of_mul_eq_right hq₂ h123
  obtain ⟨r', hr', hrtr₃⟩ := L.exists_tr_eq_of_isStarProjection hq₃
  rw [map_sub, map_sub, map_sub, L.tr_one, htr₁, htr₂, htr₃] at hrtr₃
  have hreal' : 1 - t₁ - t₂ - t₃ = r' := by exact_mod_cast hrtr₃
  have hc0 : 0 < L.modulus * t₃ := mul_pos hd ht₃
  have hc1 : 1 ≤ L.modulus * t₃ := by
    rcases hc₃ with h | h
    · exact h.ge
    · nlinarith
  have hdr' : 0 ≤ L.modulus * r' := mul_nonneg hd.le hr'
  have habc : L.modulus * t₁ + L.modulus * t₂ + L.modulus * t₃ + L.modulus * r' = L.modulus := by
    rw [← hreal']
    ring
  linarith

/-! ### The chain up to depth `2` -/

/-- A standard λ-lattice with `4 < d² < (5 + √13) / 2` has `A 0 1 = ℂ`, and its
principal graph is a chain up to depth `2`. -/
theorem isChain_two_wgraph (hst : L.IsStandard) (hd : 4 < L.modulus ^ 2)
    (hd' : L.modulus ^ 2 < (5 + √13) / 2) : L.wgraph.IsChain 2 := by
  have hpos := L.modulus_pos
  have h2 : 2 < L.modulus := by nlinarith
  have h3 : L.modulus < 1 + √2 := by
    have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    have hs1 : 1 < √2 := by nlinarith
    have h13 : (√13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have h130 : 0 < √13 := Real.sqrt_pos.2 (by norm_num)
    have h134 : √13 < 4 := by nlinarith
    by_contra hge
    rw [not_lt] at hge
    nlinarith
  have h01 : L.alg 0 1 = ⊥ := L.alg_succ_eq_bot hst h2 h3 0
  have h00 : L.alg 0 0 = ⊥ := L.alg_eq_bot 0 0 le_rfl
  have h10 : (1 : 𝔄) ≠ 0 := fun h => by
    have := L.tr_one
    rw [h, map_zero] at this
    exact zero_ne_one this
  have huniq : ∀ k, L.alg 0 k = ⊥ → ∀ v w : L.PrincipalVertex, v.1 = k → w.1 = k → v = w := by
    intro k hk v w hv hw
    have h1 := eq_one_of_isMinimalProjection_bot hk (L.isMinimalProjection_out v hv).1
    have h2 := eq_one_of_isMinimalProjection_bot hk (L.isMinimalProjection_out w hw).1
    refine L.eq_of_projectionEquiv_out hv hw ?_
    rw [h1, h2]
    exact ProjectionEquiv.refl _ (one_mem _) (IsStarProjection.one 𝔄)
  have hmin1 : IsMinimalProjection (L.alg 0 1) (1 : 𝔄) ∧ (1 : 𝔄) ∉ L.basicIdeal 1 := by
    refine ⟨⟨one_mem _, IsStarProjection.one 𝔄, h10, fun x hx => ?_⟩, ?_⟩
    · rw [h01, StarSubalgebra.mem_bot] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a, by rw [one_mul, mul_one, Algebra.algebraMap_eq_smul_one]⟩
    · have hb : L.basicIdeal 1 = ⊥ := L.basicIdeal_zero_add_one
      rw [hb, Submodule.mem_bot]
      exact h10
  have hcorner : L.corner (0 + 1) (1 : 𝔄) 1 = Submodule.span ℂ {(1 : 𝔄)} := by
    ext y
    rw [L.mem_corner, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show L.alg 0 (0 + 1) = ⊥ from h01, StarSubalgebra.mem_bot] at hx
      obtain ⟨a, rfl⟩ := hx
      exact ⟨a, by rw [one_mul, mul_one, Algebra.algebraMap_eq_smul_one]⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a • 1, (L.alg 0 (0 + 1)).smul_mem (one_mem _) a, by rw [one_mul, mul_one]⟩
  have hadj : ∀ v w : L.PrincipalVertex, v.1 = 0 → w.1 = 1 → L.principalGraph.adj v w = 1 := by
    rintro ⟨kv, cv⟩ ⟨kw, cw⟩ hv hw
    have hv' : kv = 0 := hv
    have hw' : kw = kv + 1 := by
      have : kw = 1 := hw
      omega
    subst hw'
    have h1 : L.principalGraph.adj ⟨kv, cv⟩ ⟨kv + 1, cw⟩ =
        finrank ℂ (L.corner (kv + 1) cv.out.1 cw.out.1) := if_pos rfl
    subst hv'
    rw [h1, eq_one_of_isMinimalProjection_bot h00 cv.out.2.1,
      eq_one_of_isMinimalProjection_bot h01 cw.out.2.1, hcorner, finrank_span_singleton h10]
  refine ⟨fun k => Nat.casesOn k L.principalGraph.base fun _ => ⟨1, Quot.mk _ ⟨1, hmin1⟩⟩,
    fun k hk => ?_, fun k hk => ?_⟩
  · interval_cases k
    · exact ⟨rfl, fun v hv => huniq 0 h00 v _ hv rfl⟩
    · exact ⟨rfl, fun v hv => huniq 1 h01 v _ hv rfl⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    exact hadj L.principalGraph.base ⟨1, Quot.mk _ ⟨1, hmin1⟩⟩ rfl rfl

end LambdaLattice
