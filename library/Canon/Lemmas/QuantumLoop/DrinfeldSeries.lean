/-
The power series whose q-shifts give the eigenvalues of ψ⁺ on a highest ℓ-weight vector.
-/
import Canon.Lemmas.QuantumLoop.Relations
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The Drinfeld polynomial on the positive side

Let `v` be killed by the raising operator `e` and be an eigenvector with eigenvalues `Ψ s` of the
operators `ψ s`, with `Ψ 0 = q^N`.  There is exactly one series `P` with constant term `1` and
`Ψ(u) P(u) = q^N P(q⁻² u)`, and its coefficient `P r` is, up to a nonzero scalar, what
`e^r (f 1)^r` does to `v`.  So when `(f 1)^r v = 0` for `r > N` it is a polynomial of degree at
most `N`.

This is proved through the identity, modulo operators killing `v`, of series in `u`:
`(q - q⁻¹) e X^(m+1) P = q^N ([m+1]_{q²} X'^m P' - [m+1]_{q⁻²} X^m P)`, with `X = ∑ f l u^l` and
`S'(u) = S(q⁻² u)`.

## Main statement

* `QuantumLoop.exists_drinfeld_polynomial`.
-/

namespace QuantumLoop

open PowerSeries Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two series of operators agree on `v` coefficient by coefficient. -/
def AgreeAt (v : V) (S T : (Module.End K V)⟦X⟧) : Prop :=
  ∀ n, coeff n S v = coeff n T v

/-- Agreement on a vector is kept by multiplication on the left. -/
theorem AgreeAt.mul_left {v : V} {S T : (Module.End K V)⟦X⟧} (h : AgreeAt v S T)
    (Z : (Module.End K V)⟦X⟧) : AgreeAt v (Z * S) (Z * T) := fun n => by
  simp only [coeff_mul, LinearMap.sum_apply, Module.End.mul_apply, h _]

/-- The coefficients of the series `P` with constant term `1` and `Ψ(u) P(u) = ν P(b u)`, where
`ν = Ψ 0`. -/
def drinfeldCoeff (b ν : K) (Ψ : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => (ν * (b ^ (n + 1) - 1))⁻¹ *
      ∑ j : Fin (n + 1), Ψ (n + 1 - j) * drinfeldCoeff b ν Ψ j

/-- The series of `drinfeldCoeff` satisfies its equation. -/
theorem mk_mul_drinfeldCoeff {b ν : K} {Ψ : ℕ → K} (h0 : Ψ 0 = ν) (hν : ν ≠ 0)
    (hb : ∀ n : ℕ, n ≠ 0 → b ^ n ≠ 1) :
    PowerSeries.mk Ψ * PowerSeries.mk (drinfeldCoeff b ν Ψ) =
      C ν * rescale b (PowerSeries.mk (drinfeldCoeff b ν Ψ)) := by
  ext n
  rw [coeff_C_mul, coeff_rescale, coeff_mk, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, Nat.sub_self, h0]
  rcases n with _ | n
  · simp [drinfeldCoeff]
  rw [← Fin.sum_univ_eq_sum_range (fun j => Ψ (n + 1 - j) * drinfeldCoeff b ν Ψ j)]
  have hne : ν * (b ^ (n + 1) - 1) ≠ 0 :=
    mul_ne_zero hν (sub_ne_zero.2 (hb _ n.succ_ne_zero))
  have hrec : ∑ j : Fin (n + 1), Ψ (n + 1 - j) * drinfeldCoeff b ν Ψ j =
      ν * (b ^ (n + 1) - 1) * drinfeldCoeff b ν Ψ (n + 1) := by
    conv_rhs => rw [drinfeldCoeff]
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hrec]
  ring

/-- Constant series: a scalar series times an operator series, evaluated at `v`. -/
theorem coeff_map_apply (P : K⟦X⟧) (v : V) (n : ℕ) :
    coeff n (PowerSeries.map (algebraMap K (Module.End K V)) P) v = coeff n P • v := by
  rw [coeff_map, Module.algebraMap_end_apply]

section Identity

variable {p b ν c : K} (e : Module.End K V) (f ψ : ℕ → Module.End K V) (v : V) (P : K⟦X⟧)

/-- The key identity for `e` applied to the powers of the lowering series. -/
theorem agreeAt_comm_pow
    (hquad : posSeries f * posSeries f + p • (scale b (posSeries f) * scale b (posSeries f)) =
      (1 + p) • (scale b (posSeries f) * posSeries f))
    (hψX : PowerSeries.mk ψ * posSeries f =
      ((1 + p) • scale b (posSeries f) - posSeries f) * PowerSeries.mk ψ)
    (hKX : C (ψ 0) * posSeries f = b • (posSeries f * C (ψ 0)))
    (heX : C e * posSeries f =
      posSeries f * C e + c • (PowerSeries.mk ψ - C (ψ 0)))
    (heP : AgreeAt v (C e * PowerSeries.map (algebraMap K (Module.End K V)) P) 0)
    (hψP : AgreeAt v (PowerSeries.mk ψ * PowerSeries.map (algebraMap K (Module.End K V)) P)
      (ν • scale b (PowerSeries.map (algebraMap K (Module.End K V)) P)))
    (hKP : AgreeAt v (C (ψ 0) * PowerSeries.map (algebraMap K (Module.End K V)) P)
      (ν • PowerSeries.map (algebraMap K (Module.End K V)) P))
    (m : ℕ) :
    AgreeAt v (C e * (posSeries f ^ (m + 1) * PowerSeries.map (algebraMap K (Module.End K V)) P))
      ((c * ν) • (geom p (m + 1) •
        scale b (posSeries f ^ m * PowerSeries.map (algebraMap K (Module.End K V)) P) -
        geom b (m + 1) •
          (posSeries f ^ m * PowerSeries.map (algebraMap K (Module.End K V)) P))) := by
  set Xs := posSeries f
  set Ps := PowerSeries.map (algebraMap K (Module.End K V)) P
  have hψpow : ∀ k, PowerSeries.mk ψ * Xs ^ k =
      ((1 + p) • scale b Xs - Xs) ^ k * PowerSeries.mk ψ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hψX, ← mul_assoc, ← pow_succ]
  have hKpow : ∀ k, C (ψ 0) * Xs ^ k = b ^ k • (Xs ^ k * C (ψ 0)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, hKX, mul_smul_comm, smul_smul,
        ← mul_assoc, ← pow_succ, ← pow_succ]
  induction m with
  | zero =>
    intro n
    rw [pow_one, ← mul_assoc, heX, add_mul, smul_mul_assoc, sub_mul, mul_assoc]
    simp only [map_add, map_sub, coeff_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, heP.mul_left Xs n, hψP n, hKP n]
    simp [geom, smul_sub, smul_smul, mul_assoc]
  | succ m ih =>
    intro n
    rw [pow_succ', mul_assoc, ← mul_assoc (C e), heX, add_mul, smul_mul_assoc, sub_mul,
      mul_assoc Xs, ← mul_assoc (PowerSeries.mk ψ), hψpow, mul_assoc _ (PowerSeries.mk ψ),
      ← mul_assoc (C (ψ 0)), hKpow, smul_mul_assoc, mul_assoc _ (C (ψ 0))]
    simp only [map_add, map_sub, coeff_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, ih.mul_left Xs n, hKP.mul_left (Xs ^ (m + 1)) n,
      hψP.mul_left (((1 + p) • scale b Xs - Xs) ^ (m + 1)) n]
    rw [pow_succ_eq_of_quadratic p hquad m]
    simp only [mul_smul_comm, mul_sub, sub_mul, smul_mul_assoc, mul_assoc, map_sub, map_mul,
      map_pow, coeff_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul]
    rw [geom_succ b (m + 1), pow_succ' Xs m]
    simp only [mul_assoc]
    module

end Identity

/-- The coefficient of `u^m` in the `m`-th power of the lowering series is `(f 1)^m`. -/
theorem coeff_pow_posSeries_mul (f : ℕ → Module.End K V) (P : K⟦X⟧) (v : V) (m : ℕ) :
    coeff m (posSeries f ^ m * PowerSeries.map (algebraMap K (Module.End K V)) P) v =
      coeff 0 P • (f 1 ^ m) v := by
  have hfac : posSeries f = PowerSeries.mk (fun n => f (n + 1)) * PowerSeries.X := by
    ext n
    rcases n with _ | n <;> simp [posSeries]
  rw [hfac, ((commute_X (PowerSeries.mk fun n => f (n + 1)))).mul_pow, (commute_X_pow (PowerSeries.mk (fun n => f (n + 1)) ^ m) m).eq,
    mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_mul]
  simp [coeff_map, constantCoeff_mk]

/-- **The Drinfeld polynomial on the positive side.**  With `e` the raising operator `x⁺₀`, `f l`
the lowering operators `x⁻ₗ` and `ψ` the operators `ψ⁺ₛ` of a representation of the quantum loop
algebra of `sl(2)`, a vector killed by `e` and by `(f 1)^r` for `r > N`, whose eigenvalues are
`Ψ s` with `Ψ 0 = q^N`, has a polynomial `P` of degree at most `N` with constant term `1` such
that `Ψ(u) P(u) = q^N P(q⁻² u)`. -/
theorem exists_drinfeld_polynomial [CharZero K] {q : K} (hq0 : q ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {e : Module.End K V} {f ψ : ℕ → Module.End K V}
    (hff : ∀ k l, f (k + 1) * f l + f (l + 1) * f k =
      (q ^ 2)⁻¹ • (f l * f (k + 1) + f k * f (l + 1)))
    (hψf : ∀ s l, ψ s * f l =
      ∑ i ∈ range (s + 1), shiftCoeff (q ^ 2)⁻¹ i • (f (l + i) * ψ (s - i)))
    (hef : ∀ l, e * f (l + 1) - f (l + 1) * e = (q - q⁻¹)⁻¹ • ψ (l + 1))
    {v : V} (hv : v ≠ 0) {Ψ : ℕ → K} {N : ℕ} (hev : e v = 0) (hψv : ∀ s, ψ s v = Ψ s • v)
    (hΨ0 : Ψ 0 = q ^ N) (hnil : ∀ r, N < r → (f 1 ^ r) v = 0) :
    ∃ P : Polynomial K, P.natDegree ≤ N ∧ P.coeff 0 = 1 ∧
      PowerSeries.mk Ψ * (P : K⟦X⟧) =
        C (q ^ N) * rescale (q ^ 2)⁻¹ (P : K⟦X⟧) := by
  set b := (q ^ 2)⁻¹ with hbdef
  set ν := q ^ N
  have hpb : q ^ 2 * b = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hq0)
  have hbpow : ∀ n : ℕ, n ≠ 0 → b ^ n ≠ 1 := fun n hn h => hq (2 * n) (by omega) <| by
    rwa [hbdef, inv_pow, inv_eq_one, ← pow_mul] at h
  have hν : ν ≠ 0 := pow_ne_zero _ hq0
  have hc : (q - q⁻¹)⁻¹ ≠ 0 := inv_ne_zero fun h => hq 2 (by omega) <| by
    rw [sub_eq_zero] at h
    nth_rewrite 1 [sq, h]
    exact inv_mul_cancel₀ hq0
  set Pc := drinfeldCoeff b ν Ψ with hPc
  have heq : PowerSeries.mk Ψ * PowerSeries.mk Pc = C ν * rescale b (PowerSeries.mk Pc) :=
    mk_mul_drinfeldCoeff hΨ0 hν hbpow
  have key := agreeAt_comm_pow (c := (q - q⁻¹)⁻¹) (ν := ν) e f ψ v (PowerSeries.mk Pc)
    (posSeries_quadratic hpb (fun h => hbpow 1 one_ne_zero (by rwa [pow_one])) f hff)
    (mk_mul_posSeries hpb ψ f hψf)
    (by
      ext1 n
      rcases n with _ | n
      · rw [coeff_C_mul, coeff_smul, coeff_mul_C]
        simp
      · rw [coeff_C_mul, coeff_smul, coeff_mul_C, coeff_posSeries_succ, hψf 0 (n + 1)]
        simp [shiftCoeff])
    (by
      ext1 n
      rcases n with _ | n
      · rw [map_add, coeff_C_mul, coeff_smul, coeff_mul_C]
        simp
      · rw [map_add, coeff_C_mul, coeff_smul, map_sub, coeff_mul_C, coeff_posSeries_succ, coeff_mk,
          coeff_C, if_neg n.succ_ne_zero, sub_zero, ← hef n, add_sub_cancel])
    (fun n => by
      rw [coeff_C_mul, Module.End.mul_apply, coeff_map_apply, map_smul, hev, smul_zero, map_zero,
        LinearMap.zero_apply])
    (fun n => by
      rw [coeff_mul, LinearMap.sum_apply, coeff_smul, coeff_scale, LinearMap.smul_apply,
        LinearMap.smul_apply, coeff_map_apply, smul_smul, smul_smul]
      simp only [Module.End.mul_apply, coeff_map_apply, map_smul, coeff_mk, hψv, smul_smul,
        ← sum_smul]
      congr 1
      have h := congrArg (coeff n) heq
      rw [coeff_C_mul, coeff_rescale, coeff_mul] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h)
    (fun n => by
      rw [coeff_C_mul, coeff_smul, LinearMap.smul_apply, Module.End.mul_apply, coeff_map_apply,
        map_smul, hψv, hΨ0, smul_comm])
  -- lowering the power by one multiplies by a nonzero scalar
  have hstep : ∀ r m : ℕ, m < r → ∃ κ : K, κ ≠ 0 ∧
      e (coeff r (posSeries f ^ (m + 1) * PowerSeries.map (algebraMap K (Module.End K V)) (PowerSeries.mk Pc)) v) =
        κ • coeff r (posSeries f ^ m * PowerSeries.map (algebraMap K (Module.End K V)) (PowerSeries.mk Pc)) v := by
    intro r m hm
    refine ⟨(q - q⁻¹)⁻¹ * ν * ((q ^ 2) ^ m * b ^ r - 1) * geom b (m + 1),
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc hν) ?_) ?_, ?_⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hm
      rw [add_assoc, pow_add b, ← mul_assoc, ← mul_pow, hpb, one_pow, one_mul]
      exact sub_ne_zero.2 (hbpow _ (by omega))
    · intro h
      apply hbpow (m + 1) m.succ_ne_zero
      rw [← sub_eq_zero, ← geom_sum_mul]
      rw [geom] at h
      rw [h, zero_mul]
    · have hk := key m r
      rw [coeff_C_mul, Module.End.mul_apply] at hk
      rw [hk, geom_eq_pow_mul hpb]
      simp only [coeff_smul, map_sub, LinearMap.smul_apply, coeff_scale,
        smul_smul, ← sub_smul]
      congr 1
      ring
  have hiter : ∀ s m r : ℕ, s + m = r → ∃ κ : K, κ ≠ 0 ∧ (e ^ s) ((f 1 ^ r) v) =
      κ • coeff r (posSeries f ^ m *
        PowerSeries.map (algebraMap K (Module.End K V)) (PowerSeries.mk Pc)) v := by
    intro s
    induction s with
    | zero =>
      intro m r h
      obtain rfl : m = r := by omega
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul, coeff_pow_posSeries_mul, coeff_mk]
      simp [hPc, drinfeldCoeff]
    | succ s ih =>
      intro m r h
      obtain ⟨κ, hκ, h1⟩ := ih (m + 1) r (by omega)
      obtain ⟨κ', hκ', h2⟩ := hstep r m (by omega)
      exact ⟨κ * κ', mul_ne_zero hκ hκ', by
        rw [pow_succ', Module.End.mul_apply, h1, map_smul, h2, smul_smul]⟩
  have hvan : ∀ r, N < r → Pc r = 0 := fun r hr => by
    obtain ⟨κ, hκ, h⟩ := hiter r 0 r (by omega)
    rw [hnil r hr, map_zero, pow_zero, one_mul, coeff_map_apply, coeff_mk, smul_smul] at h
    exact (mul_eq_zero.1 ((smul_eq_zero.1 h.symm).resolve_right hv)).resolve_left hκ
  refine ⟨trunc (N + 1) (PowerSeries.mk Pc), ?_, ?_, ?_⟩
  · exact Nat.lt_succ_iff.1 (natDegree_trunc_lt _ _)
  · simp [coeff_trunc, hPc, drinfeldCoeff]
  · have : ((trunc (N + 1) (PowerSeries.mk Pc) : Polynomial K) : K⟦X⟧) = PowerSeries.mk Pc := by
      ext n
      rw [Polynomial.coeff_coe, coeff_trunc, coeff_mk]
      split_ifs with h
      · rfl
      · exact (hvan n (by omega)).symm
    rw [this, heq]

end QuantumLoop
