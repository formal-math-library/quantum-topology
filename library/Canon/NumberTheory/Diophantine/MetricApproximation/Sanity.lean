import Canon.NumberTheory.Diophantine.MetricApproximation
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.WellApproximable

open scoped NNReal

namespace MetricApproximationSanity

open Real

/-- `(b + q k) / q = b / q + k` for `q ≠ 0`. -/
theorem add_mul_div_eq (q b k : ℝ) (hq : q ≠ 0) : (b + q * k) / q = b / q + k := by
  rw [add_div, mul_div_cancel_left₀ k hq]

/-- A set of pairs `(a, q)` solving `|x - a/q| < c(q)/q` with `q ≥ 1` is infinite iff infinitely
many denominators occur: each `q` admits only finitely many `a`. -/
theorem infinite_iff_infinite_snd_image {x : ℝ} {c : ℕ → ℝ} {S : Set (ℤ × ℕ)}
    (hS : ∀ aq ∈ S, 0 < aq.2 ∧ |x - aq.1 / aq.2| < c aq.2 / aq.2) :
    S.Infinite ↔ (Prod.snd '' S).Infinite := by
  refine ⟨fun h hfin => h ?_, fun h => h.of_image _⟩
  refine (hfin.biUnion fun q _ =>
    (Set.finite_Icc ⌊(q : ℝ) * x - c q⌋ ⌈(q : ℝ) * x + c q⌉).prod
      (Set.finite_singleton q)).subset ?_
  rintro ⟨a, q⟩ haq
  obtain ⟨hq, h⟩ := hS _ haq
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : |(q : ℝ) * x - a| < c q := by
    have e : (q : ℝ) * x - a = q * (x - a / q) := by
      rw [mul_sub, mul_div_cancel₀ (a : ℝ) hq'.ne']
    rw [e, abs_mul, abs_of_pos hq']
    calc (q : ℝ) * |x - a / q| < q * (c q / q) := mul_lt_mul_of_pos_left h hq'
      _ = c q := mul_div_cancel₀ (c q) hq'.ne'
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  refine Set.mem_biUnion ⟨(a, q), haq, rfl⟩ (Set.mk_mem_prod ⟨?_, ?_⟩ (Set.mem_singleton q))
  · rw [Int.floor_le_iff]; linarith
  · rw [Int.le_ceil_iff]; linarith

/-- For a denominator `q`, a reduced fraction `a/q` with `|x - a/q| < δ` exists iff, on the
circle `ℝ/ℤ`, `x` lies within `δ` of some `m/q` with `0 ≤ m < q` and `gcd(m, q) = 1`. -/
theorem exists_coprime_abs_lt_iff (x : ℝ) (q : ℕ) (δ : ℝ) :
    (∃ a : ℤ, 0 < q ∧ Int.gcd a q = 1 ∧ |x - a / q| < δ) ↔
      ∃ m < q, Nat.gcd m q = 1 ∧ ‖(x : UnitAddCircle) - ↑((m : ℝ) / q)‖ < δ := by
  constructor
  · rintro ⟨a, hq, hg, h⟩
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
    have hmod : 0 ≤ a % q := Int.emod_nonneg a hqZ.ne'
    have hlt : a % q < q := Int.emod_lt_of_pos a hqZ
    have hmZ : (((a % q).toNat : ℕ) : ℤ) = a - q * (a / q) := by
      rw [Int.toNat_of_nonneg hmod]; linarith [Int.emod_add_mul_ediv a q]
    have hmR : (((a % q).toNat : ℕ) : ℝ) = a - q * ((a / q : ℤ) : ℝ) := by exact_mod_cast hmZ
    refine ⟨(a % q).toNat, by omega, ?_, ?_⟩
    · rw [← Int.gcd_natCast_natCast, Int.toNat_of_nonneg hmod, Int.gcd_emod]; exact hg
    · rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      have ht : x - (((a % q).toNat : ℕ) : ℝ) / q - ((a / q : ℤ) : ℝ) = x - a / q := by
        rw [hmR, sub_eq_add_neg (a : ℝ), ← mul_neg, add_mul_div_eq _ _ _ hq0]; ring
      calc _ ≤ |x - (((a % q).toNat : ℕ) : ℝ) / q - ((a / q : ℤ) : ℝ)| := round_le _ _
        _ = |x - a / q| := by rw [ht]
        _ < δ := h
  · rintro ⟨m, hm, hg, h⟩
    have hq : 0 < q := by omega
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [← AddCircle.coe_sub, UnitAddCircle.norm_eq] at h
    refine ⟨m + q * round (x - (m : ℝ) / q), hq, ?_, ?_⟩
    · rw [Int.gcd_add_mul_left_left, Int.gcd_natCast_natCast]; exact hg
    · have e : x - (((m + q * round (x - (m : ℝ) / q) : ℤ) : ℝ)) / q =
          x - (m : ℝ) / q - round (x - (m : ℝ) / q) := by
        push_cast; rw [add_mul_div_eq _ _ _ hq0]; ring
      rw [e]; exact h

/-- `0` is ψ-approximable for the constant function `ψ ≡ 1/2`: every `(0, q)`, `q ≥ 1`, is a
solution. -/
theorem isPsiApproximable_zero_const_half : IsPsiApproximable (fun _ => 1 / 2) 0 := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((0 : ℤ), n + 1))
    (fun n n' h => by simpa using h) fun n => ?_
  refine ⟨Nat.succ_pos n, ?_⟩
  simp only [Int.cast_zero, zero_div, sub_zero, abs_zero]
  positivity

/-- The zero approximation function approximates nothing: `0` is not `0`-approximable. -/
theorem not_isPsiApproximable_zero_zero : ¬ IsPsiApproximable 0 0 := by
  refine fun h => h (Set.finite_empty.subset ?_)
  rintro ⟨a, q⟩ ⟨-, h⟩
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_div] at h
  exact absurd h (not_lt.mpr (abs_nonneg _))

/-- The approximation function that is `1/2` on odd and `0` on even denominators. -/
noncomputable def oddHalf (q : ℕ) : ℝ≥0 := if Odd q then 1 / 2 else 0

/-- `1/2` is not ψ-approximable for `ψ = oddHalf`: at odd `q` the inequality
`|1/2 - a/q| < 1/(2q)` says `|q - 2a| < 1`, impossible, and at even `q` it is `|…| < 0`. -/
theorem not_isPsiApproximable_half_oddHalf : ¬ IsPsiApproximable oddHalf (1 / 2) := by
  refine fun h => h (Set.finite_empty.subset ?_)
  rintro ⟨a, q⟩ ⟨hq, h⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hodd : Odd q
  · have hψ : ((oddHalf q : ℝ≥0) : ℝ) = 1 / 2 := by simp [oddHalf, hodd]
    rw [hψ] at h
    have h1 : |(q : ℝ) - 2 * a| < 1 := by
      have e : (q : ℝ) - 2 * a = 2 * q * (1 / 2 - (a : ℝ) / q) := by field_simp
      rw [e, abs_mul, abs_of_pos (by positivity)]
      calc 2 * (q : ℝ) * |1 / 2 - (a : ℝ) / q| < 2 * q * (1 / 2 / q) :=
            mul_lt_mul_of_pos_left h (by positivity)
        _ = 1 := by field_simp
    have h2 : |(q : ℤ) - 2 * a| < 1 := by exact_mod_cast h1
    obtain ⟨k, hk⟩ := hodd
    have := abs_lt.mp h2
    omega
  · have hψ : ((oddHalf q : ℝ≥0) : ℝ) = 0 := by simp [oddHalf, hodd]
    rw [hψ, zero_div] at h
    exact absurd h (not_lt.mpr (abs_nonneg _))

/-- `0` is not coprime-ψ-approximable for `ψ ≡ 1/2`: a reduced `a/q` with `|a/q| < 1/(2q)` has
`a = 0`, hence `q = gcd(0, q) = 1`; there is one solution, not infinitely many. -/
theorem not_isCoprimePsiApproximable_zero_const_half :
    ¬ IsCoprimePsiApproximable (fun _ => 1 / 2) 0 := by
  refine fun h => h ((Set.finite_singleton ((0 : ℤ), 1)).subset ?_)
  rintro ⟨a, q⟩ ⟨hq, hg, h⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : |(a : ℝ)| < 1 / 2 := by
    have e : (a : ℝ) = -(q * (0 - (a : ℝ) / q)) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hq']
    calc (q : ℝ) * |0 - (a : ℝ) / q| < q * (((1 / 2 : ℝ≥0) : ℝ) / q) :=
          mul_lt_mul_of_pos_left h hq'
      _ = 1 / 2 := by push_cast; field_simp
  obtain ⟨h2, h3⟩ := abs_lt.mp h1
  have ha1 : a < 1 := by exact_mod_cast (show (a : ℝ) < 1 by linarith)
  have ha2 : -1 < a := by exact_mod_cast (show (-1 : ℝ) < a by linarith)
  have ha : a = 0 := by omega
  subst ha
  rw [Int.gcd_zero_left, Int.natAbs_natCast] at hg
  exact Prod.ext rfl hg

/-- **Dirichlet's theorem**: every irrational `x` is coprime-ψ-approximable for `ψ(q) = 1/q`,
i.e. `|x - a/q| < 1/q²` has infinitely many reduced solutions. -/
theorem isCoprimePsiApproximable_of_irrational {x : ℝ} (hx : Irrational x) :
    IsCoprimePsiApproximable (fun q => (q : ℝ≥0)⁻¹) x := by
  refine ((infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx).image
    (f := fun r : ℚ => (r.num, r.den)) fun r _ r' _ h => ?_).mono ?_
  · simp only [Prod.mk.injEq] at h
    exact Rat.ext h.1 h.2
  · rintro _ ⟨r, hr, rfl⟩
    refine ⟨r.pos, r.reduced, ?_⟩
    have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
    have e : (((r.den : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) / r.den = 1 / (r.den : ℝ) ^ 2 := by
      push_cast; field_simp
    simp only [e, ← Rat.cast_def]
    exact hr

/-- `√2` is coprime-ψ-approximable for `ψ(q) = 1/q`. -/
theorem isCoprimePsiApproximable_sqrt_two :
    IsCoprimePsiApproximable (fun q => (q : ℝ≥0)⁻¹) (√2) :=
  isCoprimePsiApproximable_of_irrational irrational_sqrt_two

/-- Agreement with Mathlib: `x` is coprime-ψ-approximable iff its image on the circle `ℝ/ℤ` lies
in Mathlib's Duffin–Schaeffer set `addWellApproximable UnitAddCircle (fun q => ψ q / q)`. -/
theorem isCoprimePsiApproximable_iff_mem_addWellApproximable (ψ : ℕ → ℝ≥0) (x : ℝ) :
    IsCoprimePsiApproximable ψ x ↔
      (x : UnitAddCircle) ∈ addWellApproximable UnitAddCircle (fun q => (ψ q : ℝ) / q) := by
  rw [UnitAddCircle.mem_addWellApproximable_iff, IsCoprimePsiApproximable,
    infinite_iff_infinite_snd_image (c := fun q => (ψ q : ℝ)) fun aq h => ⟨h.1, h.2.2⟩]
  refine iff_of_eq (congr_arg Set.Infinite (Set.ext fun q => ⟨?_, fun hq => ?_⟩))
  · rintro ⟨⟨a, q'⟩, ⟨hq, hg, h⟩, rfl⟩
    exact (exists_coprime_abs_lt_iff x q' _).1 ⟨a, hq, hg, h⟩
  · obtain ⟨a, hq, hg, h⟩ := (exists_coprime_abs_lt_iff x q _).2 hq
    exact ⟨(a, q), ⟨hq, hg, h⟩, rfl⟩

end MetricApproximationSanity
