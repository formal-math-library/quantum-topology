import Canon.RingTheory.Perfectoid.Field
import Mathlib.NumberTheory.Padics.Complex

open Filter Topology

noncomputable section

namespace NT.Witnesses.RingTheory.Perfectoid.Field

variable (p : ℕ) [hp : Fact p.Prime]

/-- The `p`-adic absolute value `|·| = ‖·‖` on `ℂ_p`. -/
def padicComplexAbs : AbsoluteValue ℂ_[p] ℝ := NormedField.toAbsoluteValue ℂ_[p]

theorem padicComplexAbs_apply (x : ℂ_[p]) : padicComplexAbs p x = ‖x‖ := rfl

/-- `|p| < 1` in `ℂ_p`. -/
theorem padicComplexAbs_natCast_lt_one : padicComplexAbs p (p : ℂ_[p]) < 1 := by
  rw [padicComplexAbs_apply, show (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) by simp,
    PadicComplex.norm_extends', Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- `ℂ_p` with `|·|` is a (complete, nontrivially valued) nonarchimedean field. -/
theorem padicComplexAbs_definesNonarchimedeanField :
    (padicComplexAbs p).DefinesNonarchimedeanField where
  isNonarchimedean := PadicComplex.isNonarchimedean p
  isNontrivial := by
    refine ⟨p, Nat.cast_ne_zero.2 hp.out.ne_zero, (padicComplexAbs_natCast_lt_one p).ne⟩
  hasBasis_nhds x := by
    refine (Metric.nhds_basis_ball (x := x)).congr (fun _ => Iff.rfl) fun ε _ => ?_
    ext y
    simp [Metric.mem_ball, dist_eq_norm, padicComplexAbs_apply]
  exists_tendsto u hu := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => by simpa [dist_eq_norm, padicComplexAbs_apply] using hN m hm n hn⟩

/-- `ℂ_p` is a perfectoid field of residue characteristic `p`, via its `p`-adic norm. -/
theorem padicComplexAbs_definesPerfectoidField :
    (padicComplexAbs p).DefinesPerfectoidField p where
  definesNonarchimedeanField := padicComplexAbs_definesNonarchimedeanField p
  lt_one := padicComplexAbs_natCast_lt_one p
  exists_between_one ε hε := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) hε
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      linarith
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p])⁻¹) (Nat.pos_of_ne_zero hn0)
    have hxn : padicComplexAbs p x ^ n = p := by
      rw [← map_pow, hx, map_inv₀, padicComplexAbs_apply,
        show (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) by simp, PadicComplex.norm_extends',
        Padic.norm_p, inv_inv]
    have h0 := (padicComplexAbs p).nonneg x
    refine ⟨x, ?_, ?_⟩
    · by_contra h
      have := pow_le_one₀ h0 (not_lt.1 h) (n := n)
      linarith
    · by_contra h
      have := pow_le_pow_left₀ (zero_le_one.trans hε.le) (not_lt.1 h) n
      linarith
  exists_pow_add_mul x hx := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
    refine ⟨y, 0, ?_, by simp, by rw [hy, mul_zero, add_zero]⟩
    have h : padicComplexAbs p y ^ p ≤ 1 := by rwa [← map_pow, hy]
    exact (pow_le_one_iff_of_nonneg ((padicComplexAbs p).nonneg y) hp.out.ne_zero).1 h

/-- `ℂ_p` is a perfectoid field of residue characteristic `p`, for every prime `p`. -/
theorem isPerfectoidField_padicComplex : IsPerfectoidField ℂ_[p] p :=
  ⟨hp.out, ⟨padicComplexAbs p, padicComplexAbs_definesPerfectoidField p⟩⟩

/-- `ℂ₂` with its `2`-adic absolute value is a perfectoid field of residue characteristic `2`
(the concrete instance `p = 2`). -/
theorem padicComplexTwo_definesPerfectoidField :
    (padicComplexAbs 2).DefinesPerfectoidField 2 :=
  padicComplexAbs_definesPerfectoidField 2

/-- `ℂ₂` is a perfectoid field of residue characteristic `2` (the concrete instance `p = 2`). -/
theorem isPerfectoidField_padicComplexTwo : IsPerfectoidField ℂ_[2] 2 :=
  isPerfectoidField_padicComplex 2

end NT.Witnesses.RingTheory.Perfectoid.Field
