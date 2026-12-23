/-
Lemmas only: the relations between monomials of the count.
-/
import Canon.Lemmas.SkeinCount.Scalars

/-!
# The relations between monomials

A crossing relation and a split unknot relate the monomials `w z^n a^k L` which cross a wall of
the count: `L₊ = L₋ + z L₀` and `a^(k+1) L = a^(k-1) L + z a^k (L ⊔ O)`, modulo a submodule
containing the relations; multiplication by `a` and `z` shifts the monomials.
-/

open Skein

noncomputable section

namespace SkeinsOnBranes

variable {M : Type*} [TopologicalSpace M] {ι : Type*} {S : Submodule (Scalars M) (ι →₀ Scalars M)}

omit S in
/-- The variable `z` raises the degree of a monomial. -/
theorem single_mul_genusVar (n : ℤ) (p : FramingRing M) :
    HahnSeries.single n p * genusVar M = (HahnSeries.single (n + 1) p : Scalars M) := by
  rw [genusVar, HahnSeries.single_mul_single, mul_one]

omit S in
/-- The variable `a` raises the exponent of a monomial. -/
theorem single_mul_framingVar [ConnectedSpace M] (n w k : ℤ) :
    HahnSeries.single n (w • framing M k) * framingVar M =
      (HahnSeries.single n (w • framing M (k + 1)) : Scalars M) := by
  rw [framingVar, HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, smul_mul_assoc,
    ← framing_add]

omit S in
/-- The value of the unknot at a monomial. -/
theorem single_mul_unknotValue [ConnectedSpace M] (n w k : ℤ) :
    HahnSeries.single (n + 1) (w • framing M k) * unknotValue M =
      (HahnSeries.single n (w • framing M (k + 1) - w • framing M (k - 1)) : Scalars M) := by
  rw [unknotValue, HahnSeries.single_mul_single, show n + 1 + -1 = n by ring, smul_mul_assoc,
    mul_sub, ← framing_add, ← framing_add, smul_sub, sub_eq_add_neg k]

/-- **Crossing.** With `L₊ - L₋ - z L₀` in the submodule, `w z^n L₋ + w z^(n+1) L₀` is
`w z^n L₊` modulo it. -/
theorem single_add_single_sub_mem_of_triple {Lp Lm L0 : ι}
    (h : Finsupp.single Lp (1 : Scalars M) - Finsupp.single Lm 1 -
      genusVar M • Finsupp.single L0 1 ∈ S) (n : ℤ) (p : FramingRing M) :
    Finsupp.single Lm (HahnSeries.single n p) + Finsupp.single L0 (HahnSeries.single (n + 1) p) -
      Finsupp.single Lp (HahnSeries.single n p) ∈ S := by
  convert S.smul_mem (-(HahnSeries.single n p : Scalars M)) h using 1
  classical
  refine Finsupp.ext fun i => ?_
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, ← single_mul_genusVar n p]
  split_ifs <;> ring

/-- **Split unknot.** With `L ⊔ O - δ L` in the submodule, `w z^n a^(k-1) L` and
`w z^(n+1) a^k (L ⊔ O)` add up to `w z^n a^(k+1) L` modulo it. -/
theorem single_add_single_sub_mem_of_circle [ConnectedSpace M] {L LO : ι}
    (h : Finsupp.single LO (1 : Scalars M) - unknotValue M • Finsupp.single L 1 ∈ S) (n w k : ℤ) :
    Finsupp.single L (HahnSeries.single n (w • framing M (k - 1))) +
      Finsupp.single LO (HahnSeries.single (n + 1) (w • framing M k)) -
      Finsupp.single L (HahnSeries.single n (w • framing M (k + 1))) ∈ S := by
  convert S.smul_mem (HahnSeries.single (n + 1) (w • framing M k) : Scalars M) h using 1
  classical
  have e : HahnSeries.single (n + 1) (w • framing M k) * unknotValue M =
      (HahnSeries.single n (w • framing M (k + 1)) : Scalars M) -
        HahnSeries.single n (w • framing M (k - 1)) :=
    (single_mul_unknotValue n w k).trans (map_sub (HahnSeries.single.addMonoidHom n) _ _)
  refine Finsupp.ext fun i => ?_
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs <;> first | ring1 | linear_combination e

/-- If `w z^n L₁` and `w z^(n+1) L₀` add up to `w z^n L₂` modulo a submodule, then `w z^n L₂` and
`-w z^(n+1) L₀` add up to `w z^n L₁`. -/
theorem single_add_single_neg_sub_mem [ConnectedSpace M] {x y : ι →₀ Scalars M} {L0 : ι} {n w k : ℤ}
    (h : x + Finsupp.single L0 (HahnSeries.single n (w • framing M k)) - y ∈ S) :
    y + Finsupp.single L0 (HahnSeries.single n (-w • framing M k)) - x ∈ S := by
  have e : (HahnSeries.single n (-w • framing M k) : Scalars M) =
      -HahnSeries.single n (w • framing M k) := by
    rw [neg_smul]
    exact map_neg (HahnSeries.single.addMonoidHom n) _
  convert S.smul_mem (-1 : Scalars M) h using 1
  classical
  refine Finsupp.ext fun i => ?_
  simp only [e, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  split_ifs <;> ring

end SkeinsOnBranes

end
