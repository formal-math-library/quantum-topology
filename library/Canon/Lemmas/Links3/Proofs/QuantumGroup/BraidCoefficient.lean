import Canon.Lemmas.QHolonomic.SimpleLie.BraidElt
import Canon.Lemmas.QuantumGroup.LusztigOperator

/-!
# The coefficients of the braid elements

The scalar function `QuantumGroup.braidCoeff` of the terms of the braid element of `i` depends on a
weight and three integers.  At natural exponents it has the values of the coefficients in Lusztig's
formula for the operator `T_i` on the vectors of this weight.  When an exponent is negative its
value does not matter: the monomial operator is zero.
-/

noncomputable section

namespace Published3.Links.BraidCoefficient

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) (i : I)

/-- The coefficient at natural exponents `a`, `b`, `c` is `(-1)^b v_i^(b - a c)` when
`b - a - c` is the coordinate `i` of the weight, and zero otherwise. -/
theorem braidCoeff_natCast (ν : I → ℤ) (a b c : ℕ) :
    braidCoeff C s i (Sum.elim ν ![(a : ℤ), b, c]) =
      if (b : ℤ) - a - c = ν i then
        (-1) ^ b * ((((s ^ C.index) ^ C.d i) ^ ((b : ℤ) - a * c) : Kˣ) : K) else 0 := by
  have hsgn : QHolonomic.sgn K (b : ℤ) = (-1) ^ b := by simp [QHolonomic.sgn]
  change QHolonomic.kron K ((b : ℤ) - a - c - ν i) * QHolonomic.sgn K (b : ℤ) * _ = _
  by_cases h : (b : ℤ) - a - c = ν i
  · rw [if_pos h, hsgn, QHolonomic.kron, if_pos (by omega), one_mul]
    rfl
  · rw [if_neg h, QHolonomic.kron, if_neg (by omega), zero_mul, zero_mul]

variable {C s i}

/-- At exponents of which one is negative the value of the function does not matter: the monomial
operator is zero. -/
theorem monoOp_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (f : (I ⊕ Fin 3 → ℤ) → K) (κ : Fin 3 → ℤ) {j : Fin 3} (hj : κ j < 0) :
    monoOp C s ρ f (braidWord i) κ = 0 := by
  obtain ⟨l, hl, h⟩ := exists_mem_braidWord i j
  exact monoOp_eq_zero_of_neg _ _ κ hl (by rwa [h κ])

variable {M : Type*} [AddCommGroup M] [Module K M]
  [Module (Uq K (s ^ C.index) (RootDatum.rootLattice C)) M]
  [IsScalarTower K (Uq K (s ^ C.index) (RootDatum.rootLattice C)) M]

open Classical in
/-- **The coefficients are those of Lusztig's operator.**  On an integrable module, for a parameter
that is not a root of unity, the operator `T_i` sends a vector `x` of a weight with the coordinate
`ν i` to the sum of the `E_i^(a) F_i^(b) E_i^(c) x` with these coefficients. -/
theorem lusztigT_apply_eq_finsum (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hint : DirectSum.IsInternal (weightSpace (s ^ C.index) (RootDatum.rootLattice C) M))
    (hE : ∀ x : M, ∃ N : ℕ, Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i ^ N • x = 0)
    (hF : ∀ x : M, ∃ N : ℕ, Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ N • x = 0)
    (wt : (I →₀ ℤ) →+ ℤ) (ν : I → ℤ)
    (hν : wt ((RootDatum.rootLattice C).root i) = (C.d i : ℤ) * ν i) (x : M)
    (hx : x ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C) M wt) :
    Uq.lusztigT (s ^ C.index) (RootDatum.rootLattice C) M i x = ∑ᶠ p : ℕ × ℕ × ℕ,
      braidCoeff C s i (Sum.elim ν ![(p.1 : ℤ), p.2.1, p.2.2]) •
        dividedPowerB ((s ^ C.index) ^ C.d i)
            (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) p.1 •
          dividedPowerB ((s ^ C.index) ^ C.d i)
              (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) p.2.1 •
            dividedPowerB ((s ^ C.index) ^ C.d i)
              (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) p.2.2 • x := by
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  let φ (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, (ν i + p.1 + p.2).toNat, p.2)
  have hφ : Function.Injective φ := fun p p' h => Prod.ext
    (congrArg (fun y : ℕ × ℕ × ℕ => y.1) h) (congrArg (fun y : ℕ × ℕ × ℕ => y.2.2) h)
  rw [Uq.lusztigT_apply_of_mem_weightSpace hq i hint hE hF hx, Uq.braidSum_toEnd_eq_finsum, hν,
    Int.mul_ediv_cancel_left _ hd, ← finsum_mem_univ (f := fun p : ℕ × ℕ × ℕ => _),
    finsum_mem_inter_support_eq _ Set.univ (Set.range φ), finsum_mem_range hφ]
  · refine finsum_congr fun p => ?_
    rw [braidCoeff_natCast]
    split_ifs with h h' h'
    · rfl
    · exact absurd (by simp only [φ]; omega) h'
    · exact absurd (by simp only [φ] at h'; omega) h
    · rw [zero_smul]
  · refine Set.ext fun p => ⟨fun hp => ⟨⟨(p.1, p.2.2), ?_⟩, hp.2⟩, fun hp => ⟨trivial, hp.2⟩⟩
    have h : (p.2.1 : ℤ) - p.1 - p.2.2 = ν i := by
      by_contra h
      exact hp.2 (by simp only [braidCoeff_natCast, if_neg h, zero_smul])
    exact Prod.ext rfl (Prod.ext (by dsimp only [φ]; omega) rfl)

end Published3.Links.BraidCoefficient
