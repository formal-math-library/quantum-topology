/-
The rank of the modular category of a simple Lie algebra at a level.
-/
import Canon.Lemmas.Links3.QuantumInvariant.LevelDimension
import Canon.Lemmas.QuantumInvariant.StateSum
import Canon.Published3.QuantumInvariant.WittenLevelValue

/-!
# The rank of the modular category at a level

The quantum dimensions at the root of a level are positive real numbers.  So the square of the rank
`𝒟` is the inverse of the projector trace `S₀₀²` of the Verlinde algebra, and it is the value of the
unknot with framing zero coloured by the Kirby colour of the level.

## Main results

* `Published3.LevelRank.levelRank_sq`: `𝒟²` is the inverse of the projector trace.
* `Published3.LevelRank.linkValue_nil_one`: the unknot with framing zero has the value `𝒟²`.
-/

open QuantumGroup QuantumInvariant QuantumInvariant.IsLinkValue WRT.Lie Published3.LevelDimension

noncomputable section

namespace Published3.LevelRank

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ}

omit [DecidableEq I] in
/-- The weights of a level are dominant. -/
theorem isDominant_of_mem {k : ℕ} {x : I → ℤ} (hx : x ∈ Verlinde.levelWeights C k) :
    C.IsDominant x := by
  rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq] at hx
  exact hx.2.2.1

/-- The rank as the root of the sum of the squares of the quotients of sines. -/
theorem levelRank_eq (hC : C.IsSimple) (k : ℕ) :
    levelRank C k = √(∑ x ∈ Verlinde.levelWeights C k,
      C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) x ^ 2) := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => ?_)
  rw [eval_quantumDimension hC k (isDominant_of_mem hx), Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

omit [DecidableEq I] in
/-- The vacuum has the quantum dimension `1`. -/
theorem sinWeylDim_zero (hC : C.IsSimple) (k : ℕ) :
    C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) 0 = 1 := by
  have hpos := hC.sinWeylProduct_add_rho_pos (fun i => (hC.d_dvd_lacingNumber i).mul_right _)
    (Verlinde.zero_mem_alcove hC k)
  rw [zero_add] at hpos
  rw [CartanDatum.sinWeylDim, zero_add, div_self hpos.ne']

/-- **The square of the rank** is the inverse of the projector trace of the vacuum. -/
theorem levelRank_sq (hC : C.IsSimple) (k : ℕ) :
    levelRank C k ^ 2 = (Verlinde.projectorTrace C k 0)⁻¹ := by
  rw [levelRank_eq hC, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _),
    Verlinde.projectorTrace_eq_sinWeylDim_sq_div hC, sinWeylDim_zero hC, one_pow, one_div, inv_inv]

/-- The rank is positive. -/
theorem levelRank_pos (hC : C.IsSimple) (k : ℕ) : 0 < levelRank C k := by
  refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h => ?_
  have h1 := levelRank_sq hC k
  rw [← h, zero_pow two_ne_zero, eq_comm, inv_eq_zero] at h1
  have h0 : (0 : I → ℤ) ∈ Verlinde.levelWeights C k := by
    rw [← Finset.mem_coe, Verlinde.coe_levelWeights_eq_alcove hC]
    exact Verlinde.zero_mem_alcove hC k
  exact (Verlinde.LevelWeights.projectorTrace_pos C k h0).ne' h1

/-- **The unknot with framing zero** and the Kirby colour of the level has the value `𝒟²`. -/
theorem linkValue_nil_one (hC : C.IsSimple) (k : ℕ) {w₀ : List I}
    (hρ : IsLevelValue.IsModule C k ρ col w₀)
    (c : Matrix (Fin N × Fin N) (Fin N × Fin N) (RatFunc ℂ)) :
    IsLevelValue.linkValue C k ⊤ ρ col c ([] : List (Fin (1 - 1) × Bool)) =
      (levelRank C k : ℂ) ^ 2 := by
  classical
  have hlaur : ∀ x, IsStrongKirbyLevel.quantumDim C ratParam ρ col x ∈ laurentRing ℂ :=
    sum_K_neg_twoRho_mem_laurentRing hC.1 hρ.1
  have hmem : ∀ x, x ∈ Verlinde.levelWeights C k ↔ x ∈ C.levelWeights k := fun x => by
    rw [← Finset.mem_coe, Verlinde.LevelWeights.coe_eq]
  have hsum : (∑ a, IsLevelValue.colour C k ⊤ ρ col (col a) *
      ρ (Uq.K (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a) =
      ((∑ x ∈ Verlinde.levelWeights C k, ⟨_, hlaur x⟩ ^ 2 : ↥(laurentRing ℂ)) : RatFunc ℂ) := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl fun x _ => show
      ((⟨_, hlaur x⟩ ^ 2 : ↥(laurentRing ℂ)) : RatFunc ℂ) =
        ∑ a, IsStrongKirbyLevel.quantumDim C ratParam ρ col x * if x = col a then
          ρ (Uq.K (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) a a
          else 0 by rw [← Finset.mul_sum, sq]; rfl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hmem, IsLevelValue.colour,
      AddSubgroup.mem_top, and_true, ite_mul, zero_mul]
  rw [IsLevelValue.linkValue, braidValue_nil_one, hsum, param_eq,
    ← laurentEval_apply _ (C.levelRMatrixRoot k).ne_zero, map_sum, levelRank_eq hC,
    ← Complex.ofReal_pow, Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _),
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_pow, laurentEval_apply, eval_quantumDim hC k hρ.1 (hρ.2.2 ((hmem x).1 hx)),
    Complex.ofReal_pow]

end Published3.LevelRank

end
