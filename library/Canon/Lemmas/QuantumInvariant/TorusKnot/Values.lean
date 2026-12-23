/-
The values of the quantum invariant of a torus knot coloured by a simple module.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.TorusClosure
import Canon.Lemmas.QuantumInvariant.TorusKnot.TorusTrace
import Canon.Lemmas.QuantumInvariant.TorusKnot.QuantumDimension
import Canon.Lemmas.QuantumInvariant.HighestWeightSumExists
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.RootSystem.AdamsExpansion
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The values of a coloured torus knot

For coprime `m` and `n` the invariant, coloured by the simple module of highest weight `wt`, of the
closure of the torus braid with the torus framing `m n` is `∑ μ, c μ X ^ (n D c_μ) dim_q V_μ` at
`v = X ^ (m D)`, where `c` is the expansion of the `m`-th Adams operation of the module and `c_μ`
is the Casimir number; one more kink multiplies it by `X ^ (m D c_wt)`.

## Main results

* `QuantumInvariant.trace_torusBraid_eq`: the trace of the torus braid by the Adams coefficients.
* `QuantumInvariant.weylQuantumDim_pow_eq_eval`: the quantum dimension at `v = X ^ (m D)`.
* `QuantumInvariant.exists_torusKnot_values`: the values with any framing and without framing.
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The trace of a torus braid in terms of a given expansion of the Adams operation. -/
theorem trace_torusBraid_eq (hC : C.IsFiniteType) {m : ℕ} {n : ℤ} (hm : 0 < m)
    (hmn : Int.gcd m n = 1) {wt : I → ℤ} {N : ℕ} (hN : 0 < N)
    {ρ : Uq (RatFunc ℚ) ((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m) ^ C.index)
      (RootDatum.rootLattice C) →ₐ[RatFunc ℚ] Matrix (Fin N) (Fin N) (RatFunc ℚ)}
    (hρ : IsHighestWeightSum C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m) ρ
      fun _ => wt)
    {w₀ : List I} (hw₀ : C.IsLongestWord w₀)
    {c : (I → ℤ) →₀ ℤ} (hwt : C.IsDominant wt) (hc : ∀ μ ∈ c.support, C.IsDominant μ)
    (hψ : AddMonoidAlgebra.mapDomain (fun ν : I → ℤ => m • ν) (C.weylCharacter wt) =
      c.sum fun μ a => a • C.weylCharacter μ)
    (w : List (Fin (m - 1) × Bool))
    (hw : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n) :
    let X : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    (powOp (ρ (Uq.K (RatFunc ℚ) ((X ^ m) ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
      wordOp (braiding C (X ^ m) ρ ρ w₀) w).trace =
      (((X ^ m) ^ IsKnotValue.scaledCasimir C wt) ^ (-n) : (RatFunc ℚ)ˣ) *
      c.sum fun μ a => (a : RatFunc ℚ) *
        (((X ^ IsKnotValue.scaledCasimir C μ) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        weylQuantumDim C (X ^ m) μ := by
  intro X
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨c', hc'd, hc'ψ, htr⟩ := exists_adams_trace_torusBraid hC hwt hρ hw₀ hm hmn w hw
  obtain rfl : c' = c :=
    (hC.existsUnique_mapDomain_nsmul_weylCharacter_eq_sum m wt).unique ⟨hc'd, hc'ψ⟩ ⟨hc, hψ⟩
  rw [htr, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun μ _ => ?_
  have h : ((((X ^ m) ^ IsKnotValue.scaledCasimir C wt) ^ (-n) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      (((X ^ IsKnotValue.scaledCasimir C μ) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((X ^ (n * (IsKnotValue.scaledCasimir C μ -
        (m : ℤ) * IsKnotValue.scaledCasimir C wt)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    rw [← Units.val_mul, ← zpow_natCast X m, ← zpow_mul, ← zpow_mul,
      ← zpow_mul, ← zpow_add]
    congr 2
    ring
  linear_combination -((c' μ : RatFunc ℚ) * weylQuantumDim C (X ^ m) μ) * h

/-- The quantum dimension at `v = X ^ (m D)`. -/
theorem weylQuantumDim_pow_eq_eval (hC : C.IsSimple) (m : ℕ) (hm : 0 < m) (μ : I → ℤ)
    (hμ : C.IsDominant μ) :
    weylQuantumDim C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m) μ =
      RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ ((m : ℤ) * C.index))
        (C.quantumDimension μ) := by
  have hX : ¬ IsOfFinOrder (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) :=
    not_isOfFinOrder_ratFuncX
  have hv : (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ m) ^ C.index :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ ((m : ℤ) * C.index) := by
    rw [← zpow_natCast, ← zpow_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [weylQuantumDim_eq_eval_quantumDimension hC hμ (fun h => hX (h.of_pow hm.ne'))
    (algebraMap ℚ (RatFunc ℚ)) (fun p hp => ?_), hv]
  rw [hv]
  exact RatFunc.eval₂_X_zpow_ne_zero (mul_pos (by exact_mod_cast hm) hC.1.det_cartan_pos) hp

/-- The quantum invariant, coloured by a simple module, of a closure of a torus braid with
coprime parameters, with any framing and without framing. -/
theorem exists_torusKnot_values (hC : C.IsSimple) (wt : I → ℤ)
    (hwt : C.IsDominant wt) (m : ℕ) (n : ℤ) (hm : 0 < m) (hmn : Int.gcd m n = 1) :
    ∃ c : (I → ℤ) →₀ ℤ, ((∀ μ ∈ c.support, C.IsDominant μ) ∧
      AddMonoidAlgebra.mapDomain (fun ν : I → ℤ => m • ν) (C.weylCharacter wt) =
        c.sum fun μ a => a • C.weylCharacter μ) ∧
      ∀ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        Braid.IsClosure (Braid.torusBraid m n) L₀ →
      let X : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
      let S : RatFunc ℚ := c.sum fun μ a => (a : RatFunc ℚ) *
        (((X ^ IsKnotValue.scaledCasimir C μ) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ ((m : ℤ) * C.index))
          (C.quantumDimension μ)
      (∀ (f : ℤ) (L : Knot.IntFramedLink (𝓡 3)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
          L.toLink.IsotopicB L₀.toSphere → L.framing 0 = f →
          ∀ x : RatFunc ℚ, IsLinkValue C (X ^ m) L (fun _ => wt) x ↔
            x = ((((X ^ m) ^ IsKnotValue.scaledCasimir C wt) ^ (f - m * n) : (RatFunc ℚ)ˣ) :
              RatFunc ℚ) * S) ∧
        ∀ x : RatFunc ℚ, IsKnotValue C (X ^ m) wt L₀ x ↔
          x = ((((X ^ m) ^ IsKnotValue.scaledCasimir C wt) ^ (-(m * n)) : (RatFunc ℚ)ˣ) :
            RatFunc ℚ) * S := by
  classical
  have hfin := hC.1
  obtain ⟨c, ⟨hc, hψ⟩, -⟩ :=
    hfin.existsUnique_mapDomain_nsmul_weylCharacter_eq_sum m wt
  refine ⟨c, ⟨hc, hψ⟩, fun L₀ hL₀ => ?_⟩
  intro X S
  have hX : ¬ IsOfFinOrder X := not_isOfFinOrder_ratFuncX
  have hs : ¬ IsOfFinOrder (X ^ m) := fun h => hX (h.of_pow hm.ne')
  obtain ⟨N, ρ, hN, hρ⟩ := exists_isHighestWeightSum_const C (X ^ m) hfin
    (pow_index_pow_ne_one C (X ^ m) hfin hs) hwt
  obtain ⟨w₀, hw₀⟩ := CartanDatum.IsFiniteType.exists_isLongestWord C hfin
  have hS : (c.sum fun μ a => (a : RatFunc ℚ) *
      (((X ^ IsKnotValue.scaledCasimir C μ) ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
      weylQuantumDim C (X ^ m) μ) = S :=
    Finsupp.sum_congr fun μ hμ => by rw [weylQuantumDim_pow_eq_eval C hC m hm μ (hc μ hμ)]
  have hV : ∀ w : List (Fin (m - 1) × Bool),
      Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.torusBraid m n →
        (powOp (ρ (Uq.K (RatFunc ℚ) ((X ^ m) ^ C.index) (RootDatum.rootLattice C) (-C.twoRho))) *
          wordOp (braiding C (X ^ m) ρ ρ w₀) w).trace =
        (((X ^ m) ^ IsKnotValue.scaledCasimir C wt) ^ (-n) : (RatFunc ℚ)ˣ) * S := fun w hw => by
    rw [trace_torusBraid_eq C hfin hm hmn hN hρ hw₀ hwt hc hψ w hw, hS]
  refine ⟨fun f L hL hf x => ?_, fun x => ?_⟩
  · rw [isLinkValue_torusBraid_closure_iff hs hN ρ hρ hw₀ hm hmn hV hL₀ L hL hf, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, show f - ((m : ℤ) - 1) * n + -n = f - m * n by ring]
  · rw [isKnotValue_torusBraid_closure_iff hs hN ρ hρ hw₀ hm hmn hV hL₀, ← mul_assoc,
      ← Units.val_mul, ← zpow_add, show -(((m : ℤ) - 1) * n) + -n = -((m : ℤ) * n) by ring]

end QuantumInvariant
