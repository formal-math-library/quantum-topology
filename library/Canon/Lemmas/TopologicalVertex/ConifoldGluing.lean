/-
Two one-leg vertices glued along their leg: the resolved conifold.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.ColourDimension
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.SymmetricFunction.CauchyPairing
import Canon.Lemmas.TopologicalVertex.GeneratingFunction
import Canon.Lemmas.TopologicalVertex.HopfLink

/-!
# The partition function of the resolved conifold from the topological vertex

Put `a_k = 1 / (u^k - u^(-k))`.  At `L = 0` the hook and content formula gives the Schur functions
at `±a`, whence `(-1)^|ν| s_ν(a) s_(ν')(a) = s_ν(a) s_ν(-a)`, and by the identity of Cauchy their
sum over `|ν| = n` is the coefficient of `Q^n` in `exp (-∑ a_d^2 Q^d / d)`.

## Main results

* `TopologicalVertex.specializePowerSum_schur_inv_bracket`: the principal specialisation.
* `TopologicalVertex.sum_neg_one_pow_mul_vertex_mul_vertex_transpose`: the gluing.
-/

noncomputable section

open Finset SymmetricFunction Homfly.TorusKnot

namespace TopologicalVertex

variable {F : Type*} [Field F] [Algebra ℚ F] {u : Fˣ}

/-- The Schur function at `-1/[k]`, by the hook and content formula at `L = 0`. -/
theorem specializePowerSum_schur_neg_inv_bracket (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1)
    (μ : YoungDiagram) :
    specializePowerSum (fun k => -(bracket u k)⁻¹) (schur ℚ μ) =
      ∏ c ∈ μ.cells, -((u ^ (-((c.2 : ℤ) - c.1)) : Fˣ) : F) / bracket u (μ.hookLength c) := by
  classical
  let G₁ : Polynomial F := specializePowerSum (fun k : ℕ =>
    Polynomial.C (bracket u k)⁻¹ * (Polynomial.X ^ k - 1)) (schur ℚ μ)
  let G₂ : Polynomial F := ∏ c ∈ μ.cells, Polynomial.C (bracket u (μ.hookLength c))⁻¹ *
    (Polynomial.C ((u ^ ((c.2 : ℤ) - c.1) : Fˣ) : F) * Polynomial.X -
      Polynomial.C ((u ^ (-((c.2 : ℤ) - c.1)) : Fˣ) : F))
  have hroot : ∀ L : Fˣ, (G₁ - G₂).eval ((L : F) ^ 2) = 0 := fun L => by
    have h₁ : G₁.eval ((L : F) ^ 2) = (L : F) ^ μ.card *
        ∏ c ∈ μ.cells, bracket (L * u ^ ((c.2 : ℤ) - c.1)) 1 / bracket u (μ.hookLength c) := by
      rw [← specializePowerSum_schur_hookContent hu μ L,
        ← specializePowerSum_schur_scale (L : F),
        show G₁.eval ((L : F) ^ 2) = Polynomial.evalRingHom ((L : F) ^ 2) G₁ from rfl,
        ringHom_specializePowerSum]
      refine congrArg (fun p => specializePowerSum p (schur ℚ μ)) (funext fun k => ?_)
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      conv_rhs => rw [bracket, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      have := L.ne_zero
      field_simp
      ring
    rw [Polynomial.eval_sub, h₁, Polynomial.eval_prod, YoungDiagram.card, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, sub_eq_zero]
    refine prod_congr rfl fun c _ => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      bracket, zpow_neg, zpow_one, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have := L.ne_zero
    field_simp
  have h0 : G₁ - G₂ = 0 := Polynomial.eq_zero_of_infinite_isRoot _ <|
    Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((u ^ ((n : ℤ) + 1) : Fˣ) : F) ^ 2) (fun a b hab => by
        by_contra hne
        refine hu (((a : ℤ) + 1) * 2 - ((b : ℤ) + 1) * 2) (by omega) ?_
        rw [zpow_sub, zpow_mul, zpow_mul,
          show (u ^ ((a : ℤ) + 1)) ^ (2 : ℤ) = (u ^ ((b : ℤ) + 1)) ^ (2 : ℤ) by
            rw [zpow_ofNat, zpow_ofNat]
            exact Units.ext (by simpa using hab),
          mul_inv_cancel])
      fun n => hroot _
  have h := congrArg (fun P => Polynomial.evalRingHom (0 : F) P) (sub_eq_zero.1 h0)
  simp only [G₁, G₂, ringHom_specializePowerSum, Polynomial.coe_evalRingHom,
    Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, mul_zero, zero_sub] at h
  refine Eq.trans ?_ (h.trans (prod_congr rfl fun c _ => by rw [div_eq_inv_mul]))
  rw [specializePowerSum, specializePowerSum]
  refine congrArg (fun f => MvPolynomial.aeval f (schur ℚ μ)) (funext fun m => ?_)
  refine completeOfPowerSum_congr (fun j hj => ?_) _
  rw [zero_pow (by omega), zero_sub, mul_neg, mul_one]

omit [Algebra ℚ F] in
/-- The bracket of the inverse unit. -/
theorem bracket_inv (u : Fˣ) (m : ℤ) : bracket u⁻¹ m = -bracket u m := by
  simp only [bracket, inv_zpow, zpow_neg, inv_inv, neg_sub]

/-- **The principal specialisation**: the Schur function at `1/[k]` is the product of `u^c` over
the contents divided by that of the brackets of the hook lengths. -/
theorem specializePowerSum_schur_inv_bracket (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1)
    (μ : YoungDiagram) :
    specializePowerSum (fun k => (bracket u k)⁻¹) (schur ℚ μ) =
      ∏ c ∈ μ.cells, ((u ^ ((c.2 : ℤ) - c.1) : Fˣ) : F) / bracket u (μ.hookLength c) := by
  have hu' : ∀ m : ℤ, m ≠ 0 → u⁻¹ ^ m ≠ 1 := fun m hm h =>
    hu m hm (by rwa [inv_zpow, inv_eq_one] at h)
  have h := specializePowerSum_schur_neg_inv_bracket hu' μ
  simp only [bracket_inv, inv_zpow', neg_neg, inv_neg, neg_div_neg_eq] at h
  exact h

/-- The Schur function of the transpose at `1/[k]`. -/
theorem specializePowerSum_schur_transpose_inv_bracket (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1)
    (μ : YoungDiagram) :
    specializePowerSum (fun k => (bracket u k)⁻¹) (schur ℚ μ.transpose) =
      ∏ c ∈ μ.cells, ((u ^ (-((c.2 : ℤ) - c.1)) : Fˣ) : F) / bracket u (μ.hookLength c) := by
  rw [specializePowerSum_schur_inv_bracket hu,
    show μ.transpose.cells = μ.cells.map (Equiv.prodComm ℕ ℕ).toEmbedding from rfl,
    Finset.prod_map]
  refine prod_congr rfl fun c _ => ?_
  rw [Equiv.coe_toEmbedding, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, neg_sub]
  congr 2
  simp only [YoungDiagram.hookLength, Prod.fst_swap, Prod.snd_swap, YoungDiagram.rowLen_transpose,
    YoungDiagram.colLen_transpose]
  omega

/-- At the principal specialisation transposition is the sign change of the power sums. -/
theorem neg_one_pow_mul_specializePowerSum_schur_transpose (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1)
    (μ : YoungDiagram) :
    (-1) ^ μ.card * specializePowerSum (fun k => (bracket u k)⁻¹) (schur ℚ μ.transpose) =
      specializePowerSum (fun k => -(bracket u k)⁻¹) (schur ℚ μ) := by
  rw [specializePowerSum_schur_transpose_inv_bracket hu,
    specializePowerSum_schur_neg_inv_bracket hu, YoungDiagram.card, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  exact prod_congr rfl fun c _ => by rw [neg_one_mul, neg_div]

/-- The framing number of the transpose is opposite. -/
theorem kappa_transpose (μ : YoungDiagram) : μ.transpose.kappa = -μ.kappa := by
  rw [kappa_eq, kappa_eq, YoungDiagram.transpose_transpose]
  ring

/-- **The gluing of the resolved conifold**: the coefficient of `Q^n` of
`∑_ν C(∅,∅,ν) C(∅,∅,ν') (-Q)^|ν|` is that of `exp (-∑_d (q^(d/2)/(q^d - 1))^2 Q^d / d)`. -/
theorem sum_neg_one_pow_mul_vertex_mul_vertex_transpose (n : ℕ) :
    ∑ ν ∈ (YoungDiagram.finite_setOf_card n).toFinset,
        (-1) ^ n * (vertex ⊥ ⊥ ν * vertex ⊥ ⊥ ν.transpose) =
      completeOfPowerSum (fun k => -(RatFunc.X ^ k / (RatFunc.X ^ (2 * k) - 1)) ^ 2) n := by
  set u : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero with hudef
  have hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1 := fun m hm h => hm <| by
    have h1 : (RatFunc.X : RatFunc ℚ) ^ m = 1 := by
      simpa [hudef] using congrArg Units.val h
    rcases Int.natAbs_eq m with e | e <;>
    · rw [e] at h1
      have h2 : (RatFunc.X : RatFunc ℚ) ^ m.natAbs = 1 := by
        simpa only [zpow_neg, zpow_natCast, inv_eq_one] using h1
      rw [← RatFunc.algebraMap_X, ← map_pow, map_eq_one_iff _ (RatFunc.algebraMap_injective ℚ)]
        at h2
      have := congrArg Polynomial.natDegree h2
      simp at this
      omega
  have hps : ∀ k, shiftedPowerSum ⊥ k = (bracket u k)⁻¹ := fun k => by
    have h0 : (⊥ : YoungDiagram).colLen 0 = 0 := by
      by_contra hne
      exact YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hne))
    rw [shiftedPowerSum, h0, Finset.sum_range_zero, add_zero, bracket, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, hudef, Units.val_mk0]
    have := pow_ne_zero k (RatFunc.X_ne_zero (K := ℚ))
    rw [two_mul, pow_add]
    field_simp
  have hev : shiftedEval ⊥ = specializePowerSum fun k => (bracket u k)⁻¹ := by
    rw [shiftedEval, funext hps]
  have hsum : ∀ ν ∈ (YoungDiagram.finite_setOf_card n).toFinset,
      (-1) ^ n * (vertex ⊥ ⊥ ν * vertex ⊥ ⊥ ν.transpose) =
        specializePowerSum (fun k => (bracket u k)⁻¹) (schur ℚ ν) *
          specializePowerSum (fun k => -(bracket u k)⁻¹) (schur ℚ ν) := fun ν hν => by
    have hn : ν.card = n := by simpa using hν
    have hz : (RatFunc.X : RatFunc ℚ) ^ ν.kappa * RatFunc.X ^ (-ν.kappa) = 1 := by
      rw [← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero]
    rw [← neg_one_pow_mul_specializePowerSum_schur_transpose hu, hn, vertex_empty_left,
      vertex_empty_left, YoungDiagram.transpose_transpose, kappa_transpose, schur_empty, map_one,
      map_one, mul_one, mul_one, hev]
    linear_combination ((-1) ^ n * specializePowerSum (fun k => (bracket u k)⁻¹) (schur ℚ ν) *
      specializePowerSum (fun k => (bracket u k)⁻¹) (schur ℚ ν.transpose)) * hz
  rw [sum_congr rfl hsum, sum_specializePowerSum_schur_mul]
  refine completeOfPowerSum_congr (fun k _ => ?_) _
  have e := hps k
  rw [shiftedPowerSum] at e
  simp at e
  rw [← e]
  ring

end TopologicalVertex
