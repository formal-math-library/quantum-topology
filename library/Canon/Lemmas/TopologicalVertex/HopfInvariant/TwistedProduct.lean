/-
The product of two Schur functions with the framing factors of its terms.
-/
import Canon.Combinatorics.Young.Kappa
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.LMOV.Congruence.Characteristic
import Canon.Lemmas.SymmetricFunction.CauchyPairing
import Canon.Lemmas.TopologicalVertex.Interlacing
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson

/-!
# The twisted product of Schur functions

Put `κ_ν = ∑ ν_i (ν_i - 2 i + 1)`.  Let `P_(ρμ)(X)` be the Schur function of `μ` at the numbers
`u ^ (2 ρ_i - 2 i - 1)`, `i < n`, written as a polynomial in `X = u ^ (-2 n)`.  Then
`∑_ν c_(λμ)^ν u ^ (κ_ν - κ_λ - κ_μ) P_(∅ν) = P_(∅λ) P_(λμ)`.

The linear form with the value `u ^ ∑ e_i ^ 2` at the monomial `x ^ e` sends the product of the
alternants of `a` and `b` to `n! u ^ (∑ a_i ^ 2 + ∑ b_i ^ 2)` times the determinant of
`u ^ (2 a_i b_j)`.  Applied to the product of `s_λ s_μ` and the square of the Vandermonde
determinant it gives the identity at every large `n`.

## Main results

* `TopologicalVertex.squareForm_alternantPoly_mul`: the form at a product of two alternants.
* `TopologicalVertex.sum_lrNumber_mul_jtDet`: the identity for `n` numbers.
* `TopologicalVertex.sum_lrNumber_mul_shiftedPoly`: the identity of polynomials.
-/

noncomputable section

open Finset MvPolynomial JacobiTrudi SymmetricFunction
open HeckeAlgebraB.ContentRep (lrNumber)
open Homfly.TorusKnot (bracket)

namespace TopologicalVertex

section Alternants

variable {K : Type*} [Field K] {n : ℕ}

/-- The linear form with the value `u ^ ∑ (e i) ^ 2` at the monomial with the exponents `e`. -/
def squareForm (u : K) : MvPolynomial (Fin n) K →ₗ[K] K :=
  (basisMonomials (Fin n) K).constr K fun e => u ^ ∑ i, e i ^ 2

/-- The form at a multiple of a monomial. -/
theorem squareForm_monomial (u c : K) (e : Fin n →₀ ℕ) :
    squareForm u (monomial e c) = c * u ^ ∑ i, e i ^ 2 := by
  rw [show monomial e c = c • basisMonomials (Fin n) K e by simp [smul_monomial], map_smul,
    squareForm, Module.Basis.constr_basis, smul_eq_mul]

/-- The alternant with the exponents of `a` at the powers of `u ^ 2` with the exponents of `b`. -/
def alternantAt (u : K) (a b : Fin n → ℕ) : K :=
  Matrix.det (Matrix.of fun i j : Fin n => u ^ (2 * (betaSeq a i * betaSeq b j)))

/-- The alternants at powers are symmetric. -/
theorem alternantAt_comm (u : K) (a b : Fin n → ℕ) : alternantAt u a b = alternantAt u b a := by
  rw [alternantAt, ← Matrix.det_transpose, alternantAt]
  congr 1
  ext i j
  simp [mul_comm]

/-- **The form at a product of two alternants.** -/
theorem squareForm_alternantPoly_mul (u : K) (a b : Fin n → ℕ) :
    squareForm u (alternantPoly K a * alternantPoly K b) =
      (n.factorial : K) *
        (u ^ (∑ i, betaSeq a i ^ 2 + ∑ i, betaSeq b i ^ 2) * alternantAt u a b) := by
  have key : ∀ τ : Equiv.Perm (Fin n), squareForm u (∑ σ : Equiv.Perm (Fin n),
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : K) *
        monomial (Finsupp.equivFunOnFinite.symm (betaSeq a ∘ σ)) 1 *
      (MvPolynomial.C ((Equiv.Perm.sign τ : ℤ) : K) *
        monomial (Finsupp.equivFunOnFinite.symm (betaSeq b ∘ τ)) 1)) =
      u ^ (∑ i, betaSeq a i ^ 2 + ∑ i, betaSeq b i ^ 2) * alternantAt u a b := by
    intro τ
    rw [map_sum, ← Equiv.sum_comp (Equiv.mulRight τ), alternantAt, Matrix.det_apply', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [C_mul_monomial, C_mul_monomial, monomial_mul, squareForm_monomial]
    have hs : ((Equiv.Perm.sign (σ * τ) : ℤ) : K) * ((Equiv.Perm.sign τ : ℤ) : K) =
        ((Equiv.Perm.sign σ : ℤ) : K) := by
      rw [Equiv.Perm.sign_mul, ← Int.cast_mul, Units.val_mul, mul_assoc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, mul_one]
    have he : ∑ i, ((Finsupp.equivFunOnFinite.symm (betaSeq a ∘ (σ * τ : Equiv.Perm (Fin n))) +
          Finsupp.equivFunOnFinite.symm (betaSeq b ∘ τ)) i) ^ 2 =
        ∑ i, betaSeq a i ^ 2 + ∑ i, betaSeq b i ^ 2 +
          ∑ i, 2 * (betaSeq a (σ i) * betaSeq b i) := by
      rw [← Equiv.sum_comp (σ * τ) fun i => betaSeq a i ^ 2, ← Equiv.sum_comp τ fun i =>
        betaSeq b i ^ 2, ← Equiv.sum_comp τ fun i => 2 * (betaSeq a (σ i) * betaSeq b i),
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, Function.comp_apply,
        Equiv.Perm.mul_apply]
      ring
    simp only [Equiv.coe_mulRight, mul_one]
    rw [hs, he, pow_add, ← prod_pow_eq_pow_sum]
    simp only [Matrix.of_apply]
    ring
  rw [alternantPoly_eq_sum, alternantPoly_eq_sum, sum_mul_sum, sum_comm, map_sum,
    sum_congr rfl fun τ _ => key τ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- The Schur polynomials multiply by the Littlewood–Richardson numbers. -/
theorem schurPoly_mul_schurPoly [CharZero K] {lam μ : YoungDiagram} (hn : lam.card + μ.card ≤ n) :
    schurPoly K (lam.rowSeq n) * schurPoly K (μ.rowSeq n) =
      ∑ ν ∈ LMOV.diagramsOfSize (lam.card + μ.card),
        MvPolynomial.C (lrNumber lam μ ν : K) * schurPoly K (ν.rowSeq n) := by
  let φ : MvPolynomial ℕ ℚ →+* MvPolynomial (Fin n) K :=
    eval₂Hom ((MvPolynomial.C).comp (algebraMap ℚ K)) fun m => completeHom X (m + 1)
  have hφ : ∀ ν : YoungDiagram, ν.card ≤ n → φ (schur ℚ ν) = schurPoly K (ν.rowSeq n) :=
    fun ν hν => map_schur φ (completeHom_zero _) (fun m => eval₂Hom_X' _ _ _) ν
      ((ν.colLen_eq_card.trans_le (card_le_card (filter_subset _ _))).trans hν)
  rw [← hφ lam (by omega), ← hφ μ (by omega), ← map_mul,
    LMOV.Congruence.schur_mul_schur_eq_sum_lrNumber rfl rfl, map_sum]
  refine sum_congr rfl fun ν hν => ?_
  rw [smul_eq_C_mul, map_mul, hφ ν ((LMOV.mem_diagramsOfSize.1 hν).trans_le hn)]
  congr 1
  simp [φ]

/-- **The twisted product of alternants.** -/
theorem sum_lrNumber_mul_alternantAt [CharZero K] (u : K) {lam μ : YoungDiagram}
    (hn : lam.card + μ.card ≤ n) :
    ∑ ν ∈ LMOV.diagramsOfSize (lam.card + μ.card), (lrNumber lam μ ν : K) *
        (u ^ (∑ i, betaSeq (ν.rowSeq n) i ^ 2 + ∑ i, betaSeq (fun _ : Fin n => 0) i ^ 2) *
          alternantAt u (ν.rowSeq n) fun _ => 0) =
      u ^ (∑ i, betaSeq (lam.rowSeq n) i ^ 2 + ∑ i, betaSeq (μ.rowSeq n) i ^ 2) *
        alternantAt u (lam.rowSeq n) (μ.rowSeq n) := by
  have h : alternantPoly K (lam.rowSeq n) * alternantPoly K (μ.rowSeq n) =
      ∑ ν ∈ LMOV.diagramsOfSize (lam.card + μ.card), (lrNumber lam μ ν : K) •
        (alternantPoly K (ν.rowSeq n) * alternantPoly K fun _ => 0) := by
    rw [← schurPoly_mul_alternantPoly (lam.rowSeq n), ← schurPoly_mul_alternantPoly (μ.rowSeq n),
      mul_mul_mul_comm, schurPoly_mul_schurPoly hn, sum_mul]
    refine sum_congr rfl fun ν _ => ?_
    rw [← schurPoly_mul_alternantPoly (ν.rowSeq n), smul_eq_C_mul]
    ring
  have h2 := congrArg (squareForm u) h
  simp only [map_sum, map_smul, squareForm_alternantPoly_mul, smul_eq_mul,
    mul_left_comm _ (n.factorial : K), ← mul_sum] at h2
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) h2).symm

/-- The powers of `u ^ 2` with the exponents of a row of an alternant. -/
def squarePoints (u : K) (b : Fin n → ℕ) (j : Fin n) : K := u ^ (2 * betaSeq b j)

/-- The bialternant formula at powers. -/
theorem jtDet_squarePoints_mul (u : K) (a b : Fin n → ℕ) :
    jtDet (completeHom (squarePoints u b)) a * alternantAt u (fun _ => 0) b =
      alternantAt u a b := by
  have hp : ∀ c : Fin n → ℕ, alternantAt u c b =
      Matrix.det (Matrix.of fun i j : Fin n => squarePoints u b j ^ (c i + (n - 1 - (i : ℕ)))) :=
    fun c => congrArg Matrix.det (Matrix.ext fun i j => by
      rw [Matrix.of_apply, Matrix.of_apply, squarePoints, ← pow_mul, mul_assoc,
        mul_comm (betaSeq b j)]
      rfl)
  have h := jtDet_completeHom_mul_alternant (squarePoints u b) a
  rw [← hp] at h
  rw [← h, hp]
  simp only [Nat.zero_add]

/-- The alternant of the staircase at the powers with the exponents of the staircase. -/
theorem alternantAt_zero_ne_zero {u : Kˣ} (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1) :
    alternantAt (u : K) (fun _ : Fin n => 0) (fun _ => 0) ≠ 0 := by
  intro h
  have hinj : Function.Injective (squarePoints (u : K) fun _ : Fin n => 0) := fun i j hij => by
    by_contra hne
    simp only [squarePoints, ← Units.val_pow_eq_pow_val] at hij
    have h1 := Units.ext hij
    have hi := i.isLt
    have hj := j.isLt
    refine hu (((2 * betaSeq (fun _ : Fin n => 0) i : ℕ) : ℤ) -
      (2 * betaSeq (fun _ : Fin n => 0) j : ℕ)) ?_ ?_
    · have : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
      simp only [betaSeq]
      omega
    · rw [zpow_sub, zpow_natCast, zpow_natCast, h1, mul_inv_cancel]
  refine (Matrix.det_vandermonde_ne_zero_iff.2 hinj) ?_
  have hv : (Matrix.vandermonde (squarePoints (u : K) fun _ : Fin n => 0)).transpose =
      (Matrix.of fun i j : Fin n => (u : K) ^ (2 * (betaSeq (fun _ : Fin n => 0) i *
        betaSeq (fun _ : Fin n => 0) j))).submatrix Fin.revPerm id := by
    ext i j
    have hi := i.isLt
    simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, squarePoints,
      Matrix.submatrix_apply, Matrix.of_apply, id_eq, betaSeq, Fin.revPerm_apply, Fin.val_rev,
      ← pow_mul]
    congr 1
    rw [show 0 + (n - 1 - (n - ((i : ℕ) + 1))) = i by omega]
    ring
  rw [← Matrix.det_transpose, hv, Matrix.det_permute, ← alternantAt, h, mul_zero]

/-- The sum of the squares of the exponents of an alternant. -/
theorem sum_betaSeq_sq {ν : YoungDiagram} (hν : ν.colLen 0 ≤ n) :
    ((∑ i, betaSeq (ν.rowSeq n) i ^ 2 : ℕ) : ℤ) =
      (∑ i, betaSeq (fun _ : Fin n => 0) i ^ 2 : ℕ) + ν.kappa + (2 * n - 1) * ν.card := by
  have hrow : ∀ i, ν.colLen 0 ≤ i → ν.rowLen i = 0 := fun i hi =>
    YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl hi
  have hk : ν.kappa = ∑ i ∈ range n, (ν.rowLen i : ℤ) * ((ν.rowLen i : ℤ) - 2 * i - 1) :=
    sum_subset (range_subset_range.2 hν) fun i _ hi => by
      rw [hrow i (not_lt.1 fun h => hi (mem_range.2 h))]
      simp
  rw [hk, ← YoungDiagram.sum_rowLen hν]
  push_cast
  rw [mul_sum, ← Fin.sum_univ_eq_sum_range fun i => (ν.rowLen i : ℤ) * (ν.rowLen i - 2 * i - 1),
    ← Fin.sum_univ_eq_sum_range fun i => (2 * (n : ℤ) - 1) * ν.rowLen i, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  simp only [betaSeq, YoungDiagram.rowSeq]
  rw [Nat.sub_sub, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The twisted product at powers.** -/
theorem sum_lrNumber_mul_jtDet [CharZero K] {u : Kˣ} (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1)
    {lam μ : YoungDiagram} (hn : lam.card + μ.card ≤ n) :
    ∑ ν ∈ LMOV.diagramsOfSize (lam.card + μ.card), (lrNumber lam μ ν : K) *
        ((u ^ (ν.kappa - lam.kappa - μ.kappa) : Kˣ) : K) *
          jtDet (completeHom (squarePoints (u : K) fun _ : Fin n => 0)) (ν.rowSeq n) =
      jtDet (completeHom (squarePoints (u : K) fun _ : Fin n => 0)) (lam.rowSeq n) *
        jtDet (completeHom (squarePoints (u : K) (lam.rowSeq n))) (μ.rowSeq n) := by
  have hcol : ∀ ν : YoungDiagram, ν.card ≤ n → ν.colLen 0 ≤ n := fun ν hν =>
    (ν.colLen_eq_card.trans_le (card_le_card (filter_subset _ _))).trans hν
  refine mul_right_cancel₀ (alternantAt_zero_ne_zero (n := n) hu) ?_
  refine mul_left_cancel₀ (pow_ne_zero (∑ i, betaSeq (lam.rowSeq n) i ^ 2 +
    ∑ i, betaSeq (μ.rowSeq n) i ^ 2) u.ne_zero) ?_
  rw [mul_right_comm, jtDet_squarePoints_mul, alternantAt_comm _ (lam.rowSeq n),
    mul_comm (alternantAt _ _ (lam.rowSeq n)), jtDet_squarePoints_mul,
    alternantAt_comm _ (μ.rowSeq n), ← sum_lrNumber_mul_alternantAt (u : K) hn, sum_mul, mul_sum]
  refine sum_congr rfl fun ν hν => ?_
  have hν' := LMOV.mem_diagramsOfSize.1 hν
  rw [mul_assoc _ (jtDet _ _), jtDet_squarePoints_mul, mul_left_comm, mul_assoc,
    ← mul_assoc (Units.val _)]
  congr 2
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
    ← zpow_natCast, ← zpow_add]
  congr 2
  have h1 := sum_betaSeq_sq (hcol ν (hν'.trans_le hn))
  have h2 := sum_betaSeq_sq (hcol lam (by omega))
  have h3 := sum_betaSeq_sq (hcol μ (by omega))
  rw [hν'] at h1
  push_cast at h1 h2 h3 ⊢
  linear_combination h2 + h3 - h1

end Alternants

section Generic

variable {F : Type*} [Field F] [Algebra ℚ F] {u : Fˣ}

/-- The Schur function of `μ` at the `n` numbers `u ^ (2 ρ_i - 2 i - 1)` as a polynomial in
`X = u ^ (-2 n)`. -/
def shiftedPoly (u : Fˣ) (ρ μ : YoungDiagram) : Polynomial F :=
  specializePowerSum (fun k : ℕ => Polynomial.C (bracket u k)⁻¹ * (1 - Polynomial.X ^ k) +
    Polynomial.C (∑ i ∈ range (ρ.colLen 0), (((u ^ ((k : ℤ) * (2 * ρ.rowLen i - 2 * i - 1)) : Fˣ) :
      F) - ((u ^ ((k : ℤ) * (-2 * i - 1)) : Fˣ) : F)))) (schur ℚ μ)

/-- The value of the polynomial. -/
theorem map_shiftedPoly {A : Type*} [CommRing A] [Algebra ℚ A] (f : F →+* A) (y : A)
    (ρ μ : YoungDiagram) :
    (shiftedPoly u ρ μ).eval₂ f y =
      specializePowerSum (fun k : ℕ => f (bracket u k)⁻¹ * (1 - y ^ k) +
        f (∑ i ∈ range (ρ.colLen 0), (((u ^ ((k : ℤ) * (2 * ρ.rowLen i - 2 * i - 1)) : Fˣ) : F) -
          ((u ^ ((k : ℤ) * (-2 * i - 1)) : Fˣ) : F)))) (schur ℚ μ) := by
  rw [← Polynomial.coe_eval₂RingHom, shiftedPoly, Homfly.TorusKnot.ringHom_specializePowerSum]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]

omit [Algebra ℚ F] in
/-- The power sums of the numbers `u ^ (2 ρ_i - 2 i - 1)`. -/
theorem sum_zpow_rowLen (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1) {ρ : YoungDiagram} {n k : ℕ}
    (hk : k ≠ 0) (hρ : ρ.colLen 0 ≤ n) :
    (bracket u k)⁻¹ * (1 - ((u ^ (-(2 * n : ℤ)) : Fˣ) : F) ^ k) +
        ∑ i ∈ range (ρ.colLen 0), (((u ^ ((k : ℤ) * (2 * ρ.rowLen i - 2 * i - 1)) : Fˣ) : F) -
          ((u ^ ((k : ℤ) * (-2 * i - 1)) : Fˣ) : F)) =
      ∑ i ∈ range n, ((u ^ ((k : ℤ) * (2 * ρ.rowLen i - 2 * i - 1)) : Fˣ) : F) := by
  have h1 : (bracket u k)⁻¹ * (1 - ((u ^ (-(2 * n : ℤ)) : Fˣ) : F) ^ k) =
      ∑ i ∈ range n, ((u ^ ((k : ℤ) * (-2 * i - 1)) : Fˣ) : F) := by
    rw [inv_mul_eq_iff_eq_mul₀ (Homfly.TorusKnot.bracket_ne_zero hu (Int.natCast_ne_zero.2 hk)),
      mul_sum]
    have h : ∀ i : ℕ, bracket u k * ((u ^ ((k : ℤ) * (-2 * i - 1)) : Fˣ) : F) =
        ((u ^ (-(2 * (i * k : ℕ) : ℤ)) : Fˣ) : F) -
          ((u ^ (-(2 * ((i + 1 : ℕ) * k : ℕ) : ℤ)) : Fˣ) : F) := fun i => by
      rw [bracket, sub_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 3 <;> push_cast <;> ring
    rw [sum_congr rfl fun i _ => h i,
      sum_range_sub' fun i : ℕ => ((u ^ (-(2 * (i * k : ℕ) : ℤ)) : Fˣ) : F), zero_mul,
      ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 3
    · simp
    · push_cast
      ring
  rw [h1, sum_subset (range_subset_range.2 hρ) fun i _ hi => ?_, ← sum_add_distrib]
  · exact sum_congr rfl fun i _ => add_sub_cancel _ _
  · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le le_rfl (not_lt.1 fun h => hi (mem_range.2 h))]
    simp

/-- The polynomial at `u ^ (-2 n)`. -/
theorem eval_shiftedPoly (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1) {ρ μ : YoungDiagram} {n : ℕ}
    (hρ : ρ.colLen 0 ≤ n) (hμ : μ.colLen 0 ≤ n) :
    (shiftedPoly u ρ μ).eval ((u ^ (-(2 * n : ℤ)) : Fˣ) : F) =
      ((u ^ (1 - 2 * n : ℤ) : Fˣ) : F) ^ μ.card *
        jtDet (completeHom (squarePoints (u : F) (ρ.rowSeq n))) (μ.rowSeq n) := by
  have h1 : specializePowerSum (fun k => ∑ j, squarePoints (u : F) (ρ.rowSeq n) j ^ k)
      (schur ℚ μ) = jtDet (completeHom (squarePoints (u : F) (ρ.rowSeq n))) (μ.rowSeq n) :=
    Homfly.TorusKnot.specializePowerSum_schur_eq_jtDet _ (fun _ => rfl) μ hμ
  rw [Polynomial.eval, map_shiftedPoly, ← h1, ← specializePowerSum_schur_scale]
  refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
    completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ μ)
  rw [RingHom.id_apply, RingHom.id_apply, sum_zpow_rowLen hu (by omega) hρ, mul_sum,
    ← Fin.sum_univ_eq_sum_range fun i => ((u ^ ((k : ℤ) * (2 * ρ.rowLen i - 2 * i - 1)) : Fˣ) : F)]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  rw [squarePoints, betaSeq, YoungDiagram.rowSeq, ← mul_pow, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast u, ← zpow_add, ← zpow_natCast,
    ← zpow_mul]
  congr 2
  rw [Nat.sub_sub, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The twisted product of Schur functions.** -/
theorem sum_lrNumber_mul_shiftedPoly (hu : ∀ m : ℤ, m ≠ 0 → u ^ m ≠ 1) (lam μ : YoungDiagram) :
    ∑ ν ∈ LMOV.diagramsOfSize (lam.card + μ.card),
        Polynomial.C ((lrNumber lam μ ν : F) *
          ((u ^ (ν.kappa - lam.kappa - μ.kappa) : Fˣ) : F)) * shiftedPoly u ⊥ ν =
      shiftedPoly u ⊥ lam * shiftedPoly u lam μ := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  have hcol : ∀ ν : YoungDiagram, ν.colLen 0 ≤ ν.card := fun ν =>
    ν.colLen_eq_card.trans_le (card_le_card (filter_subset _ _))
  set N := lam.card + μ.card with hN
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((u ^ (-(2 * (n + N : ℕ) : ℤ)) : Fˣ) : F)) (fun a b hab => ?_) fun n => ?_)
  · by_contra hne
    refine hu (-(2 * (a + N : ℕ) : ℤ) - -(2 * (b + N : ℕ) : ℤ)) (by omega) ?_
    rw [zpow_sub, Units.ext hab, mul_inv_cancel]
  have hbot : (⊥ : YoungDiagram).rowSeq (n + N) = fun _ => 0 := funext fun i => rowLen_bot i
  have hbot' : (⊥ : YoungDiagram).colLen 0 ≤ n + N := (hcol ⊥).trans (Nat.zero_le _)
  have hl := hcol lam
  have hm := hcol μ
  rw [Set.mem_ofPred_eq, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    eval_shiftedPoly hu hbot' (by omega), eval_shiftedPoly hu (by omega) (by omega),
    mul_mul_mul_comm, ← pow_add, ← hN, hbot, ← sum_lrNumber_mul_jtDet hu (by omega), mul_sum]
  refine sum_congr rfl fun ν hν => ?_
  have hν' := LMOV.mem_diagramsOfSize.1 hν
  have := hcol ν
  rw [Polynomial.eval_mul, Polynomial.eval_C, eval_shiftedPoly hu hbot' (by omega), hν', hbot]
  ring

end Generic

end TopologicalVertex
