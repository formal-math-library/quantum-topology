/-
Tests for the leg notation of two-tensors, the series `exp(ℏ t / 2)` and twisting.
-/
import Canon.Lie.LegPair
import Canon.Lie.EnvelopingTensorPower.Sanity
import Canon.Lemmas.DrinfeldCategory.AssociatorDescent
import Canon.Lemmas.DrinfeldCategory.AssociatorTwist
import Canon.Lemmas.Lie.TensorPower
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for `UniversalEnvelopingAlgebra.legPair`, `expHalf` and `twistedAssociator`

* `legPair`: its value on pure tensors (a pure tensor of the tensor power for two different
  legs, a product in one factor for equal legs), the exchange of the two legs, compatibility
  with leg notation and with the coproduct and the counit in one factor, the commutator with the
  diagonal copy of `g`, invariance, the infinitesimal braid relation for an invariant tensor, its
  image under characters and its action in the tensor cube of a representation.
* `expHalf`: its first coefficients, the recurrence of the exponential series, the exponential
  law for commuting tensors and invertibility.
* `twistedAssociator`: twisting by `1`, additivity, the gauge transformation formula for the
  twist by an inverse and the first-order term of the twist of the trivial series.
* Twists with the counit conditions: `exp(ℏ t / 2)` is one for every tensor `t`, and for an
  abelian Lie algebra it twists `1` to `1`; `1 + ℏ a² ⊗ b` is one and twists `1` to a series with
  the coefficient `2 a ⊗ a ⊗ b` of `ℏ`, which is not `0`; twists that differ by a gauge
  transformation give gauge equivalent series.
* Examples: a non-symmetric tensor of the abelian Lie algebra `ℚ × ℚ`, the Casimir tensor of
  `𝔤𝔩₂` (for which `t₁₂ ≠ 0` and `t₁₂`, `t₂₃` do not commute), a twist of the trivial series
  with a non-zero first-order term, a twist by a series without the counit conditions that the
  counit in the middle factor does not send to `1`, and the image of `exp(ℏ t / 2)` under a
  character.
* The quasitriangular structure: for an invariant tensor `exp(ℏ t / 2)` commutes with the diagonal
  copy of `g`, for a symmetric one it is fixed by the exchange of the factors, and for a symmetric
  invariant one there is an invertible invariant series satisfying the pentagon relation and the
  hexagon relation with it.  Twisting by an invariant series can be undone, keeps the pentagon
  relation, and the twists of the series `1` by normalised series are sent to `1` by the counit
  in the middle factor; with the counit conditions on the twisting series, twisting keeps the
  counit conditions of the twisted series; the twisted coproduct is quasi-coassociative with
  the twisted series.
-/

namespace UniversalEnvelopingAlgebra

section LegPair

open scoped TensorProduct

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- On a pure tensor, `(a ⊗ b)_{ij}` is `a` in the factor `i` times `b` in the factor `j`. -/
theorem legPair_tmul_eq_single_mul_single (n : ℕ) (i j : Fin n) (a b : g) :
    legPair k g n i j (a ⊗ₜ[k] b) =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i (ι k a) *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) j (ι k b) := by
  simp [legPair, legι_apply]

/-- The same value in terms of the maps that place an element of `g` in one factor. -/
theorem legPair_tmul_eq_legι_mul_legι (n : ℕ) (i j : Fin n) (a b : g) :
    legPair k g n i j (a ⊗ₜ[k] b) = legι k g n i a * legι k g n j b := by
  simp [legPair]

/-- For two different factors `i ≠ j`, the element `(a ⊗ b)_{ij}` is the pure tensor with `a` in
the factor `i`, `b` in the factor `j` and `1` in all other factors. -/
theorem legPair_tmul_eq_tprod (n : ℕ) {i j : Fin n} (hij : i ≠ j) (a b : g) :
    legPair k g n i j (a ⊗ₜ[k] b) =
      PiTensorProduct.tprod k
        (Function.update (Function.update (fun _ : Fin n => (1 : UniversalEnvelopingAlgebra k g))
          i (ι k a)) j (ι k b)) := by
  rw [legPair_tmul_eq_single_mul_single, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext l
  by_cases hj : l = j
  · subst hj
    simp [Ne.symm hij]
  · by_cases hi : l = i
    · subst hi
      simp [hj]
    · simp [hj, hi]

/-- For `i = j` the two legs fall into one factor: `(a ⊗ b)_{ii}` is the product `a b` of
`U(g)` placed in the factor `i`. -/
theorem legPair_self_tmul (n : ℕ) (i : Fin n) (a b : g) :
    legPair k g n i i (a ⊗ₜ[k] b) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i (ι k a * ι k b) := by
  rw [legPair_tmul_eq_single_mul_single, map_mul]

/-- Exchanging the two legs is the same as exchanging the two factors of the tensor:
`t_{ji} = (t^{op})_{ij}` for `i ≠ j`. -/
theorem legPair_swap_eq_legPair_comm (n : ℕ) {i j : Fin n} (hij : i ≠ j) (t : g ⊗[k] g) :
    legPair k g n j i t = legPair k g n i j (TensorProduct.comm k g g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.comm_tmul, legPair_tmul_eq_legι_mul_legι, legPair_tmul_eq_legι_mul_legι]
    exact (legι_commute k g n hij.symm a b).eq
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- For a symmetric tensor, `t_{ji} = t_{ij}`. -/
theorem legPair_swap_of_comm_eq (n : ℕ) {i j : Fin n} (hij : i ≠ j) {t : g ⊗[k] g}
    (ht : TensorProduct.comm k g g t = t) : legPair k g n j i t = legPair k g n i j t := by
  rw [legPair_swap_eq_legPair_comm k g n hij, ht]

/-- Leg notation is compatible with moving the tensor factors along an injection of indices:
`(t_{ij})_{e} = t_{e i, e j}`. -/
theorem legs_legPair {m n : ℕ} (e : Fin m ↪ Fin n) (i j : Fin m) (t : g ⊗[k] g) :
    legs k g e (legPair k g m i j t) = legPair k g n (e i) (e j) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [legPair_tmul_eq_legι_mul_legι, legPair_tmul_eq_legι_mul_legι, map_mul, legs_apply_legι,
      legs_apply_legι]
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]

/-- In the third tensor power, `t₂₃` is `t₁₂` of the tensor square moved one step up, and `t₁₂`
is `t₁₂` of the tensor square with `1` in the last factor. -/
theorem legs_legPair_zero_one (t : g ⊗[k] g) :
    legs k g (Fin.succEmb 2) (legPair k g 2 0 1 t) = legPair k g 3 1 2 t ∧
      legs k g Fin.castSuccEmb (legPair k g 2 0 1 t) = legPair k g 3 0 1 t :=
  ⟨legs_legPair k g (Fin.succEmb 2) 0 1 t, legs_legPair k g Fin.castSuccEmb 0 1 t⟩

/-- The coproduct in the first factor: `(Δ ⊗ id)(t) = t₁₃ + t₂₃`. -/
theorem comulAt_zero_legPair (t : g ⊗[k] g) :
    comulAt k g 0 (legPair k g 2 0 1 t) = legPair k g 3 0 2 t + legPair k g 3 1 2 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [legPair_tmul_eq_legι_mul_legι, map_mul, comulAt_zero_legι_zero,
      comulAt_zero_legι_one, add_mul]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel

/-- The coproduct in the second factor: `(id ⊗ Δ)(t) = t₁₂ + t₁₃`. -/
theorem comulAt_one_legPair (t : g ⊗[k] g) :
    comulAt k g 1 (legPair k g 2 0 1 t) = legPair k g 3 0 1 t + legPair k g 3 0 2 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [legPair_tmul_eq_legι_mul_legι, map_mul, comulAt_one_legι_zero,
      comulAt_one_legι_one, mul_add]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    abel

/-- The counit in the first factor kills `t₁₂`. -/
theorem counitAt_zero_legPair (t : g ⊗[k] g) :
    counitAt k g 0 (legPair k g 2 0 1 t) = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [legPair_tmul_eq_legι_mul_legι, map_mul, counitAt_zero_legι_zero, zero_mul]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]

/-- The commutator of the diagonal image of `x` with `t_{ij}` is `(x · t)_{ij}`, where `g` acts
on `g ⊗ g` by `x · (a ⊗ b) = ⁅x, a⁆ ⊗ b + a ⊗ ⁅x, b⁆`. -/
theorem diag_commutator_legPair (n : ℕ) (i j : Fin n) (x : g) (t : g ⊗[k] g) :
    diag k g n x * legPair k g n i j t - legPair k g n i j t * diag k g n x =
      legPair k g n i j ⁅x, t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, legPair_tmul_eq_legι_mul_legι,
      legPair_tmul_eq_legι_mul_legι, legPair_tmul_eq_legι_mul_legι, diag, legSum_apply,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have key : ∀ l : Fin n, legι k g n l x * (legι k g n i a * legι k g n j b) -
        legι k g n i a * legι k g n j b * legι k g n l x =
        (if l = i then legι k g n i ⁅x, a⁆ * legι k g n j b else 0) +
          (if l = j then legι k g n i a * legι k g n j ⁅x, b⁆ else 0) := by
      intro l
      have h1 := legι_commutator k g n l i x a
      have h2 := legι_commutator k g n l j x b
      calc legι k g n l x * (legι k g n i a * legι k g n j b) -
            legι k g n i a * legι k g n j b * legι k g n l x
          = (legι k g n l x * legι k g n i a - legι k g n i a * legι k g n l x) *
              legι k g n j b + legι k g n i a *
              (legι k g n l x * legι k g n j b - legι k g n j b * legι k g n l x) := by
            simp only [sub_mul, mul_sub, mul_assoc]
            abel
        _ = _ := by
            rw [h1, h2]
            split_ifs <;> simp
    simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | add t₁ t₂ h₁ h₂ =>
    rw [lie_add, map_add, map_add, mul_add, add_mul, ← h₁, ← h₂]
    abel

/-- For a `g`-invariant tensor `t`, the element `t_{ij}` commutes with the diagonal copy of `g`:
it lies in the invariants of the `n`-th tensor power. -/
theorem legPair_mem_invariants_of_lie_eq_zero (n : ℕ) (i j : Fin n) {t : g ⊗[k] g}
    (ht : ∀ x : g, ⁅x, t⁆ = 0) : legPair k g n i j t ∈ invariants k g n := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  have h := diag_commutator_legPair k g n i j x t
  rw [ht x, map_zero, sub_eq_zero] at h
  exact h

/-- The element `t₁₂` of the third tensor power commutes with everything in the third factor. -/
theorem legPair_zero_one_commute_legι_two (t : g ⊗[k] g) (x : g) :
    Commute (legPair k g 3 0 1 t) (legι k g 3 2 x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [legPair_tmul_eq_legι_mul_legι]
    exact (legι_commute k g 3 (by decide) a x).mul_left (legι_commute k g 3 (by decide) b x)
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add]
    exact h₁.add_left h₂

/-- The infinitesimal braid relation: for a `g`-invariant tensor `t`, the element `t₁₂` commutes
with `t₁₃ + t₂₃` in the third tensor power. -/
theorem legPair_commute_add_of_lie_eq_zero {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 t + legPair k g 3 1 2 t) := by
  have h12 : ∀ x : g, Commute (legPair k g 3 0 1 t) (legι k g 3 0 x + legι k g 3 1 x) := by
    intro x
    have h := diag_commutator_legPair k g 3 0 1 x t
    rw [ht x, map_zero, sub_eq_zero, diag, legSum_apply, Fin.sum_univ_three] at h
    have h2 := (legPair_zero_one_commute_legι_two k g t x).eq
    have h3 : (legι k g 3 0 x + legι k g 3 1 x) * legPair k g 3 0 1 t =
        legPair k g 3 0 1 t * (legι k g 3 0 x + legι k g 3 1 x) := by
      have h4 : (legι k g 3 0 x + legι k g 3 1 x) * legPair k g 3 0 1 t =
          (legι k g 3 0 x + legι k g 3 1 x + legι k g 3 2 x) * legPair k g 3 0 1 t -
            legι k g 3 2 x * legPair k g 3 0 1 t := by
        rw [add_mul _ (legι k g 3 2 x), add_sub_cancel_right]
      rw [h4, h, ← h2, mul_add _ _ (legι k g 3 2 x), add_sub_cancel_right]
    exact h3.symm
  have key : ∀ s : g ⊗[k] g,
      Commute (legPair k g 3 0 1 t) (legPair k g 3 0 2 s + legPair k g 3 1 2 s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [legPair_tmul_eq_legι_mul_legι, legPair_tmul_eq_legι_mul_legι, ← add_mul]
      exact (h12 a).mul_right (legPair_zero_one_commute_legι_two k g t b)
    | add s₁ s₂ h₁ h₂ =>
      have : legPair k g 3 0 2 (s₁ + s₂) + legPair k g 3 1 2 (s₁ + s₂) =
          (legPair k g 3 0 2 s₁ + legPair k g 3 1 2 s₁) +
            (legPair k g 3 0 2 s₂ + legPair k g 3 1 2 s₂) := by
        rw [map_add, map_add]
        abel
      rw [this]
      exact h₁.add_right h₂
  exact key t

end LegPair

section Character

open scoped TensorProduct

universe u v w

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]
  {R : Type w} [CommRing R] [Algebra k R]

/-- A homomorphism from the tensor power to a commutative algebra, given in each factor by a
linear map on `g` that vanishes on brackets, sends `(a ⊗ b)_{ij}` to the product of the value of
the `i`-th map at `a` and the value of the `j`-th map at `b`. -/
theorem tensorChar_legPair_tmul (n : ℕ) (χ : Fin n → g →ₗ[k] R)
    (hχ : ∀ i, ∀ x y : g, χ i ⁅x, y⁆ = 0) (i j : Fin n) (a b : g) :
    tensorChar n χ hχ (legPair k g n i j (a ⊗ₜ[k] b)) = χ i a * χ j b := by
  simp [legPair, tensorChar_legι]

end Character

section Representation

open scoped TensorProduct

universe u v w

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]
  {M : Type w} [Ring M] [Algebra k M]

/-- In the tensor cube of a representation `ρ` of `g` on an algebra `M`, the element
`(a ⊗ b)₁₂` acts by `a` on the first factor and by `b` on the second, and `(a ⊗ b)₂₃` acts by
`a` on the second factor and by `b` on the third. -/
theorem tensorRep₃_legPair_tmul (ρ : UniversalEnvelopingAlgebra k g →ₐ[k] M) (a b : g) :
    tensorRep₃ ρ (legPair k g 3 0 1 (a ⊗ₜ[k] b)) = ρ (ι k a) ⊗ₜ[k] (ρ (ι k b) ⊗ₜ[k] 1) ∧
      tensorRep₃ ρ (legPair k g 3 1 2 (a ⊗ₜ[k] b)) =
        1 ⊗ₜ[k] (ρ (ι k a) ⊗ₜ[k] ρ (ι k b)) := by
  constructor <;>
    simp [legPair, tensorRep₃_legι_zero, tensorRep₃_legι_one, tensorRep₃_legι_two,
      Algebra.TensorProduct.tmul_mul_tmul]

end Representation

section ExpHalf

open scoped TensorProduct

universe u v

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The series `exp(ℏ t / 2)` starts with `1`. -/
theorem expHalf_coeff_zero (t : g ⊗[k] g) : PowerSeries.coeff 0 (expHalf k g t) = 1 := by
  simp [expHalf]

/-- The coefficient of `ℏ` in `exp(ℏ t / 2)` is `t₁₂ / 2`. -/
theorem expHalf_coeff_one (t : g ⊗[k] g) :
    PowerSeries.coeff 1 (expHalf k g t) = algebraMap ℚ k (1 / 2) • legPair k g 2 0 1 t := by
  simp [expHalf]

/-- The coefficient of `ℏ²` in `exp(ℏ t / 2)` is `t₁₂² / 8`. -/
theorem expHalf_coeff_two (t : g ⊗[k] g) :
    PowerSeries.coeff 2 (expHalf k g t) = algebraMap ℚ k (1 / 8) • legPair k g 2 0 1 t ^ 2 := by
  have h : ((2 : ℚ) ^ 2 * ((Nat.factorial 2 : ℕ) : ℚ))⁻¹ = 1 / 8 := by norm_num
  rw [expHalf, PowerSeries.coeff_mk, h]

/-- For `t = 0` the series `exp(ℏ t / 2)` is `1`. -/
theorem expHalf_zero_eq_one : expHalf k g (0 : g ⊗[k] g) = 1 := by
  ext n
  rcases n with _ | n
  · simp [expHalf]
  · simp [expHalf, PowerSeries.coeff_one]

/-- The recurrence of the exponential series: `(n + 1) c_{n+1} = (t₁₂ / 2) c_n` for the
coefficients `c_n` of `exp(ℏ t / 2)`. -/
theorem succ_nsmul_coeff_succ_expHalf (t : g ⊗[k] g) (n : ℕ) :
    (n + 1) • PowerSeries.coeff (n + 1) (expHalf k g t) =
      algebraMap ℚ k (1 / 2) •
        (legPair k g 2 0 1 t * PowerSeries.coeff n (expHalf k g t)) := by
  have h : ((n + 1 : ℕ) : ℚ) * ((2 : ℚ) ^ (n + 1) * ((Nat.factorial (n + 1) : ℕ) : ℚ))⁻¹ =
      1 / 2 * ((2 : ℚ) ^ n * ((Nat.factorial n : ℕ) : ℚ))⁻¹ := by
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
    have hf : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
    ring
  rw [expHalf, PowerSeries.coeff_mk, PowerSeries.coeff_mk, mul_smul_comm, smul_smul, ← pow_succ',
    ← map_mul, ← h, map_mul, ← smul_smul, ← Nat.cast_smul_eq_nsmul k, map_natCast,
    algebraMap_smul]

/-- The exponential law: if `t₁₂` and `s₁₂` commute, then
`exp(ℏ (t + s) / 2) = exp(ℏ t / 2) exp(ℏ s / 2)`. -/
theorem expHalf_add_of_commute {t s : g ⊗[k] g}
    (h : Commute (legPair k g 2 0 1 t) (legPair k g 2 0 1 s)) :
    expHalf k g (t + s) = expHalf k g t * expHalf k g s := by
  ext n
  rw [PowerSeries.coeff_mul, expHalf, PowerSeries.coeff_mk, map_add, h.add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [expHalf, expHalf, PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_mul_smul_comm,
    ← map_mul, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul]
  congr 2
  have h1 : ((Nat.factorial p.1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : ((Nat.factorial p.2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h4 : ((n.choose p.1 : ℕ) : ℚ) * (Nat.factorial p.1 : ℚ) * (Nat.factorial p.2 : ℚ) =
      (Nat.factorial n : ℚ) := by
    rw [← hp, Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
  rw [← hp, pow_add]
  rw [← hp] at h3 h4
  field_simp
  rw [← h4]

/-- The series `exp(ℏ t / 2)` is invertible, with inverse `exp(-ℏ t / 2)`. -/
theorem expHalf_mul_expHalf_neg (t : g ⊗[k] g) : expHalf k g t * expHalf k g (-t) = 1 := by
  rw [← expHalf_add_of_commute k g (by rw [map_neg]; exact (Commute.refl _).neg_right),
    add_neg_cancel, expHalf_zero_eq_one]

/-- Doubling the tensor squares the series: `exp(ℏ (t + t) / 2) = exp(ℏ t / 2)²`. -/
theorem expHalf_add_self (t : g ⊗[k] g) :
    expHalf k g (t + t) = expHalf k g t * expHalf k g t :=
  expHalf_add_of_commute k g (Commute.refl _)

end ExpHalf

section Twist

open scoped TensorProduct

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- Twisting by `1` changes nothing. -/
theorem twistedAssociator_one_left
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g 1 Φ = Φ := by
  simp [twistedAssociator]

/-- Twisting is additive in the series that is twisted. -/
theorem twistedAssociator_add
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g F (Φ + Ψ) = twistedAssociator k g F Φ + twistedAssociator k g F Ψ := by
  simp only [twistedAssociator, mul_add, add_mul]

/-- The gauge transformation of Drinfeld: for an invertible `F`, twisting by `F⁻¹` gives
`(1 ⊗ F) · (id ⊗ Δ)(F) · Φ · (Δ ⊗ id)(F)⁻¹ · (F ⊗ 1)⁻¹`. -/
theorem twistedAssociator_inv_eq
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g F⁻¹ Φ =
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom F.val *
        PowerSeries.map (comulAt k g 1).toRingHom F.val * Φ *
        (Units.map (PowerSeries.map (comulAt k g (0 : Fin 2)).toRingHom :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
              PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) F)⁻¹.val *
        (Units.map (PowerSeries.map
            (legs k g (Fin.castSuccEmb : Fin 2 ↪ Fin 3)).toRingHom :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
              PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) F)⁻¹.val := by
  rw [twistedAssociator, inv_inv, ← map_inv, ← map_inv]
  rfl

/-- The first-order term of the twist of the trivial series `1`: if `J = 1 + ℏ j + ⋯`, then
`twistedAssociator J 1 = 1 + ℏ ((Δ ⊗ id) j + j₁₂ - j₂₃ - (id ⊗ Δ) j) + ⋯`. -/
theorem coeff_one_twistedAssociator_one
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : PowerSeries.constantCoeff J.val = 1) :
    PowerSeries.coeff 1 (twistedAssociator k g J 1) =
      comulAt k g 0 (PowerSeries.coeff 1 J.val) +
        legs k g Fin.castSuccEmb (PowerSeries.coeff 1 J.val) -
        legs k g (Fin.succEmb 2) (PowerSeries.coeff 1 J.val) -
        comulAt k g 1 (PowerSeries.coeff 1 J.val) := by
  have hG := PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one J hJ
  have hG1 := PowerSeries.coeff_one_inv_of_constantCoeff_eq_one J hJ
  have c : ∀ (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
      (P : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      PowerSeries.constantCoeff P = 1 →
        PowerSeries.constantCoeff (PowerSeries.map φ.toRingHom P) = 1 := by
    intro φ P hP
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hP]
    exact map_one φ
  rw [twistedAssociator, mul_one,
    PowerSeries.coeff_one_mul_of_constantCoeff_eq_one _ (c _ _ hJ),
    PowerSeries.coeff_one_mul_of_constantCoeff_eq_one _ (c _ _ hJ),
    PowerSeries.coeff_one_mul_of_constantCoeff_eq_one (c _ _ hG) (c _ _ hG),
    PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map,
    hG1]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg]
    abel
  · rw [map_mul, c _ _ hG, c _ _ hG, mul_one]
  · rw [map_mul, map_mul, c _ _ hG, c _ _ hG, c _ _ hJ, mul_one, mul_one]

/-- A value of the first-order term: if `J = 1 + ℏ (a ⊗ 1) + ⋯` with `a` in `g`, then
`twistedAssociator J 1 = 1 + ℏ (a ⊗ 1 ⊗ 1) + ⋯`. -/
theorem coeff_one_twistedAssociator_one_of_coeff_one_eq_legι
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : PowerSeries.constantCoeff J.val = 1) (a : g)
    (hJ1 : PowerSeries.coeff 1 J.val = legι k g 2 0 a) :
    PowerSeries.coeff 1 (twistedAssociator k g J 1) = legι k g 3 0 a := by
  rw [coeff_one_twistedAssociator_one k g J hJ, hJ1, legs_apply_legι, legs_apply_legι,
      comulAt_one_legι_zero,
    comulAt_zero_legι_zero]
  have h1 : (Fin.succEmb 2) (0 : Fin 2) = (1 : Fin 3) := rfl
  have h2 : (Fin.castSuccEmb : Fin 2 ↪ Fin 3) (0 : Fin 2) = (0 : Fin 3) := rfl
  rw [h1, h2]
  abel

end Twist

section Examples

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

/-- In the abelian Lie algebra `ℚ × ℚ` the tensor `e₁ ⊗ e₂` is not symmetric, and its two
placements in the tensor square of the enveloping algebra differ: `t₂₁ ≠ t₁₂`. -/
theorem legPair_swap_ne :
    legPair ℚ (ℚ × ℚ) 2 1 0 (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) ≠
      legPair ℚ (ℚ × ℚ) 2 0 1 (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) := by
  intro h
  have hχ : ∀ i : Fin 2, ∀ x y : ℚ × ℚ,
      (![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ] i) ⁅x, y⁆ = 0 := by
    intro i x y
    rw [Ring.lie_def, mul_comm, sub_self, map_zero]
  have h2 := congrArg (tensorChar 2 ![LinearMap.fst ℚ ℚ ℚ, LinearMap.snd ℚ ℚ ℚ] hχ) h
  rw [tensorChar_legPair_tmul, tensorChar_legPair_tmul] at h2
  simp at h2

/-- The Casimir tensor `∑ E_{ij} ⊗ E_{ji}` of `𝔤𝔩₂` gives a non-zero element `t₁₂` of the tensor
square of the enveloping algebra: the trace in both factors sends it to `2`. -/
theorem legPair_gl_two_ne_zero :
    legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 1
      (∑ i : Fin 2, ∑ j : Fin 2,
        Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) ≠ 0 := by
  intro h
  have hχ : ∀ _ : Fin 2, ∀ x y : Matrix (Fin 2) (Fin 2) ℚ,
      Matrix.traceLinearMap (Fin 2) ℚ ℚ ⁅x, y⁆ = 0 := by
    intro _ x y
    rw [Ring.lie_def, map_sub, Matrix.traceLinearMap_apply, Matrix.traceLinearMap_apply,
      Matrix.trace_mul_comm, sub_self]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h
  have h2 := congrArg (tensorChar 2 (fun _ => Matrix.traceLinearMap (Fin 2) ℚ ℚ) hχ) h
  simp only [map_add, tensorChar_legPair_tmul, map_zero, Matrix.traceLinearMap_apply,
    Matrix.trace_single_eq_same,
    Matrix.trace_single_eq_of_ne (0 : Fin 2) 1 (1 : ℚ) (by decide),
    Matrix.trace_single_eq_of_ne (1 : Fin 2) 0 (1 : ℚ) (by decide)] at h2
  norm_num at h2

/-- For the Casimir tensor `∑ E_{ij} ⊗ E_{ji}` of `𝔤𝔩₂` the elements `t₁₂` and `t₂₃` of the third
tensor power of the enveloping algebra do not commute: on the tensor cube of the defining
representation they act as the exchange of the first two, respectively the last two, tensor
factors. -/
theorem legPair_gl_two_not_commute :
    ¬ Commute
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
        (∑ i : Fin 2, ∑ j : Fin 2,
          Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)))
      (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
        (∑ i : Fin 2, ∑ j : Fin 2,
          Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))) := by
  intro h
  have h01 : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ,
      tensorRep₃ (lift ℚ (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
        (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1 (a ⊗ₜ[ℚ] b)) = a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] 1) := by
    intro a b
    simpa using (tensorRep₃_legPair_tmul ℚ (Matrix (Fin 2) (Fin 2) ℚ) (lift ℚ LieHom.id) a b).1
  have h12 : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ,
      tensorRep₃ (lift ℚ (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
        (legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2 (a ⊗ₜ[ℚ] b)) = 1 ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b) := by
    intro a b
    simpa using (tensorRep₃_legPair_tmul ℚ (Matrix (Fin 2) (Fin 2) ℚ) (lift ℚ LieHom.id) a b).2
  have h2 := congrArg
    (fun z => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 1 1)
        (Matrix.entryLinearMap ℚ ℚ 1 0)))
      (tensorRep₃ (lift ℚ
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) z)) h.eq
  simp only [Fin.sum_univ_two, map_add, map_mul, h01, h12, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, Matrix.entryLinearMap_apply] at h2
  simp [Matrix.mul_apply, Matrix.single_apply] at h2

/-- Twisting the trivial series `1` can give a series that is not `1`: over the one-dimensional
Lie algebra `ℚ` there is an invertible `F` with constant coefficient `1` for which the
coefficient of `ℏ` in `twistedAssociator F 1` does not vanish. -/
theorem exists_coeff_one_twistedAssociator_one_ne_zero :
    ∃ F : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ))ˣ,
      PowerSeries.constantCoeff F.val = 1 ∧ PowerSeries.coeff 1 (twistedAssociator ℚ ℚ F 1) ≠ 0 :=
          by
  obtain ⟨F, hF, hF1⟩ := PowerSeries.exists_unit_coeff_one_eq (legι ℚ ℚ 2 0 (1 : ℚ))
  refine ⟨F, hF, fun h => ?_⟩
  rw [coeff_one_twistedAssociator_one_of_coeff_one_eq_legι ℚ ℚ F hF 1 hF1] at h
  have hχ : ∀ _ : Fin 3, ∀ x y : ℚ, (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ⁅x, y⁆ = 0 := by
    intro _ x y
    rw [Ring.lie_def, mul_comm, sub_self, map_zero]
  have h2 := congrArg (tensorChar 3 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) hχ) h
  rw [tensorChar_legι, map_zero] at h2
  exact one_ne_zero h2

/-- Without the counit conditions of a twist, twisting does not keep the counit conditions of
the series: over the one-dimensional Lie algebra `ℚ` there is an invertible `F` with constant
coefficient `1` that the counit applied in the second factor does not send to `1`, and the
counit applied in the middle factor does not send `twistedAssociator F 1` to `1`. -/
theorem exists_map_counitAt_twistedAssociator_one_ne_one :
    ∃ F : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ))ˣ,
      PowerSeries.constantCoeff F.val = 1 ∧
      PowerSeries.map (counitAt ℚ ℚ 1).toRingHom
        (F : PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) ≠ 1 ∧
      PowerSeries.map (counitAt ℚ ℚ 1).toRingHom (twistedAssociator ℚ ℚ F 1) ≠ 1 := by
  obtain ⟨F, hF, hF1⟩ := PowerSeries.exists_unit_coeff_one_eq (legι ℚ ℚ 2 0 (1 : ℚ))
  have hχ : ∀ n : ℕ, ∀ _ : Fin n, ∀ x y : ℚ, (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ⁅x, y⁆ = 0 := by
    intro _ _ x y
    rw [Ring.lie_def, mul_comm, sub_self, map_zero]
  refine ⟨F, hF, fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (PowerSeries.coeff 1) h
    rw [PowerSeries.coeff_map, hF1, PowerSeries.coeff_one, if_neg one_ne_zero] at h1
    have h2 : counitAt ℚ ℚ (1 : Fin 2) (legι ℚ ℚ 2 ((1 : Fin 2).succAbove 0) (1 : ℚ)) =
        legι ℚ ℚ 1 0 (1 : ℚ) := counitAt_legι_succAbove ℚ ℚ 1 0 1
    have h3 := congrArg (tensorChar 1 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (hχ 1))
      (h2.symm.trans h1)
    rw [tensorChar_legι, map_zero] at h3
    exact one_ne_zero h3
  · have h1 := congrArg (PowerSeries.coeff 1) h
    rw [PowerSeries.coeff_map, coeff_one_twistedAssociator_one_of_coeff_one_eq_legι ℚ ℚ F hF 1 hF1,
      PowerSeries.coeff_one, if_neg one_ne_zero] at h1
    have h2 : counitAt ℚ ℚ (1 : Fin 3) (legι ℚ ℚ 3 ((1 : Fin 3).succAbove 0) (1 : ℚ)) =
        legι ℚ ℚ 2 0 (1 : ℚ) := counitAt_legι_succAbove ℚ ℚ 1 0 1
    have h3 := congrArg (tensorChar 2 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) (hχ 2))
      (h2.symm.trans h1)
    rw [tensorChar_legι, map_zero] at h3
    exact one_ne_zero h3

/-- Over the one-dimensional Lie algebra `ℚ` and for `t = 1 ⊗ 1`, the homomorphism to `ℚ` that
sends the generator to `1` in both factors carries `exp(ℏ t / 2)` to the exponential series
`∑ ℏⁿ / (2ⁿ n!)`. -/
theorem map_tensorChar_expHalf :
    PowerSeries.map
        (tensorChar 2 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
          (fun _ x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero]) :
          (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ) →ₐ[ℚ] ℚ).toRingHom
        (expHalf ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) =
      PowerSeries.mk fun n => ((2 : ℚ) ^ n * (n.factorial : ℚ))⁻¹ := by
  ext n
  simp [expHalf, legPair, tensorChar_legι]

end Examples

section QuasiHopf

open scoped TensorProduct

universe u

variable (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type u) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- For an invariant tensor `t` the coefficients of `R = exp(ℏ t / 2)` commute with the diagonal
copy of `g`: `R Δ(x) = Δ(x) R` for `x` in `g`. -/
theorem coeff_expHalf_mem_invariants_of_lie_eq_zero {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (n : ℕ) : PowerSeries.coeff n (expHalf k g t) ∈ invariants k g 2 :=
  coeff_expHalf_mem_invariants k g ht n

/-- For a symmetric tensor `t` the exchange of the two factors fixes `R = exp(ℏ t / 2)`:
`R₂₁ = R`. -/
theorem map_legs_swap_expHalf_of_comm_eq {t : g ⊗[k] g}
    (ht : TensorProduct.comm k g g t = t) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
      (expHalf k g t) = expHalf k g t := by
  rw [map_legs_expHalf]
  exact congrArg (PowerSeries.halfExp k) (legPair_swap_of_comm_eq k g 2 (by decide) ht)

/-- For a symmetric invariant tensor `t` there is an invariant series `Φ` in `U(g)^{⊗ 3}[[ℏ]]`
with constant term `1` that satisfies the pentagon relation and, with `R = exp(ℏ t / 2)`, the
hexagon relation `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂`, where `Φ^{231}` has the first
factor of `Φ` in the second place, the second in the third place and the third in the first
place, and `Φ^{213}` is `Φ` with its first two factors exchanged. -/
theorem exists_pentagon_hexagon_expHalf {t : g ⊗[k] g}
    (ht : LieAlgebra.IsSymmInvariantTensor k t) :
    ∃ Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
      PowerSeries.coeff 0 Φ = 1 ∧ (∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3) ∧
      PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
        PowerSeries.map (comulAt k g 2).toRingHom Φ *
          PowerSeries.map (comulAt k g 0).toRingHom Φ ∧
      PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom Φ *
          PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
        PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
          PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  have h := LieAlgebra.isAlgAssociator_ratAssociator k g ht
  have e₁ : legs k g (finRotate 3).toEmbedding =
      tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  have e₂ : legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  refine ⟨_, h.coeff_zero, h.invariant, h.pentagon, ?_⟩
  rw [e₁, e₂]
  exact h.hexagon

omit [Algebra ℚ k] in
/-- Twisting by the inverse of an invertible series with invariant coefficients undoes twisting
by the series. -/
theorem twistedAssociator_inv_twistedAssociator
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : ∀ n, PowerSeries.coeff n
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g J⁻¹ (twistedAssociator k g J Φ) = Φ := by
  have h := twistedAssociator_mul k g J J⁻¹ (coeff_inv_mem_invariantsOn k g hJ) Φ
  rw [inv_inv, mul_inv_cancel, inv_one, twistedAssociator_one] at h
  exact h.symm

omit [Algebra ℚ k] in
/-- The twist of the series `1` by an invertible series with invariant coefficients satisfies
the pentagon relation. -/
theorem pentagon_twistedAssociator_one
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : ∀ n, PowerSeries.coeff n
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom (twistedAssociator k g J 1) *
        PowerSeries.map (comulAt k g 1).toRingHom (twistedAssociator k g J 1) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (twistedAssociator k g J 1) =
      PowerSeries.map (comulAt k g 2).toRingHom (twistedAssociator k g J 1) *
        PowerSeries.map (comulAt k g 0).toRingHom (twistedAssociator k g J 1) := by
  have h := pentagon_twistedAssociator k g J⁻¹ (coeff_inv_mem_invariantsOn k g hJ) (Φ := 1)
      (fun n => ?_)
    (by simp)
  · rwa [inv_inv] at h
  · rw [PowerSeries.coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

omit [Algebra ℚ k] in
/-- The counit applied in the middle factor sends the twist of the series `1` by an invertible
series `J` to `1`, when the counit applied in either factor sends `J` to `1`. -/
theorem map_counitAt_one_twistedAssociator_one
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) :
    PowerSeries.map (counitAt k g 1).toRingHom (twistedAssociator k g J 1) = 1 := by
  have hJ' : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      ((J⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := fun i => by
    have h := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := J)
      (v := 1) (by rw [hJ i, Units.val_one])
    rw [h, inv_one, Units.val_one]
  have h := map_counitAt_twistedAssociator k g J⁻¹ hJ' (fun _ => map_one _) 1
  rwa [inv_inv] at h

omit [Algebra ℚ k] in
/-- With the counit conditions of a twist, twisting keeps the counit conditions of the series:
if the counit applied in either factor sends `J` to `1` and the counit applied in each of the
three factors sends `Φ` to `1`, then the counit applied in each factor sends
`twistedAssociator J Φ` to `1`. -/
theorem map_counitAt_twistedAssociator_eq_one
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : ∀ i : Fin 3, PowerSeries.map (counitAt k g i).toRingHom Φ = 1) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom (twistedAssociator k g J Φ) = 1 := by
  have hJ' : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      ((J⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := fun i => by
    have h := PowerSeries.map_inv_eq_of_map_eq (counitAt k g i).toRingHom (u := J)
      (v := 1) (by rw [hJ i, Units.val_one])
    rw [h, inv_one, Units.val_one]
  have h := map_counitAt_twistedAssociator k g J⁻¹ hJ' hΦ i
  rwa [inv_inv] at h

omit [Algebra ℚ k] in
/-- The twisted coproduct `Δ_J(a) = J⁻¹ · Δ(a) · J` is quasi-coassociative with the twisted
series: if `(id ⊗ Δ)(Δ(a)) · Φ = Φ · (Δ ⊗ id)(Δ(a))`, then
`(id ⊗ Δ_J)(Δ_J(a)) · twistedAssociator J Φ = twistedAssociator J Φ · (Δ_J ⊗ id)(Δ_J(a))`, where
`(id ⊗ Δ_J)(X) = J₂₃⁻¹ · (id ⊗ Δ)(X) · J₂₃` and `(Δ_J ⊗ id)(X) = J₁₂⁻¹ · (Δ ⊗ id)(X) · J₁₂`. -/
theorem twistedAssociator_quasi_coassoc
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (a : UniversalEnvelopingAlgebra k g)
    (hΦ : PowerSeries.C (comulAt k g 1 (comul k g a)) * Φ =
      Φ * PowerSeries.C (comulAt k g 0 (comul k g a))) :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (J⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (comulAt k g 1).toRingHom
          ((J⁻¹ : (PowerSeries _)ˣ).val * PowerSeries.C (comul k g a) *
            (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J *
        twistedAssociator k g J Φ =
      twistedAssociator k g J Φ *
        (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (J⁻¹ : (PowerSeries _)ˣ) *
          PowerSeries.map (comulAt k g 0).toRingHom
            ((J⁻¹ : (PowerSeries _)ˣ).val * PowerSeries.C (comul k g a) *
              (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J) := by
  have c : ∀ φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g),
      PowerSeries.map φ J * PowerSeries.map φ (J⁻¹ : (PowerSeries _)ˣ) = 1 := fun φ => by
    rw [← map_mul, Units.mul_inv, map_one]
  unfold twistedAssociator
  simp only [map_mul, PowerSeries.map_C]
  set A := PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set A' := PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
    ((J⁻¹ : (PowerSeries _)ˣ) : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set B := PowerSeries.map (comulAt k g 1).toRingHom
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set B' := PowerSeries.map (comulAt k g 1).toRingHom
    ((J⁻¹ : (PowerSeries _)ˣ) : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set D := PowerSeries.map (comulAt k g 0).toRingHom
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set D' := PowerSeries.map (comulAt k g 0).toRingHom
    ((J⁻¹ : (PowerSeries _)ˣ) : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set E := PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
    (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  set E' := PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
    ((J⁻¹ : (PowerSeries _)ˣ) : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  have hA : A * A' = 1 := c _
  have hB : B * B' = 1 := c _
  have hD : D * D' = 1 := c _
  have hE : E * E' = 1 := c _
  change A' * (B' * PowerSeries.C (comulAt k g 1 (comul k g a)) * B) * A *
      (A' * B' * Φ * D * E) =
    A' * B' * Φ * D * E * (E' * (D' * PowerSeries.C (comulAt k g 0 (comul k g a)) * D) * E)
  calc A' * (B' * PowerSeries.C (comulAt k g 1 (comul k g a)) * B) * A * (A' * B' * Φ * D * E)
      = A' * B' * PowerSeries.C (comulAt k g 1 (comul k g a)) * (B * ((A * A') * B')) * Φ *
          D * E := by noncomm_ring
    _ = A' * B' * (PowerSeries.C (comulAt k g 1 (comul k g a)) * Φ) * D * E := by
        rw [hA, one_mul, hB]; noncomm_ring
    _ = A' * B' * Φ * (D * ((E * E') * D')) * PowerSeries.C (comulAt k g 0 (comul k g a)) *
          D * E := by
        rw [hΦ, hE, one_mul, hD]; noncomm_ring
    _ = _ := by noncomm_ring

omit [Algebra ℚ k] in
/-- Every element of `U(g)` has the same image under `(id ⊗ Δ) ∘ Δ` and `(Δ ⊗ id) ∘ Δ`, and
this image commutes with the invariants of `U(g)^{⊗ 3}`. -/
theorem comulAt_comul_commute_of_mem_invariants (a : UniversalEnvelopingAlgebra k g)
    {x : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g} (hx : x ∈ invariants k g 3) :
    comulAt k g 1 (comul k g a) * x = x * comulAt k g 0 (comul k g a) := by
  have h0 : comulAt k g 0 (comul k g a) = comulAt k g 1 (comul k g a) :=
    DFunLike.congr_fun (comulAt_zero_comp_comul k g) a
  have h1 : (comulAt k g 1).comp (comul k g) = lift k (diag k g 3) := by
    apply hom_ext
    refine LieHom.ext fun y => ?_
    change comulAt k g 1 (comul k g (ι k y)) = lift k (diag k g 3) (ι k y)
    rw [← diag_two, comulAt_diag, lift_ι_apply]
  have h2 : comulAt k g 1 (comul k g a) = lift k (diag k g 3) a := DFunLike.congr_fun h1 a
  rw [h0, h2]
  have := lift_mem_of_forall_mem (diag k g 3) (Subalgebra.centralizer k {x}) (fun y => by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact ((mem_invariants_iff k g 3 x).mp hx y).symm) a
  rw [Subalgebra.mem_centralizer_iff] at this
  exact (this x rfl).symm

omit [Algebra ℚ k] in
/-- For a series `Φ` with invariant coefficients, the twisted coproduct `Δ_J(a) = J⁻¹ · Δ(a) · J`
and the twisted series satisfy the quasi-coassociativity relation
`(id ⊗ Δ_J)(Δ_J(a)) · twistedAssociator J Φ = twistedAssociator J Φ · (Δ_J ⊗ id)(Δ_J(a))` for every
`a` in `U(g)`. -/
theorem twistedAssociator_quasi_coassoc_of_invariant
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3)
    (a : UniversalEnvelopingAlgebra k g) :
    PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (J⁻¹ : (PowerSeries _)ˣ) *
        PowerSeries.map (comulAt k g 1).toRingHom
          ((J⁻¹ : (PowerSeries _)ˣ).val * PowerSeries.C (comul k g a) *
            (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom J *
        twistedAssociator k g J Φ =
      twistedAssociator k g J Φ *
        (PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (J⁻¹ : (PowerSeries _)ˣ) *
          PowerSeries.map (comulAt k g 0).toRingHom
            ((J⁻¹ : (PowerSeries _)ˣ).val * PowerSeries.C (comul k g a) *
              (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
          PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom J) := by
  refine twistedAssociator_quasi_coassoc k g J Φ a ?_
  ext n
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
  exact comulAt_comul_commute_of_mem_invariants k g a (hΦ n)

end QuasiHopf

section CounitTwist

open scoped TensorProduct

universe u

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The series `exp(ℏ t / 2)` is a twist: the counit applied in either factor sends it to `1`. -/
theorem map_counitAt_expHalf_eq_one [Algebra ℚ k] (t : g ⊗[k] g) (i : Fin 2) :
    PowerSeries.map (counitAt k g i).toRingHom (expHalf k g t) = 1 := by
  have h : counitAt k g i (legPair k g 2 0 1 t) = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [legPair_tmul_eq_legι_mul_legι, map_mul]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [counitAt_legι_self k g (0 : Fin 2) a, zero_mul]
      · rw [counitAt_legι_self k g (1 : Fin 2) b, mul_zero]
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  rw [expHalf_eq_halfExp, PowerSeries.map_halfExp, h, PowerSeries.halfExp_zero]

/-- The twist by the bicharacter `exp(ℏ t / 2)`: it is invertible, both counits send it to `1`,
and for an abelian Lie algebra it twists the trivial series to itself, as
`(id ⊗ Δ)(J) J₂₃ = (Δ ⊗ id)(J) J₁₂` then holds. -/
theorem exists_twist_expHalf [Algebra ℚ k] [IsLieAbelian g] (t : g ⊗[k] g) :
    ∃ J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = expHalf k g t ∧
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
      twistedAssociator k g J 1 = 1 := by
  refine ⟨⟨_, _, expHalf_mul_neg k g t, expHalf_neg_mul k g t⟩, rfl,
    map_counitAt_expHalf_eq_one k g t, ?_⟩
  rw [twistedAssociator]
  simp only [Units.inv_mk, mul_one, expHalf_eq_halfExp, PowerSeries.map_halfExp,
    map_neg, comulAt_zero_legPair, comulAt_one_legPair, legs_legPair]
  rw [← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _),
    ← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _),
    ← PowerSeries.halfExp_add k (commute_of_isLieAbelian _ _)]
  refine (congrArg (PowerSeries.halfExp k) ?_).trans (PowerSeries.halfExp_zero k)
  change -legPair k g 3 1 2 t + -(legPair k g 3 0 1 t + legPair k g 3 0 2 t) +
    (legPair k g 3 0 2 t + legPair k g 3 1 2 t) + legPair k g 3 0 1 t = 0
  abel

/-- A twist with a non-trivial value: for `a` and `b` in an abelian Lie algebra the series
`J = 1 + ℏ a² ⊗ b` is sent to `1` by both counits, and the coefficient of `ℏ` of the twist of the
trivial series by it is `2 a ⊗ a ⊗ b`, that is `(Δ ⊗ id) j + j₁₂ - j₂₃ - (id ⊗ Δ) j` for
`j = a² ⊗ b`. -/
theorem exists_twist_sq [IsLieAbelian g] (a b : g) :
    ∃ J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
        (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
      PowerSeries.coeff 1 (twistedAssociator k g J 1) =
        2 • (legι k g 3 0 a * legι k g 3 1 a * legι k g 3 2 b) := by
  have hu : IsUnit (1 + PowerSeries.X * PowerSeries.C
      (legι k g 2 0 a * legι k g 2 0 a * legι k g 2 1 b) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine ⟨hu.unit, fun i => ?_, ?_⟩
  · rw [hu.unit_spec, map_add, map_one, map_mul, PowerSeries.map_X, PowerSeries.map_C]
    have h : counitAt k g i (legι k g 2 0 a * legι k g 2 0 a * legι k g 2 1 b) = 0 := by
      rw [map_mul, map_mul]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [counitAt_legι_self k g (0 : Fin 2) a, zero_mul, zero_mul]
      · rw [counitAt_legι_self k g (1 : Fin 2) b, mul_zero]
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h, map_zero, mul_zero, add_zero]
  · have h0 : PowerSeries.constantCoeff hu.unit.val = 1 := by
      rw [hu.unit_spec]
      simp
    have h1 : PowerSeries.coeff 1 hu.unit.val =
        legι k g 2 0 a * legι k g 2 0 a * legι k g 2 1 b := by
      rw [hu.unit_spec]
      simp
    rw [coeff_one_twistedAssociator_one k g _ h0, h1]
    simp only [map_mul, legs_apply_legι, comulAt_zero_legι_zero, comulAt_zero_legι_one,
      comulAt_one_legι_zero, comulAt_one_legι_one]
    have c : Commute (legι k g 3 1 a) (legι k g 3 0 a) := legι_commute k g 3 (by decide) a a
    change (legι k g 3 0 a + legι k g 3 1 a) * (legι k g 3 0 a + legι k g 3 1 a) *
          legι k g 3 2 b + legι k g 3 0 a * legι k g 3 0 a * legι k g 3 1 b -
        legι k g 3 1 a * legι k g 3 1 a * legι k g 3 2 b -
        legι k g 3 0 a * legι k g 3 0 a * (legι k g 3 1 b + legι k g 3 2 b) = _
    simp only [add_mul, mul_add, c.eq, two_nsmul]
    abel

/-- The value `2 a ⊗ a ⊗ b` is not zero: over the one-dimensional Lie algebra `ℚ` with
`a = b = 1` there is a twist, with both counit conditions, of which the twist of the trivial
series has a coefficient of `ℏ` that is not zero. -/
theorem exists_twist_sq_rat_ne_zero :
    ∃ J : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ))ˣ,
      (∀ i : Fin 2, PowerSeries.map (counitAt ℚ ℚ i).toRingHom
        (J : PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ ℚ)) = 1) ∧
      PowerSeries.coeff 1 (twistedAssociator ℚ ℚ J 1) ≠ 0 := by
  have : IsLieAbelian ℚ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  obtain ⟨J, hJ, h1⟩ := exists_twist_sq ℚ ℚ (1 : ℚ) 1
  refine ⟨J, hJ, fun h => ?_⟩
  have h2 := congrArg (tensorChar 3 (fun _ => (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
    (fun _ x y => by rw [Ring.lie_def, mul_comm, sub_self, map_zero])) (h1.symm.trans h)
  simp [tensorChar_legι] at h2
  rw [map_ofNat] at h2
  norm_num at h2

/-- The element of the tensor power that an element of `U(g)` gives in one factor commutes with
every element supported in the other factors. -/
theorem commute_single_legs {m n : ℕ} (e : Fin m ↪ Fin n) {i : Fin n} (hi : ∀ j, e j ≠ i)
    (a : UniversalEnvelopingAlgebra k g) (y : ⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g) :
    Commute (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i a) (legs k g e y) := by
  have h := tensorPower_algHom_mem (legs k g e) (Subalgebra.centralizer k
    {PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i a}) (fun j x => by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ rfl
    rw [legs_apply_legι, legι_apply]
    exact (single_commute k g n (hi j).symm a (ι k x)).eq) y
  rw [Subalgebra.mem_centralizer_iff] at h
  exact h _ rfl

/-- Series commute when their coefficients do. -/
theorem commute_map_map {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    (f : A →+* C) (h : B →+* C) (hc : ∀ a b, Commute (f a) (h b)) (p : PowerSeries A)
    (q : PowerSeries B) : Commute (PowerSeries.map f p) (PowerSeries.map h q) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [PowerSeries.coeff_map]
  exact (hc _ _).eq

/-- The series of a gauge transformation: `v` placed in the factor `i` of the `n`-th tensor
power. -/
noncomputable def gaugeAt (n : ℕ) (i : Fin n) :
    (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ →*
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ :=
  Units.map (PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i).toRingHom).toMonoidHom

/-- A homomorphism of tensor powers moves the series `v` placed by `f'` to `v` placed by the
composite. -/
theorem unitsMap_map_comp {R A B C : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Semiring C] [Algebra R A] [Algebra R B] [Algebra R C] {x : B →ₐ[R] C} {f' : A →ₐ[R] B}
    {f : A →ₐ[R] C} (e : x.comp f' = f) (v : (PowerSeries A)ˣ) :
    Units.map (PowerSeries.map x.toRingHom).toMonoidHom
        (Units.map (PowerSeries.map f'.toRingHom).toMonoidHom v) =
      Units.map (PowerSeries.map f.toRingHom).toMonoidHom v := by
  subst e
  ext n
  simp

/-- The two group identities behind gauge equivalence, `a`, `b`, `c` standing for the copies of
`v`, `p`, `q` for `Δ(v)` in the last two and in the first two factors, `d` for the iterated
coproduct of `v`, and `x`, `y`, `z`, `t` for the four images of the twist. -/
theorem gauge_identity {G : Type*} [Group G] (a b c p q d x y z t : G) (hap : Commute a p)
    (hax : Commute a x) (habc : Commute a (b * c)) (hct : Commute c t) :
    (p * x * (b * c)⁻¹)⁻¹ * (d * y * (a * p)⁻¹)⁻¹ = a * (b * c) * x⁻¹ * y⁻¹ * d⁻¹ ∧
      d * z * (q * c)⁻¹ * (q * t * (a * b)⁻¹) = d * z * t * (a * (b * c))⁻¹ := by
  constructor
  · calc (p * x * (b * c)⁻¹)⁻¹ * (d * y * (a * p)⁻¹)⁻¹
        = b * c * x⁻¹ * (p⁻¹ * a) * p * (y⁻¹ * d⁻¹) := by
          simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = b * c * (x⁻¹ * a) * (y⁻¹ * d⁻¹) := by
          rw [← hap.inv_right.eq]
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = b * c * a * x⁻¹ * (y⁻¹ * d⁻¹) := by
          rw [← hax.inv_right.eq]
          simp only [mul_assoc]
      _ = _ := by
          rw [← habc.eq]
          simp only [mul_assoc]
  · calc d * z * (q * c)⁻¹ * (q * t * (a * b)⁻¹)
        = d * z * (c⁻¹ * t) * (a * b)⁻¹ := by
          simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      _ = d * z * t * ((a * b) * c)⁻¹ := by
          rw [hct.inv_left.eq, mul_inv_rev (a * b) c]
          simp only [mul_assoc]
      _ = _ := by rw [mul_assoc a b c]

/-- The images of the gauge series under the coproduct in one factor and under leg notation. -/
theorem gaugeAt_images (v : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ) :
    let F := fun x : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
        ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g =>
      Units.map (PowerSeries.map x.toRingHom).toMonoidHom
    let Δv := Units.map (PowerSeries.map (comul k g).toRingHom).toMonoidHom v
    F (legs k g (Fin.succEmb 2)) (gaugeAt k g 2 0 v) = gaugeAt k g 3 1 v ∧
      F (legs k g (Fin.succEmb 2)) (gaugeAt k g 2 1 v) = gaugeAt k g 3 2 v ∧
      F (legs k g Fin.castSuccEmb) (gaugeAt k g 2 0 v) = gaugeAt k g 3 0 v ∧
      F (legs k g Fin.castSuccEmb) (gaugeAt k g 2 1 v) = gaugeAt k g 3 1 v ∧
      F (comulAt k g 1) (gaugeAt k g 2 0 v) = gaugeAt k g 3 0 v ∧
      F (comulAt k g 0) (gaugeAt k g 2 1 v) = gaugeAt k g 3 2 v ∧
      F (comulAt k g 1) (gaugeAt k g 2 1 v) = F (legs k g (Fin.succEmb 2)) Δv ∧
      F (comulAt k g 0) (gaugeAt k g 2 0 v) = F (legs k g Fin.castSuccEmb) Δv ∧
      F (comulAt k g 0) Δv = F (comulAt k g 1) Δv := by
  intro F Δv
  have hs : ∀ (e : Fin 2 ↪ Fin 3) (i : Fin 2) (j : Fin 3), e i = j →
      (legs k g e).comp (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) i) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) j := fun e i j h =>
    h ▸ AlgHom.ext (legs_singleAlgHom k g e i)
  refine ⟨unitsMap_map_comp (hs _ _ _ rfl) v, unitsMap_map_comp (hs _ _ _ rfl) v,
    unitsMap_map_comp (hs _ _ _ rfl) v, unitsMap_map_comp (hs _ _ _ rfl) v, ?_, ?_, ?_, ?_, ?_⟩
  · refine unitsMap_map_comp ?_ v
    exact hom_ext (R := k) (L := g) (LieHom.ext fun x => comulAt_one_legι_zero k g x)
  · refine unitsMap_map_comp ?_ v
    exact hom_ext (R := k) (L := g) (LieHom.ext fun x => comulAt_zero_legι_one k g x)
  · refine (unitsMap_map_comp (f := (legs k g (Fin.succEmb 2)).comp (comul k g)) ?_ v).trans
      (unitsMap_map_comp rfl v).symm
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g 1 (legι k g 2 1 x) = legs k g (Fin.succEmb 2) (comul k g (ι k x))
    rw [comulAt_one_legι_one, comul_ι, map_add, legs_apply_legι, legs_apply_legι]
    rfl
  · refine (unitsMap_map_comp (f := (legs k g Fin.castSuccEmb).comp (comul k g)) ?_ v).trans
      (unitsMap_map_comp rfl v).symm
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change comulAt k g 0 (legι k g 2 0 x) = legs k g Fin.castSuccEmb (comul k g (ι k x))
    rw [comulAt_zero_legι_zero, comul_ι, map_add, legs_apply_legι, legs_apply_legι]
    rfl
  · exact (unitsMap_map_comp (comulAt_zero_comp_comul k g) v).trans
      (unitsMap_map_comp rfl v).symm

/-- Gauge equivalence: if two twists differ by a gauge transformation, `J₂ = Δ(v) J₁ (v ⊗ v)⁻¹`
for an invertible series `v` in `U(g)[[ℏ]]`, their twists of an invariant series are conjugate by
`v ⊗ v ⊗ v`: `twistedAssociator J₂ Φ = (v ⊗ v ⊗ v) · twistedAssociator J₁ Φ · (v ⊗ v ⊗ v)⁻¹`. -/
theorem twistedAssociator_gauge
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (v : (PowerSeries (UniversalEnvelopingAlgebra k g))ˣ)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3) :
    twistedAssociator k g (Units.map (PowerSeries.map (comul k g).toRingHom).toMonoidHom v * J *
        (gaugeAt k g 2 0 v * gaugeAt k g 2 1 v)⁻¹) Φ =
      (gaugeAt k g 3 0 v * (gaugeAt k g 3 1 v * gaugeAt k g 3 2 v)).val *
        twistedAssociator k g J Φ *
        ((gaugeAt k g 3 0 v * (gaugeAt k g 3 1 v * gaugeAt k g 3 2 v))⁻¹).val := by
  obtain ⟨a1, a2, a3, a4, b1, b4, b2, b3, c4⟩ := gaugeAt_images k g v
  let F := fun x : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g =>
    Units.map (PowerSeries.map x.toRingHom).toMonoidHom
  have hA : ∀ q : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      Commute (gaugeAt k g 3 0 v) (F (legs k g (Fin.succEmb 2)) q) := fun q =>
    Units.ext (commute_map_map (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0).toRingHom
      (legs k g (Fin.succEmb 2)).toRingHom
      (fun a b => commute_single_legs k g _ (fun j => Fin.succ_ne_zero j) a b) v.val q.val).eq
  have hC : ∀ q : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      Commute (gaugeAt k g 3 2 v) (F (legs k g Fin.castSuccEmb) q) := fun q =>
    Units.ext (commute_map_map (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2).toRingHom
      (legs k g Fin.castSuccEmb).toRingHom
      (fun a b => commute_single_legs k g _ (fun j => (Fin.castSucc_lt_last j).ne) a b)
      v.val q.val).eq
  have key : ∀ K : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      twistedAssociator k g K Φ =
        ((F (legs k g (Fin.succEmb 2)) K)⁻¹ * (F (comulAt k g 1) K)⁻¹).val * Φ *
          (F (comulAt k g 0) K * F (legs k g Fin.castSuccEmb) K).val := fun K => by
    simp only [twistedAssociator, F, Units.val_mul, mul_assoc]
    rfl
  set Δv := Units.map (PowerSeries.map (comul k g).toRingHom).toMonoidHom v with hΔv
  have habc : Commute (gaugeAt k g 3 0 v) (gaugeAt k g 3 1 v * gaugeAt k g 3 2 v) := by
    rw [← a1, ← a2, ← map_mul]
    exact hA _
  obtain ⟨hL, hR⟩ := gauge_identity (gaugeAt k g 3 0 v) (gaugeAt k g 3 1 v) (gaugeAt k g 3 2 v)
    (F (legs k g (Fin.succEmb 2)) Δv) (F (legs k g Fin.castSuccEmb) Δv) (F (comulAt k g 1) Δv)
    (F (legs k g (Fin.succEmb 2)) J) (F (comulAt k g 1) J) (F (comulAt k g 0) J)
    (F (legs k g Fin.castSuccEmb) J) (hA _) (hA _) habc (hC _)
  have hD : Commute (F (comulAt k g 1) Δv).val Φ := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := comulAt_comul_commute_of_mem_invariants k g (PowerSeries.coeff x.2 v.val) (hΦ x.1)
    rw [show ∀ a, comulAt k g 0 (comul k g a) = comulAt k g 1 (comul k g a) from
      DFunLike.congr_fun (comulAt_zero_comp_comul k g)] at h
    simpa [F, hΔv] using h
  rw [key, key]
  simp only [F, map_mul, map_inv, a1, a2, a3, a4, b1, b2, b3, b4, c4] at hL hR ⊢
  rw [hL, hR]
  simp only [Units.val_mul, mul_assoc]
  rw [← mul_assoc Φ, ← hD.eq, mul_assoc, Units.inv_mul_cancel_left]

end CounitTwist

end UniversalEnvelopingAlgebra
