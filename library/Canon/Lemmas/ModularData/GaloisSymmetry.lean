import Canon.Lemmas.ModularData.Congruence

/-!
# The Galois symmetry of modular data, in matrix form

Let `ρ : SL(2, ℤ) →* PGL(ι, k)` be a projective representation in the situation of
`ModularData.Gamma_le_ker_of_trace_families`: it sends `S` and `T` to the classes of `A` and of
`B = diagonal θ`, and there are two families of matrices of traces `ΘL a m l`, `ΘR a l m`,
intertwined by a matrix `s` inverse to `A` up to a scalar, with `ΘL a 1 0` the fusion matrices.
Suppose that the principal congruence subgroup `Γ(N)` lies in the kernel of `ρ`, and let
`ρ' : SL(2, ℤ) →* GL(ι, k)` be a lift of `ρ` whose kernel contains `Γ(n)`, with `N ∣ n`.

The main result, `ModularData.map_map_lift_T_mul_eq_of_trace_families`, is the Galois symmetry
of Dong, Lin and Ng (*Congruence property in conformal field theory*, Theorem II (iii)): for
every field automorphism `σ` the matrix `G = σ (ρ' S) * (ρ' S)⁻¹` satisfies
`σ (σ (ρ' T)) * G = G * ρ' T`.  For the modular data of a modular tensor category `G` is a
signed permutation matrix, and the identity says that `σ²` permutes the normalised twists in
the same way as `σ` permutes the rows of the normalised S-matrix.

## Proof

Let `σ` raise the `n`-th roots of unity to the power `u`, and let `u * v ≡ 1` modulo `n`.

* The matrices `ΘR a l m` are the conjugates of the fusion matrix `ΘL a 1 0` by the elements of
  the modular group with second column `(m, -l)ᵀ` (`projConj_eq_of_trace_families`, Euclid's
  algorithm), and their entries are traces of `m`-th powers of endomorphisms of finite order;
  so `σ` sends `ΘR a l 1` to `ΘR a l u'` for an exponent `u' ≡ u`
  (`Module.End.map_trace_pow_of_pow_eq_one`).  Hence `σ` sends the conjugate of the fusion
  matrix by `ρ (S⁻¹ * T ^ l)` to its conjugate by `ρ (W * T ^ (u * l))`, where
  `W = T ^ (-u) * S * T ^ (-v) * S * T ^ (-u)` is congruent to `!![0, u; -v, 0]` modulo `n`
  (`map_projConj_eq_of_trace_families`).
* As `σ` fixes the fusion matrices, whose entries are natural numbers, and sends `ρ' T` to its
  `u`-th power, all the conjugates by powers of `ρ' T` of the matrix
  `Y = (ρ' W)⁻¹ * σ (ρ' S⁻¹)` commute with the fusion matrices, so `Y` is a scalar matrix
  (`eq_smul_one_of_forall_projConj_pow_commute`, a Schur lemma proved with the braid relations
  `ModularGroup.T_mul_lower_mul_T`, `ModularGroup.lower_mul_T_mul_lower`).
* Therefore `G` is a scalar multiple of `ρ' (S * W)⁻¹`, and `S * W` is congruent to a diagonal
  matrix with lower right entry `u` modulo `n`, which conjugates `T ^ (u ^ 2)` to `T` modulo
  `Γ(n)` (`ModularGroup.inv_mul_T_mul_mul_T_zpow_mem_Gamma`).
-/

open Matrix MatrixGroups ModularGroup CongruenceSubgroup

namespace ModularGroup

/-- The braid relation between `T` and the lower unitriangular matrix `S * T * S⁻¹`: the product
`T * (S * T * S⁻¹) * T` is `S⁻¹`. -/
theorem T_mul_lower_mul_T : T * (S * T * S⁻¹) * T = S⁻¹ := by
  have h := coe_S_mul_T_zpow_mul_S_inv (-1)
  rw [neg_neg, zpow_one] at h
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, h, S_inv,
    SpecialLinearGroup.coe_neg, coe_S, coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The braid relation between `T` and the lower unitriangular matrix `S * T * S⁻¹`: the product
`(S * T * S⁻¹) * T * (S * T * S⁻¹)` is `S⁻¹`. -/
theorem lower_mul_T_mul_lower : (S * T * S⁻¹) * T * (S * T * S⁻¹) = S⁻¹ := by
  have h := coe_S_mul_T_zpow_mul_S_inv (-1)
  rw [neg_neg, zpow_one] at h
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, h, S_inv,
    SpecialLinearGroup.coe_neg, coe_S, coe_T]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

section

variable {X : Type*} [MulAction SL(2, ℤ) X] {n : X}

/-- If the lower unitriangular matrices and the principal congruence subgroup of level `N` fix
`n`, then `g • n` depends only on the second column of `g` modulo `N`. -/
theorem smul_eq_smul_of_col_modEq {N : ℕ} (hU : ∀ c : ℤ, (S * T ^ c * S⁻¹) • n = n)
    (hΓ : ∀ γ ∈ Gamma N, γ • n = n) {g g' : SL(2, ℤ)}
    (h0 : (N : ℤ) ∣ g' 0 1 - g 0 1) (h1 : (N : ℤ) ∣ g' 1 1 - g 1 1) : g' • n = g • n := by
  have hD := det_fin_two_eq_one g
  have hD' := det_fin_two_eq_one g'
  -- the entries of `h = g⁻¹ * g'`
  set h : SL(2, ℤ) := g⁻¹ * g' with hh
  have e00 : h 0 0 = g 1 1 * g' 0 0 - g 0 1 * g' 1 0 := by
    rw [hh, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have e01 : h 0 1 = g 1 1 * g' 0 1 - g 0 1 * g' 1 1 := by
    rw [hh, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have e10 : h 1 0 = g 0 0 * g' 1 0 - g 1 0 * g' 0 0 := by
    rw [hh, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have e11 : h 1 1 = g 0 0 * g' 1 1 - g 1 0 * g' 0 1 := by
    rw [hh, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp
    ring
  have hDh := det_fin_two_eq_one h
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have d01 : h 0 1 = (N : ℤ) * (g 1 1 * a - g 0 1 * b) := by
    rw [e01]
    linear_combination g 1 1 * ha - g 0 1 * hb
  have d11 : h 1 1 - 1 = (N : ℤ) * (g 0 0 * b - g 1 0 * a) := by
    rw [e11]
    linear_combination g 0 0 * hb - g 1 0 * ha + hD
  -- `γ = h * (S * T ^ (h 1 0) * S⁻¹)` lies in `Γ(N)`
  set γ : SL(2, ℤ) := h * (S * T ^ (-(-(h 1 0))) * S⁻¹) with hγ
  have c00 : γ 0 0 = h 0 0 - h 0 1 * h 1 0 := by
    rw [hγ, SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
    ring
  have c01 : γ 0 1 = h 0 1 := by
    rw [hγ, SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
  have c10 : γ 1 0 = h 1 0 - h 1 1 * h 1 0 := by
    rw [hγ, SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
    ring
  have c11 : γ 1 1 = h 1 1 := by
    rw [hγ, SpecialLinearGroup.coe_mul, coe_S_mul_T_zpow_mul_S_inv, Matrix.mul_apply,
      Fin.sum_univ_two]
    simp
  set p : ℤ := g 1 1 * a - g 0 1 * b with hp
  set q : ℤ := g 0 0 * b - g 1 0 * a with hq
  have hγmem : γ ∈ Gamma N := by
    rw [Gamma_mem]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [c00]
      have h2 : (N : ℤ) ∣ h 0 0 - h 0 1 * h 1 0 - 1 :=
        ⟨-(h 0 0 * q), by linear_combination hDh - h 0 0 * d11⟩
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr h2
      push_cast at h3 ⊢
      linear_combination h3
    · rw [c01]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ⟨p, d01⟩
    · rw [c10]
      have h2 : (N : ℤ) ∣ h 1 0 - h 1 1 * h 1 0 :=
        ⟨-(q * h 1 0), by linear_combination -(h 1 0) * d11⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr h2
    · rw [c11]
      have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr ⟨q, d11⟩
      push_cast at h3 ⊢
      linear_combination h3
  have hg' : g' = g * (γ * (S * T ^ (-(h 1 0)) * S⁻¹)) := by
    rw [hγ, hh]
    group
  rw [hg', mul_smul, mul_smul, hU, hΓ γ hγmem]

end

/-- The matrix of `T ^ a * S * T ^ b * S * T ^ a`. -/
theorem coe_T_zpow_mul_S_mul_T_zpow_mul_S_mul_T_zpow (a b : ℤ) :
    ((T ^ a * S * T ^ b * S * T ^ a : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![a * b - 1, a * (a * b - 2); b, a * b - 1] := by
  simp only [SpecialLinearGroup.coe_mul, coe_S, coe_T_zpow, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- If `n` divides the lower left entry of `h` and `h 1 1 ^ 2 - e`, then
`h⁻¹ * T * h * T ^ (-e)` lies in the principal congruence subgroup of level `n`. -/
theorem inv_mul_T_mul_mul_T_zpow_mem_Gamma {n : ℕ} {h : SL(2, ℤ)} {e : ℤ}
    (h10 : (n : ℤ) ∣ h 1 0) (h11 : (n : ℤ) ∣ h 1 1 ^ 2 - e) :
    h⁻¹ * T * h * T ^ (-e) ∈ Gamma n := by
  have hD := det_fin_two_eq_one h
  have hmat : ((h⁻¹ * T * h * T ^ (-e) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1 + h 1 1 * h 1 0, -e * (1 + h 1 1 * h 1 0) + h 1 1 ^ 2;
        -(h 1 0 ^ 2), e * h 1 0 ^ 2 + 1 - h 1 0 * h 1 1] := by
    have hη : (h : Matrix (Fin 2) (Fin 2) ℤ) = !![h 0 0, h 0 1; h 1 0, h 1 1] :=
      Matrix.eta_fin_two _
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, coe_T, coe_T_zpow]
    rw [hη]
    simp only [Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j
    · simp
      linear_combination hD
    · simp
      linear_combination (-e) * hD
    · simp
      ring
    · simp
      linear_combination hD
  obtain ⟨p, hp⟩ := h10
  obtain ⟨q, hq⟩ := h11
  rw [Gamma_mem, hmat]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h2 : (n : ℤ) ∣ 1 + h 1 1 * h 1 0 - 1 := ⟨h 1 1 * p, by rw [hp]; ring⟩
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h2
    push_cast at h3 ⊢
    linear_combination h3
  · have h2 : (n : ℤ) ∣ -e * (1 + h 1 1 * h 1 0) + h 1 1 ^ 2 :=
      ⟨q - e * h 1 1 * p, by rw [hp]; linear_combination hq⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h2
  · have h2 : (n : ℤ) ∣ -(h 1 0 ^ 2) := ⟨-(p * h 1 0), by rw [hp]; ring⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h2
  · have h2 : (n : ℤ) ∣ e * h 1 0 ^ 2 + 1 - h 1 0 * h 1 1 - 1 :=
      ⟨e * p * h 1 0 - p * h 1 1, by rw [hp]; ring⟩
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr h2
    push_cast at h3 ⊢
    linear_combination h3

end ModularGroup

namespace Module.End

/-- A field automorphism that raises a primitive `M`-th root of unity to its `u`-th power sends
the trace of `E ^ j`, for an endomorphism `E` with `E ^ M = 1`, to the trace of
`E ^ (u * j)`. -/
theorem map_trace_pow_of_pow_eq_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {E : Module.End K V} {M : ℕ} (hM : 0 < M) {ζ : K}
    (hζ : IsPrimitiveRoot ζ M) (hE : E ^ M = 1) (σ : K ≃+* K) {u : ℕ} (hσ : σ ζ = ζ ^ u)
    (j : ℕ) : σ (LinearMap.trace K V (E ^ j)) = LinearMap.trace K V (E ^ (u * j)) := by
  rw [trace_pow_eq_sum_of_pow_eq_one hM hζ hE, trace_pow_eq_sum_of_pow_eq_one hM hζ hE, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_natCast, map_pow, hσ, ← pow_mul, mul_left_comm]

end Module.End

namespace ModularData

section GaloisSymmetry

universe w

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]

/-- Conjugation by a class of the projective general linear group commutes with multiplication
by a scalar. -/
theorem projConj_smul (x : ProjGenLinGroup ι k) (y : k) (M : Matrix ι ι k) :
    projConj x (y • M) = y • projConj x M := by
  induction x using ProjGenLinGroup.induction_on with | mk g =>
  rw [projConj_mk, projConj_mk, Matrix.mul_smul, Matrix.smul_mul]

/-- The entries of the conjugate of a matrix by the class of a power of a diagonal matrix. -/
theorem projConj_pow_diagonal_apply (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {B : GL ι k}
    (hT : ρ T = ProjGenLinGroup.mk B) {θ : ι → k}
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ0 : ∀ a, θ a ≠ 0) (j : ℕ)
    (M : Matrix ι ι k) (x z : ι) :
    projConj (ρ (T ^ j)) M x z = θ x ^ j * M x z * (θ z ^ j)⁻¹ := by
  have hBinv : ((B⁻¹ : GL ι k) : Matrix ι ι k) = Matrix.diagonal fun a => (θ a)⁻¹ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hB, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hθ0 a)
  induction j generalizing M x z with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, map_mul, map_mul, Equiv.Perm.mul_apply, ih, hT, projConj_mk, hBinv, hB,
      Matrix.mul_diagonal, Matrix.diagonal_mul, pow_succ, pow_succ, mul_inv]
    ring

/-- The sum of the powers `μ ^ j`, `j < N`, of an `N`-th root of unity `μ ≠ 1` is zero. -/
theorem sum_range_pow_eq_zero_of_pow_eq_one {μ : k} {N : ℕ} (hμ : μ ^ N = 1) (h : μ ≠ 1) :
    ∑ j ∈ Finset.range N, μ ^ j = 0 := by
  have h1 := mul_geom_sum μ N
  rw [hμ, sub_self] at h1
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr h)

/-- **A Schur lemma for the fusion matrices.**  Let `ρ` be a homomorphism from `SL(2, ℤ)` to the
projective general linear group sending `S` and `T` to the classes of `A` and of
`B = diagonal θ`, with `θ a ^ N = 1` and `N` invertible in the field, let `s` be a matrix with
`A * s` a non-zero scalar matrix and nowhere zero column `zero`, and let `n a` be matrices that
`s` diagonalises, `s * n a = diagonal (s i a / s i zero) * s`, with `n a a zero ≠ 0` (the fusion
matrices).  If all the conjugates of a matrix `Y` by the powers of `ρ T` commute with every
`n a`, then `Y` is a scalar matrix. -/
theorem eq_smul_one_of_forall_projConj_pow_commute
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : (N : k) ≠ 0)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (hs0 : ∀ a, s a zero ≠ 0) (n : ι → Matrix ι ι k)
    (hV : ∀ a, s * n a = Matrix.diagonal (fun i => s i a / s i zero) * s)
    (hunit : ∀ a, n a a zero ≠ 0) (Y : Matrix ι ι k)
    (hY : ∀ (j : ℕ) (a : ι), projConj (ρ (T ^ j)) Y * n a = n a * projConj (ρ (T ^ j)) Y) :
    ∃ y : k, Y = y • (1 : Matrix ι ι k) := by
  classical
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hθ0 : ∀ a, θ a ≠ 0 := by
    intro a h
    have h2 := hθ a
    rw [h, zero_pow hNpos.ne'] at h2
    exact zero_ne_one h2
  have hAinv : ((A⁻¹ : GL ι k) : Matrix ι ι k) = c⁻¹ • s :=
    coe_inv_eq_smul_of_mul_eq_smul hAs hc
  have hsA : s * (A : Matrix ι ι k) = c • (1 : Matrix ι ι k) :=
    mul_eq_smul_of_mul_eq_smul hAs hc
  have hTent : ∀ (j : ℕ) (M : Matrix ι ι k) (x z : ι),
      projConj (ρ (T ^ j)) M x z = θ x ^ j * M x z * (θ z ^ j)⁻¹ :=
    projConj_pow_diagonal_apply ρ hT hB hθ0
  -- the fusion matrices and the matrix of `S`
  have hnA : ∀ a, n a * (A : Matrix ι ι k) =
      (A : Matrix ι ι k) * Matrix.diagonal (fun i => s i a / s i zero) := by
    intro a
    have h1 : c • (n a * (A : Matrix ι ι k)) =
        c • ((A : Matrix ι ι k) * Matrix.diagonal (fun i => s i a / s i zero)) :=
      calc c • (n a * (A : Matrix ι ι k)) = (A : Matrix ι ι k) * s * n a * A := by
            rw [hAs, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
        _ = (A : Matrix ι ι k) * (s * n a) * A := by simp only [Matrix.mul_assoc]
        _ = (A : Matrix ι ι k) * Matrix.diagonal (fun i => s i a / s i zero) * (s * A) := by
            rw [hV a]; simp only [Matrix.mul_assoc]
        _ = c • ((A : Matrix ι ι k) * Matrix.diagonal (fun i => s i a / s i zero)) := by
            rw [hsA, Matrix.mul_smul, Matrix.mul_one]
    exact smul_right_injective _ hc h1
  -- a matrix that commutes with the fusion matrices is diagonalised by `S⁻¹`
  have hdiag : ∀ X : Matrix ι ι k, (∀ a, X * n a = n a * X) →
      ∀ i j, i ≠ j → projConj (ρ S⁻¹) X i j = 0 := by
    intro X hX i j hij
    have h1 : projConj (ρ S⁻¹) X = c⁻¹ • (s * X * A) := by
      rw [map_inv, hS, ← map_inv, projConj_mk, inv_inv, hAinv, Matrix.smul_mul, Matrix.smul_mul]
    have hM : ∀ a, s * X * A * Matrix.diagonal (fun i => s i a / s i zero) =
        Matrix.diagonal (fun i => s i a / s i zero) * (s * X * A) := by
      intro a
      calc s * X * A * Matrix.diagonal (fun i => s i a / s i zero)
          = s * X * (n a * A) := by rw [hnA a, Matrix.mul_assoc]
        _ = s * (X * n a) * A := by simp only [Matrix.mul_assoc]
        _ = s * n a * X * A := by rw [hX a]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => s i a / s i zero) * (s * X * A) := by
          rw [hV a]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.smul_apply, eq_zero_of_commute_diagonal hsA hc hs0 hM hij, smul_zero]
  -- such a matrix is fixed by the lower unitriangular matrix `U = S * T * S⁻¹`
  obtain ⟨U, hUdef⟩ : ∃ U : SL(2, ℤ), U = S * T * S⁻¹ := ⟨_, rfl⟩
  have hb1 : T * U * T = S⁻¹ := by rw [hUdef]; exact T_mul_lower_mul_T
  have hb2 : U * T * U = S⁻¹ := by rw [hUdef]; exact lower_mul_T_mul_lower
  have hUfix : ∀ X : Matrix ι ι k, (∀ a, X * n a = n a * X) → projConj (ρ U) X = X := by
    intro X hX
    have h1 : projConj (ρ T) (projConj (ρ S⁻¹) X) = projConj (ρ S⁻¹) X := by
      ext i j
      have h2 := hTent 1 (projConj (ρ S⁻¹) X) i j
      rw [pow_one, pow_one, pow_one] at h2
      rw [h2]
      rcases eq_or_ne i j with rfl | hij
      · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (hθ0 i), one_mul]
      · rw [hdiag X hX i j hij, mul_zero, zero_mul]
    have h3 : projConj (ρ S) (projConj (ρ S⁻¹) X) = X := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        Equiv.Perm.one_apply]
    rw [hUdef]
    simp only [map_mul, Equiv.Perm.mul_apply]
    rw [h1, h3]
  -- the isotypic components of `Y` under conjugation by `T`
  have hcomp : ∀ l : k, l ^ N = 1 → l ≠ 1 → ∀ x z, θ x = l * θ z → Y x z = 0 := by
    intro l hl hl1 x z hxz
    have hl0 : l ≠ 0 := by
      rintro rfl
      rw [zero_pow hNpos.ne'] at hl
      exact zero_ne_one hl
    set X : Matrix ι ι k := Matrix.of fun x z => if θ x = l * θ z then Y x z else 0 with hXdef
    have hXsum : X = (N : k)⁻¹ • ∑ j ∈ Finset.range N, (l ^ j)⁻¹ • projConj (ρ (T ^ j)) Y := by
      ext x z
      rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have h1 : ∀ j ∈ Finset.range N, ((l ^ j)⁻¹ • projConj (ρ (T ^ j)) Y) x z =
          Y x z * (θ x / (l * θ z)) ^ j := by
        intro j _
        rw [Matrix.smul_apply, hTent, smul_eq_mul, div_pow, mul_pow]
        field_simp
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hXdef, Matrix.of_apply]
      have hμ : (θ x / (l * θ z)) ^ N = 1 := by
        rw [div_pow, mul_pow, hθ, hθ, hl, mul_one, div_one]
      by_cases h : θ x = l * θ z
      · rw [if_pos h, h, div_self (mul_ne_zero hl0 (hθ0 z))]
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [mul_comm (Y x z), ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
      · rw [if_neg h, sum_range_pow_eq_zero_of_pow_eq_one hμ (fun h4 =>
          h ((div_eq_one_iff_eq (mul_ne_zero hl0 (hθ0 z))).mp h4)), mul_zero, mul_zero]
    have hX : ∀ a, X * n a = n a * X := by
      intro a
      rw [hXsum, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, hY j a]
    have hTX : projConj (ρ T) X = l • X := by
      ext x z
      have h2 := hTent 1 X x z
      rw [pow_one, pow_one, pow_one] at h2
      rw [h2, Matrix.smul_apply, smul_eq_mul, hXdef, Matrix.of_apply]
      split_ifs with h
      · rw [h]
        field_simp [hθ0 z]
      · rw [mul_zero, zero_mul, mul_zero]
    have hUX := hUfix X hX
    have e1 : projConj (ρ S⁻¹) X = (l * l) • X := by
      rw [← hb1]
      simp only [map_mul, Equiv.Perm.mul_apply]
      rw [hTX, projConj_smul, hUX, projConj_smul, hTX, smul_smul]
    have e2 : projConj (ρ S⁻¹) X = l • X := by
      rw [← hb2]
      simp only [map_mul, Equiv.Perm.mul_apply]
      rw [hUX, hTX, projConj_smul, hUX]
    have e3 : (l * l - l) • X = 0 := by
      rw [sub_smul, ← e1, ← e2, sub_self]
    have e4 : X = 0 := by
      rcases smul_eq_zero.mp e3 with h | h
      · exfalso
        have : l * (l - 1) = 0 := by linear_combination h
        rcases mul_eq_zero.mp this with h' | h'
        · exact hl0 h'
        · exact hl1 (sub_eq_zero.mp h')
      · exact h
    have e5 := congrFun (congrFun e4 x) z
    rwa [hXdef, Matrix.of_apply, if_pos hxz] at e5
  -- hence `Y` commutes with `T`
  have hY0 : ∀ a, Y * n a = n a * Y := by
    intro a
    have := hY 0 a
    simpa using this
  have hTY : projConj (ρ T) Y = Y := by
    ext x z
    have h2 := hTent 1 Y x z
    rw [pow_one, pow_one, pow_one] at h2
    rw [h2]
    by_cases h : θ x = θ z
    · rw [h]
      field_simp [hθ0 z]
    · have h3 : Y x z = 0 := by
        refine hcomp (θ x / θ z) ?_ ?_ x z ?_
        · rw [div_pow, hθ, hθ, div_one]
        · intro h4
          exact h ((div_eq_one_iff_eq (hθ0 z)).mp h4)
        · field_simp [hθ0 z]
      rw [h3, mul_zero, zero_mul]
  -- so it commutes with `S`, and is diagonal
  have hSY : projConj (ρ S⁻¹) Y = Y := by
    rw [← hb1]
    simp only [map_mul, Equiv.Perm.mul_apply]
    rw [hTY, hUfix Y hY0, hTY]
  have hYdiag : ∀ i j, i ≠ j → Y i j = 0 := by
    intro i j hij
    have := hdiag Y hY0 i j hij
    rwa [hSY] at this
  have hscal : ∀ a, Y a a = Y zero zero := by
    intro a
    have h1 := congrFun (congrFun (hY0 a) a) zero
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single a, Finset.sum_eq_single zero]
      at h1
    · exact mul_right_cancel₀ (hunit a) (by rw [h1, mul_comm])
    · intro b _ hb
      rw [hYdiag b zero hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      rw [hYdiag a b hb.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  refine ⟨Y zero zero, ?_⟩
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hscal]
  · rw [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, hYdiag i j hij]

/-- **Euclid's algorithm for two families of traces.**  In the situation of
`ModularData.Gamma_le_ker_of_trace_families`, with the modular group acting on the square
matrices by conjugation through `ρ`: the lower unitriangular matrices `S * T ^ e * S⁻¹` fix
`ΘL a 1 0`, and `ΘR a l m` is the image of `ΘL a 1 0` under every `g` with second column
`(m, -l)ᵀ`. -/
theorem projConj_eq_of_trace_families
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : 0 < N)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (ΘL ΘR : ι → ℕ → ℕ → Matrix ι ι k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (θ x / θ b) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (θ x / θ i) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → s * ΘL a m l = ΘR a l m * s)
    (hV : ∀ a, s * ΘL a 1 0 = Matrix.diagonal (fun i => s i a / s i zero) * s) :
    (∀ (a : ι) (e : ℤ), projConj (ρ (S * T ^ e * S⁻¹)) (ΘL a 1 0) = ΘL a 1 0) ∧
    ∀ (a : ι) (l m : ℕ), 1 ≤ l → 1 ≤ m → ∀ g : SL(2, ℤ), g 0 1 = m → g 1 1 = -l →
      ΘR a l m = projConj (ρ g) (ΘL a 1 0) := by
  classical
  let _ : MulAction SL(2, ℤ) (Matrix ι ι k) := conjAction ρ
  have hAinv : ((A⁻¹ : GL ι k) : Matrix ι ι k) = c⁻¹ • s :=
    coe_inv_eq_smul_of_mul_eq_smul hAs hc
  have hsA : s * (A : Matrix ι ι k) = c • (1 : Matrix ι ι k) :=
    mul_eq_smul_of_mul_eq_smul hAs hc
  have hθ0 : ∀ a, θ a ≠ 0 := by
    intro a h
    have h2 := hθ a
    rw [h, zero_pow hN.ne'] at h2
    exact zero_ne_one h2
  have hBinv : ((B⁻¹ : GL ι k) : Matrix ι ι k) = Matrix.diagonal fun a => (θ a)⁻¹ := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hB, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    exact mul_inv_cancel₀ (hθ0 a)
  have actSinv : ∀ M : Matrix ι ι k,
      (S⁻¹ : SL(2, ℤ)) • M = c⁻¹ • (s * M * (A : Matrix ι ι k)) := by
    intro M
    rw [conjAction_smul, map_inv, hS, ← map_inv, projConj_mk, inv_inv, hAinv, Matrix.smul_mul,
      Matrix.smul_mul]
  have actT : ∀ (M : Matrix ι ι k) (i j : ι),
      ((T : SL(2, ℤ)) • M) i j = θ i * M i j * (θ j)⁻¹ := by
    intro M i j
    rw [conjAction_smul, hT, projConj_mk, hBinv, hB, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have actTinv : ∀ (M : Matrix ι ι k) (i j : ι),
      ((T⁻¹ : SL(2, ℤ)) • M) i j = (θ i)⁻¹ * M i j * θ j := by
    intro M i j
    rw [conjAction_smul, map_inv, hT, ← map_inv, projConj_mk, inv_inv, hBinv, hB,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
  obtain ⟨D, hD⟩ : ∃ D : ι → Matrix ι ι k,
      ∀ a, D a = Matrix.diagonal (fun i => s i a / s i zero) := ⟨_, fun _ => rfl⟩
  have hSinvn : ∀ a, (S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 = D a := by
    intro a
    rw [actSinv, hV a, Matrix.mul_assoc, hsA, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      inv_mul_cancel₀ hc, one_smul, hD]
  have hTD : ∀ (a : ι) (e : ℤ), (T : SL(2, ℤ)) ^ e • D a = D a := by
    intro a e
    have h1 : (T : SL(2, ℤ)) ∈ MulAction.stabilizer SL(2, ℤ) (D a) := by
      rw [MulAction.mem_stabilizer_iff]
      ext i j
      rw [actT]
      rcases eq_or_ne i j with rfl | hij
      · rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (hθ0 i), one_mul]
      · rw [hD, Matrix.diagonal_apply_ne _ hij, mul_zero, zero_mul]
    exact MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ h1 e)
  have hLT : ∀ a m l, 1 ≤ m → ΘL a m (l + m) = (T : SL(2, ℤ)) • ΘL a m l := by
    intro a m l hm
    ext x b
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hL a m x b hm
    rw [actT, htr, htr, pow_add, hE, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    field_simp
  have hRT : ∀ a l m, 1 ≤ l → ΘR a l (m + l) = (T⁻¹ : SL(2, ℤ)) • ΘR a l m := by
    intro a l m hl
    ext i x
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hR a l i x hl
    rw [actTinv, htr, htr, pow_add, hE, mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    field_simp
  have hSS : ∀ a m l, 1 ≤ m → 1 ≤ l → ΘR a l m = (S⁻¹ : SL(2, ℤ)) • ΘL a m l := by
    intro a m l hm hl
    rw [actSinv, hF a m l hm hl, Matrix.mul_assoc, hsA, Matrix.mul_smul, Matrix.mul_one,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hU : ∀ (a : ι) (e : ℤ), (S * T ^ e * S⁻¹ : SL(2, ℤ)) • ΘL a 1 0 = ΘL a 1 0 := by
    intro a e
    rw [mul_smul, mul_smul, hSinvn, hTD, ← hSinvn, smul_inv_smul]
  refine ⟨hU, fun a l m hl hm g hg0 hg1 => ?_⟩
  exact thetaR_eq_smul (ΘL := ΘL a) (ΘR := ΘR a) (n := ΘL a 1 0) rfl (hLT a) (hRT a)
    (fun m l => hSS a m l) (hU a) hl hm hg0 hg1


/-- **Galois conjugates of the matrices of traces.**  In the situation of
`ModularData.Gamma_le_ker_of_trace_families`, suppose that `Γ(N)` lies in the kernel of `ρ`, and
let `σ` be a field automorphism that raises a primitive `n`-th root of unity to its `u`-th
power, where `N ∣ n` and `u v ≡ 1` modulo `n`.  Then `σ` maps the conjugate of `ΘL a 1 0` by
`ρ (S⁻¹ * T ^ l)` to its conjugate by `ρ (W * T ^ (u * l))`, for
`W = T ^ (-u) * S * T ^ (-v) * S * T ^ (-u)`, which is `!![0, u; -v, 0]` modulo `n`. -/
theorem map_projConj_eq_of_trace_families [IsAlgClosed k] [CharZero k]
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : 0 < N)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (ΘL ΘR : ι → ℕ → ℕ → Matrix ι ι k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (θ x / θ b) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (θ x / θ i) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → s * ΘL a m l = ΘR a l m * s)
    (hV : ∀ a, s * ΘL a 1 0 = Matrix.diagonal (fun i => s i a / s i zero) * s)
    (hΓ : Gamma N ≤ ρ.ker) (σ : k ≃+* k) {n : ℕ} (hn : 0 < n) (hNn : N ∣ n) {ζ : k}
    (hζ : IsPrimitiveRoot ζ n) {u : ℕ} (hσ : σ ζ = ζ ^ u) {v w : ℤ}
    (huv : (u : ℤ) * v + n * w = 1) (a : ι) {l : ℕ} (hl : 1 ≤ l) :
    (projConj (ρ (S⁻¹ * T ^ l)) (ΘL a 1 0)).map σ =
      projConj (ρ (T ^ (-(u : ℤ)) * S * T ^ (-v) * S * T ^ (-(u : ℤ)) * T ^ (u * l)))
        (ΘL a 1 0) := by
  classical
  obtain ⟨hU, hEu⟩ := projConj_eq_of_trace_families ρ hS hT hN hAs hc hB hθ ΘL ΘR hL hR hF hV
  -- the family `ΘR a l` and the conjugates
  have h1 : ΘR a l 1 = projConj (ρ (S⁻¹ * T ^ l)) (ΘL a 1 0) :=
    hEu a l 1 hl le_rfl _
      (by rw [S_inv_mul_apply_zero_one, ← zpow_natCast, coe_T_zpow]; simp)
      (by rw [S_inv_mul_apply_one_one, ← zpow_natCast, coe_T_zpow]; simp)
  -- a root of unity of order `l * N` and the exponent of `σ` on it
  have hlN : 0 < l * N := Nat.mul_pos hl hN
  have : NeZero (l * N) := ⟨hlN.ne'⟩
  have : NeZero ((l * N : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr hlN.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ', hζ'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (l * N)
  obtain ⟨i, -, hiζ⟩ := hζ'.eq_pow_of_pow_eq_one (ξ := σ ζ')
    (by rw [← map_pow, hζ'.pow_eq_one, map_one])
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u' = i + l * N := ⟨_, rfl⟩
  have hσ' : σ ζ' = ζ' ^ u' := by rw [hu', pow_add, hiζ, hζ'.pow_eq_one, mul_one]
  have hu'1 : 1 ≤ u' := by omega
  have hcop : Nat.Coprime u' (l * N) :=
    (hζ'.pow_iff_coprime hlN u').mp (by rw [← hσ']; exact hζ'.map_of_injective σ.injective)
  have hcop' : Nat.Coprime l u' := (Nat.Coprime.coprime_mul_right_right hcop).symm
  have h2 : (ΘR a l 1).map σ = ΘR a l u' := by
    ext i x
    obtain ⟨V, _, _, _, E, hE, htr⟩ := hR a l i x hl
    have hE' : E ^ (l * N) = 1 := by
      rw [pow_mul, hE, smul_pow, one_pow, div_pow, hθ, hθ, div_one, one_smul]
    have h3 := Module.End.map_trace_pow_of_pow_eq_one hlN hζ' hE' σ hσ' 1
    rw [mul_one] at h3
    rw [Matrix.map_apply, htr, htr, h3]
  -- an element with second column `(u', -l)ᵀ`
  have hgcd : (l : ℤ) * Nat.gcdA l u' + u' * Nat.gcdB l u' = 1 := by
    have := Nat.gcd_eq_gcd_ab l u'
    rw [hcop'.gcd_eq_one] at this
    exact_mod_cast this.symm
  let g' : SL(2, ℤ) := ⟨!![-Nat.gcdA l u', u'; -Nat.gcdB l u', -l], by
    rw [Matrix.det_fin_two_of]
    linear_combination hgcd⟩
  have h3 : ΘR a l u' = projConj (ρ g') (ΘL a 1 0) := hEu a l u' hl hu'1 g' rfl rfl
  -- `u ≡ u'` modulo `N`
  have hmod : (N : ℤ) ∣ (u : ℤ) - u' := by
    have hξ : IsPrimitiveRoot (ζ' ^ l) N := hζ'.pow hlN rfl
    have hξn : (ζ' ^ l) ^ n = 1 := by
      obtain ⟨q, rfl⟩ := hNn
      rw [pow_mul, hξ.pow_eq_one, one_pow]
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hξn
    have e1 : σ (ζ' ^ l) = (ζ' ^ l) ^ u := by
      rw [← hj, map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
    have e2 : σ (ζ' ^ l) = (ζ' ^ l) ^ u' := by
      rw [map_pow, hσ', ← pow_mul, ← pow_mul, mul_comm]
    have hξ0 : ζ' ^ l ≠ 0 := hξ.ne_zero hN.ne'
    have e3 : (ζ' ^ l) ^ ((u : ℤ) - u') = 1 := by
      rw [zpow_sub₀ hξ0, zpow_natCast, zpow_natCast, ← e1, ← e2]
      exact div_self (by rw [e1]; exact pow_ne_zero _ hξ0)
    exact (hξ.zpow_eq_one_iff_dvd _).mp e3
  -- the two elements have the same second column modulo `N`
  let _ : MulAction SL(2, ℤ) (Matrix ι ι k) := conjAction ρ
  have h4 : (T ^ (-(u : ℤ)) * S * T ^ (-v) * S * T ^ (-(u : ℤ)) * T ^ (u * l) : SL(2, ℤ)) •
      ΘL a 1 0 = g' • ΘL a 1 0 := by
    obtain ⟨q, hq⟩ := hNn
    obtain ⟨r, hr⟩ := hmod
    have hcoe : ((T ^ (-(u : ℤ)) * S * T ^ (-v) * S * T ^ (-(u : ℤ)) * T ^ (u * l) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) =
        !![(u : ℤ) * v - 1, ((u : ℤ) * v - 1) * (u * l) - u * (u * v - 2);
          -v, -v * (u * l) + (u * v - 1)] := by
      rw [SpecialLinearGroup.coe_mul, coe_T_zpow_mul_S_mul_T_zpow_mul_S_mul_T_zpow,
        ← zpow_natCast, coe_T_zpow, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j
      · simp
      · simp
        ring
      · simp
      · simp
    refine smul_eq_smul_of_col_modEq (N := N) (hU a) (fun γ hγ => ?_) ?_ ?_
    · have h5 : ρ γ = 1 := hΓ hγ
      rw [conjAction_smul, h5, map_one, Equiv.Perm.one_apply]
    · rw [hcoe]
      refine ⟨-(q * w) * (u * l - u) + r, ?_⟩
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g']
      rw [hq] at huv
      push_cast at huv ⊢
      linear_combination ((u : ℤ) * l - u) * huv + hr
    · rw [hcoe]
      refine ⟨-(q * w) * (1 - l), ?_⟩
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, g']
      rw [hq] at huv
      push_cast at huv ⊢
      linear_combination (1 - (l : ℤ)) * huv
  rw [← h1, h2, h3]
  exact h4.symm

/-- Two invertible matrices that conjugate a matrix `M` to the same matrix differ by a matrix
commuting with `M`. -/
theorem inv_mul_commute_of_conj_eq_conj {P Q : GL ι k} {M : Matrix ι ι k}
    (h : (P : Matrix ι ι k) * M * ((P⁻¹ : GL ι k) : Matrix ι ι k) =
      (Q : Matrix ι ι k) * M * ((Q⁻¹ : GL ι k) : Matrix ι ι k)) :
    ((Q⁻¹ * P : GL ι k) : Matrix ι ι k) * M = M * ((Q⁻¹ * P : GL ι k) : Matrix ι ι k) :=
  calc ((Q⁻¹ * P : GL ι k) : Matrix ι ι k) * M
      = ((Q⁻¹ : GL ι k) : Matrix ι ι k) *
          ((P : Matrix ι ι k) * M * ((P⁻¹ : GL ι k) : Matrix ι ι k)) * (P : Matrix ι ι k) := by
        simp only [Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    _ = M * ((Q⁻¹ * P : GL ι k) : Matrix ι ι k) := by
        rw [h]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- **Galois symmetry of a linear lift** (Dong, Lin and Ng).  In the situation of
`ModularData.Gamma_le_ker_of_trace_families`, suppose that `Γ(N)` lies in the kernel of `ρ`, and
let `ρ'` be a lift of `ρ` to the general linear group whose kernel contains a principal
congruence subgroup `Γ(n)`, with `N ∣ n`.  For every field automorphism `σ`, the matrix
`G = σ (ρ' S) * (ρ' S)⁻¹` conjugates `ρ' T` to `σ (σ (ρ' T))`. -/
theorem map_map_lift_T_mul_eq_of_trace_families [IsAlgClosed k] [CharZero k]
    (ρ : SL(2, ℤ) →* ProjGenLinGroup ι k) {A B : GL ι k}
    (hS : ρ S = ProjGenLinGroup.mk A) (hT : ρ T = ProjGenLinGroup.mk B)
    {s : Matrix ι ι k} {θ : ι → k} {c : k} {zero : ι} {N : ℕ} (hN : 0 < N)
    (hAs : (A : Matrix ι ι k) * s = c • (1 : Matrix ι ι k)) (hc : c ≠ 0)
    (hB : (B : Matrix ι ι k) = Matrix.diagonal θ) (hθ : ∀ a, θ a ^ N = 1)
    (hs0 : ∀ a, s a zero ≠ 0)
    (ΘL ΘR : ι → ℕ → ℕ → Matrix ι ι k)
    (hL : ∀ a m x b, 1 ≤ m → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ m = (θ x / θ b) • (1 : Module.End k V) ∧
        ∀ l, ΘL a m l x b = LinearMap.trace k V (E ^ l))
    (hR : ∀ a l i x, 1 ≤ l → ∃ (V : Type w) (_ : AddCommGroup V) (_ : Module k V)
      (_ : Module.Finite k V) (E : Module.End k V),
      E ^ l = (θ x / θ i) • (1 : Module.End k V) ∧
        ∀ m, ΘR a l m i x = LinearMap.trace k V (E ^ m))
    (hF : ∀ a m l, 1 ≤ m → 1 ≤ l → s * ΘL a m l = ΘR a l m * s)
    (hV : ∀ a, s * ΘL a 1 0 = Matrix.diagonal (fun i => s i a / s i zero) * s)
    (hunit : ∀ a, ΘL a 1 0 a zero ≠ 0) (hΓ : Gamma N ≤ ρ.ker)
    (ρ' : SL(2, ℤ) →* GL ι k) (hρ' : ∀ g, ProjGenLinGroup.mk (ρ' g) = ρ g)
    {n : ℕ} (hn : 0 < n) (hNn : N ∣ n) (hΓ' : Gamma n ≤ ρ'.ker) (σ : k ≃+* k) :
    ((ρ' T : Matrix ι ι k).map σ).map σ *
        ((ρ' S : Matrix ι ι k).map σ * (((ρ' S)⁻¹ : GL ι k) : Matrix ι ι k)) =
      (ρ' S : Matrix ι ι k).map σ * (((ρ' S)⁻¹ : GL ι k) : Matrix ι ι k) *
        (ρ' T : Matrix ι ι k) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : k) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  have : Nonempty ι := ⟨zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
  -- the exponent of `σ` on the `n`-th roots of unity
  obtain ⟨i, -, hiζ⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ)
    (by rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = i + n := ⟨_, rfl⟩
  have hσ : σ ζ = ζ ^ u := by rw [hu, pow_add, hiζ, hζ.pow_eq_one, mul_one]
  have hcop : Nat.Coprime u n :=
    (hζ.pow_iff_coprime hn u).mp (by rw [← hσ]; exact hζ.map_of_injective σ.injective)
  obtain ⟨v, w, huv⟩ : ∃ v w : ℤ, (u : ℤ) * v + n * w = 1 := by
    have := Nat.gcd_eq_gcd_ab u n
    rw [hcop.gcd_eq_one] at this
    exact ⟨Nat.gcdA u n, Nat.gcdB u n, by exact_mod_cast this.symm⟩
  obtain ⟨q, hq⟩ := hNn
  -- the automorphism on invertible matrices
  obtain ⟨φ, hφ⟩ : ∃ φ : GL ι k →* GL ι k,
      ∀ g : GL ι k, (φ g : Matrix ι ι k) = (g : Matrix ι ι k).map σ :=
    ⟨Matrix.GeneralLinearGroup.map (σ : k →+* k), fun g => rfl⟩
  have hconj : ∀ (g : SL(2, ℤ)) (M : Matrix ι ι k), projConj (ρ g) M =
      (ρ' g : Matrix ι ι k) * M * (((ρ' g)⁻¹ : GL ι k) : Matrix ι ι k) := by
    intro g M
    rw [← hρ', projConj_mk]
  -- the lift of `T` is diagonal, with `n`-th roots of unity on the diagonal
  obtain ⟨z, hz⟩ := exists_coe_eq_smul_of_mk_eq_mk ((hρ' T).trans hT)
  have hTn : ρ' T ^ n = 1 := by
    rw [← map_pow]
    have h1 := ModularGroup_T_pow_mem_Gamma (n : ℤ) (n : ℤ) dvd_rfl
    rw [Int.natAbs_natCast, zpow_natCast] at h1
    exact hΓ' h1
  have hτ : ∀ a, (z * θ a) ^ n = 1 := by
    intro a
    have h1 := congrArg (fun g : GL ι k => (g : Matrix ι ι k) a a) hTn
    simp only [Units.val_pow_eq_pow_val, Units.val_one, Matrix.one_apply_eq] at h1
    rw [hz, hB, ← Matrix.diagonal_smul, Matrix.diagonal_pow, Matrix.diagonal_apply_eq] at h1
    exact h1
  have hφT : φ (ρ' T) = ρ' T ^ u := by
    apply Units.ext
    rw [hφ, Units.val_pow_eq_pow_val, hz, hB, ← Matrix.diagonal_smul, Matrix.diagonal_pow,
      Matrix.diagonal_map (map_zero _)]
    congr 1
    funext a
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (hτ a)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    rw [← hj, map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]
  -- the fusion matrices are fixed by `σ`
  have hσn : ∀ a, (ΘL a 1 0).map σ = ΘL a 1 0 := by
    intro a
    ext x b
    obtain ⟨V, _, _, _, E, -, htr⟩ := hL a 1 x b le_rfl
    rw [Matrix.map_apply, htr, pow_zero, Module.End.one_eq_id, LinearMap.trace_id, map_natCast]
  -- the scalar matrix
  obtain ⟨W, hW⟩ : ∃ W : SL(2, ℤ),
      W = T ^ (-(u : ℤ)) * S * T ^ (-v) * S * T ^ (-(u : ℤ)) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : GL ι k, Y = (ρ' W)⁻¹ * φ (ρ' S⁻¹) := ⟨_, rfl⟩
  have hYcomm : ∀ (j : ℕ) (a : ι), projConj (ρ (T ^ j)) (Y : Matrix ι ι k) * ΘL a 1 0 =
      ΘL a 1 0 * projConj (ρ (T ^ j)) (Y : Matrix ι ι k) := by
    intro j a
    -- an exponent `l ≥ 1` with `j + u * l ≡ 0` modulo `N`
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = (-v * j) % N + N :=
      ⟨((-v * j) % N + N).toNat, Int.toNat_of_nonneg
        (add_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN.ne')) (Int.natCast_nonneg _))⟩
    have hl1 : 1 ≤ l := by
      have h1 : (0 : ℤ) ≤ (-v * j) % N := Int.emod_nonneg _ (by exact_mod_cast hN.ne')
      have h2 : (1 : ℤ) ≤ N := by exact_mod_cast hN
      have h3 : (1 : ℤ) ≤ l := by rw [hl]; linarith
      exact_mod_cast h3
    have hdvd : (N : ℤ) ∣ (j : ℤ) + u * l := by
      refine ⟨j * q * w + u - u * ((-v * j) / N), ?_⟩
      have h1 := Int.emod_add_mul_ediv (-v * j) N
      rw [hq] at huv
      push_cast at huv
      rw [hl]
      linear_combination (-(j : ℤ)) * huv + (u : ℤ) * h1
    have hTj : ρ (T ^ j) = ρ (T ^ (-((u * l : ℕ) : ℤ))) := by
      have h1 := ModularGroup_T_pow_mem_Gamma (N : ℤ) ((j : ℤ) + u * l) hdvd
      rw [Int.natAbs_natCast] at h1
      have h2 : ρ (T ^ ((j : ℤ) + u * l)) = 1 := hΓ h1
      have h3 : (T : SL(2, ℤ)) ^ j = T ^ ((j : ℤ) + u * l) * T ^ (-((u * l : ℕ) : ℤ)) := by
        rw [← zpow_add, ← zpow_natCast]
        congr 1
        push_cast
        ring
      rw [h3, map_mul, h2, one_mul]
    have hper := map_projConj_eq_of_trace_families ρ hS hT hN hAs hc hB hθ ΘL ΘR hL hR hF hV hΓ σ
      hn ⟨q, hq⟩ hζ hσ huv a hl1
    rw [← hW, hconj, hconj, Matrix.map_mul, Matrix.map_mul, hσn, ← hφ, ← hφ, map_inv φ] at hper
    have hcomm := inv_mul_commute_of_conj_eq_conj hper
    have hPQ : (ρ' (W * T ^ (u * l)))⁻¹ * φ (ρ' (S⁻¹ * T ^ l)) =
        ρ' (T ^ (-((u * l : ℕ) : ℤ))) * Y * (ρ' (T ^ (-((u * l : ℕ) : ℤ))))⁻¹ := by
      have e1 : ρ' (W * T ^ (u * l)) = ρ' W * ρ' T ^ (u * l) := by rw [map_mul, map_pow]
      have e2 : φ (ρ' (S⁻¹ * T ^ l)) = φ (ρ' S⁻¹) * ρ' T ^ (u * l) := by
        rw [map_mul, map_mul, map_pow, map_pow, hφT, ← pow_mul]
      have e3 : ρ' (T ^ (-((u * l : ℕ) : ℤ))) = (ρ' T ^ (u * l))⁻¹ := by
        rw [map_zpow, zpow_neg, zpow_natCast]
      rw [e1, e2, e3, hYdef, _root_.mul_inv_rev, inv_inv]
      simp only [mul_assoc]
    rw [hTj, hconj, ← Units.val_mul, ← Units.val_mul, ← hPQ]
    exact hcomm
  obtain ⟨y, hy⟩ := eq_smul_one_of_forall_projConj_pow_commute ρ hS hT
    (Nat.cast_ne_zero.mpr hN.ne') hAs hc hB hθ hs0 (fun a => ΘL a 1 0) hV hunit
    (Y : Matrix ι ι k) hYcomm
  have hYc : ∀ X : GL ι k, Commute Y X := by
    intro X
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hy, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one]
  -- the matrix `G`
  obtain ⟨h, hh⟩ : ∃ h : SL(2, ℤ), h = S * W := ⟨_, rfl⟩
  have hG : φ (ρ' S) * (ρ' S)⁻¹ = Y⁻¹ * ρ' h⁻¹ := by
    have h1 : φ (ρ' S⁻¹) = ρ' W * Y := by rw [hYdef, mul_inv_cancel_left]
    have h2 : φ (ρ' S) = (φ (ρ' S⁻¹))⁻¹ := by rw [map_inv, map_inv, inv_inv]
    rw [h2, h1, hh, _root_.mul_inv_rev, _root_.mul_inv_rev, map_mul, map_inv, map_inv, mul_assoc]
  have hcoe : (h : Matrix (Fin 2) (Fin 2) ℤ) =
      !![v, -((u : ℤ) * v - 1); (u : ℤ) * v - 1, -(u : ℤ) * (u * v - 2)] := by
    rw [hh, hW, SpecialLinearGroup.coe_mul, coe_S]
    have h1 := coe_T_zpow_mul_S_mul_T_zpow_mul_S_mul_T_zpow (-(u : ℤ)) (-v)
    rw [h1, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmem : h⁻¹ * T * h * T ^ (-((u : ℤ) ^ 2)) ∈ Gamma n := by
    apply inv_mul_T_mul_mul_T_zpow_mem_Gamma
    · rw [hcoe]
      exact ⟨-w, by simp; linear_combination huv⟩
    · rw [hcoe]
      refine ⟨(u : ℤ) ^ 2 * w * (2 + n * w), ?_⟩
      simp
      linear_combination ((u : ℤ) ^ 2 * (u * v - 3 - n * w)) * huv
  have hφφT : φ (φ (ρ' T)) = ρ' (h⁻¹ * T * h) := by
    have h1 : ρ' (h⁻¹ * T * h * T ^ (-((u : ℤ) ^ 2))) = 1 := hΓ' hmem
    rw [map_mul, mul_eq_one_iff_eq_inv, ← map_inv, zpow_neg, inv_inv] at h1
    rw [h1, hφT, map_pow, hφT, ← pow_mul, ← map_pow, ← zpow_natCast]
    congr 2
    push_cast
    ring
  have key : φ (φ (ρ' T)) * (φ (ρ' S) * (ρ' S)⁻¹) = φ (ρ' S) * (ρ' S)⁻¹ * ρ' T := by
    have hc' : ρ' (h⁻¹ * T * h) * Y⁻¹ = Y⁻¹ * ρ' (h⁻¹ * T * h) := ((hYc _).inv_left).eq.symm
    rw [hφφT, hG, ← mul_assoc, hc', mul_assoc Y⁻¹, mul_assoc Y⁻¹, ← map_mul, ← map_mul,
      mul_inv_cancel_right]
  have key' := congrArg (fun g : GL ι k => (g : Matrix ι ι k)) key
  simp only [Units.val_mul, hφ] at key'
  exact key'

end GaloisSymmetry

end ModularData
