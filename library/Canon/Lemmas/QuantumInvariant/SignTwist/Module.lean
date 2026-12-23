/-
A module of a quantum group at the negative of the parameter.
-/
import Canon.Lemmas.QuantumInvariant.SignTwist.Generated
import Canon.Lemmas.QuantumInvariant.SignTwist.HalfForm
import Canon.Lemmas.QuantumInvariant.SignTwist.Serre
import Canon.Lemmas.QuantumInvariant.SignTwist.WeightBasis

/-!
# Sums of highest weight modules at the negative of the parameter

Let `ρ` be a sum of highest weight modules at the parameter `v = s ^ D`, written in a basis of
weight vectors: the basis vector `a` has the colour `col a` and the weight `col a - β a`, with `β a`
in the root lattice.  Let `ζ` be a unit with `ζ ^ (2 D) = 1`, so that the parameter at `ζ * s` is
`v' = v` or `v' = -v`.  Multiplying the columns of the matrices of the `E_i` and the `F_i` by signs
gives a sum of highest weight modules at the parameter `v'`, with the same colours.

## Main results

* `QuantumInvariant.SignTwist.exists_module`: the module at `v'`.
* `QuantumInvariant.SignTwist.isHighestWeightSum`: it is a sum of highest weight modules.
-/

namespace QuantumInvariant

namespace SignTwist

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K} {col β : ι → I → ℤ}

/-- In a basis of weight vectors the matrix of an element which multiplies the weights by `v ^ δ`
under conjugation by the torus has entries only at pairs of basis vectors whose weights differ by
`δ`. -/
theorem eq_of_torus_mul_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a))
    {M : Matrix ι ι K} {δ : I → ℤ}
    (hM : ∀ i, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) * M =
      (((s ^ C.index) ^ ((C.d i : ℤ) * δ i) : Kˣ) : K) •
        (M * ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))))
    {a b : ι} (hab : M a b ≠ 0) :
    col a - C.toWeight (β a) = col b - C.toWeight (β b) + δ := by
  funext i
  have h := congrFun (congrFun (hM i) a) b
  rw [hK i, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul, mul_left_comm,
    mul_comm _ (M a b)] at h
  have h1 := mul_left_cancel₀ hab h
  rw [← Units.val_mul, ← zpow_add, Units.val_inj] at h1
  have h2 := zpow_injective_of_not_root hq h1
  have h3 : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  refine mul_left_cancel₀ h3 ?_
  rw [h2, Pi.add_apply]
  ring

section Support

variable (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
  (hρ : ∀ u a b, col a ≠ col b → ρ u a b = 0)
  (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a))

include hC hq hρ hK

/-- The matrix of `E_i` has entries only at pairs of basis vectors of one colour, the weight of the
first being larger by `α_i`. -/
theorem eq_of_E_ne_zero {i : I} {a b : ι}
    (h : ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) a b ≠ 0) :
    col a = col b ∧ β b = β a + Pi.single i 1 := by
  have h1 : col a = col b := by_contra fun hab => h (hρ _ a b hab)
  refine ⟨h1, hC.toWeight_injective ?_⟩
  have h2 := eq_of_torus_mul_ne_zero hq hK (δ := C.simpleRoot i) (fun j => by
    rw [← map_mul, Uq.K_mul_E, map_smul, map_mul, pairing_rootLattice_single_one]
    rfl) h
  rw [C.toWeight_add, C.toWeight_single]
  rw [h1, sub_add, sub_right_inj] at h2
  rw [h2, sub_add_cancel]

/-- The matrix of `F_i` has entries only at pairs of basis vectors of one colour, the weight of the
first being smaller by `α_i`. -/
theorem eq_of_F_ne_zero {i : I} {a b : ι}
    (h : ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) a b ≠ 0) :
    col a = col b ∧ β a = β b + Pi.single i 1 := by
  have h1 : col a = col b := by_contra fun hab => h (hρ _ a b hab)
  refine ⟨h1, hC.toWeight_injective ?_⟩
  have h2 := eq_of_torus_mul_ne_zero hq hK (δ := -C.simpleRoot i) (fun j => by
    rw [← map_mul, Uq.K_mul_F, map_smul, map_mul, pairing_rootLattice_single_one, Pi.neg_apply,
      mul_neg]
    rfl) h
  rw [C.toWeight_add, C.toWeight_single]
  rw [h1, ← sub_eq_add_neg, sub_sub, sub_right_inj] at h2
  exact h2

end Support

/-- A diagonal matrix commutes with a matrix up to a scalar if its entries at the rows and columns
of the entries of the matrix differ by this scalar. -/
theorem diagonal_mul_eq_smul {d : ι → K} {M : Matrix ι ι K} {c : K}
    (h : ∀ a b, M a b ≠ 0 → d a = c * d b) :
    Matrix.diagonal d * M = c • (M * Matrix.diagonal d) := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  by_cases hM : M a b = 0
  · rw [hM, mul_zero, zero_mul, mul_zero]
  · rw [h a b hM]
    ring

/-- Powers of a sign are equal when their exponents have the same parity. -/
theorem zpow_eq_zpow_of_even {η : Kˣ} (hη : η ^ (2 : ℤ) = 1) {m n : ℤ} (h : Even (m + n)) :
    η ^ m = η ^ n := by
  obtain ⟨k, hk⟩ := h
  have h1 : m = 2 * (k - n) + n := by omega
  rw [h1, zpow_add, zpow_mul, hη, one_zpow, one_mul]

variable (C) in
/-- The sign by which the column of the basis vector `a` in the matrix of `E_i` is multiplied. -/
noncomputable def raiseSign (ζ : Kˣ) (β : ι → I → ℤ) (i : I) (a : ι) : Kˣ :=
  (ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (β a)

variable (C) in
/-- The sign by which the column of the basis vector `a` in the matrix of `F_i` is multiplied. -/
noncomputable def lowerSign (ζ : Kˣ) (col β : ι → I → ℤ) (i : I) (a : ι) : Kˣ :=
  (ζ ^ C.index) ^ (C.d i * col a i + C.halfForm (β a) (Pi.single i 1))

omit [Fintype ι] [DecidableEq ι] in
/-- The sign of `E_i` at two basis vectors whose weights differ by `α_j`. -/
theorem raiseSign_eq {ζ : Kˣ} (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) (i j : I) {a b : ι}
    (h : β a = β b + Pi.single j 1 ∨ β b = β a + Pi.single j 1) :
    raiseSign C ζ β i a =
      (ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (Pi.single j 1) * raiseSign C ζ β i b := by
  rw [raiseSign, raiseSign, ← zpow_add]
  refine zpow_eq_zpow_of_even hζ ?_
  rcases h with h | h <;> rw [h, C.halfForm_add_right]
  exacts [⟨C.halfForm (Pi.single i 1) (β b) + C.halfForm (Pi.single i 1) (Pi.single j 1), by ring⟩,
    ⟨C.halfForm (Pi.single i 1) (β a) + C.halfForm (Pi.single i 1) (Pi.single j 1), by ring⟩]

omit [Fintype ι] [DecidableEq ι] in
/-- The sign of `F_i` at two basis vectors of one colour whose weights differ by `α_j`. -/
theorem lowerSign_eq {ζ : Kˣ} (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) (i j : I) {a b : ι}
    (hcol : col a = col b) (h : β a = β b + Pi.single j 1 ∨ β b = β a + Pi.single j 1) :
    lowerSign C ζ col β i a =
      (ζ ^ C.index) ^ C.halfForm (Pi.single j 1) (Pi.single i 1) * lowerSign C ζ col β i b := by
  rw [lowerSign, lowerSign, ← zpow_add, hcol]
  refine zpow_eq_zpow_of_even hζ ?_
  rcases h with h | h <;> rw [h, C.halfForm_add_left]
  exacts [⟨C.d i * col b i + C.halfForm (β b) (Pi.single i 1) +
    C.halfForm (Pi.single j 1) (Pi.single i 1), by ring⟩, ⟨C.d i * col b i +
      C.halfForm (β a) (Pi.single i 1) + C.halfForm (Pi.single j 1) (Pi.single i 1), by ring⟩]

/-- The value of the half form at a simple root is the symmetrizer. -/
theorem halfForm_single_self (i : I) : C.halfForm (Pi.single i 1) (Pi.single i 1) = C.d i := by
  have h := C.halfForm_add_swap (Pi.single i 1) (Pi.single i 1)
  rw [C.toWeight_single, C.form_single_left, CartanDatum.simpleRoot, C.cartan_diag] at h
  omega

/-- The Serre relation at `v'`. -/
theorem qSerre_twist {ζ : Kˣ} (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) {i j : I} (hij : i ≠ j)
    {x z g h : Matrix ι ι K} {a : K} {b b' : ℤ} (hgx : g * x = a • (x * g))
    (hgz : g * z = (((ζ ^ C.index) ^ b : Kˣ) : K) • (z * g))
    (hhx : h * x = (((ζ ^ C.index) ^ b' : Kˣ) : K) • (x * h)) (hgh : g * h = h * g)
    (hb : b + b' = C.d i * C.cartan i j)
    (h0 : qSerre K ((s ^ C.index) ^ C.d i) (C.serreExp i j) x z = 0) :
    qSerre K (((ζ * s) ^ C.index) ^ C.d i) (C.serreExp i j) (x * g) (z * h) = 0 := by
  have hn : (1 : ℤ) - C.serreExp i j = C.cartan i j := by
    have := C.cartan_nonpos i j hij
    unfold CartanDatum.serreExp
    omega
  have hsplit : ∀ m : ℤ, (((ζ * s) ^ C.index) ^ C.d i) ^ m =
      (ζ ^ C.index) ^ (C.d i * m) * ((s ^ C.index) ^ C.d i) ^ m := fun m => by
    rw [mul_zpow, mul_pow, mul_zpow, zpow_mul, zpow_natCast]
  refine qSerre_mul_right_eq_zero_of_sq_eq ?_ hgx hgz hhx hgh ?_ h0
  · rw [hsplit, mul_comm (C.d i : ℤ), zpow_mul, hζ, one_zpow, one_mul]
  · rw [hn, hsplit, ← Units.val_mul, ← Units.val_mul, mul_right_comm, mul_comm _ (_ ^ b),
      ← zpow_add]
    congr 2
    refine zpow_eq_zpow_of_even hζ ⟨b + b', ?_⟩
    rw [← hb]
    ring

/-- The quotients `(v ^ (d m) - v ^ (-d m)) / (v ^ d - v ^ (-d))` at `v` and at `η v`, for a sign
`η`. -/
theorem inv_sub_mul_sub_eq {η v : Kˣ} (hη : η ^ (2 : ℤ) = 1) (d : ℕ) (m : ℤ) :
    ((((η * v) ^ d : Kˣ) : K) - (((η * v) ^ d)⁻¹ : Kˣ))⁻¹ *
        ((((η * v) ^ m : Kˣ) : K) - ((η * v) ^ (-m) : Kˣ)) =
      ((η ^ ((d : ℤ) + m) : Kˣ) : K) *
        ((((v ^ d : Kˣ) : K) - ((v ^ d)⁻¹ : Kˣ))⁻¹ * (((v ^ m : Kˣ) : K) - (v ^ (-m) : Kˣ))) := by
  have hneg : ∀ n : ℤ, η ^ (-n) = η ^ n := fun n => zpow_eq_zpow_of_even hη ⟨0, by ring⟩
  have h1 : ∀ n : ℤ, (((η * v) ^ n : Kˣ) : K) - ((η * v) ^ (-n) : Kˣ) =
      ((η ^ n : Kˣ) : K) * (((v ^ n : Kˣ) : K) - (v ^ (-n) : Kˣ)) := fun n => by
    rw [mul_zpow, mul_zpow, hneg, Units.val_mul, Units.val_mul, mul_sub]
  have h2 := h1 d
  simp only [zpow_neg, zpow_natCast] at h2
  have h3 : (((η ^ d : Kˣ) : K))⁻¹ = ((η ^ (d : ℤ) : Kˣ) : K) := by
    rw [← Units.val_inv_eq_inv_val, ← zpow_natCast, ← zpow_neg, hneg]
  rw [h1, h2, mul_inv, h3, zpow_add, Units.val_mul]
  ring

/-- The module `ρ'` at the parameter `v'` arises from the module `ρ` at the parameter `v`, written
in a basis of weight vectors of weights `col a - β a`: the columns of the matrices of the `E_i` and
the `F_i` are multiplied by signs, and the basis vectors keep their weights. -/
structure IsSignTwist (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (col β : ι → I → ℤ) (ζ : Kˣ)
    (ρ' : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K) : Prop where
  /-- the matrices of the `E_i` -/
  map_E : ∀ i, ρ' (Uq.E K _ _ i) =
    ρ (Uq.E K _ _ i) * Matrix.diagonal fun a => (raiseSign C ζ β i a : K)
  /-- the matrices of the `F_i` -/
  map_F : ∀ i, ρ' (Uq.F K _ _ i) =
    ρ (Uq.F K _ _ i) * Matrix.diagonal fun a => (lowerSign C ζ col β i a : K)
  /-- the weights of the basis vectors -/
  isWeightBasis : IsWeightBasis C (ζ * s) ρ' fun a => col a - C.toWeight (β a)

omit [DecidableEq I] in
/-- The pairing of an element of the root lattice with a simple root. -/
theorem pairing_rootLattice_eq_sum (i : I) (γ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i γ = ∑ j, γ j * (C.d j * C.simpleRoot i j) := by
  show Finsupp.liftAddHom _ γ = _
  rw [Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ fun j => map_zero _]
  rfl

/-- **The module at the parameter `v'`.**  The matrices of the `E_i` and the `F_i` with their
columns multiplied by signs, and the diagonal matrices with the powers of `v'` in place of those of
`v`, satisfy the relations of the quantum group at `v'`. -/
theorem exists_module (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hρ : ∀ u a b, col a ≠ col b → ρ u a b = 0)
    (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a))
    {ζ : Kˣ} (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) :
    ∃ ρ' : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K,
      IsSignTwist ρ col β ζ ρ' := by
  have hE := fun i a b => eq_of_E_ne_zero (i := i) (a := a) (b := b) hC hq hρ hK
  have hF := fun i a b => eq_of_F_ne_zero (i := i) (a := a) (b := b) hC hq hρ hK
  have hSE : ∀ i j, (Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) * ρ (Uq.E K _ _ j) =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (Pi.single j 1) : Kˣ) : K) •
        (ρ (Uq.E K _ _ j) * Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) := fun i j =>
    diagonal_mul_eq_smul fun a b hab => by
      rw [raiseSign_eq hζ i j (Or.inr (hE j a b hab).2), Units.val_mul]
  have hSF : ∀ i j, (Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) * ρ (Uq.F K _ _ j) =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (Pi.single j 1) : Kˣ) : K) •
        (ρ (Uq.F K _ _ j) * Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) := fun i j =>
    diagonal_mul_eq_smul fun a b hab => by
      rw [raiseSign_eq hζ i j (Or.inl (hF j a b hab).2), Units.val_mul]
  have hTE : ∀ i j, (Matrix.diagonal fun a => (lowerSign C ζ col β i a : K)) * ρ (Uq.E K _ _ j) =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single j 1) (Pi.single i 1) : Kˣ) : K) •
        (ρ (Uq.E K _ _ j) * Matrix.diagonal fun a => (lowerSign C ζ col β i a : K)) := fun i j =>
    diagonal_mul_eq_smul fun a b hab => by
      rw [lowerSign_eq hζ i j (hE j a b hab).1 (Or.inr (hE j a b hab).2), Units.val_mul]
  have hTF : ∀ i j, (Matrix.diagonal fun a => (lowerSign C ζ col β i a : K)) * ρ (Uq.F K _ _ j) =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single j 1) (Pi.single i 1) : Kˣ) : K) •
        (ρ (Uq.F K _ _ j) * Matrix.diagonal fun a => (lowerSign C ζ col β i a : K)) := fun i j =>
    diagonal_mul_eq_smul fun a b hab => by
      rw [lowerSign_eq hζ i j (hF j a b hab).1 (Or.inl (hF j a b hab).2), Units.val_mul]
  have hdd : ∀ d d' : ι → K, Matrix.diagonal d * Matrix.diagonal d' =
      Matrix.diagonal d' * Matrix.diagonal d := fun d d' => by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun a => mul_comm _ _)
  have hEF : ∀ i j, ρ (Uq.E K _ _ i) * (Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) *
      (ρ (Uq.F K _ _ j) * Matrix.diagonal fun a => (lowerSign C ζ col β j a : K)) =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (Pi.single j 1) : Kˣ) : K) •
        (ρ (Uq.E K _ _ i * Uq.F K _ _ j) * ((Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) *
          Matrix.diagonal fun a => (lowerSign C ζ col β j a : K))) := fun i j => by
    rw [mul_assoc, ← mul_assoc (Matrix.diagonal _), hSF, map_mul]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  have hFE : ∀ i j, ρ (Uq.F K _ _ j) * (Matrix.diagonal fun a => (lowerSign C ζ col β j a : K)) *
      (ρ (Uq.E K _ _ i) * Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (Pi.single j 1) : Kˣ) : K) •
        (ρ (Uq.F K _ _ j * Uq.E K _ _ i) * ((Matrix.diagonal fun a => (raiseSign C ζ β i a : K)) *
          Matrix.diagonal fun a => (lowerSign C ζ col β j a : K))) := fun i j => by
    rw [mul_assoc, ← mul_assoc (Matrix.diagonal _), hTE, map_mul,
      hdd fun a => (raiseSign C ζ β i a : K)]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  refine ⟨Uq.lift (fun i => ρ (Uq.E K _ _ i) * Matrix.diagonal fun a => (raiseSign C ζ β i a : K))
    (fun i => ρ (Uq.F K _ _ i) * Matrix.diagonal fun a => (lowerSign C ζ col β i a : K))
    (fun γ => Matrix.diagonal fun a =>
      ((((ζ * s) ^ C.index) ^ (∑ i, γ i * (C.d i * (col a - C.toWeight (β a)) i)) : Kˣ) : K))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun i => Uq.lift_E .., fun i => Uq.lift_F .., fun i => ?_⟩
  · simp
  · intro μ ν
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg _ (funext fun a => ?_)
    rw [← Units.val_mul, ← zpow_add, ← Finset.sum_add_distrib]
    simp only [Finsupp.add_apply, add_mul]
  · intro μ i
    rw [← mul_assoc, mul_assoc (ρ _), hdd, ← mul_assoc, ← smul_mul_assoc]
    congr 1
    refine diagonal_mul_eq_smul fun a b hab => ?_
    rw [← Units.val_mul, ← zpow_add, pairing_rootLattice_eq_sum, ← Finset.sum_add_distrib,
      (hE i a b hab).1, (hE i a b hab).2, C.toWeight_add, C.toWeight_single]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · intro μ i
    rw [← mul_assoc, mul_assoc (ρ _), hdd, ← mul_assoc, ← smul_mul_assoc]
    congr 1
    refine diagonal_mul_eq_smul fun a b hab => ?_
    rw [← Units.val_mul, ← zpow_add, pairing_rootLattice_eq_sum, neg_add_eq_sub,
      ← Finset.sum_sub_distrib, (hF i a b hab).1, (hF i a b hab).2, C.toWeight_add,
      C.toWeight_single]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  · intro i
    rw [hEF, hFE, ← smul_sub, ← sub_mul, ← map_sub, Uq.E_mul_F_sub, map_smul, map_sub,
      LatticeDatum.rootLattice_root, hK.map_K, hK.map_K]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, smul_eq_mul]
      have h1 : ∑ j, (Finsupp.single i (1 : ℤ)) j * (C.d j * (col a - C.toWeight (β a)) j) =
          C.d i * (col a - C.toWeight (β a)) i := by
        simp [Finsupp.single_apply]
      have h2 : ∑ j, (-Finsupp.single i (1 : ℤ)) j * (C.d j * (col a - C.toWeight (β a)) j) =
          -(C.d i * (col a - C.toWeight (β a)) i) := by
        rw [← h1, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => neg_mul _ _
      have h3 : (ζ ^ C.index) ^ C.halfForm (Pi.single i 1) (Pi.single i 1) *
          (raiseSign C ζ β i a * lowerSign C ζ col β i a) =
          (ζ ^ C.index) ^ ((C.d i : ℤ) + C.d i * (col a - C.toWeight (β a)) i) := by
        rw [raiseSign, lowerSign, ← zpow_add, ← zpow_add, halfForm_single_self]
        refine zpow_eq_zpow_of_even hζ ⟨C.d i + C.d i * col a i, ?_⟩
        have h4 := C.halfForm_add_swap (Pi.single i 1) (β a)
        rw [C.form_single_left] at h4
        rw [Pi.sub_apply]
        linear_combination h4
      rw [h1, h2, mul_zpow, inv_sub_mul_sub_eq hζ, ← h3, Units.val_mul, Units.val_mul]
      ring
    · simp [Matrix.diagonal_apply_ne _ hab]
  · intro i j hij
    rw [hEF, hFE, Uq.E_mul_F_comm hij]
  · intro i j hij
    exact qSerre_twist hζ hij (hSE i i) (hSE i j) (hSE j i) (hdd _ _)
      (by rw [C.halfForm_add_swap, C.toWeight_single, C.form_single_left]; rfl) (by
        rw [← map_qSerre, Uq.qSerre_E hij, map_zero])
  · intro i j hij
    exact qSerre_twist hζ hij (hTF i i) (hTF i j) (hTF j i) (hdd _ _)
      (by rw [add_comm, C.halfForm_add_swap, C.toWeight_single, C.form_single_left]; rfl) (by
        rw [← map_qSerre, Uq.qSerre_F hij, map_zero])
  · rw [Uq.lift_K]
    refine congrArg _ (funext fun a => ?_)
    simp [Finsupp.single_apply]

/-- The parameter `v'` is not a root of unity. -/
theorem twist_pow_ne_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {ζ : Kˣ}
    (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1) (n : ℕ) (hn : n ≠ 0) : ((ζ * s) ^ C.index) ^ n ≠ 1 := by
  intro h
  refine hq (n * 2) (by omega) ?_
  have h1 : (((ζ * s) ^ C.index) ^ n) ^ 2 = 1 := by rw [h, one_pow]
  rw [mul_zpow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2, pow_mul,
    ← zpow_natCast _ 2, Nat.cast_ofNat, hζ, one_pow, one_mul] at h1
  rwa [mul_comm n 2]

section Twist

variable {ζ : Kˣ} {ρ' : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The blocks of basis vectors of one colour are stable. -/
theorem IsSignTwist.apply_eq_zero (h : IsSignTwist ρ col β ζ ρ')
    (hρ : ∀ u a b, col a ≠ col b → ρ u a b = 0)
    (u : Uq K ((ζ * s) ^ C.index) (RootDatum.rootLattice C)) (a b : ι) (hab : col a ≠ col b) :
    ρ' u a b = 0 := by
  have hd : ∀ d : ι → K, Matrix.diagonal d ∈ blockSubring (K := K) col := fun d a b hab =>
    Matrix.diagonal_apply_ne _ fun h : a = b => hab (h ▸ rfl)
  have hmem : ∀ u, ρ' u ∈ blockSubring (K := K) col := fun u => by
    induction u using Uq.induction_on with
    | algebraMap r =>
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      exact hd _
    | E i => rw [h.map_E]; exact Subring.mul_mem _ (hρ _) (hd _)
    | F i => rw [h.map_F]; exact Subring.mul_mem _ (hρ _) (hd _)
    | K γ => rw [h.isWeightBasis.map_K]; exact hd _
    | add a b ha hb => rw [map_add]; exact Subring.add_mem _ ha hb
    | mul a b ha hb => rw [map_mul]; exact Subring.mul_mem _ ha hb
  exact hmem u a b hab

/-- A vector of one colour and one weight is an eigenvector of the signs of the `E_i`. -/
theorem IsSignTwist.map_E_mulVec (h : IsSignTwist ρ col β ζ ρ') (i : I) {ν : I → ℤ} {w : ι → K}
    (hw : ∀ b, w b ≠ 0 → β b = ν) :
    (ρ' (Uq.E K _ _ i)).mulVec w =
      (((ζ ^ C.index) ^ C.halfForm (Pi.single i 1) ν : Kˣ) : K) • (ρ (Uq.E K _ _ i)).mulVec w := by
  rw [h.map_E, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  funext b
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hb : w b = 0
  · rw [hb, mul_zero, mul_zero]
  · rw [raiseSign, hw b hb]

/-- A vector of one colour and one weight is an eigenvector of the signs of the `F_i`. -/
theorem IsSignTwist.map_F_mulVec (h : IsSignTwist ρ col β ζ ρ') (i : I) {μ ν : I → ℤ} {w : ι → K}
    (hw : ∀ b, w b ≠ 0 → col b = μ ∧ β b = ν) :
    (ρ' (Uq.F K _ _ i)).mulVec w =
      (((ζ ^ C.index) ^ (C.d i * μ i + C.halfForm ν (Pi.single i 1)) : Kˣ) : K) •
        (ρ (Uq.F K _ _ i)).mulVec w := by
  rw [h.map_F, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1
  funext b
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases hb : w b = 0
  · rw [hb, mul_zero, mul_zero]
  · rw [lowerSign, (hw b hb).1, (hw b hb).2]

/-- **The module at `v'` is a sum of highest weight modules** with the colours of the module at
`v`. -/
theorem IsSignTwist.isHighestWeightSum (h : IsSignTwist ρ col β ζ ρ') (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hζ : (ζ ^ C.index) ^ (2 : ℤ) = 1)
    (hρ : IsHighestWeightSum C s ρ col)
    (hK : IsWeightBasis C s ρ fun a => col a - C.toWeight (β a)) :
    IsHighestWeightSum C (ζ * s) ρ' col := by
  have hE := fun i a b => eq_of_E_ne_zero (i := i) (a := a) (b := b) hC hq hρ.1 hK
  have hF := fun i a b => eq_of_F_ne_zero (i := i) (a := a) (b := b) hC hq hρ.1 hK
  refine isHighestWeightSum_of_generated hC (twist_pow_ne_one hq hζ)
    h.isWeightBasis.iSup_weightVectors_eq_top (h.apply_eq_zero hρ.1) fun a => ?_
  obtain ⟨⟨z, hz, hzb, hzw, hzs⟩, hirr⟩ := hρ.2 a
  have hcol : ∀ b, z b ≠ 0 → col b = col a := fun b hb => by_contra fun hab => hb (hzb b hab)
  have hβ : ∀ b, z b ≠ 0 → β b = 0 := fun b hb => by
    have h1 := (hK.isWeightVector_iff hq).1 hzw b hb
    rw [hcol b hb, sub_eq_self, ← C.toWeight_zero] at h1
    exact hC.toWeight_injective h1
  refine ⟨z, hz, hzb, (h.isWeightBasis.isWeightVector_iff (twist_pow_ne_one hq hζ)).2
    ((hK.isWeightVector_iff hq).1 hzw), fun i => ?_, fun t ht => ?_⟩
  · rw [h.map_E_mulVec i hβ, hzs i, smul_zero]
  · -- the vectors of one weight in the submodule generated by `z` span a submodule for `v`
    let G : Set (ι → K) := {w | (∃ ν, ∀ b, w b ≠ 0 → col b = col a ∧ β b = ν) ∧
      ∃ u, (ρ' u).mulVec z = w}
    have hgen : ∀ u, (∀ w ∈ G, (ρ u).mulVec w ∈ Submodule.span K G) →
        ∀ w ∈ Submodule.span K G, (ρ u).mulVec w ∈ Submodule.span K G := fun u hu w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw => exact hu w hw
      | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx
    have hinv : ∀ u, ∀ w ∈ Submodule.span K G, (ρ u).mulVec w ∈ Submodule.span K G := fun u => by
      induction u using Uq.induction_on with
      | algebraMap r =>
        intro x hx
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact Submodule.smul_mem _ r hx
      | E i =>
        refine hgen _ ?_
        rintro _ ⟨⟨ν, hν⟩, u, rfl⟩
        refine Submodule.subset_span ⟨⟨ν - Pi.single i 1, fun b hb => ?_⟩,
          (((ζ ^ C.index) ^ C.halfForm (Pi.single i 1) ν : Kˣ) : K)⁻¹ • (Uq.E K _ _ i * u), ?_⟩
        · obtain ⟨b', -, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
          obtain ⟨h1, h2⟩ := hE i b b' (left_ne_zero_of_mul hb')
          obtain ⟨h3, h4⟩ := hν b' (right_ne_zero_of_mul hb')
          exact ⟨h1.trans h3, by rw [← h4, h2, add_sub_cancel_right]⟩
        · rw [map_smul, map_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
            h.map_E_mulVec i fun b hb => (hν b hb).2, inv_smul_smul₀ (Units.ne_zero _)]
      | F i =>
        refine hgen _ ?_
        rintro _ ⟨⟨ν, hν⟩, u, rfl⟩
        refine Submodule.subset_span ⟨⟨ν + Pi.single i 1, fun b hb => ?_⟩,
          (((ζ ^ C.index) ^ (C.d i * col a i + C.halfForm ν (Pi.single i 1)) : Kˣ) : K)⁻¹ •
            (Uq.F K _ _ i * u), ?_⟩
        · obtain ⟨b', -, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
          obtain ⟨h1, h2⟩ := hF i b b' (left_ne_zero_of_mul hb')
          obtain ⟨h3, h4⟩ := hν b' (right_ne_zero_of_mul hb')
          exact ⟨h1.trans h3, by rw [← h4, h2]⟩
        · rw [map_smul, map_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
            h.map_F_mulVec i hν, inv_smul_smul₀ (Units.ne_zero _)]
      | K γ =>
        refine hgen _ fun w hw => ?_
        obtain ⟨ν, hν⟩ := hw.1
        have hw' : w ∈ weightVectors C s ρ (col a - C.toWeight ν) :=
          (hK.isWeightVector_iff hq).2 fun b hb => by rw [(hν b hb).1, (hν b hb).2]
        rw [K_mulVec_of_mem_weightVectors hw' γ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hw)
      | add u v hu hv =>
        intro x hx
        rw [map_add, Matrix.add_mulVec]
        exact Submodule.add_mem _ (hu x hx) (hv x hx)
      | mul u v hu hv =>
        intro x hx
        rw [map_mul, ← Matrix.mulVec_mulVec]
        exact hu _ (hv x hx)
    obtain ⟨u, rfl⟩ := hirr z hz hzb t ht
    have hmem := hinv u z (Submodule.subset_span
      ⟨⟨0, fun b hb => ⟨hcol b hb, hβ b hb⟩⟩, 1, by rw [map_one, Matrix.one_mulVec]⟩)
    generalize (ρ u).mulVec z = t at hmem
    induction hmem using Submodule.span_induction with
    | mem w hw => exact hw.2
    | zero => exact ⟨0, by rw [map_zero, Matrix.zero_mulVec]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u₁, rfl⟩ := hx
      obtain ⟨u₂, rfl⟩ := hy
      exact ⟨u₁ + u₂, by rw [map_add, Matrix.add_mulVec]⟩
    | smul c x _ hx =>
      obtain ⟨u₁, rfl⟩ := hx
      exact ⟨c • u₁, by rw [map_smul, Matrix.smul_mulVec]⟩

end Twist

end SignTwist

end QuantumInvariant
