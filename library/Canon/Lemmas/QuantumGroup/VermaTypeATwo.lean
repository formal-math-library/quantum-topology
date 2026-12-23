/-
The Verma modules of the quantum group of type `A₂`: the action of the generators on the vectors
of low degree, the root vectors of the word `[0, 1, 0]`, and the two ordered products of the
three operators `∑ c n • f ^ n ⊗ e ^ n` of that word on the vector `η ⊗ F₁ F₀ η`.
-/
import Canon.Lemmas.QuantumGroup.VermaLift
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.HighestWeight.Verma
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.HighestWeight.Simple
import Canon.Lemmas.QuantumGroup.WeylModule
import Canon.Lemmas.QuantumGroup.TypeATwoRootVector
import Canon.Lemmas.QuantumGroup.UhRootVector

/-!
# Verma modules in type `A₂`

For the Cartan datum `typeA 2`, in the Verma module of highest weight `x` with canonical
generator `η`:

* the action of `E_i` on the vectors `F_j η` and `F_i F_j η`;
* the root vectors of the word `[0, 1, 0]`: they are `E₀`, `E₀ E₁ - q⁻¹ E₁ E₀`, `E₁` and `F₀`,
  `F₁ F₀ - q F₀ F₁`, `F₁`, the last of each over `ℚ(X)` at the parameter `X⁻¹`;
* for operators `Θ₀`, `Θ₁`, `Θ₂` on the tensor square that send `y ⊗ z` to the sum of the
  vectors `c n • (f ^ n y ⊗ e ^ n z)`, for these three pairs of root vectors: the values of
  `Θ₂ Θ₁ Θ₀` and of `Θ₀ Θ₁ Θ₂` on `η ⊗ F₁ F₀ η`, and a case in which they differ.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- If `v` kills `v z`, the sum of the vectors `c n • (u ^ n y ⊗ v ^ n z)` has only the terms
of `n = 0` and `n = 1`. -/
theorem finsum_pow_smul_tmul_pow_smul_of_smul_smul_eq_zero {k A V : Type*} [Field k] [Ring A]
    [AddCommGroup V] [Module k V] [Module A V] (c : ℕ → k) (u v : A) (y : V) {z : V}
    (hz : v • v • z = 0) :
    ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)) =
      c 0 • (y ⊗ₜ[k] z) + c 1 • ((u • y) ⊗ₜ[k] (v • z)) := by
  have hsupp : (Function.support fun n : ℕ => c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z))) ⊆
      ((Finset.range 2 : Finset ℕ) : Set ℕ) := by
    intro n hn
    by_contra h
    have h2 : 2 ≤ n := not_lt.mp fun h' => h (by simpa using h')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
    exact hn (by
      change c (m + 2) • ((u ^ (m + 2) • y) ⊗ₜ[k] (v ^ (m + 2) • z)) = 0
      rw [pow_add v m 2, mul_smul, pow_two, mul_smul, hz, smul_zero, TensorProduct.tmul_zero,
        smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, one_smul, pow_zero, one_smul, pow_one, pow_one]

section Factor

variable {k A V : Type*} [Field k] [Ring A] [AddCommGroup V] [Module k V] [Module A V]

/-- An operator `Θ` with `Θ (y ⊗ z) = ∑ c n • (u ^ n y ⊗ v ^ n z)` and `c 0 = 1` fixes `y ⊗ z`
when `v` kills `z`. -/
theorem apply_tmul_of_smul_eq_zero {Θ : Module.End k (V ⊗[k] V)} {c : ℕ → k} {u v : A}
    (hΘ : ∀ y z : V, Θ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)))
    (hc : c 0 = 1) (y : V) {z : V} (hz : v • z = 0) : Θ (y ⊗ₜ[k] z) = y ⊗ₜ[k] z := by
  rw [hΘ, finsum_pow_smul_tmul_pow_smul_of_smul_smul_eq_zero c u v y (by rw [hz, smul_zero]),
    hz, TensorProduct.tmul_zero, smul_zero, add_zero, hc, one_smul]

/-- An operator `Θ` with `Θ (y ⊗ z) = ∑ c n • (u ^ n y ⊗ v ^ n z)` and `c 0 = 1` sends `y ⊗ z`
to `y ⊗ z + c 1 a • (u y ⊗ z')` when `v z = a z'` and `v` kills `z'`. -/
theorem apply_tmul_of_smul_eq_smul [Algebra k A] [IsScalarTower k A V]
    {Θ : Module.End k (V ⊗[k] V)}
    {c : ℕ → k} {u v : A}
    (hΘ : ∀ y z : V, Θ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z)))
    (hc : c 0 = 1) (y : V) {z z' : V} {a : k} (hz : v • z = a • z') (hz' : v • z' = 0) :
    Θ (y ⊗ₜ[k] z) = y ⊗ₜ[k] z + (c 1 * a) • ((u • y) ⊗ₜ[k] z') := by
  rw [hΘ, finsum_pow_smul_tmul_pow_smul_of_smul_smul_eq_zero c u v y
    (by rw [hz, smul_comm, hz', smul_zero]), hz, TensorProduct.tmul_smul, smul_smul, hc, one_smul]

end Factor

namespace VermaModuleB

open CartanDatum

variable {k : Type*} [Field k] (q : kˣ) (x : Fin 2 → ℤ)

/-! ### The action of the generators -/

/-- In the Verma module of type `A₂` of highest weight `x`, `E_i (F_i η) = [x i] η`. -/
theorem typeATwo_E_smul_F_smul_vermaVac (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : Fin 2) :
    Uq.E k q (RootDatum.rootLattice (typeA 2)) i •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) i •
          vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) =
      qInt q (x i) • vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) := by
  have hv : ((q ^ (typeA 2).d i : kˣ) : k) - (((q ^ (typeA 2).d i)⁻¹ : kˣ) : k) ≠ 0 :=
    val_pow_sub_inv_ne_zero hq ((typeA 2).d_pos i)
  have h := Uq.E_smul_F_pow_succ_smul
    (K_smul_vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))
    (E_smul_vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) i) hv
    (LatticeDatum.weight_rootLattice_root (typeA 2) x i) 0
  have hd : (typeA 2).d i = 1 := rfl
  rw [hd, pow_one] at h
  simpa [qInt_one] using h

/-- In the Verma module of type `A₂`, `E_i` kills `F_j η` for `i ≠ j`. -/
theorem typeATwo_E_smul_F_smul_vermaVac_of_ne {i j : Fin 2} (hij : i ≠ j) :
    Uq.E k q (RootDatum.rootLattice (typeA 2)) i •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
          vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
  rw [← mul_smul, Uq.E_mul_F_comm hij, mul_smul, E_smul_vermaVac, smul_zero]

/-- In the Verma module of type `A₂` of highest weight `x`, `E_i (F_j F_i η) = [x i] F_j η` for
`i ≠ j`. -/
theorem typeATwo_E_smul_F_smul_F_smul_vermaVac_of_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : Fin 2} (hij : i ≠ j) :
    Uq.E k q (RootDatum.rootLattice (typeA 2)) i •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
          Uq.F k q (RootDatum.rootLattice (typeA 2)) i •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) =
      qInt q (x i) • Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
        vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) := by
  rw [← mul_smul, Uq.E_mul_F_comm hij, mul_smul, typeATwo_E_smul_F_smul_vermaVac q x hq,
    smul_comm]

/-- In the Verma module of type `A₂` of highest weight `x`, `E_i (F_i F_j η) = [x i + 1] F_j η`
for `i ≠ j`: the vector `F_j η` is killed by `E_i` and has the weight `x - α_j`. -/
theorem typeATwo_E_smul_F_smul_F_smul_vermaVac (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {i j : Fin 2} (hij : i ≠ j) :
    Uq.E k q (RootDatum.rootLattice (typeA 2)) i •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) i •
          Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) =
      qInt q (x i + 1) • Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
        vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) := by
  have hv : ((q ^ (typeA 2).d i : kˣ) : k) - (((q ^ (typeA 2).d i)⁻¹ : kˣ) : k) ≠ 0 :=
    val_pow_sub_inv_ne_zero hq ((typeA 2).d_pos i)
  have hK : ∀ μ, Uq.K k q (RootDatum.rootLattice (typeA 2)) μ •
      Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
        vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) =
      ((q ^ ((typeA 2).weight x - (RootDatum.rootLattice (typeA 2)).pairing j) μ : kˣ) : k) •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) j •
          vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) := by
    intro μ
    rw [← mul_smul, Uq.K_mul_F, smul_assoc, mul_smul, K_smul_vermaVac,
      smul_comm _ _ (vermaVac _ _ _), smul_smul, ← Units.val_mul, ← zpow_add,
      AddMonoidHom.sub_apply]
    congr 3
    ring
  have hc : (typeA 2).cartan i j = -1 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hn : ((typeA 2).weight x - (RootDatum.rootLattice (typeA 2)).pairing j)
      ((RootDatum.rootLattice (typeA 2)).root i) = ((typeA 2).d i : ℤ) * (x i + 1) := by
    rw [AddMonoidHom.sub_apply, LatticeDatum.weight_rootLattice_root, LatticeDatum.pairing_root,
      hc]
    ring
  have h := Uq.E_smul_F_pow_succ_smul hK
    (typeATwo_E_smul_F_smul_vermaVac_of_ne q x hij) hv hn 0
  have hd : (typeA 2).d i = 1 := rfl
  rw [hd, pow_one] at h
  simpa [qInt_one] using h

/-! ### The root vector of the non-simple root -/

/-- In the Verma module of type `A₂`, the root vector `E₀ E₁ - q⁻¹ E₁ E₀` kills the canonical
generator. -/
theorem typeATwo_rootVector_smul_vermaVac :
    (Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 * Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 -
        ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
          Uq.E k q (RootDatum.rootLattice (typeA 2)) 0)) •
      vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
  rw [sub_smul, smul_assoc, mul_smul, mul_smul, E_smul_vermaVac, E_smul_vermaVac, smul_zero,
    smul_zero, smul_zero, sub_zero]

/-- In the Verma module of type `A₂`, the root vector `E₀ E₁ - q⁻¹ E₁ E₀` kills `F_i η`. -/
theorem typeATwo_rootVector_smul_F_smul_vermaVac (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : Fin 2) :
    (Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 * Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 -
        ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
          Uq.E k q (RootDatum.rootLattice (typeA 2)) 0)) •
      Uq.F k q (RootDatum.rootLattice (typeA 2)) i •
        vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [sub_smul, smul_assoc, mul_smul, mul_smul]
  fin_cases i
  · have hA : Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 •
        Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 •
          Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
      rw [typeATwo_E_smul_F_smul_vermaVac_of_ne q x h01.symm, smul_zero]
    have hB : Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 •
        Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 •
          Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
      rw [typeATwo_E_smul_F_smul_vermaVac q x hq, smul_comm, E_smul_vermaVac, smul_zero]
    exact (congrArg₂ (· - ·) hA (congrArg (((q⁻¹ : kˣ) : k) • ·) hB)).trans (by simp)
  · have hA : Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 •
        Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 •
          Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
      rw [typeATwo_E_smul_F_smul_vermaVac q x hq, smul_comm, E_smul_vermaVac, smul_zero]
    have hB : Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 •
        Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 •
          Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) = 0 := by
      rw [typeATwo_E_smul_F_smul_vermaVac_of_ne q x h01, smul_zero]
    exact (congrArg₂ (· - ·) hA (congrArg (((q⁻¹ : kˣ) : k) • ·) hB)).trans (by simp)

/-- In the Verma module of type `A₂` of highest weight `x`, the root vector `E₀ E₁ - q⁻¹ E₁ E₀`
sends `F₁ F₀ η` to `([x 1 + 1] [x 0] - q⁻¹ [x 0] [x 1]) η`. -/
theorem typeATwo_rootVector_smul_F_smul_F_smul_vermaVac (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    (Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 * Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 -
        ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
          Uq.E k q (RootDatum.rootLattice (typeA 2)) 0)) •
      Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
          vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) =
      (qInt q (x 1 + 1) * qInt q (x 0) - ((q⁻¹ : kˣ) : k) * (qInt q (x 0) * qInt q (x 1))) •
        vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [sub_smul, smul_assoc, mul_smul, mul_smul,
    typeATwo_E_smul_F_smul_F_smul_vermaVac q x hq h01.symm, smul_comm,
    typeATwo_E_smul_F_smul_vermaVac q x hq,
    typeATwo_E_smul_F_smul_F_smul_vermaVac_of_ne q x hq h01, smul_comm (Uq.E k q _ 1),
    typeATwo_E_smul_F_smul_vermaVac q x hq, smul_smul, smul_smul, smul_smul, sub_smul,
    mul_assoc]

section RootVector

variable (k)

/-! ### The root vectors of the word `[0, 1, 0]` -/

/-- In type `A₂` the first root vector `E_γ` of the word `[0, 1, 0]` is `E₀`. -/
theorem typeATwo_posRootVector_zero :
    Uq.posRootVector k q (typeA 2) [0, 1, 0] (0 : Fin 3) =
      Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 :=
  rootVectorE_cons_zero _ _ _ _ _ _ _ _

/-- In type `A₂` the first root vector `F_γ` of the word `[0, 1, 0]` is `F₀`. -/
theorem typeATwo_negRootVector_zero :
    Uq.negRootVector k q (typeA 2) [0, 1, 0] (0 : Fin 3) =
      Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 :=
  rootVectorF_cons_zero _ _ _ _ _ _ _ _

/-- In type `A₂` the second root vector `F_γ` of the word `[0, 1, 0]`, that of the root
`α₀ + α₁`, is `F₁ F₀ - q F₀ F₁`. -/
theorem typeATwo_negRootVector_one :
    Uq.negRootVector k q (typeA 2) [0, 1, 0] (1 : Fin 3) =
      Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
          Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
        (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
          Uq.F k q (RootDatum.rootLattice (typeA 2)) 1) := by
  have h := rootVectorF_triple_one_of_cartan_eq_neg_one q (C := typeA 2)
    (Uq.E k q (RootDatum.rootLattice (typeA 2))) (Uq.F k q (RootDatum.rootLattice (typeA 2)))
    (fun i => Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single i (-1)))
    (i := 0) (j := 1) (by decide) (by decide)
  have hd : (typeA 2).d 0 = 1 := rfl
  rw [hd, pow_one] at h
  exact h

variable {k} {q}

/-- The values of the pairings of the root lattice datum of type `A₂` at the simple root `α₀`
and its opposite. -/
theorem typeATwo_pairing_single :
    (RootDatum.rootLattice (typeA 2)).pairing 0 (Finsupp.single 0 1) = 2 ∧
    (RootDatum.rootLattice (typeA 2)).pairing 1 (Finsupp.single 0 1) = -1 ∧
    (RootDatum.rootLattice (typeA 2)).pairing 0 (Finsupp.single 0 (-1)) = -2 ∧
    (RootDatum.rootLattice (typeA 2)).pairing 1 (Finsupp.single 0 (-1)) = 1 := by
  have h0 : (RootDatum.rootLattice (typeA 2)).pairing 0 (Finsupp.single 0 1) = 2 := by
    rw [← LatticeDatum.rootLattice_root, LatticeDatum.pairing_root]
    decide
  have h1 : (RootDatum.rootLattice (typeA 2)).pairing 1 (Finsupp.single 0 1) = -1 := by
    rw [← LatticeDatum.rootLattice_root, LatticeDatum.pairing_root]
    decide
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [Finsupp.single_neg, map_neg, h0]
  · rw [Finsupp.single_neg, map_neg, h1, neg_neg]

/-- In type `A₂`, for `q` not a root of unity, the third root vector `E_γ` of the word
`[0, 1, 0]` is `E₁`: `T₀ T₁ (E₀) = E₁`. -/
theorem typeATwo_posRootVector_two (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Uq.posRootVector k q (typeA 2) [0, 1, 0] (2 : Fin 3) =
      Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 := by
  obtain ⟨p00, p10, p00', p10'⟩ := typeATwo_pairing_single
  have hd : (typeA 2).d 0 = 1 := rfl
  have h := rootVectorE_triple_of_cartan_eq_neg_one q (C := typeA 2)
    (Uq.E k q (RootDatum.rootLattice (typeA 2))) (Uq.F k q (RootDatum.rootLattice (typeA 2)))
    (fun i => Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single i (-1)))
    (i := 0) (j := 1) (by decide) (by decide) (by decide)
  rw [hd, pow_one] at h
  have ha : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    have h1 := val_pow_sub_inv_ne_zero hq (d := 1) one_pos
    rwa [pow_one] at h1
  have hef := Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice (typeA 2)) 0
  rw [hd, pow_one, LatticeDatum.rootLattice_root, ← Finsupp.single_neg] at hef
  rw [Uq.posRootVector, h]
  refine braid_triple_E (q : k) ((q⁻¹ : kˣ) : k)
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) _ _ _ _
    (Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single 0 (-1))) _ ?_ ?_ ?_ hef
    (Uq.E_mul_F_comm (by decide)) ?_
  · rw [Uq.K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, Uq.K_zero]
  · rw [Uq.K_mul_E, p00, zpow_ofNat, Units.val_pow_eq_pow_val]
  · rw [Uq.K_mul_E, p10, zpow_neg_one]
  · rw [mul_smul_comm, smul_smul, smul_mul_assoc, mul_sub, sub_mul, Uq.K_mul_E, Uq.K_mul_E, p10,
      p10', zpow_neg_one, zpow_one, smul_sub, smul_sub, smul_smul, smul_smul]
    match_scalars
    · ring
    · rw [Units.val_inv_eq_inv_val] at ha
      have e : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k) - (q : k)⁻¹) = 1 := inv_mul_cancel₀ ha
      linear_combination e

/-- In type `A₂`, for `q` not a root of unity, the third root vector `F_γ` of the word
`[0, 1, 0]` is `F₁`: `T₀ T₁ (F₀) = F₁`. -/
theorem typeATwo_negRootVector_two (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    Uq.negRootVector k q (typeA 2) [0, 1, 0] (2 : Fin 3) =
      Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 := by
  obtain ⟨-, p10, p00', p10'⟩ := typeATwo_pairing_single
  have hd : (typeA 2).d 0 = 1 := rfl
  have h := rootVectorF_triple_of_cartan_eq_neg_one q (C := typeA 2)
    (Uq.E k q (RootDatum.rootLattice (typeA 2))) (Uq.F k q (RootDatum.rootLattice (typeA 2)))
    (fun i => Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single i 1))
    (fun i => Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single i (-1)))
    (i := 0) (j := 1) (by decide) (by decide) (by decide)
  rw [hd, pow_one] at h
  have ha : (q : k) - ((q⁻¹ : kˣ) : k) ≠ 0 := by
    have h1 := val_pow_sub_inv_ne_zero hq (d := 1) one_pos
    rwa [pow_one] at h1
  have hef := Uq.E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice (typeA 2)) 0
  rw [hd, pow_one, LatticeDatum.rootLattice_root, ← Finsupp.single_neg] at hef
  rw [Uq.negRootVector, h]
  refine braid_triple_F (q : k) ((q⁻¹ : kˣ) : k)
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) _ _ _
    (Uq.K k q (RootDatum.rootLattice (typeA 2)) (Finsupp.single 0 1)) _ _ ?_ ?_ ?_ hef
    (Uq.E_mul_F_comm (by decide)) ?_
  · rw [Uq.K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, Uq.K_zero]
  · rw [Uq.K_mul_F, p00', neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val]
  · rw [Uq.K_mul_F, p10', zpow_neg_one]
  · rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, Uq.K_mul_F, Uq.K_mul_F, p10, p10',
      neg_neg, zpow_one, zpow_neg_one, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul,
      smul_smul, smul_smul]
    rw [Units.val_inv_eq_inv_val] at ha
    have e : ((q : k) - (q : k)⁻¹)⁻¹ * ((q : k) - (q : k)⁻¹) = 1 := inv_mul_cancel₀ ha
    have hq0 : (q : k) * (q : k)⁻¹ = 1 := mul_inv_cancel₀ q.ne_zero
    match_scalars
    · linear_combination (q : k) * e + ((q : k) - (q : k)⁻¹)⁻¹ * hq0
    · linear_combination -((q : k) - (q : k)⁻¹)⁻¹ * hq0

end RootVector

/-! ### The two ordered products of the three factors -/

/-- In the tensor square of the Verma module of type `A₂` of highest weight `x`, the vector
`F₁ F₀ η ⊗ η` is not zero when `[x 0] [x 1]` is not: the operator `E₁ E₀ ⊗ 1` sends it to
`[x 0] [x 1] η ⊗ η`. -/
theorem typeATwo_F_smul_F_smul_vermaVac_tmul_vermaVac_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hx : qInt q (x 0) * qInt q (x 1) ≠ 0) :
    (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
          vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
      vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ≠ 0 := by
  intro h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hE : (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
        Uq.E k q (RootDatum.rootLattice (typeA 2)) 0) •
      Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
        Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
          vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) =
      (qInt q (x 0) * qInt q (x 1)) •
        vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) := by
    rw [mul_smul, typeATwo_E_smul_F_smul_F_smul_vermaVac_of_ne q x hq h01, smul_comm,
      typeATwo_E_smul_F_smul_vermaVac q x hq, smul_smul]
  have h1 := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ
    TensorProduct.map
      (vacFun q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ∘ₗ
        Algebra.lsmul k k _ (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
          Uq.E k q (RootDatum.rootLattice (typeA 2)) 0))
      (vacFun q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) h
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Algebra.lsmul_coe, hE, map_smul,
    vacFun_vermaVac, map_zero, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul,
    mul_one] at h1
  exact hx h1

variable {c : ℕ → k}
  {Θ₀ Θ₁ Θ₂ : Module.End k
    (VermaModuleB q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗[k]
      VermaModuleB q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))}

/-- In the tensor square of the Verma module of type `A₂` of highest weight `x`, let `Θ₀`, `Θ₁`,
`Θ₂` send `y ⊗ z` to the sum of the vectors `c n • (f ^ n y ⊗ e ^ n z)`, for the pairs
`(f, e)` of the root vectors `(F₀, E₀)`, `(F₁ F₀ - q F₀ F₁, E₀ E₁ - q⁻¹ E₁ E₀)`, `(F₁, E₁)` of
the word `[0, 1, 0]`, with `c 0 = 1`.  Then `Θ₂ Θ₁ Θ₀`, in which `Θ₀` acts first, sends
`η ⊗ F₁ F₀ η` to the sum of five vectors, the last being `c 1² [x 0] [x 1] • (F₁ F₀ η ⊗ η)`. -/
theorem typeATwo_prod_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hc : c 0 = 1)
    (h₀ : ∀ y z, Θ₀ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 ^ n • y) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 ^ n • z)))
    (h₁ : ∀ y z, Θ₁ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
          (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) ^ n • y) ⊗ₜ[k]
        ((Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 *
            Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 -
          ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
            Uq.E k q (RootDatum.rootLattice (typeA 2)) 0)) ^ n • z)))
    (h₂ : ∀ y z, Θ₂ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 ^ n • y) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 ^ n • z))) :
    Θ₂ (Θ₁ (Θ₀
        (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) =
      vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (c 1 * qInt q (x 1 + 1)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
          (c 1 * (qInt q (x 1 + 1) * qInt q (x 0) -
              ((q⁻¹ : kˣ) : k) * (qInt q (x 0) * qInt q (x 1)))) •
            (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
                (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (c 1 * qInt q (x 0)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
        (c 1 * qInt q (x 0) * (c 1 * qInt q (x 1))) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [apply_tmul_of_smul_eq_smul h₀ hc _
      (typeATwo_E_smul_F_smul_F_smul_vermaVac_of_ne q x hq h01)
      (typeATwo_E_smul_F_smul_vermaVac_of_ne q x h01),
    map_add, map_smul,
    apply_tmul_of_smul_eq_smul h₁ hc _ (typeATwo_rootVector_smul_F_smul_F_smul_vermaVac q x hq)
      (typeATwo_rootVector_smul_vermaVac q x),
    apply_tmul_of_smul_eq_zero h₁ hc _ (typeATwo_rootVector_smul_F_smul_vermaVac q x hq 1),
    map_add, map_add, map_smul, map_smul,
    apply_tmul_of_smul_eq_smul h₂ hc _
      (typeATwo_E_smul_F_smul_F_smul_vermaVac q x hq h01.symm)
      (typeATwo_E_smul_F_smul_vermaVac_of_ne q x h01.symm),
    apply_tmul_of_smul_eq_zero h₂ hc _
      (E_smul_vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) 1),
    apply_tmul_of_smul_eq_smul h₂ hc _ (typeATwo_E_smul_F_smul_vermaVac q x hq 1)
      (E_smul_vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) 1)]
  module

/-- With the operators of `typeATwo_prod_apply`, the product `Θ₀ Θ₁ Θ₂` in the other order, in
which `Θ₂` acts first, sends `η ⊗ F₁ F₀ η` to the sum of the same first four vectors and of
`c 1² [x 1 + 1] [x 0] • (F₀ F₁ η ⊗ η)`. -/
theorem typeATwo_prod_apply_rev (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hc : c 0 = 1)
    (h₀ : ∀ y z, Θ₀ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 ^ n • y) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 ^ n • z)))
    (h₁ : ∀ y z, Θ₁ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
          (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) ^ n • y) ⊗ₜ[k]
        ((Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 *
            Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 -
          ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
            Uq.E k q (RootDatum.rootLattice (typeA 2)) 0)) ^ n • z)))
    (h₂ : ∀ y z, Θ₂ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 ^ n • y) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 ^ n • z))) :
    Θ₀ (Θ₁ (Θ₂
        (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) =
      vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (c 1 * qInt q (x 1 + 1)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
          (c 1 * (qInt q (x 1 + 1) * qInt q (x 0) -
              ((q⁻¹ : kˣ) : k) * (qInt q (x 0) * qInt q (x 1)))) •
            (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
                (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (c 1 * qInt q (x 0)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
        (c 1 * qInt q (x 1 + 1) * (c 1 * qInt q (x 0))) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [apply_tmul_of_smul_eq_smul h₂ hc _
      (typeATwo_E_smul_F_smul_F_smul_vermaVac q x hq h01.symm)
      (typeATwo_E_smul_F_smul_vermaVac_of_ne q x h01.symm),
    map_add, map_smul,
    apply_tmul_of_smul_eq_smul h₁ hc _ (typeATwo_rootVector_smul_F_smul_F_smul_vermaVac q x hq)
      (typeATwo_rootVector_smul_vermaVac q x),
    apply_tmul_of_smul_eq_zero h₁ hc _ (typeATwo_rootVector_smul_F_smul_vermaVac q x hq 0),
    map_add, map_add, map_smul, map_smul,
    apply_tmul_of_smul_eq_smul h₀ hc _
      (typeATwo_E_smul_F_smul_F_smul_vermaVac_of_ne q x hq h01)
      (typeATwo_E_smul_F_smul_vermaVac_of_ne q x h01),
    apply_tmul_of_smul_eq_zero h₀ hc _
      (E_smul_vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) 0),
    apply_tmul_of_smul_eq_smul h₀ hc _ (typeATwo_E_smul_F_smul_vermaVac q x hq 0)
      (E_smul_vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) 0)]
  module

/-- With the operators of `typeATwo_prod_apply`, the two products `Θ₀ Θ₁ Θ₂` and `Θ₂ Θ₁ Θ₀` take
different values on `η ⊗ F₁ F₀ η` when `c 1` and `[x 0] [x 1]` are not zero and `[x 1 + 1]` is:
the first value has no term along `F₁ F₀ η ⊗ η`. -/
theorem typeATwo_prod_apply_rev_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hc : c 0 = 1)
    (hc' : c 1 ≠ 0) (hx : qInt q (x 0) * qInt q (x 1) ≠ 0) (hx' : qInt q (x 1 + 1) = 0)
    (h₀ : ∀ y z, Θ₀ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 ^ n • y) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 ^ n • z)))
    (h₁ : ∀ y z, Θ₁ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
          (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) ^ n • y) ⊗ₜ[k]
        ((Uq.E k q (RootDatum.rootLattice (typeA 2)) 0 *
            Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 -
          ((q⁻¹ : kˣ) : k) • (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 *
            Uq.E k q (RootDatum.rootLattice (typeA 2)) 0)) ^ n • z)))
    (h₂ : ∀ y z, Θ₂ (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 ^ n • y) ⊗ₜ[k]
        (Uq.E k q (RootDatum.rootLattice (typeA 2)) 1 ^ n • z))) :
    Θ₀ (Θ₁ (Θ₂
        (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) ≠
      Θ₂ (Θ₁ (Θ₀
          (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) := by
  rw [typeATwo_prod_apply q x hq hc h₀ h₁ h₂, typeATwo_prod_apply_rev q x hq hc h₀ h₁ h₂]
  intro h
  have h1 := add_left_cancel h
  rw [hx', mul_zero, zero_mul, zero_smul] at h1
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · have h3 : c 1 * qInt q (x 0) * (c 1 * qInt q (x 1)) =
        c 1 * c 1 * (qInt q (x 0) * qInt q (x 1)) := by ring
    rw [h3] at h2
    exact mul_ne_zero (mul_ne_zero hc' hc') hx h2
  · exact typeATwo_F_smul_F_smul_vermaVac_tmul_vermaVac_ne_zero q x hq hx h2

/-! ### The products of the factors of the word `[0, 1, 0]` -/

variable
  {Θ : Fin 3 → Module.End k
    (VermaModuleB q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗[k]
      VermaModuleB q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))}

/-- In the tensor square of the Verma module of type `A₂` of highest weight `x`, for `q` not a
root of unity, let `Θ r` send `y ⊗ z` to the sum of the vectors `c n • (f_r ^ n y ⊗ e_r ^ n z)`,
for the root vectors `f_r`, `e_r` of the word `[0, 1, 0]`, with `c 0 = 1`.  Then the product
`Θ 2 * Θ 1 * Θ 0`, in which the factor of the first letter acts first, sends `η ⊗ F₁ F₀ η` to
the sum of five vectors, the last being `c 1² [x 0] [x 1] • (F₁ F₀ η ⊗ η)`. -/
theorem typeATwo_rootVector_prod_apply (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hc : c 0 = 1)
    (hΘ : ∀ (r : Fin 3) (y z), Θ r (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.negRootVector k q (typeA 2) [0, 1, 0] r ^ n • y) ⊗ₜ[k]
        (Uq.posRootVector k q (typeA 2) [0, 1, 0] r ^ n • z))) :
    Θ 2 (Θ 1 (Θ 0
        (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) =
      vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (c 1 * qInt q (x 1 + 1)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
          (c 1 * (qInt q (x 1 + 1) * qInt q (x 0) -
              ((q⁻¹ : kˣ) : k) * (qInt q (x 0) * qInt q (x 1)))) •
            (((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 -
                (q : k) • (Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 *
                  Uq.F k q (RootDatum.rootLattice (typeA 2)) 1)) •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) +
          (c 1 * qInt q (x 0)) •
            ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
              (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))) +
        (c 1 * qInt q (x 0) * (c 1 * qInt q (x 1))) •
          ((Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) ⊗ₜ[k]
            vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x)) :=
  typeATwo_prod_apply q x hq hc
    (fun y z => by rw [hΘ 0 y z, typeATwo_negRootVector_zero, typeATwo_posRootVector_zero])
    (fun y z => by rw [hΘ 1 y z, typeATwo_negRootVector_one, Uq.posRootVector_typeA_two])
    (fun y z => by
      rw [hΘ 2 y z, typeATwo_negRootVector_two hq, typeATwo_posRootVector_two hq])

/-- With the operators of `typeATwo_rootVector_prod_apply`, in the Verma module of highest weight
`(1, -1)` and for `c 1 ≠ 0`: the product `Θ 0 * Θ 1 * Θ 2` in the other order, in which the
factor of the last letter acts first, and the product `Θ 2 * Θ 1 * Θ 0` take different values on
`η ⊗ F₁ F₀ η`. -/
theorem typeATwo_rootVector_prod_apply_rev_ne (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hc : c 0 = 1)
    (hc' : c 1 ≠ 0) (hx0 : x 0 = 1) (hx1 : x 1 = -1)
    (hΘ : ∀ (r : Fin 3) (y z), Θ r (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n •
      ((Uq.negRootVector k q (typeA 2) [0, 1, 0] r ^ n • y) ⊗ₜ[k]
        (Uq.posRootVector k q (typeA 2) [0, 1, 0] r ^ n • z))) :
    Θ 0 (Θ 1 (Θ 2
        (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
          (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
            Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
              vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) ≠
      Θ 2 (Θ 1 (Θ 0
          (vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x) ⊗ₜ[k]
            (Uq.F k q (RootDatum.rootLattice (typeA 2)) 1 •
              Uq.F k q (RootDatum.rootLattice (typeA 2)) 0 •
                vermaVac q (RootDatum.rootLattice (typeA 2)) ((typeA 2).weight x))))) :=
  typeATwo_prod_apply_rev_ne q x hq hc hc'
    (by rw [hx0, hx1, qInt_one, qInt_neg_one]; norm_num)
    (by rw [hx1, neg_add_cancel, qInt_zero])
    (fun y z => by rw [hΘ 0 y z, typeATwo_negRootVector_zero, typeATwo_posRootVector_zero])
    (fun y z => by rw [hΘ 1 y z, typeATwo_negRootVector_one, Uq.posRootVector_typeA_two])
    (fun y z => by
      rw [hΘ 2 y z, typeATwo_negRootVector_two hq, typeATwo_posRootVector_two hq])

end VermaModuleB

end QuantumGroup
