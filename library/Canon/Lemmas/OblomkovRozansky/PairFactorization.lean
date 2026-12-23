import Canon.MatrixFactorization.Equivariant.Group
import Canon.MatrixFactorization.Equivariant.PotentialEq
import Canon.MatrixFactorization.Equivariant.Strict
import Canon.MatrixFactorization.Equivariant.Tensor
import Canon.OblomkovRozansky.Space

/-!
# A factorization of the potential for two strands

For `GL₂` the potential of `𝒳₂` is `y₁ x₁ - y₂ x₂`, with `y_k` the entry of `Y_k` above the
diagonal and `x_k` the entry of `g_k⁻¹ X g_k` below it.  Both products are semi-invariant, so the
tensor product of their two rank-two factorizations is an equivariant one without corrections.

## Main definitions

* `OblomkovRozansky.PairFactorization.pairObj`: the factorization of a product `a b`.
* `OblomkovRozansky.PairFactorization.twoStrandObj`: the factorization of the potential.
-/

noncomputable section

open Matrix MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)
open scoped TensorProduct

namespace OblomkovRozansky.PairFactorization

/-- The action on `ℂ × ℂ` that is trivial on the first coordinate and by `χ` on the second. -/
def pairRep {H : Type} [Group H] (χ : H →* ℂˣ) : Representation ℂ H (ℂ × ℂ) where
  toFun h := LinearMap.prodMap LinearMap.id ((χ h : ℂ) • LinearMap.id)
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_comm]

/-- The first coordinate is fixed and the second scaled by the character. -/
theorem pairRep_apply {H : Type} [Group H] (χ : H →* ℂˣ) (h : H) (w : ℂ × ℂ) :
    pairRep χ h w = (w.1, (χ h : ℂ) * w.2) :=
  rfl

/-- The parity: the first coordinate is even. -/
def pairSign : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap LinearMap.id (-LinearMap.id)

/-- The differential `(u, v) ↦ (a v, b u)`. -/
def pairMap (a b : ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  (a • LinearMap.snd ℂ ℂ ℂ).prod (b • LinearMap.fst ℂ ℂ ℂ)

/-- The value of the differential on a vector. -/
theorem pairMap_apply (a b : ℂ) (w : ℂ × ℂ) : pairMap a b w = (a * w.2, b * w.1) :=
  rfl

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The rank-two factorization of the product of two semi-invariant functions. -/
def pairObj (S : BorelSpace G R₀ n ℓ) {a b : S.Point → ℂ} (ha : a ∈ S.ring) (hb : b ∈ S.ring)
    (χ : EquivGroup G n ℓ →* ℂˣ) (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ)
    (hroot : ∀ (r : Root n ℓ) t, χ (rootSubgroup r t) = 1)
    (hwa : ∀ (h : EquivGroup G n ℓ) z, (χ h : ℂ) * a (h • z) = (h.2.2.2 : ℂ) * a z)
    (hwb : ∀ (h : EquivGroup G n ℓ) z, b (h • z) = (h.2.2.2 : ℂ) * (χ h : ℂ) * b z) :
    MixedFactorization S fun z => a z * b z :=
  EquivariantFactorization.ofStrict S _ (pairRep χ)
    (fun w => by
      convert add_mem (const_mem_regularMaps (R := equivGroupRing R₀ n ℓ) ((w.1, 0) : ℂ × ℂ))
        (smul_vec_mem_regularMaps hχ ((0, w.2) : ℂ × ℂ)) using 1
      funext h
      simp [pairRep_apply])
    pairSign (fun w => by simp [pairSign]) (fun h w => by simp [pairSign, pairRep_apply])
    (fun z => pairMap (a z) (b z))
    (fun w => by
      convert add_mem (smul_vec_mem_regularMaps ha ((w.2, 0) : ℂ × ℂ))
        (smul_vec_mem_regularMaps hb ((0, w.1) : ℂ × ℂ)) using 1
      funext z
      simp [pairMap_apply])
    (fun z w => by simp [pairSign, pairMap_apply])
    (fun s z w => by
      have h₁ := hwa (strongIncl G n ℓ s) z
      have h₂ := hwb (strongIncl G n ℓ s) z
      simp only [pairMap_apply, pairRep_apply, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      constructor
      · rw [← mul_assoc, mul_comm (a _), h₁, mul_assoc]
        rfl
      · rw [h₂]
        simp only [strongIncl, MonoidHom.coe_mk, OneHom.coe_mk]
        ring)
    (fun r t z w => by
      have h₁ := hwa (rootSubgroup r t) z
      have h₂ := hwb (rootSubgroup r t) z
      rw [hroot] at h₁ h₂
      have hμ : (rootSubgroup r t : EquivGroup G n ℓ).2.2.2 = 1 := rfl
      rw [hμ] at h₁ h₂
      simp only [Units.val_one, one_mul] at h₁ h₂
      simp [pairMap_apply, pairRep_apply, hroot, h₁, h₂])
    (fun z w => by simp [pairMap_apply, Prod.ext_iff, mul_assoc, mul_left_comm])

/-! ### Two strands -/

/-- The entry of `Y_k` above the diagonal. -/
def upperEntry (k : Fin 2) (z : (configurationSpace 2 2).Point) : ℂ :=
  z.Y k 0 1

/-- The entry of `g_k⁻¹ X g_k` below the diagonal. -/
def lowerEntry (k : Fin 2) (z : (configurationSpace 2 2).Point) : ℂ :=
  (((z.g k)⁻¹).val * z.X * (z.g k).val) 1 0

/-- The upper entry is a regular function. -/
theorem upperEntry_mem (k : Fin 2) : upperEntry k ∈ (configurationSpace 2 2).ring :=
  Y_mem_configRing k 0 1

/-- The lower entry is a regular function. -/
theorem lowerEntry_mem (k : Fin 2) : lowerEntry k ∈ (configurationSpace 2 2).ring :=
  matrixMul_mem (matrixMul_mem (fun i j => by
    simpa [Matrix.coe_units_inv] using
      matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) i j) X_mem_configRing)
    (g_mem_configRing k) 1 0

/-- An element of `B` has no entry below the diagonal. -/
theorem borel_apply_one_zero (b : borelSubgroup 2) : (b : GL (Fin 2) ℂ).val 1 0 = 0 :=
  b.2 (show (0 : Fin 2) < 1 by decide)

/-- The diagonal of an inverse in `B` is that of inverses. -/
theorem borel_inv_diag (b : borelSubgroup 2) (i : Fin 2) :
    ((b : GL (Fin 2) ℂ)⁻¹).val i i = ((b : GL (Fin 2) ℂ).val i i)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (borel_diag_mul_inv b i)).symm

/-- A diagonal entry of an element of `B` is not zero. -/
theorem borel_diag_ne_zero (b : borelSubgroup 2) (i : Fin 2) :
    (b : GL (Fin 2) ℂ).val i i ≠ 0 :=
  left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b i)

/-- The character `b₁₁ b₀₀⁻¹ λ⁻² μ⁻¹` of the copy `k`. -/
def strandCharacter (k : Fin 2) : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ where
  toFun h := Units.mk0 ((h.2.1 k : GL (Fin 2) ℂ).val 1 1 *
    ((h.2.1 k : GL (Fin 2) ℂ).val 0 0)⁻¹ * ((h.2.2.1 : ℂ)⁻¹ ^ 2 * (h.2.2.2 : ℂ)⁻¹))
    (by simp [borel_diag_ne_zero])
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by
    simp only [Units.val_mk0, Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, Units.val_mul,
      borel_diag_mul]
    field_simp)

/-- The character of a copy is regular. -/
theorem strandCharacter_mem (k : Fin 2) :
    (fun h => (strandCharacter k h : ℂ)) ∈ equivGroupRing (regularFunctions (Fin 2) ℂ) 2 2 := by
  have hl : (fun h : EquivGroup (GL (Fin 2) ℂ) 2 2 => (h.2.2.1 : ℂ)⁻¹) ∈
      equivGroupRing (regularFunctions (Fin 2) ℂ) 2 2 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  have hm : (fun h : EquivGroup (GL (Fin 2) ℂ) 2 2 => (h.2.2.2 : ℂ)⁻¹) ∈
      equivGroupRing (regularFunctions (Fin 2) ℂ) 2 2 :=
    Algebra.subset_adjoin (Or.inr (by simp))
  exact mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, 1, 1), rfl⟩))))
    (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(k, 0), rfl⟩)))) (mul_mem (pow_mem hl 2) hm)

/-- The character of a copy is trivial on the root subgroups. -/
theorem strandCharacter_rootSubgroup (k : Fin 2) (r : Root 2 2) (t : ℂ) :
    strandCharacter k (rootSubgroup r t) = 1 := by
  have hd : ∀ i, ((rootSubgroup (G := GL (Fin 2) ℂ) r t).2.1 k : GL (Fin 2) ℂ).val i i = 1 :=
    fun i => by
      by_cases hk : k = r.copy
      · subst hk
        have hne : ¬(r.row = i ∧ r.col = i) := fun e => r.row_lt_col.ne (e.1.trans e.2.symm)
        simp [rootSubgroup, transvection, hne]
      · simp [rootSubgroup, hk]
  refine Units.ext ?_
  show _ * _ * _ = (1 : ℂ)
  rw [hd, hd]
  simp [rootSubgroup]

/-- The upper entry is semi-invariant. -/
theorem upperEntry_smul (k : Fin 2) (h : EquivGroup (GL (Fin 2) ℂ) 2 2)
    (z : (configurationSpace 2 2).Point) :
    (strandCharacter k h : ℂ) * upperEntry k (h • z) = (h.2.2.2 : ℂ) * upperEntry k z := by
  have e : upperEntry k (h • z) = (h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) ^ 2 *
      ((h.2.1 k : GL (Fin 2) ℂ).val 0 0 * z.Y k 0 1 *
        ((h.2.1 k : GL (Fin 2) ℂ).val 1 1)⁻¹) := by
    show ((((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
      ((h.2.1 k : GL (Fin 2) ℂ).val * z.Y k * ((h.2.1 k : GL (Fin 2) ℂ)⁻¹).val)) 0 1) = _
    rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, z.Y_strict k 0 0 le_rfl, z.Y_strict k 1 1 le_rfl,
      z.Y_strict k 1 0 (by decide), borel_inv_diag]
    simp
  rw [e]
  show _ * _ * _ * _ = _
  have h0 := borel_diag_ne_zero (h.2.1 k) 0
  have h1 := borel_diag_ne_zero (h.2.1 k) 1
  simp only [upperEntry]
  field_simp

/-- The lower entry is semi-invariant. -/
theorem lowerEntry_smul (k : Fin 2) (h : EquivGroup (GL (Fin 2) ℂ) 2 2)
    (z : (configurationSpace 2 2).Point) :
    lowerEntry k (h • z) = (h.2.2.2 : ℂ) * (strandCharacter k h : ℂ) * lowerEntry k z := by
  set b : GL (Fin 2) ℂ := (h.2.1 k : GL (Fin 2) ℂ)
  set M := ((z.g k)⁻¹).val * z.X * (z.g k).val with hM
  have e : lowerEntry k (h • z) = (h.2.2.1 : ℂ)⁻¹ ^ 2 * (b.val * M * (b⁻¹).val) 1 0 := by
    show (((h.1 * z.g k * b⁻¹)⁻¹).val * (((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      (h.1.val * z.X * (h.1⁻¹).val)) * (h.1 * z.g k * b⁻¹).val) 1 0 = _
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, Units.inv_mul_cancel_left, Matrix.smul_apply, hM]
    simp
  have hb : b.val 1 0 = 0 := borel_apply_one_zero (h.2.1 k)
  have hb' : (b⁻¹).val 1 0 = 0 := borel_apply_one_zero (h.2.1 k)⁻¹
  rw [e, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two, hb, hb', borel_inv_diag]
  show _ = _ * (_ * _ * _) * M 1 0
  field_simp
  ring

/-- For `GL₂` the potential is the sum of the two products. -/
theorem potential_two (z : (configurationSpace 2 2).Point) :
    upperEntry 0 z * lowerEntry 0 z + -upperEntry 1 z * lowerEntry 1 z = potential 2 z := by
  have key : ∀ k, (z.X * ((z.g k).val * z.Y k * ((z.g k)⁻¹).val)).trace =
      upperEntry k z * lowerEntry k z := fun k => by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.trace_fin_two, ← Matrix.mul_assoc]
    simp only [Matrix.mul_apply (M := ((z.g k)⁻¹).val * z.X * (z.g k).val), Fin.sum_univ_two,
      z.Y_strict k 0 0 le_rfl, z.Y_strict k 1 1 le_rfl, z.Y_strict k 1 0 (by decide)]
    simp [upperEntry, lowerEntry, mul_comm]
  rw [potential, Matrix.mul_sub, Matrix.trace_sub, key 0, key 1]
  ring

/-- The factorization of the potential of `𝒳₂` for `GL₂`. -/
def twoStrandObj : MixedFactorization (configurationSpace 2 2) (potential 2) :=
  EquivariantFactorization.ofPotentialEqObj potential_two
    (EquivariantFactorization.tensorObj
      (pairObj (configurationSpace 2 2) (upperEntry_mem 0) (lowerEntry_mem 0) (strandCharacter 0)
        (strandCharacter_mem 0) (strandCharacter_rootSubgroup 0) (upperEntry_smul 0)
        (lowerEntry_smul 0))
      (pairObj (configurationSpace 2 2) (a := -upperEntry 1) (Subalgebra.neg_mem _ (upperEntry_mem 1))
        (lowerEntry_mem 1) (strandCharacter 1) (strandCharacter_mem 1)
        (strandCharacter_rootSubgroup 1)
        (fun h z => by simpa using upperEntry_smul 1 h z) (lowerEntry_smul 1)))

/-- The basis vector made of the `i`-th and the `j`-th coordinate vectors. -/
def twoStrandVector (i j : Bool) : twoStrandObj.carrier :=
  (if i then ((0, 1) : ℂ × ℂ) else (1, 0)) ⊗ₜ[ℂ] (if j then ((0, 1) : ℂ × ℂ) else (1, 0))

/-- The product of the first coordinate vectors is not zero. -/
theorem twoStrandVector_false_ne_zero : twoStrandVector false false ≠ 0 := fun h => by
  let L : (ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ) →ₗ[ℂ] ℂ := (TensorProduct.lid ℂ ℂ).toLinearMap.comp
    (TensorProduct.map (LinearMap.fst ℂ ℂ ℂ) (LinearMap.fst ℂ ℂ ℂ))
  have h1 : L (twoStrandVector false false) = 1 := mul_one (1 : ℂ)
  rw [h] at h1
  exact zero_ne_one ((map_zero L).symm.trans h1)

end OblomkovRozansky.PairFactorization

end
