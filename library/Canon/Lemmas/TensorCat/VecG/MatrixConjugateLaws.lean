import Canon.Lemmas.TensorCat.VecG.MatrixConjugate

/-!
# The conjugate equations of `ℂⁿ` in the matrix model

In the matrix model `TensorCat.MatHilb` of finite-dimensional Hilbert spaces, the morphism
`R = TensorCat.MatHilb.coev n : 𝟙 ⟶ ℂⁿ ⊗ ℂⁿ`, `1 ↦ ∑ eₐ ⊗ eₐ`, solves the conjugate equations
for `ℂⁿ` with itself: `(R† ⊗ 1) ∘ (1 ⊗ R) = 1` and `R† ∘ R = n`. The left and the right trace
that `R` gives to an endomorphism of `ℂⁿ` are the trace of its matrix. The morphism `R ∘ R†`
is not zero for `n ≥ 1` and is not a scalar for `n ≥ 2`.

* `TensorCat.MatHilb.coev_zigzag`: the conjugate equation.
* `TensorCat.MatHilb.coev_comp_dagger`: `R† ∘ R = n`.
* `TensorCat.MatHilb.coev_whiskerRight_dagger`, `TensorCat.MatHilb.coev_whiskerLeft_dagger`:
  the two traces.
* `TensorCat.MatHilb.smul_id_injective`: scalars act faithfully on a nonzero object.
* `TensorCat.MatHilb.dagger_coev_comp_ne_smul`, `TensorCat.MatHilb.dagger_coev_comp_ne_zero`,
  `TensorCat.MatHilb.exists_ne_smul_id`: morphisms that are not scalars.
-/

namespace TensorCat

namespace MatHilb

open CategoryTheory MonoidalCategory DaggerCategory

/-! ### Entries and sums -/

/-- The entries of `coev n`: `1` at the pairs `(a, a)` and `0` elsewhere. -/
theorem mat_coev (n : ℕ) (u : (𝟙_ MatHilb).ι) (p : (std n).ι × (std n).ι) :
    VecG.mat (coev n) u p = if p.1 = p.2 then 1 else 0 :=
  rfl

/-- The entries of the dagger of `coev n`: `1` at the pairs `(a, a)` and `0` elsewhere. -/
theorem mat_dagger_coev (n : ℕ) (p : (std n).ι × (std n).ι) (u : (𝟙_ MatHilb).ι) :
    VecG.mat (dagger (coev n)) p u = if p.1 = p.2 then 1 else 0 := by
  rw [VecG.dagger_eq_adjoint, VecG.mat_adjoint_apply, mat_coev]
  split_ifs <;> simp

/-- A sum over the basis of `ℂⁿ ⊗ ℂⁿ` is a double sum over the basis of `ℂⁿ`. -/
theorem sum_tensor_std (n : ℕ) (f : (std n).ι × (std n).ι → ℂ) :
    ∑ p : (std n ⊗ std n).ι, f p = ∑ a : (std n).ι, ∑ b : (std n).ι, f (a, b) :=
  Fintype.sum_prod_type f

/-- A sum over the basis of `ℂⁿ ⊗ (ℂⁿ ⊗ ℂⁿ)` is a triple sum over the basis of `ℂⁿ`. -/
theorem sum_tensor_std_std (n : ℕ) (f : (std n).ι × (std n).ι × (std n).ι → ℂ) :
    ∑ p : (std n ⊗ std n ⊗ std n).ι, f p =
      ∑ a : (std n).ι, ∑ b : (std n).ι, ∑ c : (std n).ι, f (a, b, c) :=
  (Fintype.sum_prod_type f).trans
    (Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type fun q => f (a, q))

/-- A sum over the basis of the unit object has one term. -/
theorem sum_unit (f : (𝟙_ MatHilb).ι → ℂ) : ∑ u : (𝟙_ MatHilb).ι, f u = f PUnit.unit :=
  show ∑ u : PUnit, f u = f PUnit.unit from Fintype.sum_unique _

/-- The basis of `ℂⁿ` has `n` elements. -/
theorem card_std (n : ℕ) : Fintype.card (std n).ι = n :=
  Fintype.card_fin n

/-- The entries of `R ∘ R†`: `1` at the pairs of diagonal pairs and `0` elsewhere. -/
theorem mat_dagger_coev_comp (n : ℕ) (p q : (std n).ι × (std n).ι) :
    VecG.mat (dagger (coev n) ≫ coev n) p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
  rw [VecG.mat_comp_apply, sum_unit, mat_dagger_coev, mat_coev]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

/-- The entries of `f ⊗ 1` followed by `R†`. -/
theorem mat_whiskerRight_comp_dagger_coev (n : ℕ) (f : std n ⟶ std n) (a b : (std n).ι)
    (u : (𝟙_ MatHilb).ι) :
    VecG.mat (f ▷ std n ≫ dagger (coev n)) (a, b) u = VecG.mat f a b := by
  rw [VecG.mat_comp_apply, sum_tensor_std, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single b]
    · rw [VecG.mat_whiskerRight, if_pos rfl, mat_dagger_coev, if_pos rfl, mul_one]
    · intro d _ hd
      rw [mat_dagger_coev, if_neg (Ne.symm hd), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ b) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [VecG.mat_whiskerRight, mat_dagger_coev]
    by_cases h1 : b = d
    · rw [if_neg (fun h : c = d => hc (h.trans h1.symm)), mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ b) h

/-- The entries of `1 ⊗ f` followed by `R†`. -/
theorem mat_whiskerLeft_comp_dagger_coev (n : ℕ) (f : std n ⟶ std n) (a b : (std n).ι)
    (u : (𝟙_ MatHilb).ι) :
    VecG.mat (std n ◁ f ≫ dagger (coev n)) (a, b) u = VecG.mat f b a := by
  rw [VecG.mat_comp_apply, sum_tensor_std, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · rw [VecG.mat_whiskerLeft, if_pos rfl, mat_dagger_coev, if_pos rfl, mul_one]
    · intro d _ hd
      rw [mat_dagger_coev, if_neg (Ne.symm hd), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [VecG.mat_whiskerLeft, if_neg (Ne.symm hc), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The entries of the last three factors of the conjugate equation. -/
theorem mat_associator_inv_comp_dagger_coev (n : ℕ) (a b c j : (std n).ι) :
    VecG.mat ((α_ (std n) (std n) (std n)).inv ≫ dagger (coev n) ▷ std n ≫ (λ_ (std n)).hom)
      (a, b, c) j = if a = b ∧ c = j then 1 else 0 := by
  rw [VecG.mat_associator_inv_comp, VecG.mat_comp_leftUnitor_hom, VecG.mat_whiskerRight,
    mat_dagger_coev]
  by_cases h1 : a = b <;> by_cases h2 : c = j <;> simp [h1, h2]

/-! ### The conjugate equations and the traces -/

/-- The conjugate equation `(R† ⊗ 1) ∘ (1 ⊗ R) = 1` for `R = coev n`. -/
theorem coev_zigzag (n : ℕ) :
    (ρ_ (std n)).inv ≫ std n ◁ coev n ≫ (α_ (std n) (std n) (std n)).inv ≫
      dagger (coev n) ▷ std n ≫ (λ_ (std n)).hom = 𝟙 (std n) := by
  apply VecG.hom_ext
  intro i j
  rw [VecG.mat_rightUnitor_inv_comp, VecG.mat_comp_apply, sum_tensor_std_std,
    Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [VecG.mat_whiskerLeft, if_pos rfl, mat_coev, if_pos rfl,
          mat_associator_inv_comp_dagger_coev, VecG.mat_id_apply]
        by_cases h : i = j <;> simp [h]
      · intro c _ hc
        rw [VecG.mat_whiskerLeft, if_pos rfl, mat_coev, if_neg (Ne.symm hc), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [mat_associator_inv_comp_dagger_coev, if_neg (fun h => hb h.1.symm), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
    rw [VecG.mat_whiskerLeft, if_neg (Ne.symm ha), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- `R† ∘ R = n`. -/
theorem coev_comp_dagger (n : ℕ) : coev n ≫ dagger (coev n) = (n : ℂ) • 𝟙 (𝟙_ MatHilb) := by
  apply VecG.hom_ext
  intro i j
  have hij : i = j := Subsingleton.elim (α := PUnit) i j
  rw [VecG.mat_comp_apply, VecG.mat_smul, Matrix.smul_apply, VecG.mat_id_apply, if_pos hij,
    sum_tensor_std, smul_eq_mul, mul_one]
  have h : ∀ a : (std n).ι,
      ∑ b : (std n).ι, VecG.mat (coev n) i (a, b) * VecG.mat (dagger (coev n)) (a, b) j = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [mat_coev, if_pos rfl, mat_dagger_coev, if_pos rfl, mul_one]
    · intro b _ hb
      rw [mat_coev, if_neg (Ne.symm hb), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ a) h
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_const, Finset.card_univ, card_std,
    nsmul_eq_mul, mul_one]

/-- The left trace of an endomorphism of `ℂⁿ` is the trace of its matrix. -/
theorem coev_whiskerRight_dagger (n : ℕ) (f : std n ⟶ std n) :
    coev n ≫ f ▷ std n ≫ dagger (coev n) = (∑ a, VecG.mat f a a) • 𝟙 (𝟙_ MatHilb) := by
  apply VecG.hom_ext
  intro i j
  have hij : i = j := Subsingleton.elim (α := PUnit) i j
  rw [VecG.mat_comp_apply, VecG.mat_smul, Matrix.smul_apply, VecG.mat_id_apply, if_pos hij,
    sum_tensor_std, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [mat_coev, if_pos rfl, one_mul, mat_whiskerRight_comp_dagger_coev]
  · intro b _ hb
    rw [mat_coev, if_neg (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- The right trace of an endomorphism of `ℂⁿ` is the trace of its matrix. -/
theorem coev_whiskerLeft_dagger (n : ℕ) (f : std n ⟶ std n) :
    coev n ≫ std n ◁ f ≫ dagger (coev n) = (∑ a, VecG.mat f a a) • 𝟙 (𝟙_ MatHilb) := by
  apply VecG.hom_ext
  intro i j
  have hij : i = j := Subsingleton.elim (α := PUnit) i j
  rw [VecG.mat_comp_apply, VecG.mat_smul, Matrix.smul_apply, VecG.mat_id_apply, if_pos hij,
    sum_tensor_std, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [mat_coev, if_pos rfl, one_mul, mat_whiskerLeft_comp_dagger_coev]
  · intro b _ hb
    rw [mat_coev, if_neg (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-! ### Scalars -/

/-- Scalar multiples of the identity of an object with a nonempty basis determine the scalar. -/
theorem smul_id_injective (P : MatHilb) [Nonempty P.ι] :
    Function.Injective fun a : ℂ => a • 𝟙 P := by
  intro a b h
  obtain ⟨i⟩ := ‹Nonempty P.ι›
  have h1 : VecG.mat (a • 𝟙 P) i i = VecG.mat (b • 𝟙 P) i i := congrArg (fun g => VecG.mat g i i) h
  rw [VecG.mat_smul, Matrix.smul_apply, VecG.mat_smul, Matrix.smul_apply, VecG.mat_id_apply_self,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  exact h1

/-- For `n ≥ 2` the basis of `ℂⁿ` has two distinct elements. -/
theorem exists_ne_std (n : ℕ) (hn : 2 ≤ n) : ∃ a b : (std n).ι, a ≠ b :=
  ⟨(⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n), fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩

/-- For `n ≥ 2` the morphism `R ∘ R†` of `ℂⁿ ⊗ ℂⁿ` is not a scalar: it has rank one. -/
theorem dagger_coev_comp_ne_smul (n : ℕ) (hn : 2 ≤ n) (t : ℂ) :
    dagger (coev n) ≫ coev n ≠ t • 𝟙 (std n ⊗ std n) := by
  intro h
  obtain ⟨a, b, hab⟩ := exists_ne_std n hn
  have hne : ((a, a) : (std n).ι × (std n).ι) ≠ (b, b) := fun h => hab (congrArg Prod.fst h)
  have h1 : VecG.mat (dagger (coev n) ≫ coev n) (a, a) (b, b) =
      VecG.mat (t • 𝟙 (std n ⊗ std n)) (a, a) (b, b) := by
    rw [h]
  have h2 : ((a, a) : (std n).ι × (std n).ι).1 = ((a, a) : (std n).ι × (std n).ι).2 ∧
      ((b, b) : (std n).ι × (std n).ι).1 = ((b, b) : (std n).ι × (std n).ι).2 := ⟨rfl, rfl⟩
  rw [mat_dagger_coev_comp, if_pos h2, VecG.mat_smul, Matrix.smul_apply,
    VecG.mat_id_apply, if_neg hne, smul_zero] at h1
  exact one_ne_zero h1

/-- `R ∘ R†` is not zero for `n ≥ 1`. -/
theorem dagger_coev_comp_ne_zero (n : ℕ) [NeZero n] : dagger (coev n) ≫ coev n ≠ 0 := by
  intro h
  obtain ⟨a⟩ : Nonempty (std n).ι := ⟨(0 : Fin n)⟩
  have h1 : VecG.mat (dagger (coev n) ≫ coev n) (a, a) (a, a) =
      VecG.mat (0 : std n ⊗ std n ⟶ std n ⊗ std n) (a, a) (a, a) := by
    rw [h]
  have h2 : ((a, a) : (std n).ι × (std n).ι).1 = ((a, a) : (std n).ι × (std n).ι).2 ∧
      ((a, a) : (std n).ι × (std n).ι).1 = ((a, a) : (std n).ι × (std n).ι).2 := ⟨rfl, rfl⟩
  rw [mat_dagger_coev_comp, if_pos h2, VecG.mat_zero, Matrix.zero_apply] at h1
  exact one_ne_zero h1

/-- For `n ≥ 2` there is an endomorphism of `ℂⁿ` that is not a scalar. -/
theorem exists_ne_smul_id (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : std n ⟶ std n, ∀ t : ℂ, f ≠ t • 𝟙 (std n) := by
  obtain ⟨a, b, hab⟩ := exists_ne_std n hn
  refine ⟨VecG.ofMat (X := std n) (Y := std n) (fun i j => if i = a ∧ j = b then 1 else 0)
    fun _ _ h => absurd (Subsingleton.elim _ _) h, fun t h => ?_⟩
  have h1 : (if a = a ∧ b = b then (1 : ℂ) else 0) = VecG.mat (t • 𝟙 (std n)) a b :=
    congrArg (fun g => VecG.mat g a b) h
  have h2 : a = a ∧ b = b := ⟨rfl, rfl⟩
  rw [if_pos h2, VecG.mat_smul, Matrix.smul_apply, VecG.mat_id_apply, if_neg hab,
    smul_zero] at h1
  exact one_ne_zero h1

end MatHilb

end TensorCat
