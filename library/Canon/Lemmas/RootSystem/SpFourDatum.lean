import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Tactic.FinCases

/-!
# The root datum of `Sp₄`

The root pairing of type `C₂` with weights and coweights `ℤ²` under the dot product: the roots
are `±2e₁`, `±2e₂`, `±(e₁ + e₂)`, `±(e₁ - e₂)`, with coroots `±e₁`, `±e₂`, `±(e₁ + e₂)`,
`±(e₁ - e₂)`, indexed by `Fin 8` in this order (the four listed first, then their negatives). Its
base `sp4Base` has the simple roots `e₁ - e₂` (index `3`) and `2e₂` (index `1`); the positive
roots are the indices `0, 1, 2, 3`, and their sum is `2ρ = (4, 2)`.
-/

noncomputable section

namespace RootDatumSp4

open RootPairing

/-- The dot product on `ℤ²`. -/
def dot : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)
    (fun _ _ _ => by rw [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring)

/-- The value of `dot`. -/
theorem dot_apply (x y : ℤ × ℤ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

/-- The dot product on `ℤ²` is a perfect pairing. -/
theorem isPerfPair_dot : dot.IsPerfPair := by
  refine LinearMap.IsPerfPair.of_bijective _ ⟨fun x y h => ?_, fun f => ?_⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp only [dot_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  · refine ⟨(f (1, 0), f (0, 1)), LinearMap.ext fun y => ?_⟩
    have hy : y = y.1 • ((1 : ℤ), (0 : ℤ)) + y.2 • ((0 : ℤ), (1 : ℤ)) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    rw [dot_apply, smul_eq_mul, smul_eq_mul]; ring

/-- The roots of `C₂`: `2e₁, 2e₂, e₁ + e₂, e₁ - e₂` and their negatives. -/
def sp4Root : Fin 8 → ℤ × ℤ :=
  ![(2, 0), (0, 2), (1, 1), (1, -1), (-2, 0), (0, -2), (-1, -1), (-1, 1)]

/-- The coroots of `C₂`: `e₁, e₂, e₁ + e₂, e₁ - e₂` and their negatives. -/
def sp4Coroot : Fin 8 → ℤ × ℤ :=
  ![(1, 0), (0, 1), (1, 1), (1, -1), (-1, 0), (0, -1), (-1, -1), (-1, 1)]

/-- The reflection in the root of index `i`, on the indices of the roots of `C₂`. -/
def sp4Refl : Fin 8 → Fin 8 → Fin 8 :=
  ![![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6], ![5, 4, 6, 3, 1, 0, 2, 7],
    ![1, 0, 2, 7, 5, 4, 6, 3], ![4, 1, 7, 6, 0, 5, 3, 2], ![0, 5, 3, 2, 4, 1, 7, 6],
    ![5, 4, 6, 3, 1, 0, 2, 7], ![1, 0, 2, 7, 5, 4, 6, 3]]

/-- Each `sp4Refl i` is an involution. -/
theorem sp4Refl_involutive (i : Fin 8) : Function.Involutive (sp4Refl i) := by
  have h : ∀ i j : Fin 8, sp4Refl i (sp4Refl i j) = j := by decide
  exact h i

/-- The root datum of `Sp₄`, of type `C₂`: weights and coweights `ℤ²`, roots `±2eᵢ` with coroots
`±eᵢ` and roots `±e₁ ± e₂` with coroots `±e₁ ± e₂`. -/
def sp4 : RootPairing (Fin 8) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot
  isPerfPair_toLinearMap := isPerfPair_dot
  root := ⟨sp4Root, by decide⟩
  coroot := ⟨sp4Coroot, by decide⟩
  root_coroot_two i := by rw [dot_apply]; revert i; decide
  reflectionPerm i := (sp4Refl_involutive i).toPerm
  reflectionPerm_root i j := by
    rw [Function.Embedding.coeFn_mk, dot_apply]; revert i j; decide
  reflectionPerm_coroot i j := by
    rw [Function.Embedding.coeFn_mk, dot_apply]; revert i j; decide

/-- The roots of `sp4`. -/
theorem sp4_root (i : Fin 8) : sp4.root i = sp4Root i := rfl

/-- The coroots of `sp4`. -/
theorem sp4_coroot (i : Fin 8) : sp4.coroot i = sp4Coroot i := rfl

/-- The pairing of a weight of `sp4` with a coroot. -/
theorem sp4_coroot' (i : Fin 8) (x : ℤ × ℤ) : sp4.coroot' i x = dot x (sp4Coroot i) := rfl

/-- The pairing of a root of `sp4` with a coroot. -/
theorem sp4_pairing (i j : Fin 8) : sp4.pairing i j = dot (sp4Root i) (sp4Coroot j) := rfl

/-- The coefficients of the roots of `C₂` on the simple root `e₁ - e₂`. -/
def sp4CoeffA : Fin 8 → ℤ := ![2, 0, 1, 1, -2, 0, -1, -1]

/-- The coefficients of the roots of `C₂` on the simple root `2e₂`. -/
def sp4CoeffB : Fin 8 → ℤ := ![1, 1, 1, 0, -1, -1, -1, 0]

/-- The base `{e₁ - e₂, 2e₂}` of `sp4`. -/
def sp4Base : sp4.Base where
  support := {3, 1}
  linearIndepOn_root := by
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [sp4_root, sp4Root, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_pair, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [sp4_coroot, sp4Coroot, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
    omega
  root_mem_or_neg_mem i := by
    rw [Finset.coe_pair, Set.image_pair, AddSubmonoid.mem_closure_pair,
      AddSubmonoid.mem_closure_pair, sp4_root, sp4_root, sp4_root]
    fin_cases i
    · exact Or.inl ⟨2, 1, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
    · exact Or.inl ⟨1, 1, rfl⟩
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr ⟨2, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
    · exact Or.inr ⟨1, 1, rfl⟩
    · exact Or.inr ⟨1, 0, rfl⟩
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_pair, Set.image_pair, AddSubmonoid.mem_closure_pair,
      AddSubmonoid.mem_closure_pair]
    fin_cases i
    · exact Or.inl ⟨1, 1, rfl⟩
    · exact Or.inl ⟨0, 1, rfl⟩
    · exact Or.inl ⟨1, 2, rfl⟩
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr ⟨1, 1, rfl⟩
    · exact Or.inr ⟨0, 1, rfl⟩
    · exact Or.inr ⟨1, 2, rfl⟩
    · exact Or.inr ⟨1, 0, rfl⟩

/-- The heights of the roots of `sp4` for the base `sp4Base`. -/
theorem sp4Base_height (i : Fin 8) : sp4Base.height i = sp4CoeffA i + sp4CoeffB i := by
  have h : ∀ i : Fin 8, sp4Root i = sp4CoeffA i • sp4Root 3 + sp4CoeffB i • sp4Root 1 := by
    decide
  rw [Base.height_eq_sum (f := fun j => if j = 3 then sp4CoeffA i else sp4CoeffB i)]
  · exact Finset.sum_pair (by decide)
  · change sp4Root i = ∑ j ∈ ({3, 1} : Finset (Fin 8)), _
    rw [h i, Finset.sum_pair (by decide)]
    rfl

/-- The positive roots of `sp4` are those of index `0, 1, 2, 3`. -/
theorem sp4Base_isPos_iff (i : Fin 8) : sp4Base.IsPos i ↔ i.val < 4 := by
  rw [Base.isPos_iff, sp4Base_height]; revert i; decide

/-- The set of positive roots of `sp4`. -/
theorem sp4Base_filter_isPos {d : DecidablePred sp4Base.IsPos} :
    @Finset.filter (Fin 8) sp4Base.IsPos d Finset.univ = {0, 1, 2, 3} := by
  ext i
  rw [Finset.mem_filter, sp4Base_isPos_iff]
  revert i; decide

/-- The pairings of the positive roots of `sp4` with the coroot of index `j` add up to the dot
product of `2ρ = (4, 2)` with that coroot. -/
theorem sp4Base_sum_pairing_isPos {d : DecidablePred sp4Base.IsPos} (j : Fin 8) :
    ∑ i ∈ @Finset.filter (Fin 8) sp4Base.IsPos d Finset.univ, sp4.pairing i j =
      dot (4, 2) (sp4Coroot j) := by
  rw [sp4Base_filter_isPos]
  simp only [sp4_pairing, dot_apply]
  revert j; decide

/-- The root datum `sp4` is reduced. -/
instance sp4_isReduced : sp4.IsReduced := by
  refine ⟨fun i j h => ?_⟩
  by_contra hne
  rw [not_or] at hne
  refine h (LinearIndependent.pair_iff.2 fun s t hst => ?_)
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp only [sp4_root, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2 hne
  revert hne h1 h2
  fin_cases i <;> fin_cases j <;> simp [sp4Root] <;> omega

end RootDatumSp4
