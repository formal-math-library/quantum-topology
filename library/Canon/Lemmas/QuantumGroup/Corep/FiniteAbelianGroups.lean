import Canon.QuantumGroup.CompactMatrix
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.RCLike.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Finite abelian groups as compact matrix quantum groups

The functions on a finite abelian group, with the comultiplication `f ↦ ((g, h) ↦ f (g + h))`
and the diagonal matrix of a separating family of characters, form a compact matrix quantum
group.  The cyclic group of order four and Klein's four-group are the two examples used.
-/

noncomputable section

open CStarMinTensor
open scoped TensorProduct ComplexConjugate

namespace CompactMatrixQuantumGroup.AbelianGroup

variable {H : Type} [Fintype H] [DecidableEq H] {n : ℕ}

/-- The indicator function of a point. -/
def delta (g : H) : H → ℂ := Pi.single g 1

omit [Fintype H] in
theorem delta_apply (g h : H) : delta g h = if h = g then 1 else 0 := by
  simp [delta, Pi.single_apply]

theorem sum_smul_delta (f : H → ℂ) : ∑ g, f g • delta g = f := by
  ext h
  simp [Finset.sum_apply, delta_apply]

omit [Fintype H] in
theorem delta_mul (g h : H) : delta g * delta h = if g = h then delta g else 0 := by
  ext x
  by_cases hgh : g = h
  · subst hgh
    simp [delta_apply]
  · simp only [if_neg hgh, Pi.mul_apply, Pi.zero_apply, delta_apply]
    split_ifs with h₁ h₂ <;> simp
    exact hgh (h₁ ▸ h₂)

omit [Fintype H] in
theorem star_delta (g : H) : star (delta g) = delta g := by
  ext x
  simp [delta_apply, apply_ite (star : ℂ → ℂ)]

/-- A star subalgebra of the functions on a finite type that separates points contains every
function. -/
theorem mem_of_separating (S : StarSubalgebra ℂ (H → ℂ))
    (hS : ∀ g h, g ≠ h → ∃ f ∈ S, f g ≠ f h) (f : H → ℂ) : f ∈ S := by
  have hd : ∀ g, delta g ∈ S := by
    intro g
    have hfac : ∀ h, h ≠ g → ∃ f ∈ S, f g = 1 ∧ f h = 0 := by
      intro h hh
      obtain ⟨f, hf, hne⟩ := hS g h hh.symm
      refine ⟨(f g - f h)⁻¹ • (f - f h • 1),
        SMulMemClass.smul_mem _ (sub_mem hf (SMulMemClass.smul_mem _ (one_mem S))), ?_, by simp⟩
      simp [inv_mul_cancel₀ (sub_ne_zero.2 hne)]
    choose! φ hφ h1 h0 using hfac
    have e : delta g = ∏ h ∈ Finset.univ.erase g, φ h := by
      ext x
      rw [Finset.prod_apply, delta_apply]
      by_cases hx : x = g
      · rw [if_pos hx, hx]
        exact (Finset.prod_eq_one fun h hh => h1 h (Finset.mem_erase.1 hh).1).symm
      · rw [if_neg hx]
        exact (Finset.prod_eq_zero (f := fun c => φ c x)
          (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
          (h0 x hx)).symm
    exact e ▸ prod_mem fun h hh => hφ h (Finset.mem_erase.1 hh).1
  exact sum_smul_delta f ▸ sum_mem fun g _ => SMulMemClass.smul_mem _ (hd g)

variable [AddCommGroup H]

/-- The function `(g, h) ↦ f (g + h)` as an element of the tensor square. -/
def comulFun (f : H → ℂ) : CStarMinTensor (H → ℂ) (H → ℂ) :=
  ofAlgTensor (H → ℂ) (H → ℂ) (∑ g, ∑ h, f (g + h) • (delta g ⊗ₜ delta h))

/-- The comultiplication `f ↦ ((g, h) ↦ f (g + h))`. -/
def groupComul : (H → ℂ) →⋆ₐ[ℂ] CStarMinTensor (H → ℂ) (H → ℂ) where
  toFun := comulFun
  map_one' := by
    have h1 : ∀ u : H → ℂ, ∑ h, (u ⊗ₜ[ℂ] delta h) = u ⊗ₜ 1 := fun u => by
      rw [← TensorProduct.tmul_sum]
      exact congrArg _ (by simpa using sum_smul_delta (1 : H → ℂ))
    simp only [comulFun, Pi.one_apply, one_smul, h1, ← TensorProduct.sum_tmul]
    rw [show ∑ g, delta g = (1 : H → ℂ) by simpa using sum_smul_delta (1 : H → ℂ),
      ← Algebra.TensorProduct.one_def, map_one]
  map_zero' := by simp [comulFun]
  map_add' x y := by simp [comulFun, add_smul, Finset.sum_add_distrib]
  map_mul' x y := by
    rw [comulFun, comulFun, comulFun, ← map_mul]
    refine congrArg _ ?_
    simp only [← Fintype.sum_prod_type']
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ => Eq.symm ?_
    rw [Finset.sum_eq_single q (fun r _ hr => ?_) (fun h => absurd (Finset.mem_univ q) h)]
    · rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, delta_mul, delta_mul,
        if_pos rfl, if_pos rfl, Pi.mul_apply]
    · rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, delta_mul, delta_mul]
      by_cases h₁ : q.1 = r.1
      · rw [if_pos h₁, if_neg fun h₂ => hr (Prod.ext h₁.symm h₂.symm), TensorProduct.tmul_zero,
          smul_zero]
      · rw [if_neg h₁, TensorProduct.zero_tmul, smul_zero]
  commutes' c := by
    have h1 : ∑ g, delta g = (1 : H → ℂ) := by simpa using sum_smul_delta (1 : H → ℂ)
    rw [comulFun]
    simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← Finset.smul_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, h1]
    rw [map_smul, ← Algebra.TensorProduct.one_def, map_one, Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    rw [comulFun, comulFun, ← map_star]
    refine congrArg _ ?_
    simp [star_sum, star_smul, TensorProduct.star_tmul, star_delta]

theorem groupComul_apply (f : H → ℂ) : groupComul f = comulFun f := rfl

/-- A character is group-like. -/
theorem groupComul_character (χ : AddChar H ℂ) :
    groupComul (⇑χ) = tmul (χ : H → ℂ) (χ : H → ℂ) := by
  rw [groupComul_apply, comulFun, tmul]
  refine congrArg _ ?_
  conv_rhs => rw [← sum_smul_delta (χ : H → ℂ), TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [AddChar.map_add_eq_mul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', smul_smul, mul_comm]

omit [DecidableEq H] in
theorem star_mul_character (χ : AddChar H ℂ) : star (χ : H → ℂ) * (χ : H → ℂ) = 1 := by
  ext g
  change conj (χ g) * χ g = 1
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]

omit [DecidableEq H] in
theorem diagonal_character_mem_unitary (χ : Fin n → AddChar H ℂ) :
    Matrix.diagonal (fun i => (χ i : H → ℂ)) ∈ unitary (Matrix (Fin n) (Fin n) (H → ℂ)) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;>
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
  · exact congrArg Matrix.diagonal (funext fun i => star_mul_character (χ i))
  · exact congrArg Matrix.diagonal
      (funext fun i => (mul_comm _ _).trans (star_mul_character (χ i)))

end CompactMatrixQuantumGroup.AbelianGroup

namespace CompactMatrixQuantumGroup

open AbelianGroup

variable {H : Type} [Fintype H] [DecidableEq H] [AddCommGroup H] {n : ℕ}

/-- A finite abelian group with a separating family of characters as a compact matrix quantum
group. -/
def ofFiniteAbelian (χ : Fin n → AddChar H ℂ)
    (hχ : ∀ g h, g ≠ h → ∃ i, χ i g ≠ χ i h) : CompactMatrixQuantumGroup.{0} n where
  carrier := H → ℂ
  fund := Matrix.diagonal fun i => (χ i : H → ℂ)
  fund_mem_unitary := diagonal_character_mem_unitary χ
  isUnit_transpose := by
    rw [Matrix.diagonal_transpose]
    exact Unitary.isUnit_coe (U := ⟨_, diagonal_character_mem_unitary χ⟩)
  dense_adjoin := Dense.mono (fun f _ => mem_of_separating _ (fun g h hgh => by
      obtain ⟨i, hi⟩ := hχ g h hgh
      exact ⟨χ i, StarAlgebra.subset_adjoin ℂ _ ⟨(i, i), Matrix.diagonal_apply_eq _ i⟩, hi⟩) f)
    dense_univ
  comul := groupComul
  comul_fund i j := by
    rw [Finset.sum_eq_single i (fun k _ hk => by
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hk), tmul, TensorProduct.zero_tmul, map_zero])
      (fun h => absurd (Finset.mem_univ i) h), Matrix.diagonal_apply_eq]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      exact groupComul_character (χ i)
    · rw [Matrix.diagonal_apply_ne _ hij, map_zero, tmul, TensorProduct.tmul_zero, map_zero]

namespace AbelianGroup

/-- The character `j ↦ i ^ j` of the cyclic group of order four. -/
def quarterChar : AddChar (ZMod 4) ℂ := AddChar.zmodChar 4 Complex.I_pow_four

/-- The character of the group with two elements. -/
def halfChar : AddChar (ZMod 2) ℂ := AddChar.zmodChar 2 (neg_one_sq (R := ℂ))

/-- The two coordinate characters of Klein's four-group. -/
def kleinChar : Fin 2 → AddChar (ZMod 2 × ZMod 2) ℂ :=
  ![halfChar.compAddMonoidHom (AddMonoidHom.fst _ _),
    halfChar.compAddMonoidHom (AddMonoidHom.snd _ _)]

theorem quarterChar_separates (g h : ZMod 4) (hgh : g ≠ h) :
    ∃ _i : Fin 1, quarterChar g ≠ quarterChar h := by
  refine ⟨0, fun e => hgh ?_⟩
  change Complex.I ^ g.val = Complex.I ^ h.val at e
  fin_cases g <;> fin_cases h <;> first | rfl |
    (exfalso; revert e; norm_num [ZMod.val, Complex.ext_iff, pow_succ])

theorem halfChar_injective : Function.Injective halfChar := by
  intro g h e
  change (-1 : ℂ) ^ g.val = (-1 : ℂ) ^ h.val at e
  fin_cases g <;> fin_cases h <;> first | rfl |
    (exfalso; revert e; norm_num [ZMod.val])

theorem kleinChar_separates (g h : ZMod 2 × ZMod 2) (hgh : g ≠ h) :
    ∃ i, kleinChar i g ≠ kleinChar i h := by
  by_cases h₁ : g.1 = h.1
  · exact ⟨1, fun e => hgh (Prod.ext h₁ (halfChar_injective e))⟩
  · exact ⟨0, fun e => h₁ (halfChar_injective e)⟩

end AbelianGroup

/-- The cyclic group of order four. -/
abbrev cyclicFour : CompactMatrixQuantumGroup.{0} 1 :=
  ofFiniteAbelian (fun _ => quarterChar) quarterChar_separates

/-- Klein's four-group. -/
abbrev kleinFour : CompactMatrixQuantumGroup.{0} 2 := ofFiniteAbelian kleinChar kleinChar_separates

end CompactMatrixQuantumGroup
