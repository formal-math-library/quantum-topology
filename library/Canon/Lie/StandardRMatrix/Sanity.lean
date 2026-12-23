import Canon.Lie.StandardRMatrix
import Canon.Lie.Casimir.Sanity
import Canon.Lie.Reductive.Sanity
import Canon.Lie.Root.Sanity
import Canon.Lie.RootLength.Sanity
import Canon.Lemmas.FurtherTheory.ReductiveRMatrix
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.StandardRMatrix
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

/-!
# Tests for the standard r-matrix and Chevalley generators

On a reductive Lie algebra with a split Cartan subalgebra there is exactly one standard r-matrix,
`½ t₀ + ∑ e_β ⊗ f_β` over the positive roots with `κ (e_β, f_β) = 1`; it solves the classical
Yang-Baxter equation. On `gl₂` over the rationals with the trace form, the diagonal subalgebra and
the root `h ↦ h 0 0 - h 1 1` it is `½ (E₀₀ ⊗ E₀₀ + E₁₁ ⊗ E₁₁) + E₀₁ ⊗ E₁₀`; its flip, half the
Casimir tensor and the negative are not standard.

`E₀₁`, `E₁₀` are Chevalley generators of `gl₂`; rescaled on one side or exchanged they are not. In
general the bracket of a pair is the coroot: all relations of Serre hold and, for an invariant form,
`κ (e i, f i) = 2 / (α i, α i)`.

In a semisimple Lie algebra the coroots of Chevalley generators are a basis of the Cartan
subalgebra and the `e i`, `f i` alone generate; the notion is that of `LieAlgebra.Basis` in
Mathlib, and root vectors are Chevalley generators exactly when their product in the Killing form
is `2 / (α i, α i)`. In the Lie algebra of matrices of trace zero the matrix units next to the
diagonal are Chevalley generators.
-/

namespace LieSubalgebra

open TensorProduct

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

/-- The matrix units of `gl₂` over the rationals. -/
abbrev unitGl2 (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.single i j 1

theorem lie_diagGl2 (h : diagGl2) (x : Matrix (Fin 2) (Fin 2) ℚ) :
    ⁅(h : Matrix (Fin 2) (Fin 2) ℚ), x⁆ =
      !![0, alphaGl2 h * x 0 1; -(alphaGl2 h) * x 1 0, 0] := by
  obtain ⟨h, h1, h2⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, alphaGl2, diagGl2Form, h1, h2] <;> ring

theorem unitGl2_mem_positiveRootSpan :
    unitGl2 0 1 ∈ diagGl2.positiveRootSpan (fun _ : Unit => alphaGl2) := by
  refine Submodule.subset_span ⟨fun _ => 1, fun h => by simpa using congrFun h (), fun h => ?_⟩
  rw [lie_diagGl2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitGl2]

theorem unitGl2_mem_negativeRootSpan :
    unitGl2 1 0 ∈ diagGl2.positiveRootSpan (-fun _ : Unit => alphaGl2) := by
  refine Submodule.subset_span ⟨fun _ => 1, fun h => by simpa using congrFun h (), fun h => ?_⟩
  rw [lie_diagGl2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unitGl2]

theorem apply_eq_zero_of_mem_positiveRootSpan (s : ℚ) (hs : s = 1 ∨ s = -1)
    {x : Matrix (Fin 2) (Fin 2) ℚ}
    (hx : x ∈ diagGl2.positiveRootSpan (fun _ : Unit => s • alphaGl2)) :
    x 0 0 = 0 ∧ x 1 1 = 0 ∧ (s = 1 → x 1 0 = 0) ∧ (s = -1 → x 0 1 = 0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, hx⟩ := hx
    have hc' : (c () : ℚ) ≠ 0 := fun h => hc (funext fun _ => by exact_mod_cast h)
    have ha : alphaGl2 (diagGl2Elem 1 0) = 1 := by simp [alphaGl2, diagGl2Form, diagGl2Elem]
    have h := hx (diagGl2Elem 1 0)
    rw [lie_diagGl2, ha] at h
    have e00 := congrFun (congrFun h 0) 0
    have e11 := congrFun (congrFun h 1) 1
    have e10 := congrFun (congrFun h 1) 0
    have e01 := congrFun (congrFun h 0) 1
    simp [ha, hc', nsmul_eq_mul] at e00 e11 e10 e01
    have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hc1 : (1 : ℚ) ≤ c () := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hc')
    refine ⟨e00.resolve_left hs', e11.resolve_left hs', fun h1 => ?_, fun h1 => ?_⟩
    · subst h1
      nlinarith [e10, hc1]
    · subst h1
      nlinarith [e01, hc1]
  | zero => simp
  | add x y _ _ hx hy => simp +contextual [hx.1, hx.2, hy.1, hy.2]
  | smul a x _ hx => simp +contextual [hx.1, hx.2]

/-- The standard r-matrix of `gl₂`. -/
def rMatrixGl2 : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (2 : ℚ)⁻¹ • (unitGl2 0 0 ⊗ₜ unitGl2 0 0 + unitGl2 1 1 ⊗ₜ unitGl2 1 1) +
    unitGl2 0 1 ⊗ₜ unitGl2 1 0

theorem casimirTensor_traceFormGl2 :
    LieAlgebra.casimirTensor traceFormGl2 =
      unitGl2 0 0 ⊗ₜ unitGl2 0 0 + unitGl2 0 1 ⊗ₜ unitGl2 1 0 +
        (unitGl2 1 0 ⊗ₜ unitGl2 0 1 + unitGl2 1 1 ⊗ₜ unitGl2 1 1) := by
  have h : traceFormGl2 = LieAlgebra.matrixTraceForm (Fin 2) ℚ := rfl
  rw [h, LieAlgebra.casimirTensor_matrixTraceForm]
  simp [Fin.sum_univ_two]

/-- The coordinates of a diagonal matrix. -/
def diagGl2Equiv : diagGl2 ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun h := ![h.1 0 0, h.1 1 1]
  invFun v := diagGl2Elem (v 0) (v 1)
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' c x := by
    funext i
    fin_cases i <;> rfl
  left_inv h := Subtype.ext (Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [diagGl2Elem, h.2.1, h.2.2])
  right_inv v := by
    funext i
    fin_cases i <;> simp [diagGl2Elem]

theorem map_casimirTensor_diagGl2 :
    TensorProduct.map (diagGl2.incl : diagGl2 →ₗ[ℚ] _) (diagGl2.incl : diagGl2 →ₗ[ℚ] _)
        (LieAlgebra.casimirTensor (traceFormGl2.compl₁₂ (diagGl2.incl : diagGl2 →ₗ[ℚ] _)
          (diagGl2.incl : diagGl2 →ₗ[ℚ] _))) =
      unitGl2 0 0 ⊗ₜ unitGl2 0 0 + unitGl2 1 1 ⊗ₜ unitGl2 1 1 := by
  have hb : ∀ i, Module.Basis.ofEquivFun diagGl2Equiv i =
      diagGl2Elem (if i = 0 then 1 else 0) (if i = 1 then 1 else 0) := fun i => by
    refine diagGl2Equiv.injective ?_
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    funext j
    fin_cases i <;> fin_cases j <;> simp [diagGl2Equiv, diagGl2Elem]
  rw [LieAlgebra.casimirTensor_eq_sum _ (Module.Basis.ofEquivFun diagGl2Equiv)
    (fun i => Module.Basis.ofEquivFun diagGl2Equiv i) fun i j => by
      rw [hb, hb]
      fin_cases i <;> fin_cases j <;>
        simp [traceFormGl2_apply, diagGl2Elem]]
  rw [Fin.sum_univ_two, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, hb, hb]
  congr 2 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [unitGl2, diagGl2Elem]

/-- The standard r-matrix of `gl₂` is one. -/
theorem isStandardRMatrix_rMatrixGl2 :
    diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2) rMatrixGl2 := by
  refine ⟨?_, ?_⟩
  · rw [casimirTensor_traceFormGl2, rMatrixGl2]
    simp only [map_add, map_smul, TensorProduct.comm_tmul]
    match_scalars <;> norm_num
  · rw [map_casimirTensor_diagGl2]
    refine ⟨(⟨_, unitGl2_mem_positiveRootSpan⟩ : diagGl2.positiveRootSpan fun _ : Unit => alphaGl2)
      ⊗ₜ ⟨_, unitGl2_mem_negativeRootSpan⟩, ?_⟩
    rw [rMatrixGl2, add_sub_cancel_left, TensorProduct.map_tmul]
    rfl

/-- On the line with the product as form the standard r-matrix is half the Casimir tensor. -/
theorem isStandardRMatrix_line :
    (⊤ : LieSubalgebra ℚ ℚ).IsStandardRMatrix (LinearMap.mul ℚ ℚ)
      (fun i : Empty => i.elim) ((2 : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) := by
  have h1 : LieAlgebra.casimirTensor (LinearMap.mul ℚ ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
    rw [LieAlgebra.casimirTensor_eq_sum _ (Module.Basis.singleton Unit ℚ) (fun _ => 1)
      fun _ _ => by simp]
    simp
  have h2 : TensorProduct.map ((⊤ : LieSubalgebra ℚ ℚ).incl : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ)
      ((⊤ : LieSubalgebra ℚ ℚ).incl : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ) (LieAlgebra.casimirTensor
        ((LinearMap.mul ℚ ℚ).compl₁₂ ((⊤ : LieSubalgebra ℚ ℚ).incl : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ)
          ((⊤ : LieSubalgebra ℚ ℚ).incl : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ))) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
    let e : (⊤ : LieSubalgebra ℚ ℚ) ≃ₗ[ℚ] (Unit → ℚ) :=
      { toFun := fun x _ => x.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun v => ⟨v (), trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hb : ∀ u, Module.Basis.ofEquivFun e u = (⟨1, trivial⟩ : (⊤ : LieSubalgebra ℚ ℚ)) :=
      fun u => e.injective (by
        rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
        funext v
        simp [e])
    rw [LieAlgebra.casimirTensor_eq_sum _ (Module.Basis.ofEquivFun e)
      (fun _ => (⟨1, trivial⟩ : (⊤ : LieSubalgebra ℚ ℚ))) fun i j => by simp [hb]]
    simp [hb]
  refine ⟨?_, ?_⟩
  · rw [h1, map_smul, TensorProduct.comm_tmul, ← add_smul]
    norm_num
  · rw [h2, sub_self]
    exact zero_mem _

/-- The coordinate of a tensor at a pair of entries. -/
def coordGl2 (i j k l : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (Matrix.entryLinearMap ℚ ℚ i j)
    (Matrix.entryLinearMap ℚ ℚ k l))

theorem coord_of_isStandardRMatrix {r : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ}
    (h : diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2) r) :
    coordGl2 1 0 0 1 r = 0 ∧ coordGl2 0 0 0 0 r = 2⁻¹ := by
  obtain ⟨z, hz⟩ := h.2
  rw [map_casimirTensor_diagGl2] at hz
  have hpos : ∀ x ∈ diagGl2.positiveRootSpan (fun _ : Unit => alphaGl2),
      x 0 0 = 0 ∧ x 1 0 = 0 := fun x hx => by
    have h1 := apply_eq_zero_of_mem_positiveRootSpan 1 (Or.inl rfl) (x := x) (by simpa using hx)
    exact ⟨h1.1, h1.2.2.1 rfl⟩
  have key : coordGl2 1 0 0 1 (TensorProduct.map
      (diagGl2.positiveRootSpan fun _ : Unit => alphaGl2).subtype
      (diagGl2.positiveRootSpan (-fun _ : Unit => alphaGl2)).subtype z) = 0 ∧
      coordGl2 0 0 0 0 (TensorProduct.map
      (diagGl2.positiveRootSpan fun _ : Unit => alphaGl2).subtype
      (diagGl2.positiveRootSpan (-fun _ : Unit => alphaGl2)).subtype z) = 0 := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have hx := hpos x.1 x.2
      simp [coordGl2, hx.1, hx.2]
    | add x y hx hy => simp [hx.1, hx.2, hy.1, hy.2]
  rw [hz] at key
  constructor
  · have := key.1
    simpa [coordGl2, unitGl2] using this
  · have := key.2
    simp [coordGl2, unitGl2] at this
    simp only [coordGl2]
    linarith

/-- The flip of the standard r-matrix is not one. -/
theorem not_isStandardRMatrix_comm_rMatrixGl2 :
    ¬ diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2)
      (TensorProduct.comm ℚ _ _ rMatrixGl2) := fun h => by
  have := (coord_of_isStandardRMatrix h).1
  simp [coordGl2, rMatrixGl2, unitGl2] at this

/-- The negative of the standard r-matrix is not one. -/
theorem not_isStandardRMatrix_neg_rMatrixGl2 :
    ¬ diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2) (-rMatrixGl2) := fun h => by
  have := (coord_of_isStandardRMatrix h).2
  simp [coordGl2, rMatrixGl2, unitGl2] at this
  norm_num at this

/-- Half the Casimir tensor is not a standard r-matrix. -/
theorem not_isStandardRMatrix_half_casimirTensor :
    ¬ diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2)
      ((2 : ℚ)⁻¹ • LieAlgebra.casimirTensor traceFormGl2) := fun h => by
  have := (coord_of_isStandardRMatrix h).1
  rw [casimirTensor_traceFormGl2] at this
  simp [coordGl2, unitGl2] at this

theorem isSl2Triple_unitGl2 :
    IsSl2Triple ⁅unitGl2 0 1, unitGl2 1 0⁆ (unitGl2 0 1) (unitGl2 1 0) := by
  refine ⟨fun h => ?_, rfl, ?_, ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [Ring.lie_def, unitGl2] at this
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, unitGl2, Matrix.mul_apply]
    norm_num

/-- A matrix of size `2` is a combination of the matrix units. -/
theorem lieSpan_eq_top_of_unitGl2 {s : Set (Matrix (Fin 2) (Fin 2) ℚ)}
    (h : ∀ i j, unitGl2 i j ∈ lieSpan ℚ (Matrix (Fin 2) (Fin 2) ℚ) s) :
    lieSpan ℚ (Matrix (Fin 2) (Fin 2) ℚ) s = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [Matrix.matrix_eq_sum_single x]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [show Matrix.single i j (x i j) = x i j • unitGl2 i j by simp [unitGl2]]
  exact LieSubalgebra.smul_mem _ _ (h i j)

/-- The root `h ↦ h 0 0 - h 1 1` alone is a base of the roots of `gl₂`. -/
theorem isRootBase_diagGl2 : diagGl2.IsRootBase fun _ : Unit => alphaGl2 := by
  have h0 : alphaGl2 ≠ 0 := fun h => by
    simpa [alphaGl2, diagGl2Form, diagGl2Elem] using LinearMap.congr_fun h (diagGl2Elem 1 0)
  refine ⟨isCartanSubalgebra_diagGl2,
    fun _ => ⟨h0, unitGl2 0 1, LieSubmodule.mem_top _, fun h => ?_, fun h => ?_⟩, ?_,
    fun β hβ => ?_⟩
  · simpa [unitGl2] using congrFun (congrFun h 0) 1
  · rw [lie_diagGl2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitGl2]
  · exact linearIndependent_unique_iff.2 h0
  · obtain ⟨hβ0, x, -, hx0, hx⟩ := hβ
    obtain ⟨a, b, hab⟩ : ∃ a b, x a b ≠ 0 := by
      by_contra hne
      exact hx0 (Matrix.ext fun a b => not_not.1 fun hab => hne ⟨a, b, hab⟩)
    have key : ∀ h, !![0, alphaGl2 h * x 0 1; -(alphaGl2 h) * x 1 0, 0] a b = β h * x a b :=
      fun h => by
        rw [← lie_diagGl2, hx]
        rfl
    fin_cases a <;> fin_cases b
    · exact absurd (LinearMap.ext fun h =>
        (mul_eq_zero.1 ((key h).symm.trans (by simp))).resolve_right hab) hβ0
    · refine ⟨fun _ => 1, Or.inl fun _ => zero_le_one, LinearMap.ext fun h => ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, one_smul]
      exact (mul_right_cancel₀ hab (by simpa using key h)).symm
    · refine ⟨fun _ => -1, Or.inr fun _ => by norm_num, LinearMap.ext fun h => ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton, neg_smul, one_smul, LinearMap.neg_apply]
      exact (mul_right_cancel₀ hab (by simpa using key h)).symm
    · exact absurd (LinearMap.ext fun h =>
        (mul_eq_zero.1 ((key h).symm.trans (by simp))).resolve_right hab) hβ0

/-- The matrix units are Chevalley generators of `gl₂`. -/
theorem isChevalleyGenerators_unitGl2 :
    diagGl2.IsChevalleyGenerators (fun _ : Unit => alphaGl2) (fun _ => unitGl2 0 1)
      fun _ => unitGl2 1 0 := by
  refine ⟨isRootBase_diagGl2, fun _ => ⟨?_, isSl2Triple_unitGl2, fun x => ?_⟩,
    fun i j h => absurd (Subsingleton.elim i j) h, lieSpan_eq_top_of_unitGl2 fun i j => ?_⟩
  · constructor <;> simp [Ring.lie_def, unitGl2]
  · rw [lie_diagGl2, lie_diagGl2]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [unitGl2]
  · refine subset_lieSpan ?_
    fin_cases i <;> fin_cases j
    · exact Or.inl (Or.inl ⟨by simp [unitGl2], by simp [unitGl2]⟩)
    · exact Or.inl (Or.inr ⟨(), rfl⟩)
    · exact Or.inr ⟨(), rfl⟩
    · exact Or.inl (Or.inl ⟨by simp [unitGl2], by simp [unitGl2]⟩)

/-- Root vectors with the wrong normalisation are not Chevalley generators. -/
theorem not_isChevalleyGenerators_smul_unitGl2 :
    ¬ diagGl2.IsChevalleyGenerators (fun _ : Unit => alphaGl2) (fun _ => (2 : ℚ) • unitGl2 0 1)
      fun _ => unitGl2 1 0 := fun h => by
  have := congrFun (congrFun (h.2.1 ()).2.1.lie_h_e_nsmul 0) 1
  simp [Ring.lie_def, unitGl2, Matrix.mul_apply] at this

/-- Chevalley generators of a root are not those of its negative. -/
theorem not_isChevalleyGenerators_swap_unitGl2 :
    ¬ diagGl2.IsChevalleyGenerators (fun _ : Unit => alphaGl2) (fun _ => unitGl2 1 0)
      fun _ => unitGl2 0 1 := fun h => by
  have h1 := ((h.2.1 ()).2.2 (diagGl2Elem 1 0)).1
  rw [lie_diagGl2] at h1
  have := congrFun (congrFun h1 1) 0
  simp [unitGl2, alphaGl2, diagGl2Form, diagGl2Elem] at this
  norm_num at this

/-- With respect to the scalar matrices the coroot is outside the subalgebra. -/
theorem not_isChevalleyGenerators_center :
    ¬ (LieAlgebra.center ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toLieSubalgebra.IsChevalleyGenerators
      (fun _ : Unit => 0) (fun _ => unitGl2 0 1) fun _ => unitGl2 1 0 := fun h => by
  have := congrFun (congrFun ((LieModule.mem_maxTrivSubmodule ℚ
    (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) _).1 (h.2.1 ()).1 (unitGl2 0 1)) 0) 1
  simp [Ring.lie_def, unitGl2, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- The diagonal matrices in `gl₂`. -/
def diagTwo : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 0 1 = 0 ∧ x 1 0 = 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩
  lie_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]

/-- The linear form `h ↦ p * h 0 0 + q * h 1 1` on the diagonal matrices. -/
def diagTwoForm (p q : ℚ) : Module.Dual ℚ diagTwo where
  toFun h := p * (h : Matrix (Fin 2) (Fin 2) ℚ) 0 0 + q * (h : Matrix (Fin 2) (Fin 2) ℚ) 1 1
  map_add' x y := by
    change p * (x.1 + y.1) 0 0 + q * (x.1 + y.1) 1 1 = _
    simp only [Matrix.add_apply]
    ring
  map_smul' c x := by
    change p * (c • x.1) 0 0 + q * (c • x.1) 1 1 = _
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The positive root of `gl₂`. -/
def alphaTwo : Module.Dual ℚ diagTwo :=
  diagTwoForm 1 (-1)

/-- The upper matrix unit has the weight `h 0 0 - h 1 1` and the lower one its negative. -/
theorem isChevalleyGenerators_diagTwo :
    diagTwo.IsChevalleyGenerators (fun _ : Unit => alphaTwo) (fun _ => unitGl2 0 1)
      fun _ => unitGl2 1 0 := by
  refine ⟨isRootBase_diagGl2, fun i => ⟨(isChevalleyGenerators_unitGl2.2.1 i).1,
    (isChevalleyGenerators_unitGl2.2.1 i).2.1,
    fun x => (isChevalleyGenerators_unitGl2.2.1 i).2.2 ⟨x.1, x.2⟩⟩,
    isChevalleyGenerators_unitGl2.2.2.1, ?_⟩
  rw [show (diagTwo : Set (Matrix (Fin 2) (Fin 2) ℚ)) = (diagGl2 : Set _) from rfl]
  exact isChevalleyGenerators_unitGl2.2.2.2

/-- The normalisation is part of the notion: twice a root vector with the same partner is no
Chevalley generator, since the root takes the value `4` on the bracket. -/
theorem not_isChevalleyGenerators_smul_diagTwo :
    ¬ diagTwo.IsChevalleyGenerators (fun _ : Unit => alphaTwo) (fun _ => (2 : ℚ) • unitGl2 0 1)
      fun _ => unitGl2 1 0 := fun h => by
  have := congrFun (congrFun (h.2.1 ()).2.1.lie_h_e_nsmul 0) 1
  simp [Ring.lie_def, unitGl2, Matrix.mul_apply] at this

/-- The diagonal matrices with no generators at all do not generate `gl₂`. -/
theorem not_isChevalleyGenerators_empty :
    ¬ diagTwo.IsChevalleyGenerators (fun i : Empty => i.elim)
      (fun i => (i.elim : Matrix (Fin 2) (Fin 2) ℚ)) fun i => i.elim := fun h => by
  have hle : lieSpan ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((diagTwo : Set _) ∪
      Set.range (fun i : Empty => (i.elim : Matrix (Fin 2) (Fin 2) ℚ)) ∪
        Set.range fun i : Empty => i.elim) ≤ diagTwo := by
    rw [lieSpan_le, Set.range_eq_empty, Set.union_empty, Set.union_empty]
  have h1 : unitGl2 0 1 ∈ diagTwo := hle (h.2.2.2 ▸ trivial)
  have h2 : (unitGl2 0 1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 := h1.1
  simp [unitGl2] at h2

/-- The same root twice: the generators of the two indices do not commute. -/
theorem not_isChevalleyGenerators_repeat :
    ¬ diagTwo.IsChevalleyGenerators (fun _ : Bool => alphaTwo) (fun _ => unitGl2 0 1)
      fun _ => unitGl2 1 0 := fun h => by
  have := congrFun (congrFun (h.2.2.1 false true Bool.false_ne_true) 0) 0
  simp [Ring.lie_def, unitGl2] at this

/-- A positive combination with a coefficient larger than one is positive as well. -/
theorem unitGl2_mem_positiveRootSpan_half :
    unitGl2 0 1 ∈ diagTwo.positiveRootSpan (fun _ : Unit => (2 : ℚ)⁻¹ • alphaTwo) := by
  refine Submodule.subset_span ⟨fun _ => 2, fun h => by simpa using congrFun h (), fun h => ?_⟩
  have h1 := ((isChevalleyGenerators_diagTwo.2.1 ()).2.2 h).1
  simp only [Finset.univ_unique, Finset.sum_singleton, LinearMap.smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  convert h1 using 2
  push_cast
  ring

/-- A root together with its negative is not a base, so `E₀₁, E₁₀` and `E₁₀, E₀₁` are not Chevalley
generators, although they form `sl₂`-triples with coroots in `H`, commute for different indices and
generate: extended systems of roots are excluded. -/
theorem not_isChevalleyGenerators_pair_neg :
    ¬ diagTwo.IsChevalleyGenerators (fun b : Bool => if b then alphaTwo else -alphaTwo)
      (fun b => if b then unitGl2 0 1 else unitGl2 1 0)
      fun b => if b then unitGl2 1 0 else unitGl2 0 1 := fun h => by
  have e := Fintype.linearIndependent_iff.1 h.1.2.2.1 (fun _ => 1) (by simp) true
  simp at e

/-- The commutation is forced by the base, and the coroot lies in the Cartan subalgebra. -/
theorem IsRootBase.lie_eq_zero_and_mem {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [Fintype ι] [DecidableEq ι] {H : LieSubalgebra K L}
    {α : ι → Module.Dual K H} (hα : H.IsRootBase α) {e f : ι → L}
    (he : ∀ i (x : H), ⁅(x : L), e i⁆ = α i x • e i)
    (hf : ∀ i (x : H), ⁅(x : L), f i⁆ = -(α i x • f i)) :
    (∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) ∧ ∀ i, ⁅e i, f i⁆ ∈ H := by
  refine ⟨fun i j hij => by_contra fun h0 => hα.not_isRootOf_sub H hij ⟨?_, _, LieSubmodule.mem_top _,
    h0, fun x => ?_⟩, fun i => hα.mem_of_forall_lie_mem H fun y hy => ?_⟩
  · exact sub_ne_zero.2 fun h => hij (hα.injective H h)
  · rw [leibniz_lie, he, hf, smul_lie, lie_neg, lie_smul, LinearMap.sub_apply, sub_smul]
    abel
  · rw [← lie_skew, leibniz_lie, he i ⟨y, hy⟩, hf i ⟨y, hy⟩, smul_lie, lie_neg, lie_smul,
      add_neg_cancel, neg_zero]
    exact H.zero_mem

/-- The matrices `a • 1 + b • J` in the Lie algebra of all `2 × 2` rational matrices, where
`J = !![0, -1; 1, 0]` is the rotation through a right angle: a copy of the field `ℚ(i)`. -/
def rotTwo : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {x | x 0 0 = x 1 1 ∧ x 0 1 = -x 1 0}
  add_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]; ring⟩
  zero_mem' := ⟨rfl, by simp⟩
  smul_mem' := by
    rintro c x ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩
  lie_mem' := by
    rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    constructor <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4] <;> ring

/-- Over the rationals the rotations and scalars are a Cartan subalgebra of `gl₂` without roots:
the empty family is a base, and yet there are no Chevalley generators, as `gl₂` is not generated
by that subalgebra. -/
theorem not_isChevalleyGenerators_rotTwo :
    rotTwo.IsRootBase (fun i : Empty => i.elim) ∧
      ¬ rotTwo.IsChevalleyGenerators (fun i : Empty => i.elim)
        (fun i => (i.elim : Matrix (Fin 2) (Fin 2) ℚ)) fun i => i.elim := by
  refine ⟨⟨isCartanSubalgebra_of_rot fun _ => Iff.rfl, fun i => i.elim,
    linearIndependent_empty_type, fun β hβ =>
      absurd hβ (not_isRootOf_of_rot (fun _ => Iff.rfl) ⊤ β)⟩, fun h => ?_⟩
  have hle : lieSpan ℚ (Matrix (Fin 2) (Fin 2) ℚ) ((rotTwo : Set _) ∪
      Set.range (fun i : Empty => (i.elim : Matrix (Fin 2) (Fin 2) ℚ)) ∪
        Set.range fun i : Empty => i.elim) ≤ rotTwo := by
    rw [lieSpan_le, Set.range_eq_empty, Set.union_empty, Set.union_empty]
  have h1 : unitGl2 0 0 ∈ rotTwo := hle (h.2.2.2 ▸ trivial)
  simpa [unitGl2] using h1.1

/-- Adding a multiple of `E₀₁ ⊗ E₁₀` keeps the tensor `½ t₀` plus a sum in `𝔫₊ ⊗ 𝔫₋`, and fails
only because `r + r₂₁` is no longer the Casimir tensor. -/
theorem not_isStandardRMatrix_add_root :
    ¬ diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2)
      (rMatrixGl2 + unitGl2 0 1 ⊗ₜ unitGl2 1 0) := fun h => by
  have e := congrArg (coordGl2 0 1 1 0) h.1
  rw [casimirTensor_traceFormGl2] at e
  simp [coordGl2, rMatrixGl2, unitGl2] at e

/-- For every form, a standard r-matrix of `gl₂` stops being one when a tensor of `𝔫₊ ⊗ 𝔫₋`
is added. -/
theorem not_isStandardRMatrix_add_of_isStandardRMatrix
    {κ : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)}
    {r : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ}
    (h : diagTwo.IsStandardRMatrix κ (fun _ : Unit => alphaTwo) r) :
    ¬ diagTwo.IsStandardRMatrix κ (fun _ : Unit => alphaTwo)
      (r + unitGl2 0 1 ⊗ₜ unitGl2 1 0) := fun h' => by
  have e := congrArg (coordGl2 0 1 1 0) (h'.1.trans h.1.symm)
  simp [coordGl2, unitGl2] at e

/-- For every form, the positive root vector of `gl₂` stands in the first factor: the tensor
`E₁₀ ⊗ E₀₁` does not occur in a standard r-matrix. -/
theorem coord_eq_zero_of_isStandardRMatrix
    {κ : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)}
    {r : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ}
    (h : diagTwo.IsStandardRMatrix κ (fun _ : Unit => alphaTwo) r) : coordGl2 1 0 0 1 r = 0 := by
  obtain ⟨z, hz⟩ := h.2
  have hpos : ∀ x ∈ diagTwo.positiveRootSpan (fun _ : Unit => alphaTwo),
      (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := fun x hx =>
    (apply_eq_zero_of_mem_positiveRootSpan 1 (Or.inl rfl) (x := x) (by
      simp only [one_smul]; exact hx)).2.2.1 rfl
  have hl : coordGl2 1 0 0 1 (TensorProduct.map
      (diagTwo.positiveRootSpan (fun _ : Unit => alphaTwo)).subtype
      (diagTwo.positiveRootSpan (-fun _ : Unit => alphaTwo)).subtype z) = 0 := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [coordGl2, hpos x.1 x.2]
    | add x y hx hy => simp [hx, hy]
  have hT : ∀ t : diagTwo ⊗[ℚ] diagTwo, coordGl2 1 0 0 1 (TensorProduct.map
      (diagTwo.incl : diagTwo →ₗ[ℚ] _) (diagTwo.incl : diagTwo →ₗ[ℚ] _) t) = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [coordGl2, x.2.2]
    | add x y hx hy => simp [hx, hy]
  rwa [hz, map_sub, map_smul, hT, smul_zero, sub_zero] at hl

/-- The standard r-matrix of `gl₂` is the only one. -/
theorem eq_rMatrixGl2_of_isStandardRMatrix
    {r : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] Matrix (Fin 2) (Fin 2) ℚ}
    (h : diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2) r) :
    r = rMatrixGl2 := by
  obtain ⟨z, hz⟩ := h.2
  have hspan : ∀ w, ∃ c : ℚ, TensorProduct.map
      (diagGl2.positiveRootSpan fun _ : Unit => alphaGl2).subtype
      (diagGl2.positiveRootSpan (-fun _ : Unit => alphaGl2)).subtype w =
        c • (unitGl2 0 1 ⊗ₜ unitGl2 1 0) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      have hx := apply_eq_zero_of_mem_positiveRootSpan 1 (Or.inl rfl) (x := x.1) (by simp)
      have hy := apply_eq_zero_of_mem_positiveRootSpan (-1) (Or.inr rfl) (x := y.1) <| by
        rw [show (fun _ : Unit => (-1 : ℚ) • alphaGl2) = -fun _ : Unit => alphaGl2 from
          funext fun _ => neg_one_smul ℚ _]
        exact y.2
      have ex : x.1 = x.1 0 1 • unitGl2 0 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [unitGl2, hx.1, hx.2.1, hx.2.2.1 rfl]
      have ey : y.1 = y.1 1 0 • unitGl2 1 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [unitGl2, hy.1, hy.2.1, hy.2.2.2 rfl]
      refine ⟨x.1 0 1 * y.1 1 0, ?_⟩
      rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply, ex, ey,
        TensorProduct.smul_tmul_smul]
      simp [unitGl2]
    | add a b ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
  obtain ⟨c, hc⟩ := hspan z
  rw [hc, map_casimirTensor_diagGl2, eq_sub_iff_add_eq] at hz
  have e := congrArg (coordGl2 0 1 1 0) h.1
  rw [casimirTensor_traceFormGl2, ← hz] at e
  simp [coordGl2, unitGl2] at e
  rw [← hz, rMatrixGl2, e, one_smul]
  abel

/-! ### The standard r-matrix of a reductive Lie algebra -/

section Reductive

open LieModule

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [Fintype ι] {H : LieSubalgebra K L} [IsTriangularizable K H L]
  {α : ι → Module.Dual K H} {κ : LinearMap.BilinForm K L}

/-- **The formula of the standard r-matrix.** Let `L` be reductive, `H` a split Cartan subalgebra,
`α` a base of the roots and `κ` a nondegenerate symmetric invariant form. For root vectors `e_β` of
the positive roots `β` and `f_β` of `-β` with `κ (e_β, f_β) = 1`, the tensor `½ t₀ + ∑ e_β ⊗ f_β` is
a standard r-matrix, and no other tensor is. -/
theorem isStandardRMatrix_iff_eq_sum (hL : LieAlgebra.IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L)
    {Φ : Finset (Module.Dual K H)}
    (hΦ : ∀ β, β ∈ Φ ↔ H.IsRootOf ⊤ β ∧ ∃ c : ι → ℕ, β = ∑ i, c i • α i)
    {e f : Module.Dual K H → L} (he : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), e β⁆ = β h • e β)
    (hf : ∀ β ∈ Φ, ∀ h : H, ⁅(h : L), f β⁆ = -(β h • f β)) (hef : ∀ β ∈ Φ, κ (e β) (f β) = 1)
    (r : L ⊗[K] L) :
    H.IsStandardRMatrix κ α r ↔ r = (2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L)
      (H.incl : H →ₗ[K] L) (LieAlgebra.casimirTensor
        (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) + ∑ β ∈ Φ, e β ⊗ₜ[K] f β :=
  have := hα.1
  LieAlgebra.ReductiveCartan.isStandardRMatrix_iff_eq_sum hL hα hκ hs hinv hΦ he hf hef r

/-- Root vectors as in the formula exist, for the finitely many positive roots. -/
theorem exists_isStandardRMatrix_eq_sum (hL : LieAlgebra.IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L) :
    ∃ (Φ : Finset (Module.Dual K H)) (e f : Module.Dual K H → L),
      (∀ β, β ∈ Φ ↔ H.IsRootOf ⊤ β ∧ ∃ c : ι → ℕ, β = ∑ i, c i • α i) ∧
      (∀ β ∈ Φ, (∀ h : H, ⁅(h : L), e β⁆ = β h • e β) ∧ (∀ h : H, ⁅(h : L), f β⁆ = -(β h • f β)) ∧
        κ (e β) (f β) = 1) ∧
      H.IsStandardRMatrix κ α ((2 : K)⁻¹ • TensorProduct.map (H.incl : H →ₗ[K] L)
        (H.incl : H →ₗ[K] L) (LieAlgebra.casimirTensor
          (κ.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) + ∑ β ∈ Φ, e β ⊗ₜ[K] f β) := by
  have := hα.1
  obtain ⟨Φ, e, f, hΦ, he, hf, hef⟩ :=
    LieAlgebra.ReductiveCartan.exists_rootVectors hL hκ hinv α
  exact ⟨Φ, e, f, hΦ, fun β hβ => ⟨he β hβ, hf β hβ, hef β hβ⟩,
    (isStandardRMatrix_iff_eq_sum hL hα hκ hs hinv hΦ he hf hef _).2 rfl⟩

/-- A reductive Lie algebra with a split Cartan subalgebra has exactly one standard r-matrix, for
every nondegenerate symmetric invariant form and every base of the roots. -/
theorem existsUnique_isStandardRMatrix (hL : LieAlgebra.IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L) :
    ∃! r : L ⊗[K] L, H.IsStandardRMatrix κ α r :=
  have := hα.1
  LieAlgebra.ReductiveCartan.existsUnique_isStandardRMatrix hL hα hκ hs hinv

/-- **The classical Yang-Baxter equation** holds for the standard r-matrix of every reductive Lie
algebra. -/
theorem IsStandardRMatrix.isClassicalYangBaxter_of_isReductive {r : L ⊗[K] L}
    (hr : H.IsStandardRMatrix κ α r) (hL : LieAlgebra.IsReductive K L) (hα : H.IsRootBase α)
    (hκ : κ.Nondegenerate) (hs : κ.IsSymm) (hinv : κ.lieInvariant L) :
    LieAlgebra.IsClassicalYangBaxter K r :=
  have := hα.1
  LieAlgebra.ReductiveCartan.isClassicalYangBaxter hL hα hκ hs hinv hr

/-- The symmetric part of the standard r-matrix is invariant under the whole Lie algebra, the
r-matrix itself under the Cartan subalgebra. -/
theorem IsStandardRMatrix.lie_eq_zero {r : L ⊗[K] L} (hr : H.IsStandardRMatrix κ α r)
    (hL : LieAlgebra.IsReductive K L) (hα : H.IsRootBase α) (hκ : κ.Nondegenerate)
    (hs : κ.IsSymm) (hinv : κ.lieInvariant L) :
    (∀ x : L, ⁅x, r + TensorProduct.comm K L L r⁆ = 0) ∧ ∀ h : H, ⁅(h : L), r⁆ = 0 :=
  have := hα.1
  ⟨hr.lie_add_comm hκ hinv,
    LieAlgebra.ReductiveCartan.lie_standardRMatrix_eq_zero hL hα hκ hs hinv hr⟩

end Reductive

/-- The standard r-matrix of `gl₂` solves the classical Yang-Baxter equation. -/
theorem isClassicalYangBaxter_rMatrixGl2 :
    diagGl2.IsStandardRMatrix traceFormGl2 (fun _ : Unit => alphaGl2) rMatrixGl2 ∧
      LieAlgebra.IsClassicalYangBaxter ℚ rMatrixGl2 := by
  have := isTriangularizable_diagGl2
  have hb : Function.Bijective traceFormGl2 := LieAlgebra.matrixTraceForm_bijective (Fin 2) ℚ
  have hs : traceFormGl2.IsSymm := isSymm_traceFormGl2
  have hB : traceFormGl2.Nondegenerate := ⟨fun x hx => hb.injective (by ext y; simp [hx y]),
    fun y hy => hb.injective (LinearMap.ext fun x => by
      rw [map_zero, LinearMap.zero_apply]
      exact (hs.eq y x).trans (hy x))⟩
  exact ⟨isStandardRMatrix_rMatrixGl2,
    isStandardRMatrix_rMatrixGl2.isClassicalYangBaxter_of_isReductive
      (LieAlgebra.isReductive_matrix_two ℚ) isRootBase_diagGl2 hB hs
      (LieAlgebra.matrixTraceForm_lieInvariant (Fin 2) ℚ)⟩

section Normalisation

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [Fintype ι]
  {H : LieSubalgebra K L}

/-- The bracket of a pair of Chevalley generators is the coroot: the simple root takes the value
`2` on it, the brackets of two pairs commute, and they act on all generators through the values
of the roots, as in the relations of Serre. -/
theorem IsChevalleyGenerators.serre_relations [DecidableEq ι] {α : ι → Module.Dual K H}
    {e f : ι → L} (hc : H.IsChevalleyGenerators α e f) (i j : ι) :
    α i ⟨⁅e i, f i⁆, (hc.2.1 i).1⟩ = 2 ∧
      ⁅⁅e i, f i⁆, e j⁆ = α j ⟨⁅e i, f i⁆, (hc.2.1 i).1⟩ • e j ∧
      ⁅⁅e i, f i⁆, f j⁆ = -(α j ⟨⁅e i, f i⁆, (hc.2.1 i).1⟩ • f j) ∧
      ⁅e i, f j⁆ = (if i = j then ⁅e i, f i⁆ else 0) ∧
      ⁅⁅e i, f i⁆, ⁅e j, f j⁆⁆ = 0 := by
  obtain ⟨hmem, htr, hw⟩ := hc.2.1 i
  have he := ((hc.2.1 j).2.2 ⟨⁅e i, f i⁆, hmem⟩).1
  have hf := ((hc.2.1 j).2.2 ⟨⁅e i, f i⁆, hmem⟩).2
  refine ⟨smul_left_injective K htr.e_ne_zero ?_, he, hf, ?_, ?_⟩
  · exact ((hw ⟨⁅e i, f i⁆, hmem⟩).1).symm.trans (htr.lie_h_e_smul (R := K))
  · split
    · subst j; rfl
    · exact hc.2.2.1 i j (by assumption)
  · rw [leibniz_lie, he, hf, smul_lie, lie_neg, lie_smul, add_neg_cancel]

/-- For an invariant symmetric form and the vector `t` of `H` dual to a simple root, the
generators satisfy `κ (e i, f i) * α i t = 2`. -/
theorem IsChevalleyGenerators.form_mul_eq_two [DecidableEq ι] {α : ι → Module.Dual K H}
    {e f : ι → L} (hc : H.IsChevalleyGenerators α e f) {κ : LinearMap.BilinForm K L}
    (hs : κ.IsSymm) (hinv : κ.lieInvariant L) (i : ι) {t : H}
    (ht : ∀ x : H, κ (t : L) (x : L) = α i x) :
    κ (e i) (f i) * α i t = 2 := by
  have h1 := hinv (e i) (f i) (t : L)
  have h2 : κ (t : L) ⁅e i, f i⁆ = 2 :=
    (ht ⟨_, (hc.2.1 i).1⟩).trans (hc.serre_relations i i).1
  rw [← lie_skew (e i) (t : L), ((hc.2.1 i).2.2 t).1, map_neg, map_smul, smul_eq_mul,
    neg_neg, hs.eq (f i) (e i)] at h1
  rw [hs.eq (t : L) ⁅e i, f i⁆, h1] at h2
  rw [mul_comm, h2]

/-- Conversely, for a form whose restriction to `H` separates points, root vectors of `α` and
`-α` with `κ (e, f) * α t = 2` and bracket in `H` form with it an `sl₂`-triple: this normalisation
is the whole of what the triple asks. -/
theorem isSl2Triple_of_form_mul_eq_two {α : Module.Dual K H} {e f : L}
    (hw : ∀ x : H, ⁅(x : L), e⁆ = α x • e ∧ ⁅(x : L), f⁆ = -(α x • f)) (hmem : ⁅e, f⁆ ∈ H)
    {κ : LinearMap.BilinForm K L} (hs : κ.IsSymm) (hinv : κ.lieInvariant L) {t : H}
    (ht : ∀ x : H, κ (t : L) (x : L) = α x)
    (hnd : ∀ x : H, (∀ y : H, κ (x : L) (y : L) = 0) → x = 0) (h2 : κ e f * α t = 2) :
    IsSl2Triple ⁅e, f⁆ e f ∧ ⁅e, f⁆ = κ e f • (t : L) := by
  have key : (⟨⁅e, f⁆, hmem⟩ : H) - κ e f • t = 0 := hnd _ fun y => by
    have h1 := hinv e f (y : L)
    rw [← lie_skew e (y : L), (hw y).1, map_neg, map_smul, smul_eq_mul, neg_neg,
      hs.eq f e] at h1
    simp [h1, ht y, mul_comm]
  have heq : ⁅e, f⁆ = κ e f • (t : L) := congrArg Subtype.val (sub_eq_zero.1 key)
  have hval : α ⟨⁅e, f⁆, hmem⟩ = 2 := by
    rw [sub_eq_zero.1 key, map_smul, smul_eq_mul, h2]
  refine ⟨⟨fun h0 => ?_, rfl, ?_, ?_⟩, heq⟩
  · rw [show (⟨⁅e, f⁆, hmem⟩ : H) = 0 from Subtype.ext h0, map_zero] at hval
    norm_num at hval
  · rw [(hw ⟨_, hmem⟩).1, hval]
    module
  · rw [(hw ⟨_, hmem⟩).2, hval]
    module

/-- Root vectors are normalised in exactly one way: of the multiples of `e`, exactly one forms a
triple with `f`, if the root does not vanish on their bracket. -/
theorem existsUnique_smul_isSl2Triple {α : Module.Dual K H} {e f : L}
    (hw : ∀ x : H, ⁅(x : L), e⁆ = α x • e ∧ ⁅(x : L), f⁆ = -(α x • f)) (hmem : ⁅e, f⁆ ∈ H)
    (hne : α ⟨⁅e, f⁆, hmem⟩ ≠ 0) :
    ∃! c : K, IsSl2Triple ⁅c • e, f⁆ (c • e) f := by
  set a := α ⟨⁅e, f⁆, hmem⟩ with ha
  have he : ⁅⁅e, f⁆, e⁆ = a • e := (hw ⟨_, hmem⟩).1
  have hf : ⁅⁅e, f⁆, f⁆ = -(a • f) := (hw ⟨_, hmem⟩).2
  have hz : (⁅e, f⁆ : L) ≠ 0 := fun h => hne (by
    rw [ha, show (⟨⁅e, f⁆, hmem⟩ : H) = 0 from Subtype.ext h, map_zero])
  have h0 : e ≠ 0 := fun h => hz (by rw [h, zero_lie])
  refine ⟨2 / a, ⟨?_, rfl, ?_, ?_⟩, fun c hc => ?_⟩
  · rw [smul_lie]
    exact smul_ne_zero (div_ne_zero two_ne_zero hne) hz
  · rw [smul_lie, smul_lie, lie_smul, he, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ hne]
    module
  · rw [smul_lie, smul_lie, hf, smul_neg, smul_smul, div_mul_cancel₀ _ hne]
    module
  · have h1 := hc.lie_h_e_smul (R := K)
    rw [smul_lie, smul_lie, lie_smul, he, smul_smul, smul_smul, smul_smul] at h1
    have h2 := smul_left_injective K h0 h1
    have hc0 : c ≠ 0 := fun h => hc.e_ne_zero (by simp [h])
    rw [eq_div_iff hne]
    exact mul_right_cancel₀ hc0 (by linear_combination h2)

end Normalisation

section GlThree

/-- The matrix units of `gl₃` over the rationals. -/
abbrev unitGl3 (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.single i j 1

/-- The simple roots of `gl₃`. -/
def simpleGl3 (i : Fin 2) : Module.Dual ℚ (matDiag 3) :=
  matEps 3 i.castSucc i.succ

theorem lie_matDiag_unitGl3 (h : matDiag 3) (i j : Fin 3) :
    ⁅(h : Matrix (Fin 3) (Fin 3) ℚ), unitGl3 i j⁆ = matEps 3 i j h • unitGl3 i j := by
  ext a b
  rw [lie_matDiag_apply, Matrix.smul_apply, smul_eq_mul, matEps_apply]
  simp only [unitGl3, Matrix.single_apply]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := hab
    simp
  · rw [if_neg hab, mul_zero, mul_zero]

theorem unitGl3_mem_positiveRootSpan {i j : Fin 3} (hij : i < j) :
    unitGl3 i j ∈ (matDiag 3).positiveRootSpan simpleGl3 ∧
      unitGl3 j i ∈ (matDiag 3).positiveRootSpan (-simpleGl3) := by
  have hc : ∃ c : Fin 2 → ℕ, c ≠ 0 ∧ ∀ h, matEps 3 i j h = ∑ l, c l • simpleGl3 l h := by
    refine ⟨fun l => if i ≤ l.castSucc ∧ l.castSucc < j then 1 else 0, ?_, fun h => ?_⟩
    · revert hij
      revert i j
      decide
    · fin_cases i <;> fin_cases j <;> simp at hij <;>
        simp [simpleGl3, matEps_apply, Fin.sum_univ_two]
  obtain ⟨c, hc0, hc⟩ := hc
  refine ⟨Submodule.subset_span ⟨c, hc0, fun h => ?_⟩, Submodule.subset_span ⟨c, hc0, fun h => ?_⟩⟩
  · rw [lie_matDiag_unitGl3, hc]
  · rw [lie_matDiag_unitGl3, show matEps 3 j i h = -matEps 3 i j h by simp [matEps_apply], hc]
    simp [Finset.sum_neg_distrib]

theorem apply_eq_zero_of_mem_positiveRootSpan_gl3 (s : ℚ) (hs : s = 1 ∨ s = -1)
    {x : Matrix (Fin 3) (Fin 3) ℚ} (hx : x ∈ (matDiag 3).positiveRootSpan (s • simpleGl3)) :
    ∀ i j : Fin 3, (if s = 1 then j ≤ i else i ≤ j) → x i j = 0 := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => exact fun i j h => by simp [ha i j h, hb i j h]
  | smul t a _ ha => exact fun i j h => by simp [ha i j h]
  | mem x hx =>
    obtain ⟨c, hc, hx⟩ := hx
    intro i j hij
    by_contra hne
    have key : ∀ l, matEps 3 i j (matDiagUnit 3 l) =
        ∑ m, c m • (s • simpleGl3 m) (matDiagUnit 3 l) := fun l => by
      have e := congrFun (congrFun (hx (matDiagUnit 3 l)) i) j
      rw [lie_matDiag_apply, Matrix.smul_apply, smul_eq_mul] at e
      simpa [matEps_apply] using mul_right_cancel₀ hne e
    have k0 := key 0
    have k1 := key 1
    simp only [Fin.sum_univ_two, simpleGl3, LinearMap.smul_apply, matEps_matDiagUnit,
      nsmul_eq_mul, smul_eq_mul] at k0 k1
    have c0 : (0 : ℚ) ≤ c 0 := Nat.cast_nonneg _
    have c1 : (0 : ℚ) ≤ c 1 := Nat.cast_nonneg _
    have hsum : (0 : ℚ) < c 0 + c 1 := by
      rcases Nat.eq_zero_or_pos (c 0) with h0 | h0
      · rcases Nat.eq_zero_or_pos (c 1) with h1 | h1
        · exact absurd (funext fun m => by fin_cases m <;> simp [h0, h1]) hc
        · exact_mod_cast Nat.add_pos_right _ h1
      · exact_mod_cast Nat.add_pos_left h0 _
    rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;> norm_num [Fin.le_def] at hij <;> norm_num [Fin.ext_iff] at k0 <;>
      norm_num [Fin.ext_iff] at k1 <;>
      first
      | linarith
      | (simp only [k0, Nat.cast_zero] at hsum k1; linarith)

/-- The standard r-matrix of `gl₃`, with the three positive roots. -/
def rMatrixGl3 : Matrix (Fin 3) (Fin 3) ℚ ⊗[ℚ] Matrix (Fin 3) (Fin 3) ℚ :=
  (2 : ℚ)⁻¹ • (∑ i, unitGl3 i i ⊗ₜ unitGl3 i i) + (unitGl3 0 1 ⊗ₜ unitGl3 1 0 +
    unitGl3 0 2 ⊗ₜ unitGl3 2 0 + unitGl3 1 2 ⊗ₜ unitGl3 2 1)

theorem map_casimirTensor_matDiag :
    TensorProduct.map ((matDiag 3).incl : matDiag 3 →ₗ[ℚ] _)
        ((matDiag 3).incl : matDiag 3 →ₗ[ℚ] _)
        (LieAlgebra.casimirTensor ((LieAlgebra.matrixTraceForm (Fin 3) ℚ).compl₁₂
          ((matDiag 3).incl : matDiag 3 →ₗ[ℚ] _) ((matDiag 3).incl : matDiag 3 →ₗ[ℚ] _))) =
      ∑ i, unitGl3 i i ⊗ₜ unitGl3 i i := by
  let e : matDiag 3 ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    { toFun := fun h i => h.1 i i
      invFun := fun v => ⟨Matrix.diagonal v, fun i j h => Matrix.diagonal_apply_ne _ h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun h => Subtype.ext (Matrix.ext fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · simp [hij, h.2 i j hij])
      right_inv := fun v => funext fun i => by simp }
  have hb : ∀ i, Module.Basis.ofEquivFun e i = matDiagUnit 3 i := fun i => e.injective (by
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    funext j
    rw [Pi.single_apply]
    change _ = Matrix.single i i (1 : ℚ) j j
    simp [Matrix.single_apply, eq_comm])
  rw [LieAlgebra.casimirTensor_eq_sum _ (Module.Basis.ofEquivFun e)
    (fun i => Module.Basis.ofEquivFun e i) fun i j => by
      simp [hb, matDiagUnit, LieAlgebra.matrixTraceForm_single_right, Matrix.single_apply]]
  simp [map_sum, hb, matDiagUnit]

/-- The tensor over all three positive roots, the one that is not simple included, is standard. -/
theorem isStandardRMatrix_rMatrixGl3 :
    (matDiag 3).IsStandardRMatrix (LieAlgebra.matrixTraceForm (Fin 3) ℚ) simpleGl3
      rMatrixGl3 := by
  refine ⟨?_, ?_⟩
  · rw [LieAlgebra.casimirTensor_matrixTraceForm, rMatrixGl3]
    simp only [map_add, map_smul, TensorProduct.comm_tmul, Fin.sum_univ_three]
    module
  · rw [map_casimirTensor_matDiag, rMatrixGl3, add_sub_cancel_left]
    have m : ∀ i j : Fin 3, i < j → unitGl3 i j ⊗ₜ unitGl3 j i ∈ LinearMap.range
        (TensorProduct.map ((matDiag 3).positiveRootSpan simpleGl3).subtype
          ((matDiag 3).positiveRootSpan (-simpleGl3)).subtype) := fun i j h =>
      ⟨⟨_, (unitGl3_mem_positiveRootSpan h).1⟩ ⊗ₜ ⟨_, (unitGl3_mem_positiveRootSpan h).2⟩, rfl⟩
    exact add_mem (add_mem (m 0 1 (by decide)) (m 0 2 (by decide))) (m 1 2 (by decide))

/-- The standard r-matrix of `gl₃` solves the classical Yang-Baxter equation and its symmetric
part is invariant. -/
theorem isClassicalYangBaxter_rMatrixGl3 :
    (matDiag 3).IsStandardRMatrix (LieAlgebra.matrixTraceForm (Fin 3) ℚ) simpleGl3 rMatrixGl3 ∧
      LieAlgebra.IsClassicalYangBaxter ℚ rMatrixGl3 ∧
      ∀ x : Matrix (Fin 3) (Fin 3) ℚ,
        ⁅x, rMatrixGl3 + TensorProduct.comm ℚ _ _ rMatrixGl3⁆ = 0 := by
  set κ := LieAlgebra.matrixTraceForm (Fin 3) ℚ with hκ
  have hb : Function.Bijective κ := LieAlgebra.matrixTraceForm_bijective (Fin 3) ℚ
  have hB : κ.Nondegenerate := ⟨fun x hx => hb.injective (by ext y; simp [hx y]),
    fun y hy => hb.injective (LinearMap.ext fun x => by
      rw [map_zero, LinearMap.zero_apply]
      exact ((LieAlgebra.matrixTraceForm_isSymm (Fin 3) ℚ).eq y x).trans (hy x))⟩
  have hs : κ.IsSymm := LieAlgebra.matrixTraceForm_isSymm (Fin 3) ℚ
  have hinv := LieAlgebra.matrixTraceForm_lieInvariant (Fin 3) ℚ
  have up : ∀ x ∈ (matDiag 3).positiveRootSpan simpleGl3, ∀ i j : Fin 3, j ≤ i → x i j = 0 :=
    fun x hx i j h => apply_eq_zero_of_mem_positiveRootSpan_gl3 1 (Or.inl rfl)
      (by rwa [one_smul]) i j (by simpa using h)
  have down : ∀ x ∈ (matDiag 3).positiveRootSpan (-simpleGl3), ∀ i j : Fin 3, i ≤ j →
      x i j = 0 := fun x hx i j h => apply_eq_zero_of_mem_positiveRootSpan_gl3 (-1) (Or.inr rfl)
      (by rwa [neg_one_smul]) i j (by norm_num; exact h)
  refine ⟨isStandardRMatrix_rMatrixGl3,
    isStandardRMatrix_rMatrixGl3.isClassicalYangBaxter hB hs hinv
    (fun h k => congrArg Subtype.val (lie_matDiag_eq_zero 3 h k)) (fun x => ?_) ?_ ?_ ?_ ?_,
    isStandardRMatrix_rMatrixGl3.lie_add_comm hB hinv⟩
  · have mp : ∀ i j : Fin 3, i < j → x i j • unitGl3 i j ∈ (matDiag 3).positiveRootSpan simpleGl3 :=
      fun i j h => Submodule.smul_mem _ _ (unitGl3_mem_positiveRootSpan h).1
    have mn : ∀ i j : Fin 3, j < i →
        x i j • unitGl3 i j ∈ (matDiag 3).positiveRootSpan (-simpleGl3) :=
      fun i j h => Submodule.smul_mem _ _ (unitGl3_mem_positiveRootSpan h).2
    refine ⟨_, add_mem (add_mem (mp 0 1 (by decide)) (mp 0 2 (by decide))) (mp 1 2 (by decide)),
      _, add_mem (add_mem (mn 1 0 (by decide)) (mn 2 0 (by decide))) (mn 2 1 (by decide)),
      ⟨Matrix.diagonal fun i => x i i, fun i j h => Matrix.diagonal_apply_ne _ h⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx y hy
    simp [LieAlgebra.matrixTraceForm_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      up x hx 0 0, up x hx 1 1, up x hx 2 2, up x hx 1 0, up x hx 2 0, up x hx 2 1,
      up y hy 1 0, up y hy 2 0, up y hy 2 1]
  · intro x hx y hy
    simp [LieAlgebra.matrixTraceForm_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      down x hx 0 0, down x hx 1 1, down x hx 2 2, down x hx 0 1, down x hx 0 2, down x hx 1 2,
      down y hy 0 1, down y hy 0 2, down y hy 1 2]
  · intro x hx h
    simp [LieAlgebra.matrixTraceForm_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      up x hx 0 0, up x hx 1 1, up x hx 2 2, h.2 0 1, h.2 0 2, h.2 1 0, h.2 1 2, h.2 2 0, h.2 2 1]
  · intro x hx h
    simp [LieAlgebra.matrixTraceForm_apply, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three,
      down x hx 0 0, down x hx 1 1, down x hx 2 2, h.2 0 1, h.2 0 2, h.2 1 0, h.2 1 2, h.2 2 0,
      h.2 2 1]

/-- The positive root vectors include those of the root that is not simple. -/
theorem unitGl3_zero_two_mem :
    unitGl3 0 2 ∈ (matDiag 3).positiveRootSpan simpleGl3 :=
  (unitGl3_mem_positiveRootSpan (by decide)).1

/-- The matrix units next to the diagonal are Chevalley generators of `gl₃`. -/
theorem isChevalleyGenerators_unitGl3 :
    (matDiag 3).IsChevalleyGenerators simpleGl3 (fun i => unitGl3 i.castSucc i.succ)
      fun i => unitGl3 i.succ i.castSucc := by
  have hα : (matDiag 3).IsRootBase simpleGl3 := by
    convert isRootBase_diag_three using 1
    funext i
    fin_cases i <;> rfl
  have he : ∀ (i : Fin 2) (x : matDiag 3), ⁅(x : Matrix (Fin 3) (Fin 3) ℚ),
      unitGl3 i.castSucc i.succ⁆ = simpleGl3 i x • unitGl3 i.castSucc i.succ := fun i x =>
    lie_matDiag_unitGl3 x _ _
  have hf : ∀ (i : Fin 2) (x : matDiag 3), ⁅(x : Matrix (Fin 3) (Fin 3) ℚ),
      unitGl3 i.succ i.castSucc⁆ = -(simpleGl3 i x • unitGl3 i.succ i.castSucc) := fun i x => by
    rw [lie_matDiag_unitGl3, matEps_swap, LinearMap.neg_apply, neg_smul]
    rfl
  refine ⟨hα, fun i => ⟨(hα.lie_eq_zero_and_mem he hf).2 i, ⟨fun h => ?_, rfl, ?_, ?_⟩,
    fun x => ⟨he i x, hf i x⟩⟩, (hα.lie_eq_zero_and_mem he hf).1, ?_⟩
  · have := congrFun (congrFun h i.castSucc) i.castSucc
    fin_cases i <;> simp [Ring.lie_def, unitGl3] at this
  iterate 2
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [Ring.lie_def, unitGl3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  set G := lieSpan ℚ (Matrix (Fin 3) (Fin 3) ℚ) ((matDiag 3 : Set _) ∪
    Set.range (fun i : Fin 2 => unitGl3 i.castSucc i.succ) ∪
      Set.range fun i : Fin 2 => unitGl3 i.succ i.castSucc)
  have h01 : unitGl3 0 1 ∈ G := subset_lieSpan (Or.inl (Or.inr ⟨0, rfl⟩))
  have h12 : unitGl3 1 2 ∈ G := subset_lieSpan (Or.inl (Or.inr ⟨1, rfl⟩))
  have h10 : unitGl3 1 0 ∈ G := subset_lieSpan (Or.inr ⟨0, rfl⟩)
  have h21 : unitGl3 2 1 ∈ G := subset_lieSpan (Or.inr ⟨1, rfl⟩)
  have h02 : unitGl3 0 2 ∈ G := by
    have e : ⁅unitGl3 0 1, unitGl3 1 2⁆ = unitGl3 0 2 := by simp [Ring.lie_def, unitGl3]
    exact e ▸ G.lie_mem h01 h12
  have h20 : unitGl3 2 0 ∈ G := by
    have e : ⁅unitGl3 2 1, unitGl3 1 0⁆ = unitGl3 2 0 := by simp [Ring.lie_def, unitGl3]
    exact e ▸ G.lie_mem h21 h10
  have hd : ∀ i : Fin 3, unitGl3 i i ∈ G := fun i =>
    subset_lieSpan (Or.inl (Or.inl (matDiagUnit 3 i).2))
  refine eq_top_iff.2 fun x _ => ?_
  rw [Matrix.matrix_eq_sum_single x]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  rw [show Matrix.single i j (x i j) = x i j • unitGl3 i j by simp [unitGl3]]
  refine G.smul_mem _ ?_
  fin_cases i <;> fin_cases j
  exacts [hd 0, h01, h02, h10, hd 1, h12, h20, h21, hd 2]

/-- The coroot of the first simple root of `gl₃` takes the value `-1` on the second: an
off-diagonal entry of the Cartan matrix. -/
theorem simpleGl3_coroot :
    simpleGl3 1 ⟨⁅unitGl3 0 1, unitGl3 1 0⁆, (isChevalleyGenerators_unitGl3.2.1 0).1⟩ = -1 := by
  simp [simpleGl3, matEps_apply, Ring.lie_def, unitGl3]

end GlThree

section Semisimple

open LieAlgebra LieModule

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [Fintype ι] {H : LieSubalgebra K L} {α : ι → Module.Dual K H}
  {e f : ι → L}

/-- The relations of Serre between the `e i` alone and between the `f i` alone. For `i ≠ j` the
value `a = α j (h i)` is an integer that is not positive, and `1 - a` brackets with `e i` kill
`e j`, as `1 - a` brackets with `f i` kill `f j`. -/
theorem IsChevalleyGenerators.ad_pow_eq_zero (hc : H.IsChevalleyGenerators α e f) {i j : ι}
    (hij : i ≠ j) :
    ∃ n : ℕ, α j ⟨⁅e i, f i⁆, (hc.2.1 i).1⟩ = -(n : K) ∧
      (ad K L (e i) ^ (1 + n)) (e j) = 0 ∧ (ad K L (f i) ^ (1 + n)) (f j) = 0 := by
  obtain ⟨hmem, t, -⟩ := hc.2.1 i
  have P : t.HasPrimitiveVectorWith (f j) (-α j ⟨⁅e i, f i⁆, hmem⟩) :=
    ⟨(hc.2.1 j).2.1.f_ne_zero, by rw [neg_smul]; exact ((hc.2.1 j).2.2 ⟨_, hmem⟩).2,
      hc.2.2.1 i j hij⟩
  have Q : t.symm.HasPrimitiveVectorWith (e j) (-α j ⟨⁅e i, f i⁆, hmem⟩) :=
    ⟨(hc.2.1 j).2.1.e_ne_zero, by
      rw [neg_lie, neg_smul]; exact congrArg Neg.neg ((hc.2.1 j).2.2 ⟨_, hmem⟩).1,
      by rw [← lie_skew, hc.2.2.1 j i hij.symm, neg_zero]⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  exact ⟨n, by rw [← hn, neg_neg], by rw [add_comm]; exact Q.pow_toEnd_f_eq_zero_of_eq_nat hn,
    by rw [add_comm]; exact P.pow_toEnd_f_eq_zero_of_eq_nat hn⟩

/-- The generators of a `LieAlgebra.Basis` of Mathlib are Chevalley generators. -/
theorem isChevalleyGenerators_of_basis (b : LieAlgebra.Basis ι H) :
    H.IsChevalleyGenerators b.baseSupp b.e b.f := by
  refine ⟨b.isRootBase, fun i => ⟨?_, ?_, fun x => ⟨(b.baseSupp_apply_smul_e i x).symm, ?_⟩⟩,
    b.lie_e_f_ne, eq_top_iff.2 ?_⟩
  · rw [(b.sl2 i).lie_e_f]
    exact (b.h' i).2
  · rw [(b.sl2 i).lie_e_f]
    exact b.sl2 i
  · rw [b.baseSupp_apply_smul_f, neg_neg]
    rfl
  · rw [← b.span_ef]
    exact lieSpan_mono (Set.union_subset_union_left _ Set.subset_union_right)

variable [IsSemisimple K L]

/-- In a semisimple Lie algebra an element of `H` that all simple roots kill is zero. -/
theorem IsChevalleyGenerators.eq_zero_of_forall_apply_eq_zero
    (hc : H.IsChevalleyGenerators α e f) {x : H} (hx : ∀ i, α i x = 0) : x = 0 := by
  have := hc.1.1
  have hz : (x : L) ∈ LieAlgebra.center K L := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    have hy : y ∈ lieSpan K L ((H : Set L) ∪ Set.range e ∪ Set.range f) := by
      rw [hc.2.2.2]
      exact LieSubalgebra.mem_top y
    rw [← lie_skew, neg_eq_zero]
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      rcases hy with (hy | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact congrArg Subtype.val (trivial_lie_zero H H x ⟨y, hy⟩)
      · rw [((hc.2.1 i).2.2 x).1, hx, zero_smul]
      · rw [((hc.2.1 i).2.2 x).2, hx, zero_smul, neg_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
    | smul t u _ hu => rw [lie_smul, hu, smul_zero]
    | lie u v _ _ hu hv => rw [leibniz_lie, hu, hv, zero_lie, lie_zero, add_zero]
  rw [LieAlgebra.center_eq_bot] at hz
  exact Subtype.ext ((LieSubmodule.mem_bot _).1 hz)

/-- On a semisimple Lie algebra the notion is that of the source: the `h i = ⁅e i, f i⁆` are a
basis of `H`, and the `e i` and `f i` alone generate the Lie algebra. -/
theorem IsChevalleyGenerators.coroots_basis (hc : H.IsChevalleyGenerators α e f) :
    LinearIndependent K (fun i => ⁅e i, f i⁆) ∧
      Submodule.span K (Set.range fun i => ⁅e i, f i⁆) = H.toSubmodule ∧
      lieSpan K L (Set.range e ∪ Set.range f) = ⊤ := by
  classical
  have := hc.1.1
  have hs : (killingForm K L).IsSymm := ⟨LieModule.traceForm_comm K L L⟩
  have hinv : (killingForm K L).lieInvariant L := LieModule.traceForm_lieInvariant K L L
  let φ := LieAlgebra.IsKilling.cartanEquivDual H
  have ht : ∀ i (x : H), killingForm K L (φ.symm (α i) : L) (x : L) = α i x := fun i x =>
    LinearMap.congr_fun (φ.apply_symm_apply (α i)) x
  have hnd : ∀ x : H, (∀ y : H, killingForm K L (x : L) (y : L) = 0) → x = 0 := fun x hx =>
    φ.injective ((LinearMap.ext hx).trans (map_zero φ).symm)
  have hco : ∀ i, ⁅e i, f i⁆ = killingForm K L (e i) (f i) • (φ.symm (α i) : L) := fun i =>
    (isSl2Triple_of_form_mul_eq_two (hc.2.1 i).2.2 (hc.2.1 i).1 hs hinv (ht i) hnd
      (hc.form_mul_eq_two hs hinv i (ht i))).2
  have h0 : ∀ i, killingForm K L (e i) (f i) ≠ 0 := fun i h =>
    (hc.2.1 i).2.1.h_ne_zero (by rw [hco, h, zero_smul])
  have hli : LinearIndependent K fun i => ⁅e i, f i⁆ := by
    have h1 : LinearIndependent K fun i => (φ.symm (α i) : L) :=
      (hc.1.2.2.1.map' φ.symm.toLinearMap φ.symm.ker).map' H.toSubmodule.subtype
        (Submodule.ker_subtype _)
    have h2 := h1.units_smul fun i => Units.mk0 _ (h0 i)
    convert h2 using 1
    funext i
    exact hco i
  have hsp : Submodule.span K (Set.range fun i => ⁅e i, f i⁆) = H.toSubmodule := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact (hc.2.1 i).1
    · rw [finrank_span_eq_card hli]
      have hinj : Function.Injective (LinearMap.pi α : H →ₗ[K] ι → K) :=
        (injective_iff_map_eq_zero _).2 fun x hx =>
          hc.eq_zero_of_forall_apply_eq_zero fun i => congrFun hx i
      exact (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq (Module.finrank_fintype_fun_eq_card K)
  refine ⟨hli, hsp, ?_⟩
  set S := lieSpan K L (Set.range e ∪ Set.range f) with hS
  have he : ∀ i, e i ∈ S := fun i => subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hf : ∀ i, f i ∈ S := fun i => subset_lieSpan (Or.inr ⟨i, rfl⟩)
  rw [eq_top_iff, ← hc.2.2.2, lieSpan_le]
  rintro _ ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · have hx' : _ ∈ H.toSubmodule := hx
    rw [← hsp] at hx'
    refine Submodule.span_le (p := S.toSubmodule).2 ?_ hx'
    rintro _ ⟨i, rfl⟩
    exact S.lie_mem (he i) (hf i)
  · exact he i
  · exact hf i

/-- Link with Mathlib: for a semisimple Lie algebra, Chevalley generators for the simple roots
`α` are the generators `e`, `f` of a `LieAlgebra.Basis` with the roots `α`. -/
theorem isChevalleyGenerators_iff_exists_basis :
    H.IsChevalleyGenerators α e f ↔
      ∃ b : LieAlgebra.Basis ι H, b.baseSupp = α ∧ b.e = e ∧ b.f = f := by
  classical
  refine ⟨fun hc => ?_, ?_⟩
  · obtain ⟨hli, hsp, hef⟩ := hc.coroots_basis
    have hA : ∀ i j, ∃ a : ℤ, α i ⟨⁅e j, f j⁆, (hc.2.1 j).1⟩ = a ∧ (i = j → a = 2) := by
      intro i j
      by_cases hij : j = i
      · subst hij
        exact ⟨2, by simpa using (hc.serre_relations j j).1, fun _ => rfl⟩
      · obtain ⟨n, hn, -⟩ := hc.ad_pow_eq_zero hij
        exact ⟨-n, by rw [hn]; push_cast; rfl, fun h => absurd h.symm hij⟩
    choose A hA hA2 using hA
    have hhe : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i := fun i j => by
      rw [(hc.serre_relations j i).2.1, hA, Int.cast_smul_eq_zsmul]
    have hhf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i := fun i j => by
      rw [(hc.serre_relations j i).2.2.1, hA, Int.cast_smul_eq_zsmul, neg_smul]
    let b : LieAlgebra.Basis ι H :=
      { A := A
        h := fun i => ⁅e i, f i⁆
        e := e
        f := f
        cartan_eq_lieSpan := by
          apply LieSubalgebra.toSubmodule_injective
          rw [LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero, hsp]
          rintro - ⟨i, rfl⟩ - ⟨j, rfl⟩
          exact (hc.serre_relations i j).2.2.2.2
        span_ef := hef
        linInd := hli
        nondegen := LieAlgebra.nondegenerate_of_invariant_form A _ e f hef hli
          (fun i => by rw [hA2 i i rfl]; norm_num) hhe hhf
          (LieAlgebra.IsKilling.killingForm_nondegenerate K L)
          (LieModule.traceForm_lieInvariant K L L)
        sl2 := fun i => (hc.2.1 i).2.1
        lie_h_h := fun i j => (hc.serre_relations i j).2.2.2.2
        lie_h_e := hhe
        lie_h_f := hhf
        lie_e_f_ne := hc.2.2.1 }
    refine ⟨b, funext fun i => LinearMap.ext fun x => ?_, rfl, rfl⟩
    exact smul_left_injective K (hc.2.1 i).2.1.e_ne_zero
      ((b.baseSupp_apply_smul_e i x).trans ((hc.2.1 i).2.2 x).1)
  · rintro ⟨b, rfl, rfl, rfl⟩
    exact isChevalleyGenerators_of_basis b

/-- The source's own description: in a semisimple Lie algebra with splitting Cartan subalgebra `H`
and simple roots `α`, the Chevalley generators are the root vectors `e i` of `α i` and `f i` of
`-α i` with `(e i, f i) = 2 / (α i, α i)` for the Killing form. That such root vectors generate
the Lie algebra is a theorem. -/
theorem isChevalleyGenerators_iff_killingForm [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (hα : H.IsRootBase α) :
    H.IsChevalleyGenerators α e f ↔
      ∀ i, e i ∈ rootSpace H (α i) ∧ f i ∈ rootSpace H (-α i) ∧ killingForm K L (e i) (f i) =
        2 / α i ((LieAlgebra.IsKilling.cartanEquivDual H).symm (α i)) := by
  classical
  have hs : (killingForm K L).IsSymm := ⟨LieModule.traceForm_comm K L L⟩
  have hinv : (killingForm K L).lieInvariant L := LieModule.traceForm_lieInvariant K L L
  let φ := LieAlgebra.IsKilling.cartanEquivDual H
  have ht : ∀ i (x : H), killingForm K L (φ.symm (α i) : L) (x : L) = α i x := fun i x =>
    LinearMap.congr_fun (φ.apply_symm_apply (α i)) x
  have hnd : ∀ x : H, (∀ y : H, killingForm K L (x : L) (y : L) = 0) → x = 0 := fun x hx =>
    φ.injective ((LinearMap.ext hx).trans (map_zero φ).symm)
  have hroot : ∀ i, ∃ r : H.root, ((r : Weight K H L) : H → K) = α i := fun i => by
    obtain ⟨χ, hχ, h⟩ := (hα.2.1 i).exists_weight
    exact ⟨⟨χ, by simpa [LieSubalgebra.root] using hχ⟩, h⟩
  have h0 : ∀ i, α i (φ.symm (α i)) ≠ 0 := fun i => by
    obtain ⟨r, hr⟩ := hroot i
    have hr' : Weight.toLinear K H L r = α i := LinearMap.ext fun x => congrFun hr x
    have := LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero
      (LieSubalgebra.isNonZero_coe_root r)
    rwa [hr', hr] at this
  constructor
  · intro hc i
    refine ⟨?_, ?_, ?_⟩
    · exact LieModule.weightSpace_le_genWeightSpace L _
        ((LieModule.mem_weightSpace _ _).2 fun x => ((hc.2.1 i).2.2 x).1)
    · refine LieModule.weightSpace_le_genWeightSpace L _
        ((LieModule.mem_weightSpace _ _).2 fun x => ?_)
      rw [Pi.neg_apply, neg_smul]
      exact ((hc.2.1 i).2.2 x).2
    · exact eq_div_of_mul_eq (h0 i) (hc.form_mul_eq_two hs hinv i (ht i))
  · intro h
    have he : ∀ i (x : H), ⁅(x : L), e i⁆ = α i x • e i := fun i x =>
      LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (h i).1 x
    have hf : ∀ i (x : H), ⁅(x : L), f i⁆ = -(α i x • f i) := fun i x => by
      rw [← neg_smul]
      exact LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (h i).2.1 x
    have hmem := (hα.lie_eq_zero_and_mem he hf).2
    have t : ∀ i, IsSl2Triple ⁅e i, f i⁆ (e i) (f i) := fun i =>
      (isSl2Triple_of_form_mul_eq_two (fun x => ⟨he i x, hf i x⟩) (hmem i) hs hinv (ht i) hnd
        (by rw [(h i).2.2]; exact div_mul_cancel₀ _ (h0 i))).1
    refine ⟨hα, fun i => ⟨hmem i, t i, fun x => ⟨he i x, hf i x⟩⟩,
      (hα.lie_eq_zero_and_mem he hf).1, ?_⟩
    obtain ⟨-, b, hb⟩ := (isRootBase_iff_exists_base H α).1 hα
    set S := lieSpan K L ((H : Set L) ∪ Set.range e ∪ Set.range f)
    have hsimple : ∀ r ∈ b.support, ∃ i, ((r : Weight K H L) : H → K) = α i := fun r hr => by
      obtain ⟨i, hi⟩ : (LieAlgebra.IsKilling.rootSystem H).root r ∈ Set.range α :=
        hb ▸ ⟨r, hr, rfl⟩
      exact ⟨i, by rw [hi]; rfl⟩
    have hpos : ∀ r ∈ b.support, ∀ x ∈ rootSpace H (r : Weight K H L), x ∈ S := fun r hr x hx => by
      obtain ⟨i, hi⟩ := hsimple r hr
      obtain ⟨c, rfl⟩ := LieAlgebra.IsKilling.exists_smul_eq_of_mem_rootSpace
        (LieSubalgebra.isNonZero_coe_root r) (hi ▸ (h i).1) (t i).e_ne_zero hx
      exact S.smul_mem c (subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩)))
    have hneg : ∀ r ∈ b.support, ∀ x ∈ rootSpace H (-(r : Weight K H L) : Weight K H L),
        x ∈ S := fun r hr x hx => by
      obtain ⟨i, hi⟩ := hsimple r hr
      obtain ⟨c, rfl⟩ := LieAlgebra.IsKilling.exists_smul_eq_of_mem_rootSpace
        (LieSubalgebra.isNonZero_coe_root r).neg
        (by rw [Weight.coe_neg, hi]; exact (h i).2.1) (t i).f_ne_zero hx
      exact S.smul_mem c (subset_lieSpan (Or.inr ⟨i, rfl⟩))
    rw [eq_top_iff]
    rintro x -
    have hx : x ∈ ⨆ χ : Weight K H L, genWeightSpace L χ := by
      simp [iSup_genWeightSpace_eq_top' K H L]
    induction hx using LieSubmodule.iSup_induction' with
    | zero => exact S.zero_mem
    | add y z _ _ hy hz => exact S.add_mem hy hz
    | mem χ y hy =>
      by_cases hχ : χ.IsZero
      · have hy0 : y ∈ rootSpace H (0 : H → K) := by rwa [← hχ]
        rw [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at hy0
        exact subset_lieSpan (Or.inl (Or.inl hy0))
      · let r : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
        let _ := (LieAlgebra.IsKilling.rootSystem H).indexNeg
        rcases RootPairing.Base.IsPos.or_neg b r with hr | hr
        · exact LieAlgebra.IsKilling.rootSpace_le_of_isPos b hpos hr y hy
        · refine LieAlgebra.IsKilling.rootSpace_neg_le_of_isPos b hneg hr y ?_
          have h1 : (LieAlgebra.IsKilling.rootSystem H).root (-r) =
              -(LieAlgebra.IsKilling.rootSystem H).root r := by
            change (LieAlgebra.IsKilling.rootSystem H).root
              ((LieAlgebra.IsKilling.rootSystem H).reflectionPerm r r) = _
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          have h2 : (-((-r : H.root) : Weight K H L) : Weight K H L) = χ := by
            ext x
            rw [Weight.coe_neg, Pi.neg_apply, neg_eq_iff_eq_neg]
            exact congrArg (fun φ : Module.Dual K H => φ x) h1
          rwa [h2]

end Semisimple

section SpecialLinear

open LieAlgebra LieAlgebra.SpecialLinear

variable (K : Type*) [Field K] (k : ℕ)

/-- The diagonal matrices in the Lie algebra of matrices of size `k + 1` and trace zero. -/
def slDiag : LieSubalgebra K (sl (Fin (k + 1)) K) where
  carrier := {h | ∀ i j, i ≠ j → h.1 i j = 0}
  add_mem' := fun {a b} ha hb i j hij => by
    change a.1 i j + b.1 i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c a ha i j hij => by
    change c • a.1 i j = 0
    rw [ha i j hij, smul_zero]
  lie_mem' := fun {a b} ha hb i j hij => by
    have h : ∀ a b : sl (Fin (k + 1)) K, (∀ i j, i ≠ j → a.1 i j = 0) →
        (∀ i j, i ≠ j → b.1 i j = 0) → (a.1 * b.1) i j = 0 := fun a b ha hb => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases eq_or_ne i l with rfl | hl
      · rw [hb i j hij, mul_zero]
      · rw [ha i l hl, zero_mul]
    rw [sl_bracket, Matrix.sub_apply, h a b ha hb, h b a hb ha, sub_zero]

/-- The linear form `h ↦ h i i - h j j` on the diagonal matrices of trace zero. -/
def slEps (i j : Fin (k + 1)) : Module.Dual K (slDiag K k) where
  toFun h := h.1.1 i i - h.1.1 j j
  map_add' a b := by
    change a.1.1 i i + b.1.1 i i - (a.1.1 j j + b.1.1 j j) = _
    ring
  map_smul' c a := by
    change c * a.1.1 i i - c * a.1.1 j j = c * _
    ring

/-- A diagonal matrix acts on a matrix through the differences of its entries. -/
theorem lie_slDiag_apply (h : slDiag K k) (x : sl (Fin (k + 1)) K) (i j : Fin (k + 1)) :
    ⁅(h : sl (Fin (k + 1)) K), x⁆.1 i j = slEps K k i j h * x.1 i j := by
  rw [sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single i,
    Finset.sum_eq_single j]
  · change _ = (h.1.1 i i - h.1.1 j j) * x.1 i j
    ring
  · exact fun l _ hl => by rw [h.2 l j hl, mul_zero]
  · simp
  · exact fun l _ hl => by rw [h.2 i l hl.symm, zero_mul]
  · simp

/-- The example of the source: in the Lie algebra of matrices of trace zero, with the diagonal
matrices as Cartan subalgebra and the simple roots `h ↦ h i i - h (i + 1) (i + 1)`, the matrix
units next to the diagonal are Chevalley generators. -/
theorem isChevalleyGenerators_sl [CharZero K] :
    (slDiag K k).IsChevalleyGenerators (fun i : Fin k => slEps K k i.castSucc i.succ)
      (fun i => single i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne 1)
      fun i => single i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne' 1 := by
  obtain ⟨H, b, -, hb⟩ := exists_basis_cartanMatrix_A_coe K k
  have hab : ∀ x ∈ slDiag K k, ∀ y ∈ slDiag K k, ⁅x, y⁆ = 0 := fun x hx y hy =>
    Subtype.ext (Matrix.ext fun i j => by
      rw [lie_slDiag_apply K k ⟨x, hx⟩ y i j]
      rcases eq_or_ne i j with rfl | hij
      · exact mul_eq_zero_of_left (sub_self _) _
      · exact mul_eq_zero_of_right _ (hy i j hij))
  have hle : H ≤ slDiag K k := by
    intro x hx
    rw [← LieSubalgebra.mem_toSubmodule, b.coe_cartan_eq_span] at hx
    refine Submodule.span_le (p := (slDiag K k).toSubmodule).2 ?_ hx
    rintro _ ⟨i, rfl⟩ a c hac
    rw [(hb i).1, Matrix.sub_apply, Matrix.single_apply_of_ne, Matrix.single_apply_of_ne, sub_zero]
    · exact fun h => hac (h.1.symm.trans h.2)
    · exact fun h => hac (h.1.symm.trans h.2)
  have hH : H = slDiag K k := le_antisymm hle fun x hx =>
    b.isRootBase.mem_of_forall_lie_mem H fun y hy => by
      rw [hab x hx y (hle hy)]
      exact H.zero_mem
  subst hH
  have he : b.e = fun i => single i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne 1 :=
    funext fun i => Subtype.ext (hb i).2.1
  have hf : b.f = fun i => single i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne' 1 :=
    funext fun i => Subtype.ext (hb i).2.2
  have hα : b.baseSupp = fun i => slEps K k i.castSucc i.succ :=
    funext fun i => LinearMap.ext fun x => by
      have h := congrArg (fun y : sl (Fin (k + 1)) K => y.1 i.castSucc i.succ)
        (b.baseSupp_apply_smul_e i x)
      have h1 : (b.e i).1 i.castSucc i.succ = 1 := by
        rw [(hb i).2.1, Matrix.single_apply_same]
      have h2 := lie_slDiag_apply K k x (b.e i) i.castSucc i.succ
      rw [h1, mul_one] at h2
      rw [← h2]
      refine Eq.trans ?_ h
      change _ = b.baseSupp i x * (b.e i).1 i.castSucc i.succ
      rw [h1, mul_one]
  rw [← he, ← hf, ← hα]
  exact isChevalleyGenerators_of_basis b

end SpecialLinear

end

end LieSubalgebra
