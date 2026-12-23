/-
A standard form of the two by two matrices.
-/
import Canon.Lemmas.VonNeumann.SmallAlgebras
import Canon.Lemmas.VonNeumann.Modular.StandardForm
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A standard form of the matrices

The operators `a ⊗ 1` on `ℂ² ⊗ ℂ²` form a von Neumann algebra with the cyclic and separating
vector `e₀ ⊗ e₀ + e₁ ⊗ e₁`, and isomorphic to all operators on `ℂ²`; so the latter have a standard
form.

## Main results

* `VonNeumannAlgebra.Plane.nonempty_standardForm_allOperators`: the standard form exists.
-/

open scoped Kronecker

noncomputable section

namespace VonNeumannAlgebra.Plane

/-- The Hilbert space `ℂ² ⊗ ℂ²`. -/
abbrev Square : Type := EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- Four by four matrices as operators. -/
abbrev opSquare : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ ≃⋆ₐ[ℂ] (Square →L[ℂ] Square) :=
  Matrix.toEuclideanCLM (n := Fin 2 × Fin 2) (𝕜 := ℂ)

/-- The amplification `x ↦ x ⊗ 1`. -/
def amp : (Space →L[ℂ] Space) →⋆ₐ[ℂ] (Square →L[ℂ] Square) where
  toFun x := opSquare (mat x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  map_one' := by simp
  map_mul' x y := by rw [← map_mul, mat_mul, ← Matrix.mul_kronecker_mul, one_mul]
  map_zero' := by simp [mat_zero]
  map_add' x y := by rw [← map_add, mat_add, Matrix.add_kronecker]
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one, mat_smul, Matrix.smul_kronecker]
  map_star' x := by
    rw [← map_star, mat_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one]

/-- The operators `a ⊗ 1`, as the commutant of the operators `1 ⊗ b`. -/
def leftAlgebra : VonNeumannAlgebra Square :=
  ofCommutant (Set.range fun b : Matrix (Fin 2) (Fin 2) ℂ =>
    opSquare ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ b))

/-- The algebra consists of the amplifications. -/
theorem mem_leftAlgebra_iff {z : Square →L[ℂ] Square} : z ∈ leftAlgebra ↔ ∃ x, amp x = z := by
  rw [leftAlgebra, mem_ofCommutant_of_star_mem]
  swap
  · rintro _ ⟨b, rfl⟩
    exact ⟨b.conjTranspose, by
      simp only [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_one]⟩
  constructor
  · intro h
    set m := opSquare.symm z with hm
    refine ⟨op (Matrix.of fun i j => m (i, 0) (j, 0)), ?_⟩
    have hc : ∀ b, ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ b) * m = m * (1 ⊗ₖ b) := fun b => by
      refine opSquare.injective ?_
      have e := h _ ⟨b, rfl⟩
      refine (map_mul opSquare _ _).trans (Eq.trans ?_ (map_mul opSquare _ _).symm)
      rw [hm, opSquare.apply_symm_apply]
      exact e
    refine (congrArg opSquare ?_).trans (opSquare.apply_symm_apply z)
    rw [mat_op, ← hm]
    ext ⟨i, k⟩ ⟨j, l⟩
    have h₀ : m (i, k) (j, l) = if k = l then m (i, 0) (j, 0) else 0 := by
      have e01 := congrFun (congrFun (hc (Matrix.single 0 k 1)) (i, 0)) (j, l)
      simp only [Matrix.mul_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Matrix.single_apply] at e01
      fin_cases k <;> fin_cases l <;> simp at e01 ⊢ <;>
        fin_cases i <;> fin_cases j <;> simp_all
    rw [h₀]
    simp [Matrix.one_apply]
  · rintro ⟨x, rfl⟩ _ ⟨b, rfl⟩
    show opSquare _ * opSquare _ = opSquare _ * opSquare _
    rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one,
      one_mul, mul_one, one_mul]

/-- The amplification is injective. -/
theorem amp_injective : Function.Injective amp := fun x y h => by
  refine mat_injective (Matrix.ext fun i j => ?_)
  have := congrFun (congrFun (opSquare.injective h) (i, 0)) (j, 0)
  simpa using this

/-- All operators on `ℂ²` onto their amplifications. -/
def ampElements :
    (allOperators Space).toStarSubalgebra →⋆ₐ[ℂ] leftAlgebra.toStarSubalgebra :=
  (amp.comp (allOperators Space).toStarSubalgebra.subtype).codRestrict _ fun x =>
    mem_leftAlgebra_iff.2 ⟨x.1, rfl⟩

/-- It is bijective. -/
theorem bijective_ampElements : Function.Bijective ampElements :=
  ⟨fun _ _ h => Subtype.ext (amp_injective (congrArg Subtype.val h)), fun z => by
    obtain ⟨x, hx⟩ := mem_leftAlgebra_iff.1 z.2
    exact ⟨⟨x, mem_allOperators _⟩, Subtype.ext hx⟩⟩

/-- All operators on `ℂ²` have a standard form. -/
theorem nonempty_standardForm_allOperators : Nonempty (StandardForm (allOperators Space)) := by
  obtain ⟨S⟩ : Nonempty (StandardForm leftAlgebra) := by
    refine nonempty_standardForm_of_cyclic_separating leftAlgebra
      (Ω := (WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0 : Square))
      (fun v => subset_closure ⟨amp (op (Matrix.of fun i j => v (i, j))),
        mem_leftAlgebra_iff.2 ⟨_, rfl⟩, ?_⟩) fun z hz h => ?_
    · ext ⟨i, j⟩
      show (mat (op _) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec _ (i, j) = v (i, j)
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    · obtain ⟨x, rfl⟩ := mem_leftAlgebra_iff.1 hz
      rw [show x = 0 from mat_injective (Matrix.ext fun i j => ?_), map_zero]
      have h' : (mat x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec
          (fun p => if p.1 = p.2 then 1 else 0) (i, j) = 0 :=
        congrArg (fun w : Square => w (i, j)) h
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply] using h'
  have hnorm : ∀ x, ‖(ampElements x : Square →L[ℂ] Square)‖ ≤ ‖(x : Space →L[ℂ] Space)‖ :=
    fun x => NonUnitalStarAlgHom.norm_apply_le amp x.1
  refine ⟨{
    space := S.space
    rep := S.rep.comp ampElements
    rep_injective := S.rep_injective.comp bijective_ampElements.1
    rep_normal := isNormalMap_of_finiteDimensional (H := Space) (K := S.space)
      (S.rep.comp ampElements).toAlgHom.toLinearMap fun x => (S.rep_normal.1 _).trans (hnorm x)
    mem_range_rep := fun z hz => ?_
    J := S.J
    J_J := S.J_J
    cone := S.cone
    cone_eq := S.cone_eq
    right := S.right.comp ampElements
    right_apply := fun y ξ => (S.right_apply _ ξ).trans (congrArg
      (fun w => S.J (S.rep w (S.J ξ))) (map_star ampElements y).symm)
    right_normal := isNormalMap_of_finiteDimensional (H := Space) (K := S.space)
      { toFun := fun y => (S.right (ampElements y)).unop
        map_add' := fun a b => by simp
        map_smul' := fun c a => by simp }
      fun x => (S.right_normal.1 _).trans (hnorm x)
    mem_commutant := fun z => ?_
    right_of_mem_center := fun c hc => S.right_of_mem_center _ (mem_commutant_iff.2 fun g hg => ?_)
    J_of_mem_cone := S.J_of_mem_cone
    mul_right_mem_cone := fun a ξ hξ => by
      show S.rep (ampElements a) ((S.right (ampElements (star a))).unop ξ) ∈ S.cone
      rw [map_star]
      exact S.mul_right_mem_cone _ ξ hξ }⟩
  · have hr : Set.range (S.rep.comp ampElements) = Set.range S.rep :=
      bijective_ampElements.2.range_comp S.rep
    rw [hr] at hz ⊢
    exact S.mem_range_rep z hz
  · rw [show Set.range (S.rep.comp ampElements) = Set.range S.rep from
      bijective_ampElements.2.range_comp S.rep, S.mem_commutant]
    exact ⟨fun ⟨y, hy⟩ => (bijective_ampElements.2 y).elim fun w hw =>
      ⟨w, by rw [← hy, ← hw]; rfl⟩, fun ⟨y, hy⟩ => ⟨_, hy⟩⟩
  · obtain ⟨x, rfl⟩ := mem_leftAlgebra_iff.1 hg
    show amp x * amp c.1 = amp c.1 * amp x
    rw [← map_mul, ← map_mul, mem_commutant_iff.1 hc x (mem_allOperators x)]

end VonNeumannAlgebra.Plane

end
