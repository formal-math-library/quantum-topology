import Canon.Lemmas.SharedLemmas.Switch.PrincipalGraph.Level
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The levels of a subfactor planar algebra are C*-algebras

The trace makes `P (+, n)` a Hilbert space, on which it acts by left multiplication.
-/

noncomputable section

namespace SharedLemmas.Subfactor

open ShadedPlanar Module
open scoped ComplexConjugate

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ}

namespace Level

open PlanarEmbedding

variable {h : IsSubfactor O δ} {n : ℕ}

/-- The trace of the adjoint is the conjugate of the trace. -/
theorem tr_star (x : Level h n) : tr h n (star x) = conj (tr h n x) := by
  have hx : (subfactorCalculus h).contract 0 n (box x) ∈ (subfactorCalculus h).gr false 0 :=
    (subfactorCalculus h).contract_mem (by rw [Nat.zero_add]; exact box_mem x) le_rfl
  rw [tr_eq, tr_eq, box_star, ← (subfactorCalculus h).adj_contract (c := 0) (d := 0)
    (by rw [Nat.zero_add]; exact box_mem x)]
  conv_lhs =>
    rw [(subfactorCalculus h).eq_coeff_smul hx, map_smulₛₗ, (subfactorCalculus h).adj_unit,
      map_smul, (subfactorCalculus h).coeff_unit, smul_eq_mul, mul_one]

/-- The inner product of a level. -/
abbrev innerCore (h : IsSubfactor O δ) (n : ℕ) : InnerProductSpace.Core ℂ (Level h n) where
  inner x y := tr h n (star x * y)
  conj_inner_symm x y := by rw [← tr_star, star_mul, star_star]
  re_inner_nonneg x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · obtain ⟨r, hr, he⟩ := exists_tr_star_mul_self hx
      rw [he]
      exact hr.le
  add_left x y z := by rw [star_add, add_mul, map_add]
  smul_left x y r := by rw [star_smul, smul_mul_assoc, map_smul]; rfl
  definite x hx := by
    by_contra h0
    obtain ⟨r, hr, he⟩ := exists_tr_star_mul_self h0
    exact hr.ne' (Complex.ofReal_eq_zero.1 (he.symm.trans hx))

/-- Each level is isomorphic to a finite-dimensional C*-algebra. -/
theorem exists_cstarAlgebra_equiv (h : IsSubfactor O δ) (n : ℕ) :
    ∃ (A : Type) (_ : CStarAlgebra A) (e : P (false, n) ≃ₗ[ℂ] A),
      Module.Finite ℂ A ∧ e (O.unit false n) = 1 ∧ (∀ x y, e (O.mul x y) = e x * e y) ∧
        ∀ x, e (O.star x) = star (e x) := by
  let : NormedAddCommGroup (Level h n) := (innerCore h n).toNormedAddCommGroup
  let : InnerProductSpace ℂ (Level h n) := InnerProductSpace.ofCore (innerCore h n).toCore
  let E := EuclideanSpace ℂ (Fin (finrank ℂ (Level h n)))
  let L : Level h n →⋆ₐ[ℂ] (Level h n →ₗ[ℂ] Level h n) :=
    { Algebra.lmul ℂ (Level h n) with
      map_star' := fun x => (LinearMap.eq_adjoint_iff _ _).2 fun y z => by
        show tr h n (star (star x * y) * z) = tr h n (star y * (x * z))
        rw [star_mul, star_star, mul_assoc] }
  let M : (Level h n →ₗ[ℂ] Level h n) ≃⋆ₐ[ℂ] (E →L[ℂ] E) :=
    (LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ (Level h n))).trans Matrix.toEuclideanCLM
  let T : Level h n →⋆ₐ[ℂ] (E →L[ℂ] E) := M.toStarAlgHom.comp L
  have hT : Function.Injective T := M.injective.comp fun x y e => by
    have e1 := LinearMap.congr_fun e 1
    exact ((mul_one x).symm.trans e1).trans (mul_one y)
  have hc : IsClosed (T.range : Set (E →L[ℂ] E)) :=
    (LinearMap.range (T : Level h n →ₗ[ℂ] (E →L[ℂ] E))).closed_of_finiteDimensional
  let e := StarAlgEquiv.ofInjective T hT
  exact ⟨T.range, StarSubalgebra.cstarAlgebra T.range, e.toAlgEquiv.toLinearEquiv,
    Module.Finite.equiv e.toAlgEquiv.toLinearEquiv, map_one e, map_mul e, map_star e⟩

end Level

end SharedLemmas.Subfactor

end
