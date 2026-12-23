import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.FinCases

/-!
# The twisted diagonal in the matrices of size two

For an automorphism `θ` of a complex algebra `A`, the matrices `diag(a, θ a)` form a copy of `A`
inside the matrices of size two over `A`, the twisted diagonal. The matrices are free of rank
four as a left module over it. The automorphism `θ`, applied to the entries, maps the twisted
diagonal to itself; the matrix unit `e₂₁` satisfies `diag(a, θ a) e₂₁ = e₂₁ diag(θ a, θ² a)`, and
the map `m ↦ diag(m₂₁, θ m₂₁)` is a twisted coordinate. These are the hypotheses of
`Canon.Lemmas.Subfactor.TwistedInclusion` on an inclusion without finite depth.

The field of rational functions over `ℂ` with the shift `t ↦ t + 1` is an example of an algebra
with an automorphism no power of which is inner.

## Main definitions

* `Subfactor.twistedDiagonal θ`: the algebra map `a ↦ diag(a, θ a)`.
* `Subfactor.twistedEntry θ`: the linear map `m ↦ diag(m₂₁, θ m₂₁)`.
* `Subfactor.ratFuncShift`: the automorphism `t ↦ t + 1` of the rational functions.
-/

open Polynomial

namespace Subfactor

universe u

variable {A : Type u} [Ring A] [Algebra ℂ A]

/-- The twisted diagonal embedding `a ↦ diag(a, θ a)` of an algebra in its matrices of size
two. -/
noncomputable def twistedDiagonal (θ : A ≃ₐ[ℂ] A) : A →ₐ[ℂ] Matrix (Fin 2) (Fin 2) A :=
  (Matrix.diagonalAlgHom ℂ).comp
    (AlgHom.pi (A := fun _ : Fin 2 => A) ![AlgHom.id ℂ A, (θ : A →ₐ[ℂ] A)])

theorem twistedDiagonal_apply (θ : A ≃ₐ[ℂ] A) (a : A) :
    twistedDiagonal θ a = Matrix.diagonal ![a, θ a] := by
  show Matrix.diagonal _ = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem twistedDiagonal_injective (θ : A ≃ₐ[ℂ] A) : Function.Injective (twistedDiagonal θ) := by
  intro a b h
  have h1 := congrFun (congrFun h 0) 0
  rwa [twistedDiagonal_apply, twistedDiagonal_apply, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq] at h1

/-- The twisted diagonal of a simple ring is a simple ring. -/
theorem isSimpleRing_range_twistedDiagonal [IsSimpleRing A] (θ : A ≃ₐ[ℂ] A) :
    IsSimpleRing (twistedDiagonal θ).range :=
  IsSimpleRing.of_ringEquiv
    (AlgEquiv.ofInjective (twistedDiagonal θ) (twistedDiagonal_injective θ)).toRingEquiv
    inferInstance

/-- The automorphism `θ`, applied to the entries, maps the twisted diagonal to itself. -/
theorem mapMatrix_twistedDiagonal (θ : A ≃ₐ[ℂ] A) (a : A) :
    θ.mapMatrix (twistedDiagonal θ a) = twistedDiagonal θ (θ a) := by
  rw [twistedDiagonal_apply, twistedDiagonal_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mapMatrix_symm_twistedDiagonal (θ : A ≃ₐ[ℂ] A) (a : A) :
    (θ.mapMatrix (m := Fin 2)).symm (twistedDiagonal θ a) = twistedDiagonal θ (θ.symm a) := by
  rw [AlgEquiv.symm_apply_eq, mapMatrix_twistedDiagonal, AlgEquiv.apply_symm_apply]

theorem iterate_mapMatrix_twistedDiagonal (θ : A ≃ₐ[ℂ] A) (d : ℕ) (a : A) :
    (⇑(θ.mapMatrix (m := Fin 2)))^[d] (twistedDiagonal θ a) = twistedDiagonal θ ((⇑θ)^[d] a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, mapMatrix_twistedDiagonal, Function.iterate_succ_apply']

/-- The matrix unit `e₂₁` intertwines the twisted diagonal with its image under `θ`. -/
theorem twistedDiagonal_mul_single (θ : A ≃ₐ[ℂ] A) (a : A) :
    twistedDiagonal θ a * Matrix.single 1 0 1 =
      Matrix.single 1 0 1 * θ.mapMatrix (twistedDiagonal θ a) := by
  rw [mapMatrix_twistedDiagonal, twistedDiagonal_apply, twistedDiagonal_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single, Matrix.diagonal]

/-- The lower left entry of a matrix, on the twisted diagonal: `m ↦ diag(m₂₁, θ m₂₁)`. -/
noncomputable def twistedEntry (θ : A ≃ₐ[ℂ] A) :
    Matrix (Fin 2) (Fin 2) A →ₗ[ℂ] Matrix (Fin 2) (Fin 2) A :=
  (twistedDiagonal θ).toLinearMap ∘ₗ Matrix.entryLinearMap ℂ A 1 0

theorem twistedEntry_apply (θ : A ≃ₐ[ℂ] A) (m : Matrix (Fin 2) (Fin 2) A) :
    twistedEntry θ m = twistedDiagonal θ (m 1 0) := rfl

theorem twistedEntry_mul_left (θ : A ≃ₐ[ℂ] A) (a : A) (m : Matrix (Fin 2) (Fin 2) A) :
    twistedEntry θ (twistedDiagonal θ a * m) =
      θ.mapMatrix (twistedDiagonal θ a) * twistedEntry θ m := by
  rw [twistedEntry_apply, twistedEntry_apply, mapMatrix_twistedDiagonal, ← map_mul]
  congr 1
  rw [twistedDiagonal_apply, Matrix.diagonal_mul]
  rfl

theorem twistedEntry_mul_right (θ : A ≃ₐ[ℂ] A) (m : Matrix (Fin 2) (Fin 2) A) (a : A) :
    twistedEntry θ (m * twistedDiagonal θ a) = twistedEntry θ m * twistedDiagonal θ a := by
  rw [twistedEntry_apply, twistedEntry_apply, ← map_mul]
  congr 1
  rw [twistedDiagonal_apply, Matrix.mul_diagonal]
  rfl

theorem twistedEntry_single (θ : A ≃ₐ[ℂ] A) : twistedEntry θ (Matrix.single 1 0 1) = 1 := by
  rw [twistedEntry_apply, Matrix.single_apply_same, map_one]

/-- If no nonzero element of `A` intertwines the identity with `θ ^ d`, no nonzero element of the
twisted diagonal intertwines it with its image under `θ ^ d`. -/
theorem eq_zero_of_twistedDiagonal_mul_eq (θ : A ≃ₐ[ℂ] A) (d : ℕ)
    (hθ : ∀ v : A, (∀ a, a * v = v * (⇑θ)^[d] a) → v = 0) (v : A)
    (h : ∀ a, twistedDiagonal θ a * twistedDiagonal θ v =
      twistedDiagonal θ v * (⇑(θ.mapMatrix (m := Fin 2)))^[d] (twistedDiagonal θ a)) :
    twistedDiagonal θ v = 0 := by
  rw [hθ v fun a => twistedDiagonal_injective θ (by
    rw [map_mul, map_mul, h a, iterate_mapMatrix_twistedDiagonal]), map_zero]

/-- The entries of a combination of the four matrix units with coefficients in the twisted
diagonal. -/
theorem sum_twistedDiagonal_mul_single_apply (θ : A ≃ₐ[ℂ] A) (n : Fin 2 → Fin 2 → A)
    (i j : Fin 2) :
    (∑ k, ∑ l, twistedDiagonal θ (n k l) * Matrix.single k l (1 : A)) i j =
      ![n i j, θ (n i j)] i := by
  simp only [twistedDiagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Matrix.add_apply]

/-- The matrices of size two are free of rank four as a left module over the twisted diagonal:
every matrix is `∑ i j, diag(n i j, θ (n i j)) * e i j` for a unique family `n` of four elements
of `A`, where the `e i j` are the matrix units. -/
theorem existsUnique_sum_twistedDiagonal_mul (θ : A ≃ₐ[ℂ] A) (m : Matrix (Fin 2) (Fin 2) A) :
    ∃! n : Fin 2 → Fin 2 → A,
      m = ∑ i, ∑ j, twistedDiagonal θ (n i j) * Matrix.single i j (1 : A) := by
  refine ⟨fun i j => ![m i j, θ.symm (m i j)] i, ?_, fun n hn => ?_⟩
  · ext i j
    rw [sum_twistedDiagonal_mul_single_apply]
    fin_cases i <;> simp
  · funext i j
    have h : m i j = ![n i j, θ (n i j)] i := by
      rw [← sum_twistedDiagonal_mul_single_apply θ n i j]
      exact congrFun (congrFun hn i) j
    fin_cases i
    · exact h.symm
    · exact (θ.symm_apply_eq.2 h).symm

/-- The matrices of size two are finitely generated as a left module over the twisted
diagonal. -/
theorem finite_range_twistedDiagonal (θ : A ≃ₐ[ℂ] A) :
    Module.Finite (twistedDiagonal θ).range (Matrix (Fin 2) (Fin 2) A) := by
  refine Module.finite_def.2 (Submodule.fg_def.2
    ⟨Set.range fun p : Fin 2 × Fin 2 => Matrix.single p.1 p.2 (1 : A), Set.finite_range _,
      eq_top_iff.2 fun m _ => ?_⟩)
  obtain ⟨n, hn, -⟩ := existsUnique_sum_twistedDiagonal_mul θ m
  rw [hn]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  have h : twistedDiagonal θ (n i j) * Matrix.single i j (1 : A) =
      (⟨twistedDiagonal θ (n i j), AlgHom.mem_range_self _ _⟩ : (twistedDiagonal θ).range) •
        Matrix.single i j (1 : A) := rfl
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-! ### The rational functions with the shift -/

/-- The automorphism `t ↦ t + 1` of the field of rational functions over `ℂ`. -/
noncomputable def ratFuncShift : RatFunc ℂ ≃ₐ[ℂ] RatFunc ℂ :=
  IsFractionRing.algEquivOfAlgEquiv (Polynomial.algEquivAevalXAddC (1 : ℂ))

theorem ratFuncShift_algebraMap (p : ℂ[X]) :
    ratFuncShift (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.algEquivAevalXAddC (1 : ℂ) p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ p

/-- The iterates of the shift move the variable by natural numbers. -/
theorem iterate_ratFuncShift_X (d : ℕ) :
    (⇑ratFuncShift)^[d] (RatFunc.X : RatFunc ℂ) = RatFunc.X + (d : RatFunc ℂ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_natCast, ← RatFunc.algebraMap_X,
      ratFuncShift_algebraMap]
    simp only [algEquivAevalXAddC, map_one, algEquivOfCompEqX_apply, aeval_X, map_add,
      RatFunc.algebraMap_X, Nat.cast_add, Nat.cast_one]
    ring

/-- No power of the shift is inner: no nonzero rational function intertwines the identity with
a power of the shift. -/
theorem eq_zero_of_mul_eq_mul_iterate_ratFuncShift (d : ℕ) (hd : d ≠ 0) (v : RatFunc ℂ)
    (h : ∀ a, a * v = v * (⇑ratFuncShift)^[d] a) : v = 0 := by
  have h1 := h RatFunc.X
  rw [iterate_ratFuncShift_X, mul_add, mul_comm, left_eq_add] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact h2
  · exact absurd h2 (Nat.cast_ne_zero.2 hd)

end Subfactor
