/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ChangeExamples
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ExteriorMonomials
import Canon.Lemmas.StatementNotions.OblomkovRozansky.StrictKoszul

/-!
# Koszul matrices over a point

Over a point on which the group acts trivially, the matrix without rows gives the trivial
factorization, and the rows `[1 | 0]` and `[0 | 1]` give contractible ones.  The matrix of zeros
with three rows also has a factorization with a correction.

## Main definitions

* `FurtherTheory.PointMatrix.line`: the trivial factorization of a point.
* `FurtherTheory.PointMatrix.wedge`, `contraction`: those of `[1 | 0]` and `[0 | 1]`.
* `FurtherTheory.PointMatrix.corrected`: a factorization of zero with a correction.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherTheory.PointMatrix

open ChangeExamples (pointSpace)

/-- The trivial factorization of a point. -/
def line (n : ℕ) : MixedFactorization (pointSpace n) 0 :=
  strictKoszul (ι := Fin 0) (a := finZeroElim) (b := finZeroElim) (ρ := characterAction 1)
    (characterAction_rational fun k => k.elim0) (fun k => k.elim0) (fun k => k.elim0)
    (fun _ _ => funext fun k => k.elim0) (fun _ _ _ => by simp) fun _ => by simp

/-- The group acts trivially on it. -/
theorem line_rep {n : ℕ} (h : EquivGroup Unit n 1) (v : (line n).carrier) :
    (line n).rep h v = v := by
  have e : characterAction (1 : Fin 0 → EquivGroup Unit n 1 →* ℂˣ) h = LinearMap.id :=
    LinearMap.ext fun x => funext fun k => k.elim0
  exact (congrArg (fun f => ExteriorAlgebra.map f v) e).trans (by rw [ExteriorAlgebra.map_id]; rfl)

/-- The character of the degree `t`. -/
def degree (n : ℕ) : EquivGroup Unit n 1 →* ℂˣ :=
  (muCharacter Unit n 1).comp (strongProj Unit n 1)

/-- The row `[1 | 0]` is equivariant, with a generator on which the group acts by `t⁻¹`. -/
theorem wedge_equivariant (n : ℕ) :
    let a : Fin 1 → (pointSpace n).Point → ℂ := 1
    let b : Fin 1 → (pointSpace n).Point → ℂ := 0
    let ρ := characterAction fun _ : Fin 1 => (degree n)⁻¹
    IsRationalRep ⊤ ρ ∧ (∀ k, a k ∈ (pointSpace n).ring) ∧ (∀ k, b k ∈ (pointSpace n).ring) ∧
      (∀ h z, (fun k => a k (h • z)) = (h.2.2.2 : ℂ) • ρ h fun k => a k z) ∧
      (∀ h z v, ∑ k, b k (h • z) * ρ h v k = h.2.2.2 * ∑ k, b k z * v k) ∧
      ∀ z, ∑ k, a k z * b k z = (0 : (pointSpace n).Point → ℂ) z :=
  ⟨characterAction_rational fun _ => (inv_mem muCharacter_mem).2.1,
    fun _ => (pointSpace n).ring.one_mem, fun _ => (pointSpace n).ring.zero_mem,
    fun h _ => funext fun _ => ((congrArg (h.2.2.2.val * ·) (mul_one _)).trans
      (Units.mul_inv h.2.2.2)).symm,
    fun _ _ _ => by simp, fun _ => by simp⟩

/-- The factorization of `[1 | 0]`. -/
def wedge (n : ℕ) : MixedFactorization (pointSpace n) 0 :=
  strictKoszul (wedge_equivariant n).1 (wedge_equivariant n).2.1 (wedge_equivariant n).2.2.1
    (wedge_equivariant n).2.2.2.1 (wedge_equivariant n).2.2.2.2.1 (wedge_equivariant n).2.2.2.2.2

/-- The factorization of `[0 | 1]`. -/
def contraction (n : ℕ) : MixedFactorization (pointSpace n) 0 :=
  strictKoszul (ι := Fin 1) (a := 0) (b := 1) (ρ := characterAction fun _ => degree n)
    (characterAction_rational fun _ => muCharacter_mem.2.1)
    (fun _ => (pointSpace n).ring.zero_mem) (fun _ => (pointSpace n).ring.one_mem)
    (fun _ _ => funext fun _ => ((congrArg _ (mul_zero _)).trans (mul_zero _)).symm)
    (fun _ _ v => by simp; rfl) fun _ => by simp

/-- Its differential is that of the matrix. -/
theorem wedge_koszul {n : ℕ} (z : (pointSpace n).Point) (v : ExteriorAlgebra ℂ (Fin 1 → ℂ)) :
    (wedge n).diff ∅ z v = koszulMap 1 0 v :=
  strictKoszul_diff _ _ _ _ _ _ z v

/-- The differential of the factorization of `[0 | 1]` is that of the matrix. -/
theorem contraction_koszul {n : ℕ} (z : (pointSpace n).Point) (v : ExteriorAlgebra ℂ (Fin 1 → ℂ)) :
    (contraction n).diff ∅ z v = koszulMap 0 1 v :=
  strictKoszul_diff _ _ _ _ _ _ z v

/-- It is the multiplication with the generator. -/
theorem wedge_diff {n : ℕ} (z : (pointSpace n).Point) (v : ExteriorAlgebra ℂ (Fin 1 → ℂ)) :
    (wedge n).diff ∅ z v = ExteriorAlgebra.ι ℂ 1 * v := by
  refine (wedge_koszul z v).trans ?_
  simp [koszulMap]
  rfl

/-- It is the contraction of the generator. -/
theorem contraction_diff {n : ℕ} (z : (pointSpace n).Point) (v : ExteriorAlgebra ℂ (Fin 1 → ℂ)) :
    (contraction n).diff ∅ z v = CliffordAlgebra.contractLeft (LinearMap.proj 0) v := by
  refine (contraction_koszul z v).trans ?_
  simp [koszulMap]
  rfl

/-- Neither has corrections. -/
theorem wedge_correction {n : ℕ} {T : Finset (Root n 1)} (hT : T ≠ ∅) :
    (wedge n).diff T = 0 ∧ (contraction n).diff T = 0 :=
  ⟨strictKoszul_correction _ _ _ _ _ _ hT, strictKoszul_correction _ _ _ _ _ _ hT⟩

open ChangeExamples (keepingChar keepingMap keepingMap_apply keepingObject keepingRep odd_two)
open ExteriorMonomial (contractLeft_basis involute_basis involute_of_basis map_of_basis ι_mul_basis)

/-- The factorizations of zero with the correction `θ₀θ₂ ↦ θ₁θ₂`, `θ₀ ↦ ε θ₁`. -/
abbrev corrected (ε : ℂ) : MixedFactorization (pointSpace 2) 0 :=
  keepingObject 2 odd_two ε

/-- The action on the three generators. -/
def correctedAction (h : EquivGroup Unit 2 1) : (Fin 3 → ℂ) →ₗ[ℂ] Fin 3 → ℂ :=
  LinearMap.mulLeft ℂ fun k => (keepingChar 2 k (strongProj Unit 2 1 h) : ℂ)

/-- They are free on the products of these generators. -/
def correctedGens (ε : ℂ) : ExteriorAlgebra ℂ (Fin 3 → ℂ) ≃ₗ[ℂ] (corrected ε).carrier :=
  (Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra.equiv (Pi.basisFun ℂ (Finset (Fin 3))) (Equiv.refl _)

variable {ε : ℂ}

theorem correctedGens_basis (A : Finset (Fin 3)) :
    correctedGens ε ((Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra A) =
      (Pi.single A 1 : Finset (Fin 3) → ℂ) :=
  ((Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra.equiv_apply A _ (Equiv.refl _)).trans
    (Pi.basisFun_apply ..)

theorem corrected_rep (h : EquivGroup Unit 2 1) (v : ExteriorAlgebra ℂ (Fin 3 → ℂ)) :
    (corrected ε).rep h (correctedGens ε v) =
      correctedGens ε (ExteriorAlgebra.map (correctedAction h) v) :=
  map_of_basis (fun A => by
    rw [correctedGens_basis]
    refine (diagRep_single _ _).trans ?_
    rw [MonoidHom.finsetProd_apply, Units.coe_prod]
    rfl) v

theorem corrected_sign (v : ExteriorAlgebra ℂ (Fin 3 → ℂ)) :
    (corrected ε).sign (correctedGens ε v) = correctedGens ε (CliffordAlgebra.involute v) :=
  involute_of_basis (fun A => by
    rw [correctedGens_basis]
    exact diagSign_single _) v

/-- The differential is that of the matrix of zeros. -/
theorem corrected_koszul (z : (pointSpace 2).Point) (v : ExteriorAlgebra ℂ (Fin 3 → ℂ)) :
    (corrected ε).diff ∅ z (correctedGens ε v) = correctedGens ε (koszulMap 0 0 v) := by
  have h : (corrected ε).diff ∅ = 0 := Forms.single_apply_ne
    (by decide : (∅ : Finset (Root 2 1)) ≠ Finset.univ) fun _ => keepingMap ε
  simp [h, koszulMap]

theorem corrected_root (r : Root 2 1) (z : (pointSpace 2).Point) :
    (corrected ε).diff {r} z = keepingMap ε := by
  have hr : ∀ r : Root 2 1, ({r} : Finset (Root 2 1)) = Finset.univ := by decide
  rw [hr r]
  exact congrFun (Forms.single_apply_self (Finset.univ : Finset (Root 2 1)) _) z

/-- The correction in terms of the generators. -/
theorem corrected_root_gens (r : Root 2 1) (z : (pointSpace 2).Point)
    (v : ExteriorAlgebra ℂ (Fin 3 → ℂ)) :
    (corrected ε).diff {r} z (correctedGens ε v) =
      correctedGens ε (ExteriorAlgebra.ι ℂ (Pi.single 1 1) *
        (((1 + ε) / 2) • CliffordAlgebra.contractLeft (LinearMap.proj 0) v - ((1 - ε) / 2) •
          CliffordAlgebra.involute (CliffordAlgebra.contractLeft (LinearMap.proj 0) v))) := by
  let φ : ExteriorAlgebra ℂ (Fin 3 → ℂ) →ₗ[ℂ] Finset (Fin 3) → ℂ := (correctedGens ε).toLinearMap
  have hφ : ∀ A, φ ((Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra A) = Pi.single A 1 :=
    correctedGens_basis
  let δ : ExteriorAlgebra ℂ (Fin 3 → ℂ) →ₗ[ℂ] ExteriorAlgebra ℂ (Fin 3 → ℂ) :=
    CliffordAlgebra.contractLeft (LinearMap.proj 0)
  have e : keepingMap ε ∘ₗ φ = φ ∘ₗ LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (Pi.single 1 1)) ∘ₗ
      (((1 + ε) / 2) • δ - ((1 - ε) / 2) • CliffordAlgebra.involute.toLinearMap ∘ₗ δ) :=
    (Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra.ext fun A => by
      have h1 : δ ((Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra A) = _ :=
        contractLeft_basis (Pi.basisFun ℂ (Fin 3)) 0 A
      have h2 B : CliffordAlgebra.involute ((Pi.basisFun ℂ (Fin 3)).ExteriorAlgebra B) = _ :=
        involute_basis (Pi.basisFun ℂ (Fin 3)) B
      have h3 B := ι_mul_basis (Pi.basisFun ℂ (Fin 3)) 1 B
      rw [Pi.basisFun_apply] at h3
      funext B
      simp only [LinearMap.comp_apply, hφ, keepingMap_apply, LinearMap.mulLeft_apply,
        LinearMap.sub_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, h1]
      have hA : ∀ A : Finset (Fin 3), A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {2} ∨ A = {0, 1} ∨
        A = {0, 2} ∨ A = {1, 2} ∨ A = {0, 1, 2} := by decide
      rcases hA A with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp +decide [h2, h3, hφ, mul_sub, mul_add, Forms.shuffle, Pi.single_apply]
      · by_cases h : B = {1}
        · subst h
          rw [if_neg (by decide), if_pos rfl, if_pos rfl, if_pos rfl]
          ring
        · simp [h]
      · split_ifs <;> ring
  rw [corrected_root]
  exact LinearMap.congr_fun e v

theorem corrected_root_ne_zero (r : Root 2 1) (z : (pointSpace 2).Point) :
    (corrected ε).diff {r} z ≠ 0 := fun h => by
  rw [corrected_root] at h
  have h1 : keepingMap ε (Pi.single {0, 2} 1) {1, 2} = 0 :=
    congrFun (LinearMap.congr_fun h (Pi.single {0, 2} 1 : Finset (Fin 3) → ℂ)) {1, 2}
  rw [keepingMap_apply] at h1
  simp at h1

/-- For `ε = 0` the correction vanishes on the odd vectors. -/
theorem corrected_zero_root (r : Root 2 1) (z : (pointSpace 2).Point) :
    ∀ v, (corrected 0).sign v = -v → (corrected 0).diff {r} z v = 0 := by
  rw [corrected_root]
  refine fun (v : Finset (Fin 3) → ℂ) (hv : diagSign Finset.card v = -v) =>
    funext fun B => (keepingMap_apply 0 v B).trans ?_
  have h1 := congrFun hv {0, 2}
  rw [diagSign_apply, Finset.card_pair (by decide), neg_one_sq, one_mul, Pi.neg_apply,
    eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero_iff_left two_ne_zero] at h1
  rw [h1, zero_mul, ite_self, ite_self]
  rfl

end FurtherTheory.PointMatrix
