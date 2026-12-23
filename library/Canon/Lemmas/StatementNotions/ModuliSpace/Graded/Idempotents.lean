/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Idempotent matrices of subspaces

A subspace of the row vectors over the field of fractions of a Dedekind domain is the row space of
an idempotent matrix over the domain.  Such a matrix `p` splits the row vectors over every algebra,
and `s p + (1 - p)` has determinant `s ^ r`, where `r` is the dimension of the subspace.

## Main results

* `StatementNotions.exists_isIdempotentElem_forall_mem_iff`: the idempotent matrix of a subspace.
* `StatementNotions.det_smul_map_add`: the determinant.
-/

open Matrix Module

namespace StatementNotions

variable {A F ι : Type*} [CommRing A] [Field F] [Algebra A F] [Fintype ι] [DecidableEq ι]

/-- **The idempotent matrix of a subspace** over a Dedekind domain. -/
theorem exists_isIdempotentElem_forall_mem_iff [IsDedekindDomain A] [IsFractionRing A F]
    (W : Submodule F (ι → F)) : ∃ p : Matrix ι ι A, IsIdempotentElem p ∧
      ∀ w, w ∈ W ↔ w ᵥ* p.map (algebraMap A F) = w := by
  let j : (ι → A) →ₗ[A] ι → F := (Algebra.linearMap A F).compLeft ι
  have hj : Function.Injective j := fun x y h ↦
    funext fun i ↦ IsFractionRing.injective A F (congrFun h i)
  let M : Submodule A (ι → A) := (W.restrictScalars A).comap j
  have hsmul {a : A} (ha : a ∈ nonZeroDivisors A) (w : ι → F) : a • w ∈ W ↔ w ∈ W := by
    rw [← algebraMap_smul F a w]
    exact W.smul_mem_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ha)
  -- the rows that lie in the subspace split off
  have : Module.Flat A ((ι → A) ⧸ M) := by
    refine IsDedekindDomain.flat_iff_torsion_eq_bot.2 ((Submodule.eq_bot_iff _).2 fun z hz ↦ ?_)
    obtain ⟨⟨a, ha⟩, haz⟩ := hz
    obtain ⟨x, rfl⟩ := M.mkQ_surjective z
    refine (Submodule.Quotient.mk_eq_zero M).2 ((hsmul ha (j x)).1 ?_)
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero M).1 haz
  have := Module.finitePresentation_of_finite A ((ι → A) ⧸ M)
  have : Module.Projective A ((ι → A) ⧸ M) := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := Module.projective_lifting_property M.mkQ LinearMap.id M.mkQ_surjective
  let π : (ι → A) →ₗ[A] ι → A := LinearMap.id - s ∘ₗ M.mkQ
  have hπ (x : ι → A) : π x = x ↔ x ∈ M := by
    refine sub_eq_self.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 := (DFunLike.congr_fun hs (M.mkQ x)).symm.trans (congrArg M.mkQ h)
      exact (Submodule.Quotient.mk_eq_zero M).1 (h1.trans (map_zero _))
    · exact (congrArg s ((Submodule.Quotient.mk_eq_zero M).2 h)).trans (map_zero s)
  have hππ (x : ι → A) : π (π x) = π x := (hπ _).2 ((Submodule.Quotient.mk_eq_zero M).1
    ((map_sub M.mkQ x _).trans (sub_eq_zero.2 (DFunLike.congr_fun hs (M.mkQ x)).symm)))
  let p : Matrix ι ι A := LinearMap.toMatrixRight' π
  have hp (x : ι → A) : x ᵥ* p = π x :=
    DFunLike.congr_fun (LinearMap.toMatrixRight'.symm_apply_apply π) x
  refine ⟨p, ?_, fun w ↦ ?_⟩
  · refine toLinearMapRight'.injective (LinearMap.ext fun x ↦ ?_)
    rw [toLinearMapRight'_apply, toLinearMapRight'_apply, ← vecMul_vecMul, hp, hp, hππ]
  · obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) w
    choose x hx using h
    have hbx : b • w = j x := funext fun i ↦ (hx i).symm
    have h1 : b • (w ᵥ* p.map (algebraMap A F)) = j (x ᵥ* p) := by
      rw [← smul_vecMul, hbx]
      exact funext fun i ↦ ((algebraMap A F).map_vecMul p x i).symm
    have h2 : algebraMap A F b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    rw [← hsmul hb, hbx, ← (smul_right_injective _ h2).eq_iff, algebraMap_smul, algebraMap_smul, h1,
      hbx, hj.eq_iff, hp, hπ]
    rfl

/-- The determinant over the field. -/
private theorem det_smul_add {P : Matrix ι ι F} {W : Submodule F (ι → F)} (hP : IsIdempotentElem P)
    (hW : ∀ w, w ∈ W ↔ w ᵥ* P = w) (a : F) : (a • P + (1 - P)).det = a ^ finrank F W := by
  let φ : (ι → F) →ₗ[F] ι → F := toLin' Pᵀ
  have hφ (w : ι → F) : φ w = w ᵥ* P := mulVec_transpose P w
  have h : LinearMap.IsProj W φ :=
    ⟨fun w ↦ (hW _).2 (by rw [hφ, vecMul_vecMul, hP.eq]), fun w hw ↦ (hφ w).trans ((hW w).1 hw)⟩
  let e := W.prodEquivOfIsCompl (LinearMap.ker φ) h.isCompl
  have h1 : toLin' (a • P + (1 - P))ᵀ = e.conj ((a • LinearMap.id).prodMap LinearMap.id) := by
    have h2 : ((a • LinearMap.id).prodMap LinearMap.id : Module.End F (W × LinearMap.ker φ)) =
        a • LinearMap.id.prodMap 0 + (LinearMap.id - LinearMap.id.prodMap 0) := by
      ext <;> simp
    have h3 : e.conj (LinearMap.id - LinearMap.id.prodMap 0) = LinearMap.id - φ :=
      (map_sub e.conj _ _).trans (by rw [e.conj_id, ← h.eq_conj_prodMap])
    rw [h2, map_add, map_smul, ← h.eq_conj_prodMap, h3, transpose_add, transpose_smul,
      transpose_sub, transpose_one, map_add, map_smul, map_sub, toLin'_one]
  rw [← det_transpose, ← LinearMap.det_toLin', h1, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id,
    LinearMap.det_id, mul_one, mul_one]

/-- The determinant as a polynomial in the coefficient. -/
private theorem det_smul_map_add_eq_eval₂ (p : Matrix ι ι A) {B : Type*} [CommRing B] (f : A →+* B)
    (s : B) : (s • p.map f + (1 - p.map f)).det = Polynomial.eval₂ f s
      ((Polynomial.X : Polynomial A) • p.map Polynomial.C + (1 - p.map Polynomial.C)).det := by
  refine Eq.trans (congrArg det ?_) (RingHom.map_det (Polynomial.eval₂RingHom f s) _).symm
  ext i j
  simp [Matrix.one_apply, apply_ite (Polynomial.eval₂ f s), mul_comm s]

/-- **The determinant** of a linear combination of complementary idempotents. -/
theorem det_smul_map_add [FaithfulSMul A F] [Infinite F] {p : Matrix ι ι A}
    {W : Submodule F (ι → F)} (hp : IsIdempotentElem p)
    (hW : ∀ w, w ∈ W ↔ w ᵥ* p.map (algebraMap A F) = w) {B : Type*} [CommRing B] (f : A →+* B)
    (s : B) : (s • p.map f + (1 - p.map f)).det = s ^ finrank F W := by
  have h : ((Polynomial.X : Polynomial A) • p.map Polynomial.C + (1 - p.map Polynomial.C)).det =
      Polynomial.X ^ finrank F W := by
    refine Polynomial.map_injective _ (FaithfulSMul.algebraMap_injective A F)
      (Polynomial.funext fun a ↦ ?_)
    rw [Polynomial.eval_map, ← det_smul_map_add_eq_eval₂, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine det_smul_add ?_ hW a
    rw [IsIdempotentElem, ← Matrix.map_mul, hp.eq]
  rw [det_smul_map_add_eq_eval₂, h, Polynomial.eval₂_X_pow]

end StatementNotions
