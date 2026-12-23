/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RowCover

/-!
# The torus and the other roots on the row space

The torus scales each free entry by a character whose degree in the first entry of the torus is
one, and changes a function of rank `n + 1` as the torus without that entry does.  A root off the
first row acts on these functions as the root of rank `n + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.entryWeight o`: the character of a free entry.

## Main results

* `OblomkovRozansky.Markov.rowPolynomial_torus`: translation by the torus on polynomials.
* `OblomkovRozansky.Markov.lie_pullRow_succ`: the other roots on functions of rank `n + 1`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor)

variable {n : ℕ}

/-- The scalings of the two matrices by the torus of scalings. -/
def entryScale : Fin 2 → (ScaledTorus (n + 2) 1 → ℂˣ) :=
  ![fun s => s.2.1⁻¹ ^ 2, fun s => s.2.1 ^ 2 * s.2.2 ^ 2]

/-- The scalar by which the torus multiplies a free entry. -/
def entryWeight (o : RowIndex n) (s : ScaledTorus (n + 2) 1) : ℂˣ :=
  o.elim (s.2.1 * s.1 0 0) fun p => entryScale p.1 s * s.1 0 0 * (s.1 0 p.2.succ)⁻¹

/-- The torus scales the free entries. -/
theorem entries_torusIncl_smul (s : ScaledTorus (n + 2) 1) (z : RowPoint n) :
    (torusIncl Unit (n + 2) 1 s • z).entries = fun o => (entryWeight o s : ℂ) * z.entries o := by
  set g := torusIncl Unit (n + 2) 1 s
  have hm : (matrixPart g).val = Matrix.diagonal fun i => (s.1 0 i : ℂ) := by
    ext i j
    simp [g, matrixPart, torusIncl, strongIncl, borelDiag]
  have hm' : ((matrixPart g)⁻¹).val = Matrix.diagonal fun i => (((s.1 0 i)⁻¹ : ℂˣ) : ℂ) := by
    rw [Matrix.coe_units_inv, hm]
    refine Matrix.inv_eq_right_inv ?_
    simp
  funext o
  rcases o with _ | ⟨a, j⟩
  · show (g • z.1.1).v 0 = _
    rw [FreeTriple.v_smul, hm]
    simp [entryWeight, mulVec_diagonal, RowPoint.entries, g, torusIncl, strongIncl, mul_assoc]
  · show (g • z.1.1).pair a 0 j.succ = _
    rw [FreeTriple.pair_smul]
    show pairFactor g a * ((matrixPart g).val * z.1.1.pair a * ((matrixPart g)⁻¹).val) 0 j.succ = _
    rw [hm, hm', Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases a <;>
      simp [entryWeight, entryScale, pairFactor, RowPoint.entries, g, torusIncl, strongIncl] <;>
      ring

/-- A function of rank `n + 1` after translation by the torus without its first entry. -/
def torusTranslate (s : ScaledTorus (n + 2) 1) :
    restrictedRing (n + 1) →ₐ[ℂ] restrictedRing (n + 1) :=
  AlgHom.mk'
    { toFun := fun a => ⟨fun b => a.1 (torusIncl Unit (n + 1) 1 (dropScaled n s) • b),
        section_mem_of_mem_prodRing ((restrictedSpace (n + 1)).regular_smul a.1 a.2) _⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    fun _ _ => rfl

/-- **The torus on polynomials**: the coefficients move as in rank `n + 1`, each variable is
scaled by its weight. -/
theorem rowPolynomial_torus (s : ScaledTorus (n + 2) 1)
    (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) (z : RowPoint n) :
    (rowPolynomial n p).1 (torusIncl Unit (n + 2) 1 s • z) =
      (rowPolynomial n (eval₂ (C.comp (torusTranslate s).toRingHom)
        (fun o => C (algebraMap ℂ _ (entryWeight o s : ℂ)) * X o) p)).1 z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, RingHom.comp_apply, rowPolynomial_C, rowPolynomial_C]
    show a.1 (torusIncl Unit (n + 2) 1 s • z).drop = _
    rw [RowPoint.drop_smul, dropHom_torusIncl]
    rfl
  | add p q hp hq =>
    simp only [map_add, eval₂_add, Subalgebra.coe_add, Pi.add_apply, hp, hq]
  | mul_X p o hp =>
    simp only [map_mul, eval₂_mul, eval₂_X, Subalgebra.coe_mul, Pi.mul_apply, hp, rowPolynomial_X,
      rowPolynomial_C]
    congr 1
    show (torusIncl Unit (n + 2) 1 s • z).entries o = _
    rw [entries_torusIncl_smul]
    rfl

/-- **A root off the first row acts on functions of rank `n + 1` as its root of rank `n + 1`.** -/
theorem lie_pullRow_succ {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit (n + 1) 1) W} (hρ : IsRationalRep unitFunctions ρ)
    (a : Root (n + 1) 1) {f : RestrictedPoint (n + 1) → W}
    (hf : f ∈ regularMaps (restrictedRing (n + 1)) W) :
    (rowSpace n).lie (ρ.comp (dropHom Unit (n + 1) 1)) a.succ (fun z => f z.drop) =
      fun z => (restrictedSpace (n + 1)).lie ρ a f z.drop := by
  have hf' : (fun z : RowPoint n => f z.drop) ∈ regularMaps (rowSpace n).ring W :=
    comp_mem_regularMaps RowPoint.drop (fun _ h => comp_drop_mem h) hf
  funext z
  refine (curveDeriv_linearMap (LinearMap.proj (R := ℂ) (φ := fun _ : RowPoint n => W) z)
    (curve_mem (isRationalRep_inflate hρ) a.succ hf')).symm.trans ?_
  refine Eq.trans ?_ (curveDeriv_linearMap
    (LinearMap.proj (R := ℂ) (φ := fun _ : RestrictedPoint (n + 1) => W) z.drop)
    (curve_mem (S := restrictedSpace (n + 1)) hρ a hf))
  refine congrArg curveDeriv (funext fun t => ?_)
  show ρ (dropHom Unit (n + 1) 1 _) (f ((rootSubgroup a.succ t)⁻¹ • z).drop) =
    ρ (rootSubgroup a t) (f ((rootSubgroup a t)⁻¹ • z.drop))
  rw [RowPoint.drop_smul, map_inv, dropHom_rootSubgroup_succ]

end OblomkovRozansky.Markov
