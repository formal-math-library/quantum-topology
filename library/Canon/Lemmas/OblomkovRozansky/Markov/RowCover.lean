/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.FreeHilbertFibreChart
import Canon.Lemmas.OblomkovRozansky.Markov.RowTranslations

/-!
# The two covers of the row space

The row space has the cover by the chart minors of its triple and, pulled back, that of the space
of rank `n + 1`.  A chart of rank `n + 2` is a chart of rank `n + 1` with one more word; its minor is
the minor of that chart times a minor which is a polynomial in the free entries over the functions
of rank `n + 1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.rowCover n`, `OblomkovRozansky.Markov.rowBaseCover n`: the covers.
* `OblomkovRozansky.Markov.memberPolynomial l w`: the minor of a word in front of a tuple.

## Main results

* `OblomkovRozansky.Markov.rowCover_fn_eq`: the minors of the row space as polynomials.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor evalAt)

variable {n : ℕ}

variable (n) in
/-- The cover of the row space by the chart minors of the triple. -/
def rowCover : (rowSpace n).CoverFamily (ChartIndex (n + 2)) where
  fn w := ⟨fun z => evalAt z.1.1 (chartFunction w), ⟨triple_mem_rowRing (chartFunction w).2,
    fun g z => by rw [show ((g, 1, 1) : EquivGroup Unit (n + 2) 1) = 1 from rfl, one_smul]⟩,
    fun r t z => by
      show evalAt (rootSubgroup r t • z.1.1) (chartMinor (ofLex w.1)) = _
      rw [evalAt_smul_chartMinor, chartWeight_rootSubgroup, one_mul]⟩
  weight := (closureCover (n + 2)).weight
  fn_smul w s z := by
    show evalAt ((torusIncl Unit (n + 2) 1 s)⁻¹ • z.1.1) (chartMinor (ofLex w.1)) = _
    have e : ((closureCover (n + 2)).weight w s : ℂ) =
        coverWeight {w} (torusIncl Unit (n + 2) 1 s)⁻¹ := by
      rw [coe_closureCover_weight, inv_eq_of_mul_eq_one_right (coverWeight_mul_inv {w} _)]
    rw [evalAt_smul_chartMinor, e, coverWeight, Finset.prod_singleton]

/-- Forgetting the first entry of the torus. -/
def dropScaled (n : ℕ) : ScaledTorus (n + 2) 1 →* ScaledTorus (n + 1) 1 where
  toFun s := (fun k i => s.1 k i.succ, s.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem dropHom_torusIncl (s : ScaledTorus (n + 2) 1) :
    dropHom Unit (n + 1) 1 (torusIncl Unit (n + 2) 1 s) =
      torusIncl Unit (n + 1) 1 (dropScaled n s) :=
  dropHom_strongIncl (G := Unit) ((1, s.1, s.2) : StrongGroup Unit (n + 2) 1)

variable (n) in
/-- The cover of the restricted space of rank `n + 1` pulled back to the row space. -/
def rowBaseCover : (rowSpace n).CoverFamily (ChartIndex (n + 1)) where
  fn w := ⟨fun z => ((closureCover (n + 1)).fn w).1 z.drop,
    ⟨comp_drop_mem ((closureCover (n + 1)).fn w).2.1.1, fun g z => by
      rw [show ((g, 1, 1) : EquivGroup Unit (n + 2) 1) = 1 from rfl, one_smul]⟩,
    fun r t z => by
      show ((closureCover (n + 1)).fn w).1 (rootSubgroup r t • z).drop = _
      rw [RowPoint.drop_smul]
      by_cases hr : r.row = 0
      · rw [dropHom_rootSubgroup_zero hr, one_smul]
      · obtain ⟨a, rfl⟩ := Root.exists_succ_eq hr
        rw [dropHom_rootSubgroup_succ]
        exact ((closureCover (n + 1)).fn w).2.2 a t z.drop⟩
  weight w := ((closureCover (n + 1)).weight w).comp (dropScaled n)
  fn_smul w s z := by
    show ((closureCover (n + 1)).fn w).1 ((torusIncl Unit (n + 2) 1 s)⁻¹ • z).drop = _
    rw [RowPoint.drop_smul, map_inv, dropHom_torusIncl]
    exact (closureCover (n + 1)).fn_smul w (dropScaled n s) z.drop

theorem rowBaseCover_fn_eq (w : ChartIndex (n + 1)) :
    ((rowBaseCover n).fn w).1 =
      (rowPolynomial n (C ⟨_, ((closureCover (n + 1)).fn w).2.1.1⟩)).1 := by
  rw [rowPolynomial_C]
  rfl

/-- The minor of a word in front of a tuple, as a polynomial in the free entries. -/
def memberPolynomial (l : List (Fin 2)) (w : Fin (n + 1) → List (Fin 2)) :
    MvPolynomial (RowIndex n) (restrictedRing (n + 1)) :=
  (wordMatrix
    (extendFamily (fun a => (baseFamily n a).map C) (C ∘ baseCorner n)
      (universalRow (restrictedRing (n + 1)) (Fin 2) (n + 1)))
    (extendVec (C ∘ baseVec n) (universalRow (restrictedRing (n + 1)) (Fin 2) (n + 1)))
    (Fin.cons l w)).det

/-- A map of rings carries the determinant of a word matrix to that of the mapped one. -/
theorem map_det_wordMatrix {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} {m : ℕ}
    (f : R →+* S) (Z : ι → Matrix (Fin m) (Fin m) R) (v : Fin m → R) (w : Fin m → List ι) :
    f (wordMatrix Z v w).det = (wordMatrix (fun a => (Z a).map f) (f ∘ v) w).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, wordMatrix_map]

/-- The values of the minor of a word in front of a tuple. -/
theorem rowPolynomial_memberPolynomial (l : List (Fin 2)) (w : Fin (n + 1) → List (Fin 2))
    (z : RowPoint n) :
    (rowPolynomial n (memberPolynomial l w)).1 z =
      (wordMatrix z.1.1.pair z.1.1.v (Fin.cons l w)).det := by
  obtain ⟨⟨b, c⟩, rfl⟩ := (rowPointEquiv n).symm.surjective z
  have hd : ((rowPointEquiv n).symm (b, c)).drop = b :=
    congrArg Prod.fst ((rowPointEquiv n).apply_symm_apply (b, c))
  have hc : ((rowPointEquiv n).symm (b, c)).entries = c :=
    congrArg Prod.snd ((rowPointEquiv n).apply_symm_apply (b, c))
  rw [rowPolynomial_apply, hd, hc]
  show eval₂Hom (baseEval n b).toRingHom c (memberPolynomial l w) = _
  unfold memberPolynomial
  set ψ : MvPolynomial (RowIndex n) (restrictedRing (n + 1)) →+* ℂ :=
    eval₂Hom (baseEval n b).toRingHom c with hψ
  refine (map_det_wordMatrix (R := MvPolynomial (RowIndex n) (restrictedRing (n + 1))) (S := ℂ)
    ψ _ _ _).trans (congrArg Matrix.det ?_)
  rw [hψ]
  show _ = wordMatrix (rowTriple b c).pair (rowTriple b c).v _
  congr 1
  · funext a
    ext i k
    induction i using Fin.cases <;> induction k using Fin.cases <;> fin_cases a <;>
      simp [extendFamily, universalRow, baseFamily, baseCorner, baseEval, rowTriple,
        cornerPair, FreeTriple.pair]
  · funext i
    induction i using Fin.cases <;>
      simp [extendVec, universalRow, baseVec, baseEval, rowTriple]

/-- A chart of rank `n + 2` is one of rank `n + 1` with one more word. -/
theorem exists_chart_eq_cons (w : ChartIndex (n + 2)) :
    ∃ (w' : ChartIndex (n + 1)) (a : Fin 2) (j : Fin (n + 1)),
      ofLex w.1 = Fin.cons (a :: ofLex w'.1 j) (ofLex w'.1) := by
  obtain ⟨⟨⟨a, j⟩, w', hw'⟩, h⟩ := w.2
  exact ⟨⟨toLex w', hw'⟩, a, j, h.symm⟩

/-- **The minors of the row space as polynomials.** -/
theorem rowCover_fn_eq {w : ChartIndex (n + 2)} {w' : ChartIndex (n + 1)} {l : List (Fin 2)}
    (h : ofLex w.1 = Fin.cons l (ofLex w'.1)) :
    ((rowCover n).fn w).1 = (rowPolynomial n (C ⟨_, ((closureCover (n + 1)).fn w').2.1.1⟩ *
      memberPolynomial l (ofLex w'.1))).1 := by
  funext z
  rw [map_mul, Subalgebra.coe_mul, Pi.mul_apply, ← rowBaseCover_fn_eq,
    rowPolynomial_memberPolynomial]
  show evalAt z.1.1 (chartMinor (ofLex w.1)) = ((closureCover (n + 1)).fn w').1 z.drop * _
  rw [closureCover_fn_apply, evalAt_chartMinor, evalAt_chartMinor, h,
    cornerMinors_wordMatrix_cons fun a i => z.1.1.blockTriangular_pair a (Fin.succ_pos i),
    mul_comm]
  rw [show dropFirst z.1.1.pair = z.drop.triple.pair from funext fun a => by fin_cases a <;> rfl]
  rfl

end OblomkovRozansky.Markov
