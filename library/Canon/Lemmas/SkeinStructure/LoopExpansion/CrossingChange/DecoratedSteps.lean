/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPrefix

/-!
# Levels with elements inserted above them

A list of levels, each with an element of the algebra on the places of the cut above it, gives the
product on the edges of the elements of the levels and of the inserted ones.  The permutation of
the product is that of the levels alone, and inserted central elements come out of the chords.

## Main definitions

* `SkeinStructure.LoopExpansion.decoratedSteps`: the product.

## Main results

* `SkeinStructure.LoopExpansion.right_decoratedSteps`: its permutation.
* `SkeinStructure.LoopExpansion.steps_eq_decoratedSteps`: levels that are other levels times
  inserted elements.
* `SkeinStructure.LoopExpansion.left_decoratedSteps_mul`: inserted central elements come out.
-/

open StrandChord StrandChord.SlicedPlat
open CompletedChordAlgebra SemidirectProduct
open Kontsevich (Level)
open Kontsevich.Level.Shape

noncomputable section

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ) {N : ℕ}

/-- The product on the edges of levels with elements inserted: with the number `d` of pairs that
have ended above the level `a.1`, the element `a.2 d` sits above it on the places of its cut. -/
def decoratedSteps (N : ℕ) :
    List (Level.Shape × (ℕ → (CompletedChordAlgebra R (Fin N))ˣ)) → List (List Bool) → ℕ →
      Strands R N
  | [], _, _ => 1
  | a :: L, o, d => inl (a.2 d) * a.1.stepEl h N o.headI o.tail.headI d *
      decoratedSteps N L o.tail (a.1.deadBelow d)

/-- The permutation is that of the levels alone. -/
theorem right_decoratedSteps
    (L : List (Level.Shape × (ℕ → (CompletedChordAlgebra R (Fin N))ˣ))) (o : List (List Bool))
    (d : ℕ) :
    (decoratedSteps h N L o d).right = (steps h N (L.map Prod.fst) o d).right := by
  induction L generalizing o d with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, decoratedSteps, steps, mul_right, right_inl, one_mul, ih]

/-- **Levels that are other levels times inserted elements.** If every level `l` has the
permutation and the ended pairs of the level `a.1` and its chords are those of `a.1` below the
element `a.2`, then the product of the levels is that of the others with these elements. -/
theorem steps_eq_decoratedSteps {ls : List Level.Shape}
    {L : List (Level.Shape × (ℕ → (CompletedChordAlgebra R (Fin N))ˣ))}
    (hL : List.Forall₂ (fun l a => ∀ d, l.deadBelow d = a.1.deadBelow d ∧
      (∀ t b, l.stepPerm N t b d = a.1.stepPerm N t b d) ∧
      l.chordsEl h N d = a.2 d * a.1.chordsEl h N d) ls L)
    (o : List (List Bool)) (d : ℕ) :
    steps h N ls o d = decoratedSteps h N L o d := by
  induction hL generalizing o d with
  | nil => rfl
  | cons hla _ ih =>
    obtain ⟨h1, h2, h3⟩ := hla d
    rw [steps, decoratedSteps, stepEl, stepEl, h1, h2, h3, map_mul, ih]
    simp only [mul_assoc]

variable {α : Type*} (s : α → Level.Shape)
  (B S : α → ℕ → (CompletedChordAlgebra R (Fin N))ˣ)

/-- **Central elements come out.** If the elements `S` are central, inserting the products of `B`
and `S` gives the chords with `B` inserted times the elements `S` moved to the top. -/
theorem left_decoratedSteps_mul (hS : ∀ a d, S a d ∈ Subgroup.center _) (L : List α)
    (o : List (List Bool)) (d : ℕ) :
    (decoratedSteps h N (L.map fun a => (s a, fun e => B a e * S a e)) o d).left =
      (decoratedSteps h N (L.map fun a => (s a, B a)) o d).left *
        (List.ofFn fun j : Fin L.length =>
          permAut R (Fin N) (prefixPerm N (L.map s) o d j)
            (S (L.get j) (deadAt (L.map s) d j))).prod := by
  induction L generalizing o d with
  | nil => simp [decoratedSteps]
  | cons a L ih =>
    have hc : ∀ u, S a d * u = u * S a d := fun u => ((Subgroup.mem_center_iff.1 (hS a d)) u).symm
    have hP : ∀ σ, permAut R (Fin N) σ ((List.ofFn fun j : Fin L.length =>
          permAut R (Fin N) (prefixPerm N (L.map s) o.tail ((s a).deadBelow d) j)
            (S (L.get j) (deadAt (L.map s) ((s a).deadBelow d) j))).prod) =
        (List.ofFn fun j : Fin L.length =>
          permAut R (Fin N) (σ * prefixPerm N (L.map s) o.tail ((s a).deadBelow d) j)
            (S (L.get j) (deadAt (L.map s) ((s a).deadBelow d) j))).prod := fun σ => by
      rw [map_list_prod, List.map_ofFn]
      simp only [Function.comp_def, map_mul, MulAut.mul_apply]
    simp only [List.map_cons, decoratedSteps, stepEl, mul_left, mul_right, left_inl, right_inl,
      left_inr, right_inr, map_one, MulAut.one_apply, one_mul, mul_one, map_mul, ih, hP,
      List.length_cons, List.ofFn_succ, List.prod_cons]
    simp only [mul_assoc]
    refine congrArg (B a d * ·) ?_
    rw [hc]
    simp only [mul_assoc]
    refine congrArg _ (congrArg _ ?_)
    simp only [Fin.val_zero, Fin.val_succ, prefixPerm, deadAt]
    refine ((hc _).symm).trans ?_
    simp

end SkeinStructure.LoopExpansion

end
