/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SwitchedSteps

/-!
# The changed crossings on the plat of the changed diagram

A diagram with other kinds of crossings has the plat of the diagram: the same edges, the same
permutation and the same pairs.  So the value at framing zero of a knot diagram is the closure,
along the plat of the changed diagram, of its levels with the bands inserted and one bead.

## Main results

* `SkeinStructure.LoopExpansion.maxima_withPos`, `prefixPerm_mapIdx_withPos`: the plat is kept.
* `SkeinStructure.LoopExpansion.exists_beads_zeroFramedValue_switched_withPos`: the value at framing
  zero on the plat of the changed diagram.
-/

open StrandChord StrandChord.SlicedPlat GradedCompletion
open StrandChord.CompletedChordAlgebra
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape
open ChordDiagram (Space)

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- Levels with other kinds of crossings have the same maxima. -/
theorem numCaps_mapIdx_withPos (ls : List Level.Shape) (c : ℕ → Bool) :
    numCaps (ls.mapIdx fun i l => shapeWithPos (c i) l) = numCaps ls := by
  induction ls generalizing c with
  | nil => rfl
  | cons l ls ih =>
    rw [List.mapIdx_cons]
    cases l with
    | cap t i => exact congrArg (· + 1) (ih fun i => c (i + 1))
    | crossing pos t i => exact ih fun i => c (i + 1)
    | cup t i => exact ih fun i => c (i + 1)
    | move rev t i A B C => exact ih fun i => c (i + 1)

/-- Levels with other kinds of crossings move the edges in the same way. -/
theorem prefixPerm_mapIdx_withPos (N : ℕ) (ls : List Level.Shape) (c : ℕ → Bool)
    (o : List (List Bool)) (d j : ℕ) :
    prefixPerm N (ls.mapIdx fun i l => shapeWithPos (c i) l) o d j = prefixPerm N ls o d j := by
  induction ls generalizing c o d j with
  | nil => rfl
  | cons l ls ih =>
    cases j with
    | zero => rw [prefixPerm_zero, prefixPerm_zero]
    | succ j =>
      rw [List.mapIdx_cons]
      show (shapeWithPos (c 0) l).stepPerm N _ _ d *
          prefixPerm N _ _ ((shapeWithPos (c 0) l).deadBelow d) j =
        l.stepPerm N _ _ d * prefixPerm N ls _ (l.deadBelow d) j
      rw [ih fun i => c (i + 1)]
      cases l <;> rfl

/-- A diagram with other kinds of crossings has the same maxima. -/
theorem maxima_withPos {k : ℕ} (D : ParenthesizedDiagram k) (b : ℕ → Bool) :
    (withPos D b).maxima = D.maxima := by
  unfold ParenthesizedDiagram.maxima
  rw [levels_withPos D b, numCaps_mapIdx_withPos]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The value at framing zero on the plat of the changed diagram.** If the crossings of a knot
diagram join opposite directions, an edge of the changed diagram that runs downwards carries a
bead, beginning with one, with which the levels with the bands inserted give the value at framing
zero of the diagram. -/
theorem exists_beads_zeroFramedValue_switched_withPos (D : ParenthesizedDiagram 1)
    (h : IsAssociator R Φ) (b : ℕ → Bool)
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    (p : Fin 1 → (withPos D b).Strand) (hp : ∀ c, (withPos D b).componentOf (p c) = c)
    {q : Fin (2 * (withPos D b).maxima)} (hq : StrandChord.Plat.isUp q = false) :
    ∃ x : CompletedChordAlgebra R (Fin 1),
      component (ChordAlgebra.degreePart R (Fin 1)) 0 x = 1 ∧
      circleClosure R x =
        framingSeries R (algebraMap ℚ R (-((withPos D b).selfWrithe 0 : ℚ) / 2)) *
          Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0 ∧
      ∀ d, (zeroFramedValue D Φ d : Space R 1) =
        ChordAlgebra.closures R ((withPos D b).isBase_pairBelow p hp).comp
          (StrandChord.Plat.order (withPos D b).platPerm fun c => (withPos D b).pairBelow (p c))
          (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0)) StrandChord.Plat.isUp
            ((decoratedSteps h (2 * (withPos D b).maxima) (switchBands R _ D b)
                (withPos D b).dirs 0).left.val *
              beads (k := 1) (fun _ => q) fun _ => x))) := by
  set p₀ : Fin 1 → D.Strand := fun c => withPosStrand D b (p c)
  have hp₀ : ∀ c, D.componentOf (p₀ c) = c := fun _ => Subsingleton.elim _ _
  have key : ∀ (n : ℕ) (τ : Equiv.Perm (Fin (2 * n))) (f : Fin 1 → Fin n)
      (hf : StrandChord.Plat.IsBase τ f) (q : Fin (2 * n)), n = D.maxima →
      τ = prefixPerm (2 * n) D.levels D.dirs 0 D.levels.length →
      (∀ c, (f c).val = (D.pairBelow (p₀ c)).val) → StrandChord.Plat.isUp q = false →
      ∃ x : CompletedChordAlgebra R (Fin 1),
        component (ChordAlgebra.degreePart R (Fin 1)) 0 x = 1 ∧
        circleClosure R x =
          framingSeries R (algebraMap ℚ R (-((withPos D b).selfWrithe 0 : ℚ) / 2)) *
            Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0 ∧
        ∀ d, (zeroFramedValue D Φ d : Space R 1) =
          ChordAlgebra.closures R hf.comp (StrandChord.Plat.order τ f)
            (component (ChordAlgebra.degreePart R _) d (glue R (fun a => (a, 0))
              StrandChord.Plat.isUp
              ((decoratedSteps h (2 * n) (switchBands R _ D b) D.dirs 0).left.val *
                beads (k := 1) (fun _ => q) fun _ => x))) := by
    rintro n τ f hf q rfl hτ hf₀ hq
    obtain rfl : τ = D.platPerm := hτ
    obtain rfl : f = fun c => D.pairBelow (p₀ c) := funext fun c => Fin.ext (hf₀ c)
    exact exists_beads_zeroFramedValue_switched D h b hopp p₀ hp₀ hq
  have hlen : (withPos D b).levels.length = D.levels.length := by
    rw [levels_withPos D b, List.length_mapIdx]
  have hdead : ∀ j, deadAt (withPos D b).levels 0 j = deadAt D.levels 0 j := fun j => by
    rw [levels_withPos D b, deadAt_mapIdx_withPos]
  have hprefix : ∀ N j, prefixPerm N (withPos D b).levels (withPos D b).dirs 0 j =
      prefixPerm N D.levels D.dirs 0 j := fun N j => by
    rw [dirs_withPos D b, levels_withPos D b, prefixPerm_mapIdx_withPos]
  have hτ : (withPos D b).platPerm =
      prefixPerm (2 * (withPos D b).maxima) D.levels D.dirs 0 D.levels.length := by
    rw [← hlen, ← hprefix]
    rfl
  -- the pair under a point is the same number in both diagrams
  have hpair : ∀ (n : ℕ), n = D.maxima → ∀ (x : Fin (2 * n)) (s : D.Strand),
      x.val = (D.edgePlace s).val →
      (StrandChord.Plat.slot ((prefixPerm (2 * n) D.levels D.dirs 0 D.levels.length).symm
        (prefixPerm (2 * n) D.levels D.dirs 0 s.1.1 x))).val = (D.pairBelow s).val := by
    rintro n rfl x s hx
    obtain rfl : x = D.edgePlace s := Fin.ext hx
    rfl
  obtain ⟨x, hx0, hx, hval⟩ := key _ _ _ ((withPos D b).isBase_pairBelow p hp) q
    (maxima_withPos D b) hτ (fun c => by
      rw [← hpair _ (maxima_withPos D b) ((withPos D b).edgePlace (p c)) (p₀ c) (by
        change 2 * deadAt _ 0 _ + _ = 2 * deadAt _ 0 _ + _
        rw [hdead]
        rfl)]
      unfold ParenthesizedDiagram.pairBelow ParenthesizedDiagram.edge ParenthesizedDiagram.toTop
      rw [hτ, hprefix]
      rfl) hq
  exact ⟨x, hx0, hx, fun d => by rw [dirs_withPos D b]; exact hval d⟩

end SkeinStructure.LoopExpansion

end
