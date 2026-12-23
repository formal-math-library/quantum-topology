/-
The framed integral of a diagram on its edges, split at a ring round a bundle.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramPlat
import Canon.Lemmas.SkeinStructure.LoopExpansion.Ring.RingBundleLeft

/-!
# The integral of a diagram with a ring round a bundle

With framing, the integral of a diagram is the closure, along the closed curves of its plat, of
the chords of its levels on the edges.  When the levels are those of a ring round a bundle between
two runs, these chords are the product of those of the run above, the element of a ring round one
strand cabled with the bundle, and those of the run below.

* `SkeinStructure.LoopExpansion.combinatorialIntegral_eq_closures_steps`: the integral on edges.
* `SkeinStructure.LoopExpansion.steps_append_ringBundleLeft`: the chords split at the ring.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra SemidirectProduct
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape

namespace SkeinStructure.LoopExpansion

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The framed integral on the edges.**  In every degree the integral of a diagram is the
closure along the closed curves of its plat of the chords of its levels on the edges. -/
theorem combinatorialIntegral_eq_closures_steps {k : ℕ} (D : ParenthesizedDiagram k)
    (h : IsAssociator R Φ) (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) (d : ℕ) :
    (D.combinatorialIntegral Φ d : ChordDiagram.Space R k) =
      ChordAlgebra.closures R (D.isBase_pairBelow p hp).comp
        (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c))
        (GradedCompletion.component (ChordAlgebra.degreePart R _) d
          (glue R (fun a => (a, 0)) StrandChord.Plat.isUp
            (steps h (2 * D.maxima) D.levels D.dirs 0).left.val)) := by
  show ChordAlgebra.closures R D.componentOf D.strandsAlong
    (GradedCompletion.component _ d (glue R (fun s => (s, 0)) (fun s => D.isUp s.1) _)) = _
  rw [component_glue, ← D.closures_glue_edge R p hp, component_glue, ← D.glue_edgePiece_levels h,
    component_glue]

/-- **The chords split at a ring**: the run above, the permutation of the maximum, the cabled
element of a ring round one strand, the permutation of the minimum, and the run below. -/
theorem steps_append_ringBundleLeft (h : IsAssociator R Φ) (N : ℕ) (up down : List Level.Shape)
    (pos : Bool) (P t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) (o : List (List Bool))
    (d : ℕ) (hN : 2 * deadAt up d up.length + t.length + P.length + 1 ≤ N) :
    steps h N (up ++ (ringBundleLeftShapes pos P t i hi ++ down)) o d =
      steps h N up o d *
        (inr (stepPerm N (.cap (graftLeaf (.of () * P) t i) i
            (hi := leaf_lt_leftRingTree P t hi)) (o.drop up.length).headI
            (o.drop up.length).tail.headI (deadAt up d up.length)) *
          inl (pullU R (fun c => (cable N (2 * deadAt up d up.length + i)
              (2 * deadAt up d up.length + i + 1) (2 * deadAt up d up.length + i + 2)
              (2 * deadAt up d up.length + i + 2 + P.length) c).bind ![some 2, some 1, some 0])
            (ringElement h pos)) *
          inr (stepPerm N (.cup (graftLeaf (.of () * P) t i) i
            (hi := leaf_lt_leftRingTree P t hi))
            ((o.drop up.length).tail.drop (ringBundleLeftMiddle pos P t i hi).length).headI
            ((o.drop up.length).tail.drop (ringBundleLeftMiddle pos P t i hi).length).tail.headI
            (deadAt up d up.length))) *
        steps h N down
          ((o.drop up.length).drop (ringBundleLeftShapes pos P t i hi).length)
          (deadAt up d up.length + 1) := by
  have hdead : deadAt (ringBundleLeftShapes pos P t i hi) (deadAt up d up.length)
      (ringBundleLeftShapes pos P t i hi).length = deadAt up d up.length + 1 := by
    generalize deadAt up d up.length = e
    have hm := fun l hl => deadBelow_of_mem_ringBundleLeftMiddle pos e P t i hi l hl
    unfold ringBundleLeftShapes
    generalize ringBundleLeftMiddle pos P t i hi = m at hm
    show deadAt _ e (List.length _ + 1) = _
    rw [show ∀ (a : Level.Shape) (l : List Level.Shape) (j : ℕ),
      deadAt (a :: l) e (j + 1) = deadAt l (a.deadBelow e) j from fun _ _ _ => rfl]
    induction m with
    | nil => rfl
    | cons a m ih =>
      show deadAt (m ++ _) (a.deadBelow e) _ = _
      rw [hm a List.mem_cons_self]
      exact ih fun l hl => hm l (List.mem_cons_of_mem _ hl)
  rw [steps_append, steps_append, hdead, ← mul_assoc]
  refine congrArg (· * _) (congrArg (_ * ·) ?_)
  rw [ringBundleLeftShapes, steps, steps_append,
    show (Level.Shape.cap (graftLeaf (.of () * P) t i) i
      (hi := leaf_lt_leftRingTree P t hi)).deadBelow (deadAt up d up.length) =
        deadAt up d up.length from rfl,
    steps_ringBundleLeftMiddle h pos P t i hi _ _ hN,
    deadAt_eq_self (deadBelow_of_mem_ringBundleLeftMiddle pos _ P t i hi)]
  simp only [steps, stepEl, chordsEl, map_one, one_mul, mul_one, mul_assoc]

end SkeinStructure.LoopExpansion
