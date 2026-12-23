import Canon.Lemmas.Soergel.Yified.Lefschetz.ClassEquiv
import Canon.Lemmas.Soergel.Yified.Lefschetz.CrossingLefschetz
import Canon.Lemmas.Soergel.Yified.Lefschetz.Rotation
import Canon.Lemmas.Soergel.Yified.Lefschetz.SplitStrand
import Canon.Lemmas.Soergel.Yified.Lefschetz.Stabilisation
import Canon.Lemmas.Soergel.Yified.Lefschetz.WordInduction

/-!
# The Lefschetz property for every braid word

The property depends only on the braid, is invariant under rotation, passes to split strands and
stabilisations and between the two signs of a crossing, so every word has it.

## Main results

* `Soergel.isLefschetz_rouquierAction`.
-/

noncomputable section

namespace Soergel

/-- **The second tautological operators of every braid word are Lefschetz.** -/
theorem isLefschetz_rouquierAction (k : Type) [Field k] [CharZero k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) : (rouquierAction k n w).IsLefschetz :=
  Braid.word_induction (P := fun n w => (rouquierAction k n w).IsLefschetz)
    isLefschetz_rouquierAction_nil
    (fun _ w w' h hw => isLefschetz_rouquierAction_of_mk_eq w w' h hw)
    (fun _ a w h => isLefschetz_rouquierAction_rotate a w h)
    (fun _ i e w h h' => isLefschetz_rouquierAction_skein i e w h h')
    (fun n w h => isLefschetz_rouquierAction_add n w h)
    (fun n hn w e h => isLefschetz_rouquierAction_stabilisation n hn w e h) n w

end Soergel
