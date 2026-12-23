/-
Crossings in the skein algebras of oriented tangles, with more straight strands on their right.
-/
import Canon.Homfly.MarkovTrace.Statements.TangleAlgebra
import Canon.Lemmas.MixedLemmas.HomflyTangle.StrandBeside

/-!
# Adding strands to crossings

The maps that add straight strands on the right of the oriented tangles keep the numbers of the
crossings of neighbours.

## Main results

* `MixedLemmas.incl_ofBraid_σ`: crossings and more strands.
-/

open CategoryTheory MonoidalCategory BraidRep CategoryTheory.Semisimple MixedLemmas.Homfly

universe w

namespace MixedLemmas

variable {R : Type w} [CommRing R] (x v : Rˣ) (z : R)

/-- The class of a tangle goes to the class of this tangle beside one more straight strand. -/
theorem addStrand_ofTangle {n : ℕ} (T : End (upRow n)) :
    TangleAlgebra.addStrand x v z n (TangleAlgebra.ofTangle x v z T) =
      TangleAlgebra.ofTangle x v z (TangleAlgebra.strandBeside n T) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans
    (congrArg (RingQuot.mkAlgHom R _) (MonoidAlgebra.mapDomain_single ..))

/-- A crossing beside one more straight strand. -/
theorem addStrand_ofBraid_σ {n : ℕ} (i : Fin (n - 1)) :
    TangleAlgebra.addStrand x v z n (TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) =
      TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ (Fin.castLE (by omega) i)) := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    refine (addStrand_ofTangle x v z _).trans (congrArg (TangleAlgebra.ofTangle x v z) ?_)
    change (tensorPowSuccIso up (n + 1)).hom ≫ (rep up (n + 1) (Braid.BraidGroup.σ i)).hom ▷ up ≫
      (tensorPowSuccIso up (n + 1)).inv = (rep up (n + 2) _).hom
    rw [rep_σ, gen_whiskerRight, Iso.hom_inv_id_assoc]
    exact (congrArg Iso.hom (rep_σ up (n + 1) i.castSucc)).symm

/-- **Crossings and more strands.**  The map that adds straight strands on the right keeps the
number of a crossing of neighbours. -/
theorem incl_ofBraid_σ {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    TangleAlgebra.incl x v z h (TangleAlgebra.ofBraid x v z (Braid.BraidGroup.σ i)) =
      TangleAlgebra.ofBraid x v z
        (Braid.BraidGroup.σ (Fin.castLE (Nat.sub_le_sub_right h 1) i)) := by
  induction h with
  | refl => rw [TangleAlgebra.incl_self]; rfl
  | step h ih =>
    rw [TangleAlgebra.incl_succ x v z h, AlgHom.comp_apply, ih, addStrand_ofBraid_σ]
    rfl

end MixedLemmas
