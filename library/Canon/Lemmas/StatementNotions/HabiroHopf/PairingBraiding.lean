/-
The pairing of a Habiro Hopf algebra is not symmetric.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Carried
import Canon.Lemmas.StatementNotions.HabiroHopf.Pairs

/-!
# The pairing of a Habiro Hopf algebra is not symmetric

The braiding changes the pairing of the pairs of elements of the symmetric group on three letters,
so it changes the pairing of the generating Habiro Hopf algebra.

## Main results

* `StatementNotions.braiding_pairPairing_ne`: the pairing of the pairs.
* `StatementNotions.FreeHabiroHopfCat.braiding_pairing_ne`: the pairing of the generating Habiro Hopf
  algebra.
-/

open CategoryTheory MonoidalCategory CrossedSetRel BPHopfObj.Transfer

namespace StatementNotions

/-- If the pairing did not change under the braiding, the second entry of a pair would be the
conjugate of the inverse of another one. -/
theorem eq_conj_of_braiding_pairPairing {G : Type} [Group G]
    (h : (β_ (pairs G) (pairs G)).hom ≫ pairPairing = pairPairing) {a b c d k : G}
    (hc : c = b * a * b⁻¹ * a⁻¹ * b⁻¹) (hd : d = b * a⁻¹ * b⁻¹) (hk : k = b * a * b⁻¹ * a⁻¹) :
    b = k * d * k⁻¹ * (k * c * k⁻¹)⁻¹ * (k * d * k⁻¹)⁻¹ := by
  have e := congrArg (fun r => r.rel ((a, b), (c, d)) PUnit.unit) h
  obtain ⟨_, rfl, -, h'⟩ := (iff_of_eq e).2 ⟨hc, hd⟩
  exact hk ▸ h'

/-- The pairing of the pairs of elements of the symmetric group on three letters is not
symmetric. -/
theorem braiding_pairPairing_ne :
    (β_ (pairs (Equiv.Perm (Fin 3))) (pairs _)).hom ≫ pairPairing ≠ pairPairing := fun h =>
  absurd (eq_conj_of_braiding_pairPairing h (a := Equiv.swap 0 1) (b := Equiv.swap 1 2)
    (c := Equiv.swap 0 1) (d := Equiv.swap 0 2) (k := Equiv.swap 0 1 * Equiv.swap 1 2) (by decide)
    (by decide) (by decide)) (by decide)

/-- The pairing of the generating Habiro Hopf algebra is not symmetric. -/
theorem FreeHabiroHopfCat.braiding_pairing_ne :
    (β_ gen gen).hom ≫ habiroHopfObj.pairing ≠ habiroHopfObj.pairing := fun h =>
  have k := (carriesHabiro_liftOfInterp (pairHabiro (Equiv.Perm (Fin 3)))).pairing
  braiding_pairPairing_ne (Sq.eq _ (Sq.comp _ (Sq.braiding _) k) k h)

end StatementNotions
