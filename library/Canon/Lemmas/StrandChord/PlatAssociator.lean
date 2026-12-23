/-
The plat closure of a braid word does not depend on the associator.
-/
import Canon.Lemmas.StrandChord.PlatClosure
import Canon.Lemmas.StrandChord.PlatTwist

/-!
# The plat closure of a braid word does not depend on the associator

The closing map of a plat has a cap on the two strands at every top pair and a cup on the two
strands from every bottom pair (`Plat.hasCap_kappaC`, `Plat.hasCup_kappaC`), and the permutation
of a plat keeps the parity of the places.  So the closing map does not see the twist by which
the braid group representations of two associators differ
(`StrandChord.map_left_braidRep_eq_of_hasCap_of_hasCup`): the plat closure `Plat.comb` of a
braid word is the same for all associators (`Plat.comb_eq`).
-/

namespace StrandChord

namespace Plat

open CompletedChordAlgebra Braid BraidGroup

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n k : ℕ} {Φ Φ' : CompletedChordAlgebra R (Fin 3)}

/-- **The plat closure of a braid word does not depend on the associator.** -/
theorem comb_eq (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ')
    (W : List (Fin (2 * n - 1) × Bool)) (f : Fin k → Fin n) : comb hΦ' W f = comb hΦ W f := by
  unfold comb
  by_cases hf : IsBase (toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f
  · refine map_left_braidRep_eq_of_hasCap_of_hasCup _ hΦ hΦ' _ (fun u y hu hy => ?_)
      (fun u y hu hy => ?_) hf.parity
    · have h := hasCap_kappaC R (toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f
        (slot u)
      rwa [even_slot hu, show odd (slot u) = y from
        Fin.ext (by simp only [val_odd, val_slot]; omega)] at h
    · have h := hasCup_kappaC R (toPerm (2 * n) (BraidGroup.mk (2 * n) (FreeGroup.mk W))) f
        (slot u)
      rwa [even_slot hu, show odd (slot u) = y from
        Fin.ext (by simp only [val_odd, val_slot]; omega)] at h
  · rw [kappaC_of_not_isBase R hf]
    rfl

end Plat

end StrandChord
