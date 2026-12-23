import Canon.Lemmas.Tangle.Higher.Colimit.EquivalencePlacedTuple
import Canon.Lemmas.Tangle.Higher.Colimit.Place.Tang

/-!
# The placed family of tangles is placed for its tuple

## Main results

* `HigherTangle.Bridge.isPlaced_placeTang`.
-/

namespace HigherTangle.Bridge

open HigherBord HigherCat InfinityCat

variable {M k l r q : ℕ} {K : Fin (M + k) → SimplexCategory} {p : LevelTuple K l}

/-- **The placed family of tangles of a tuple is placed for it.** -/
theorem isPlaced_placeTang (hp : IsBoundedTuple r p)
    (hK : ∀ i : Fin M, q ≤ (i : ℕ) → (K (Fin.castAdd k i)).len = 1) (hqr : q + r ≤ M)
    (hkq : k ≤ q) :
    IsPlaced q r hkq ((Nat.le_add_right q r).trans hqr) (placeTang hp hK hqr hkq) p :=
  isPlaced_of_placePoint hp hkq _ (placeTang hp hK hqr hkq) (placeTang_I hp hK hqr hkq)
    (placeTang_M hp hK hqr hkq) (placeFrame hp hK hqr)
    (fun _ _ hz t ht => placeFrame_apply hp hK hqr t hz ht.symm)
    fun t s => complPath_placeTang hp hK hqr hkq t _
      (fun _ _ hz e => placeFrame_apply hp hK hqr t hz e) s

end HigherTangle.Bridge
