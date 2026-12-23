import Canon.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.Dehornoy.SignFunction

/-!
# Artin's action on words

`Braid.artinEndomorphism i` acts on the free group of finite rank. `Braid.artinLetterWord (i, true)`
describes the same map letter by letter, on words in infinitely many generators. For the letter
`(i, false)` it describes the inverse.

## Main results

* `SharedLemmasB.mk_flatMap_artinLetterWord_true`: the map on words.
* `SharedLemmasB.mk_flatMap_artinLetterWord_false`: its inverse on words.
-/

open FreeGroup

namespace SharedLemmasB

variable {n : ℕ}

/-- A word in the generators of the free group of rank `n`, with the numbers of the generators. -/
theorem map_val_mk (L : List (Fin n × Bool)) :
    FreeGroup.map Fin.val (FreeGroup.mk L) = FreeGroup.mk (L.map (Prod.map Fin.val id)) := by
  rw [FreeGroup.map.mk]
  rfl

/-- On the free group of rank `n` the automorphism of a braid letter is Artin's endomorphism. -/
theorem map_val_artinEndomorphism (i : Fin (n - 1)) (g : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (Braid.artinEndomorphism i g) =
      Braid.artinLetter (i, true) (FreeGroup.map Fin.val g) := by
  have key : ∀ a b : Fin n, a ≠ b → (FreeGroup.map Fin.val).comp (artinHom a b) =
      (artinHom (a : ℕ) b).comp (FreeGroup.map Fin.val) := fun a b hab => by
    have hab' := Fin.val_ne_of_ne hab
    ext j
    simp only [MonoidHom.comp_apply, FreeGroup.map.of]
    rcases eq_or_ne j a with rfl | h1
    · simp
    · rcases eq_or_ne j b with rfl | h2
      · rw [artinHom_of_right hab, artinHom_of_right hab', FreeGroup.map.of]
      · rw [artinHom_of_ne h1 h2, artinHom_of_ne (Fin.val_ne_of_ne h1) (Fin.val_ne_of_ne h2),
          FreeGroup.map.of]
  exact DFunLike.congr_fun (key _ _ (by simp)) g

/-- **Artin's endomorphism on words.** The image of a word under `Braid.artinEndomorphism i` is
represented by the word in which every letter is replaced as `Braid.artinLetterWord (i, true)`
says. -/
theorem mk_flatMap_artinLetterWord_true (i : Fin (n - 1)) (L : List (Fin n × Bool)) :
    FreeGroup.mk ((L.map (Prod.map Fin.val id)).flatMap (Braid.artinLetterWord (i, true))) =
      FreeGroup.map Fin.val (Braid.artinEndomorphism i (FreeGroup.mk L)) := by
  rw [map_val_artinEndomorphism, map_val_mk]
  exact Braid.mk_artinWordStep _ _

/-- The letter `(i, false)` gives the inverse of Artin's endomorphism. -/
theorem mk_flatMap_artinLetterWord_false (i : Fin (n - 1)) {L L' : List (Fin n × Bool)}
    (h : Braid.artinEndomorphism i (FreeGroup.mk L) = FreeGroup.mk L') :
    FreeGroup.mk ((L'.map (Prod.map Fin.val id)).flatMap (Braid.artinLetterWord (i, false))) =
      FreeGroup.map Fin.val (FreeGroup.mk L) := by
  refine (Braid.mk_artinWordStep _ _).trans ?_
  rw [← map_val_mk, ← h, map_val_artinEndomorphism]
  exact MulAut.inv_apply_self _ _ _

end SharedLemmasB
