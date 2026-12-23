/-
The two folds of an associator cabled along its first strand are inverse to each other.
-/
import Canon.Lemmas.StrandChord.ZigzagFold
import Canon.Lemmas.StrandChord.GluePush

/-!
# The folds `κ` and `κ'` of a cabled associator

The elements `κ = foldKappa Φ` and `κ' = foldKappa' Φ` on two strands are glued from
`Φ^{z,y,(au)}` and from `Φ^{(au),y,z}`, with the strands `z`, `y` turned and glued on top of the
strands `a`, `u` for `κ` and below them for `κ'`.  For an associator they are inverse to each
other.  Indeed the strands `a`, `u` are the two copies of the first strand of `Φ`, one in each
glued strand, so that they may be pushed from the top to the bottom
(`CompletedChordAlgebra.glue_pull_eq_of_first_of_last`): `κ'` is also the gluing of `κ` applied
to `Φ^{(au),y,z}`.  That gluing reverses products of cabled elements
(`StrandChord.glue_capFold_pull_mul`), and `Φ^{z,y,(au)}` is the inverse of `Φ^{(au),y,z}`.

* `StrandChord.foldKappa'_mul_foldKappa`: `κ' * κ = 1`.
-/

namespace StrandChord

open CompletedChordAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- `κ' * κ = 1`: the two folds of an associator cabled along its first strand are inverse to
each other.  Pushing the cabled strand from the top to the bottom turns the gluing of `κ'` into
the gluing of `κ`, which reverses products, and `Φ^{2,1,0} * Φ = 1`. -/
theorem foldKappa'_mul_foldKappa (h : IsAssociator R Φ) : foldKappa' Φ * foldKappa Φ = 1 := by
  have hpush : foldKappa' Φ =
      glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
        (pull R ![some 0, some 0, some 1, some 2] Φ) := by
    unfold foldKappa'
    exact (glue_pull_eq_of_first_of_last R
      (p := ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)])
      (p' := ![((0 : Fin 2), 1), (1, 1), (1, 0), (0, 0)]) (r := ![false, false, true, true])
      (f := ![some 0, some 0, some 1, some 2]) (j := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) Φ).symm
  have hfun : (![some 2, some 2, some 1, some 0] : Fin 4 → Option (Fin 3)) = fun c =>
      ((![some 0, some 0, some 1, some 2] : Fin 4 → Option (Fin 3)) c).bind fun a =>
        some ((Equiv.swap (0 : Fin 3) 2).symm a) := by decide
  have hinv : pull R ![some 2, some 2, some 1, some 0] Φ =
      pull R ![some 0, some 0, some 1, some 2] (permute R (Equiv.swap 0 2) Φ) := by
    rw [hfun]
    exact (pull_pull R (fun a => some ((Equiv.swap (0 : Fin 3) 2).symm a))
      ![some 0, some 0, some 1, some 2] Φ).symm
  have hmul := glue_capFold_pull_mul (R := R) (![some 0, some 0, some 1, some 2] :
    Fin 4 → Option (Fin 3)) 0 rfl rfl (by decide) (by decide) (permute R (Equiv.swap 0 2) Φ) Φ
  have hone : glue R ![((0 : Fin 2), 0), (1, 0), (1, 1), (0, 1)] ![false, false, true, true]
      (1 : CompletedChordAlgebra R (Fin 4)) = 1 := glue_one (by decide) _
  rw [hpush]
  unfold foldKappa
  rw [hinv, ← hmul, h.permute_mul, map_one, hone]

end StrandChord
