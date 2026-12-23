import Canon.Lemmas.Soergel.TwistedCoordinates
import Canon.Lemmas.Soergel.Invariance

/-!
# Rouquier's relations for towers of models of crossings

The towers `Soergel.BimoduleComplex.tower w R` of the models of the crossings of a word `w` over
the bimodule `R = k[x_1, …, x_n]` satisfy the relations of the braid group up to homotopy
equivalence of complexes of graded bimodules: two crossings of opposite signs of the same two
strands cancel, and three crossings of one sign of three neighbouring strands satisfy the braid
relation.  These are the explicit homotopy equivalences of `Canon.Lemmas.Soergel.Relations`
and, for the braid relation between the models of the other sign, the invariance of the Rouquier
complex of a braid word.

## Main results

* `Soergel.htpyEquiv_tower_cancel`: a crossing and the crossing of the opposite sign cancel.
* `Soergel.htpyEquiv_tower_braid`: the braid relation for three crossings of one sign.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Two crossings of opposite signs of the strands `i`, `j`, one after the other, cancel up to
homotopy equivalence. -/
theorem htpyEquiv_tower_cancel (s s' : Bool) (hs : s ≠ s') (i j : Fin n) (hij : i ≠ j) :
    HtpyEquiv (tower [(i, j, s), (i, j, s')] (regular k n)) (regular k n) := by
  cases s <;> cases s'
  · exact absurd rfl hs
  · exact htpyEquiv_Fm_Fp_regular i j hij
  · exact htpyEquiv_Fp_Fm_regular i j hij
  · exact absurd rfl hs

/-- The braid relation for the models `Fp` of three crossings of any three different strands. -/
theorem htpyEquiv_tower_braid_false (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    HtpyEquiv (tower [(i, j, false), (j, l, false), (i, j, false)] (regular k n))
      (tower [(j, l, false), (i, j, false), (j, l, false)] (regular k n)) :=
  htpyEquiv_Fp_braid i j l hij hil hjl

/-- The inverses of two neighbouring generators of the braid group satisfy the braid relation. -/
theorem mk_inv_braid (a b : Fin (n - 1)) (hab : a.val + 1 = b.val) :
    Braid.BraidGroup.mk n (FreeGroup.mk [(a, false), (b, false), (a, false)]) =
      Braid.BraidGroup.mk n (FreeGroup.mk [(b, false), (a, false), (b, false)]) := by
  have h1 : ∀ c d : Fin (n - 1), FreeGroup.mk [(c, false), (d, false), (c, false)] =
      (FreeGroup.of c * FreeGroup.of d * FreeGroup.of c)⁻¹ := fun c d => rfl
  rw [h1, h1, map_inv, map_inv, map_mul, map_mul, map_mul, map_mul, Braid.BraidGroup.mk_of,
    Braid.BraidGroup.mk_of, Braid.BraidGroup.σ_braid hab]

/-- The braid relation for the models `Fm` of three crossings of three neighbouring strands. -/
theorem htpyEquiv_tower_braid_true (a b : Fin (n - 1)) (hab : a.val + 1 = b.val) :
    HtpyEquiv
      (tower [(lo n a, hi n a, true), (lo n b, hi n b, true), (lo n a, hi n a, true)]
        (regular k n))
      (tower [(lo n b, hi n b, true), (lo n a, hi n a, true), (lo n b, hi n b, true)]
        (regular k n)) := by
  have e := rouquierEH_htpyEquiv_of_mk_eq k n _ _ (mk_inv_braid a b hab)
  have e1 : ∀ c d : Fin (n - 1), HtpyEquiv (rouquierEH k n [(c, false), (d, false), (c, false)])
      (tower [(lo n c, hi n c, true), (lo n d, hi n d, true), (lo n c, hi n c, true)]
        (regular k n)) := fun c d =>
    htpyEquiv_negativeEH_tensor_of c (htpyEquiv_negativeEH_tensor_of d
      (htpyEquiv_negativeEH_tensor_of c (HtpyEquiv.refl _)))
  exact ((e1 a b).symm.trans e).trans (e1 b a)

/-- **The braid relation for towers.**  For three neighbouring strands `i`, `j`, `l`, the towers
of the models of the crossings of `(i, j)`, `(j, l)`, `(i, j)` and of `(j, l)`, `(i, j)`,
`(j, l)`, all of one sign, are homotopy equivalent. -/
theorem htpyEquiv_tower_braid (s : Bool) (i j l : Fin n) (hij : i.val + 1 = j.val)
    (hjl : j.val + 1 = l.val) :
    HtpyEquiv (tower [(i, j, s), (j, l, s), (i, j, s)] (regular k n))
      (tower [(j, l, s), (i, j, s), (j, l, s)] (regular k n)) := by
  cases s
  · exact htpyEquiv_tower_braid_false i j l (fun h => by rw [h] at hij; omega)
      (fun h => by rw [h] at hij; omega) (fun h => by rw [h] at hjl; omega)
  · have hi' : i.val < n - 1 := by have := l.isLt; omega
    have hj' : j.val < n - 1 := by have := l.isLt; omega
    have h := htpyEquiv_tower_braid_true (k := k) (⟨i.val, hi'⟩ : Fin (n - 1)) ⟨j.val, hj'⟩ hij
    have e1 : lo n ⟨i.val, hi'⟩ = i := rfl
    have e2 : hi n ⟨i.val, hi'⟩ = j := Fin.ext hij
    have e3 : lo n ⟨j.val, hj'⟩ = j := rfl
    have e4 : hi n ⟨j.val, hj'⟩ = l := Fin.ext hjl
    rwa [e1, e2, e3, e4] at h

end Soergel
