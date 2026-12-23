/-
The patch of a 2–3 move across a side.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Patch

/-!
# The patch of a 2–3 move across a side

A side of a tetrahedron and the tetrahedron beyond it, if that is another one, form a patch at
`{0, 1}`: the tetrahedron of the side misses the name `1` and has the name `0` opposite the side,
the one beyond it misses `0` and has the name `1` opposite. The new tetrahedra all have the two
names `0` and `1`.

## Main definitions

* `SpineCalculus.Flip.poles`: the names `0` and `1`.
* `SpineCalculus.Flip.patchOfSide`: the patch of a side.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.Flip

/-- The two names missed by the tetrahedra before a 2–3 move. -/
abbrev poles : Finset (Fin 5) := {0, 1}

/-- The name missed by the tetrahedron of the side. -/
abbrev nearPole : ↥poles := ⟨1, by decide⟩

/-- The name missed by the tetrahedron beyond the side. -/
abbrev farPole : ↥poles := ⟨0, by decide⟩

/-- The poles are two. -/
theorem eq_nearPole_or_farPole : ∀ p : ↥poles, p = nearPole ∨ p = farPole := by decide

/-- The vertex named `0` of a tetrahedron missing `1` is the one in the first place. -/
theorem place_one_zero (π : Perm (Fin 4)) : place 1 π 0 = π.symm 0 := by
  refine name_injective 1 π ((name_place π (by decide)).trans ?_)
  show (0 : Fin 5) = (1 : Fin 5).succAbove (π (π.symm 0))
  rw [Equiv.apply_symm_apply]
  decide

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The order of the vertices of the tetrahedron of a side. -/
def nearOrder (x : T.Tet × Fin 4) : Perm (Fin 4) :=
  Equiv.swap x.2 0

/-- The order of the vertices of the tetrahedron beyond a side, which keeps the names. -/
def farOrder (x : T.Tet × Fin 4) : Perm (Fin 4) :=
  apexExchange 1 0 * nearOrder x * (T.gluingPerm x.1 x.2)⁻¹

/-- The gluing at a side keeps the names. -/
theorem corr_nearOrder (x : T.Tet × Fin 4) :
    corr 1 0 (nearOrder x) (farOrder x) = T.gluingPerm x.1 x.2 := by
  rw [corr, farOrder]
  group

/-- The vertex named `0` is opposite the side. -/
theorem place_nearOrder (x : T.Tet × Fin 4) : place 1 (nearOrder x) 0 = x.2 := by
  rw [place_one_zero, Equiv.symm_apply_eq, nearOrder, Equiv.swap_apply_left]

/-- The patch of a side that leads to another tetrahedron. -/
def patchOfSide (x : T.Tet × Fin 4) (h : (T.neighbourSide x.1 x.2).1 ≠ x.1) : Patch T poles where
  tet p := if p = nearPole then x.1 else (T.neighbourSide x.1 x.2).1
  tet_injective p q := by
    obtain rfl | rfl := eq_nearPole_or_farPole p <;>
      obtain rfl | rfl := eq_nearPole_or_farPole q <;>
        simp [h, h.symm, show (farPole : ↥poles) ≠ nearPole by decide]
  order p := if p = nearPole then nearOrder x else farOrder x
  glue p q hne := by
    have hn : (T.neighbourSide x.1 x.2) =
        ((T.neighbourSide x.1 x.2).1, place 0 (farOrder x) 1) := by
      refine Prod.ext rfl ?_
      rw [← gluingPerm_apply_self, ← corr_nearOrder x]
      exact (congrArg _ (place_nearOrder x).symm).trans (corr_place _ _ (by decide))
    obtain rfl | rfl := eq_nearPole_or_farPole p <;>
      obtain rfl | rfl := eq_nearPole_or_farPole q
    · exact absurd rfl hne
    · simp only [if_pos, if_neg (show (farPole : ↥poles) ≠ nearPole by decide)]
      rw [place_nearOrder]
      exact ⟨hn, (corr_nearOrder x).symm⟩
    · simp only [if_pos, if_neg (show (farPole : ↥poles) ≠ nearPole by decide)]
      have h1 := T.neighbourSide_neighbourSide x.1 x.2
      have h2 := T.gluingPerm_neighbourSide x.1 x.2
      rw [hn] at h1 h2
      refine ⟨h1.trans (Prod.ext rfl (place_nearOrder x).symm), h2.trans ?_⟩
      rw [← corr_nearOrder x, ← Perm.inv_def, corr_symm]
    · exact absurd rfl hne

/-- The tetrahedron of the side misses `1`. -/
theorem tet_patchOfSide_nearPole (x : T.Tet × Fin 4) (h : (T.neighbourSide x.1 x.2).1 ≠ x.1) :
    (patchOfSide x h).tet nearPole = x.1 :=
  by simp [patchOfSide]

/-- The tetrahedron beyond the side misses `0`. -/
theorem tet_patchOfSide_farPole (x : T.Tet × Fin 4) (h : (T.neighbourSide x.1 x.2).1 ≠ x.1) :
    (patchOfSide x h).tet farPole = (T.neighbourSide x.1 x.2).1 :=
  by simp [patchOfSide]

/-- In a patch at the poles the side beside the near pole leads to the far tetrahedron. -/
theorem Patch.neighbourSide_nearPole (X : Patch T poles) :
    (T.neighbourSide (X.tet nearPole) (place 1 (X.order nearPole) 0)).1 = X.tet farPole :=
  congrArg Prod.fst (X.glue nearPole farPole (by decide)).1

end SpineCalculus.Flip

end
