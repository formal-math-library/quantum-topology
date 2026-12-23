/-
Patches of 2–3 moves that grow the star of a vertex.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Commute
import Canon.Lemmas.SpineCalculus.Moves.Flip.Frontier
import Canon.Lemmas.SpineCalculus.Moves.Star

/-!
# Patches that grow a star

A 2–3 move grows the star of a point `v` if it is made across a frontier side: its near tetrahedron
has a corner at `v`, its far one has none. Then `v` is the corner named `0` of the near tetrahedron.
Growing patches with different far tetrahedra have no tetrahedron in common.

## Main definitions

* `SpineCalculus.IsGrowPatch`: a patch that grows the star of a point.

## Main results

* `SpineCalculus.IsGrowPatch.cornerPoint_eq`: where the point is.
* `SpineCalculus.IsGrowPatch.isApart`: different targets give patches apart.
* `SpineCalculus.exists_isGrowPatch_far_ne`: growing patches of a point that is touched nowhere.
-/

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.Flip

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The patch is that of a 2–3 move across a side that leads out of the star of `v`. -/
def IsGrowPatch (hT : T.IsQuasiRegular) (v : M) (X : Patch T poles) : Prop :=
  X.tet nearPole ∈ vertexStar hT v ∧ X.tet farPole ∉ vertexStar hT v

variable {hT : T.IsQuasiRegular} {v : M} {X Y : Patch T poles}

/-- The side between the two tetrahedra is on the frontier. -/
theorem IsGrowPatch.isFrontier (h : IsGrowPatch hT v X) :
    IsFrontier hT v (X.tet nearPole, place 1 (X.order nearPole) 0) :=
  ⟨h.1, X.neighbourSide_nearPole.symm ▸ h.2⟩

/-- The point is the corner named `0` of the near tetrahedron. -/
theorem IsGrowPatch.cornerPoint_eq (h : IsGrowPatch hT v X) :
    cornerPoint hT (X.tet nearPole) (place 1 (X.order nearPole) 0) = v :=
  h.isFrontier.corner_eq

/-- The point is no corner of the far tetrahedron. -/
theorem IsGrowPatch.cornerPoint_ne (h : IsGrowPatch hT v X) (a : Fin 4) :
    cornerPoint hT (X.tet farPole) a ≠ v :=
  fun e => h.2 (mem_vertexStar.2 ⟨a, e⟩)

/-- Growing patches with different far tetrahedra are apart. -/
theorem IsGrowPatch.isApart (h : IsGrowPatch hT v X) (h' : IsGrowPatch hT v Y)
    (hne : X.tet farPole ≠ Y.tet farPole) : X.IsApart Y := by
  intro p q
  obtain rfl | rfl := eq_nearPole_or_farPole p <;> obtain rfl | rfl := eq_nearPole_or_farPole q
  · exact h.isFrontier.fst_ne h'.isFrontier
      (by rwa [X.neighbourSide_nearPole, Y.neighbourSide_nearPole])
  · exact fun e => h'.2 (e ▸ h.1)
  · exact fun e => h.2 (e ▸ h'.1)
  · exact hne

/-- A frontier side leads to another tetrahedron. -/
theorem IsFrontier.neighbourSide_fst_ne {x : T.Tet × Fin 4} (h : IsFrontier hT v x) :
    (T.neighbourSide x.1 x.2).1 ≠ x.1 :=
  fun e => h.2 (e.symm ▸ h.1)

/-- The patch of a frontier side grows the star. -/
theorem IsFrontier.isGrowPatch {x : T.Tet × Fin 4} (h : IsFrontier hT v x) :
    IsGrowPatch hT v (patchOfSide x h.neighbourSide_fst_ne) := by
  rw [IsGrowPatch, tet_patchOfSide_nearPole, tet_patchOfSide_farPole]
  exact h

/-- A vertex which is no end of an edge and is not touched at it has, for any tetrahedron outside
its star, a growing patch with another far tetrahedron. -/
theorem exists_isGrowPatch_far_ne [PreconnectedSpace M] (hv : (vertexStar hT v).Nonempty)
    {e : T.Edge} (hend : v ∉ edgeEnds hT e) (he : ¬ IsTouchedAt hT v e) {u : T.Tet}
    (hu : u ∉ vertexStar hT v) :
    ∃ X : Patch T poles, IsGrowPatch hT v X ∧ X.tet farPole ≠ u := by
  obtain ⟨x, hx, hxu⟩ := exists_isFrontier_target_ne hv hend he hu
  exact ⟨_, hx.isGrowPatch, by rwa [tet_patchOfSide_farPole]⟩

/-- A vertex which is no end of an edge and is not touched at it has a growing patch. -/
theorem exists_isGrowPatch [PreconnectedSpace M] (hv : (vertexStar hT v).Nonempty) {e : T.Edge}
    (hend : v ∉ edgeEnds hT e) (he : ¬ IsTouchedAt hT v e) :
    ∃ X : Patch T poles, IsGrowPatch hT v X := by
  obtain ⟨t, -, -, ht, -⟩ := exists_two_notMem_vertexStar hend he
  obtain ⟨X, hX, -⟩ := exists_isGrowPatch_far_ne hv hend he ht
  exact ⟨X, hX⟩

end SpineCalculus
