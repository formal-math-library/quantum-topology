/-
Ideal triangulations with torus cusps are the oriented ones with flat vertex links.
-/
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# Flat vertex links and torus cusps

The proofs on the 3D index ask that every vertex link of an ideal triangulation has Euler
characteristic zero, `TuraevViro.GluedTetrahedra.HasFlatLinks`, in terms of vectors of disc
numbers.  The official notion `TuraevViro.GluedTetrahedra.IsTorusCusped` asks the same of the
triangulated surfaces at the cusps, and that the triangulation is ideal and oriented.

* `Published3.Links.isTorusCusped_iff_hasFlatLinks`: an oriented ideal triangulation has torus
  cusps exactly when its vertex links are flat.
-/

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- Twice the Euler characteristic of the link of a vertex, computed from the numbers of discs, is
twice the number of vertices less the number of triangles of the triangulated surface at the
cusp. -/
theorem eulerTwice_link (h : T.IsOrientedIdeal) (c : T.Cusp) {v : T.Tet → Fin 4 → ℤ}
    {z : T.Edge → ℤ} (hv : ∀ t a, v t a = if T.cuspAt t a = c then 1 else 0)
    (hz : ∀ t s, z (T.edge t s) = discsAtEdge v 0 t s) :
    eulerTwice v 0 z = 2 * #{w : T.CuspVertex | CuspVertex.cusp T w = c} -
      #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = c} := by
  have hends : ∀ e, z e = ∑ w with CuspVertex.edge T w = e,
      if CuspVertex.cusp T w = c then (1 : ℤ) else 0 := fun e => by
    obtain ⟨w, rfl⟩ := CuspVertex.edge_surjective e
    rw [CuspVertex.filter_edge, sum_pair (CuspVertex.opposite_ne h w).symm]
    obtain ⟨⟨⟨t, a, b⟩, hab⟩, rfl⟩ := Quot.mk_surjective w
    refine (hz t ⟨{a, b}, card_pair hab⟩).trans ?_
    simp only [discsAtEdge, Pi.zero_apply, sum_const_zero, sub_zero, add_zero, sum_pair hab, hv]
    rfl
  have hedges : ∑ e, z e = #{w : T.CuspVertex | CuspVertex.cusp T w = c} := by
    rw [← sum_boole, ← sum_fiberwise univ (CuspVertex.edge T)]
    exact sum_congr rfl fun e _ => hends e
  have htriangles : ∑ t, ∑ a, v t a = #{x : T.Tet × Fin 4 | T.cuspAt x.1 x.2 = c} := by
    simp only [hv, ← sum_boole, Fintype.sum_prod_type]
  simp only [eulerTwice, Pi.zero_apply, sum_const_zero, mul_zero, add_zero, hedges, htriangles]

/-- **Flat links are torus cusps.**  An ideal triangulation has torus cusps exactly when it is
oriented and ideal and every vertex link has Euler characteristic zero. -/
theorem isTorusCusped_iff_hasFlatLinks :
    T.IsTorusCusped ↔ T.IsOrientedIdeal ∧ T.HasFlatLinks := by
  classical
  refine ⟨fun h => ⟨h.1, h.hasFlatLinks⟩, fun h => ⟨h.1, fun c => ?_⟩⟩
  let v (t : T.Tet) (a : Fin 4) : ℤ := if T.cuspAt t a = c then 1 else 0
  have hm : IsMatched v 0 := fun f b hb => by
    have hglued : T.cuspAt (T.side (f, false)).1 b = T.cuspAt (T.side (f, true)).1 (T.perm f b) :=
      Quot.sound ⟨f, rfl, hb, rfl⟩
    simp [arcsAtCorner, v, hglued]
  obtain ⟨z, hz⟩ := hm.exists_weight
  have hflat : eulerTwice v 0 z = 0 :=
    h.2 c v z (fun t a => ⟨fun ha => if_pos ha, fun ha => if_neg ha⟩) hz
  rw [eulerTwice_link h.1 c (fun _ _ => rfl) hz] at hflat
  omega

end Published3.Links
