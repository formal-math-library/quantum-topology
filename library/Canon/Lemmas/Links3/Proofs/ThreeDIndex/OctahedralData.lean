/-
Orderings of the tetrahedra of an octahedral splitting are octahedral splittings.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Geometry.OctahedralData

/-!
# Octahedral splittings, tetrahedron by tetrahedron

The proof on the one-loop invariant uses `SpineCalculus.OctahedralData`: an ordering of the vertices
of each tetrahedron, the ends of the diagonal first.  The official notion
`FundamentalShadowLink.IsOctahedralSplitting` gives each vertex its strand instead.

* `Published3.Links.nonempty_octahedralData_iff`: such orderings exist exactly for the octahedral
  splittings.
-/

open Finset TuraevViro SpineCalculus

namespace Published3.Links

variable {g : ℕ} {D : FundamentalShadowLink g} {M : Type*} [TopologicalSpace M]
  {T : GluedTetrahedra M} {z : T.Tet → ℂ}

/-- The strands on the side opposite to the vertex at the place `m`. -/
private theorem image_erase_strand (O : OctahedralData D T z) (t : T.Tet) (m : Fin 4) :
    (univ.erase (O.place t m)).image (O.strand t) =
      (univ.erase m).image (row (O.diag (O.octa t).1) (O.octa t).2) := by
  rw [show univ.erase (O.place t m) = (univ.erase m).image (O.place t) by
    rw [image_erase (O.place t).injective, image_univ_equiv], image_image]
  exact image_congr fun x _ => O.strand_place t x

/-- **Ordered splittings are splittings.**  The tetrahedra of a triangulation can be ordered as in
`SpineCalculus.OctahedralData`, for the shapes `z`, exactly when the triangulation splits every
octahedron into four tetrahedra around a diagonal and `z` are their shapes. -/
theorem nonempty_octahedralData_iff :
    Nonempty (OctahedralData D T z) ↔ D.IsOctahedralSplitting T z := by
  refine ⟨fun ⟨O⟩ => ⟨O.oriented, O.octa, O.diag, O.strand, fun t => ?_⟩, exists_octahedralData D T⟩
  have hrow {a : Fin 4} {m : Fin 4} :
      O.strand t a = row (O.diag (O.octa t).1) (O.octa t).2 m ↔ a = O.place t m := by
    rw [← O.strand_place t m, (O.strand_injective t).eq_iff]
  refine ⟨O.strand_injective t, ?_, fun a b hab ha hb => ?_, fun a => ?_⟩
  · have himage : univ.image (O.strand t) =
        univ.image (row (O.diag (O.octa t).1) (O.octa t).2) := by
      conv_lhs => rw [← image_univ_equiv (O.place t), image_image]
      exact image_congr fun m _ => O.strand_place t m
    rw [himage]
    ext x
    simp [row, diagonalEnd, Fin.exists_fin_succ, eq_comm]
  · obtain rfl := hrow (m := 0).1 ha
    obtain rfl := hrow (m := 1).1 hb
    exact O.shape t
  · obtain ⟨m, rfl⟩ := (O.place t).surjective a
    have hm {k : Fin 4} : O.strand t (O.place t m) =
        row (O.diag (O.octa t).1) (O.octa t).2 k ↔ m = k :=
      hrow.trans (O.place t).injective.eq_iff
    refine ⟨fun h0 h1 => O.inner t m (fun h => h0 (hm.2 h)) (fun h => h1 (hm.2 h)), fun h => ?_⟩
    have h' : m = 0 ∨ m = 1 := h.imp (hm (k := 0)).1 (hm (k := 1)).1
    rw [image_erase_strand]
    exact ⟨fun i hi => (O.corner t m i h' hi).imp_right fun hc b hb c hc' => hc b hb c hc',
      fun hi => O.hexagon t m h' hi⟩

end Published3.Links
