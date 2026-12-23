/-
The two descriptions of the triangulated Fermat surface.
-/
import Canon.Lemmas.Links2.SimplicialRealization
import Canon.Lemmas.Links3.Proofs.CassonGordon.FermatSurface

/-!
# The triangulated Fermat surface

The triangulation of the Fermat curve of degree `N` has three classes of `N` vertices, numbered
by the integers modulo `N`, and a triangle with one vertex of each class when the numbers add up
to `0` or to `1`.  The proofs describe the surface by weights of the points at the vertices.  It is
the geometric realisation of the triangular embedding of the complete tripartite graph, and the
symmetries that shift the numbers of the vertices are realisations of simplicial maps.

## Main results

* `Published3.Links.CyclicSurface.homeo`: the homeomorphism between the two surfaces.
* `Published3.Links.CyclicSurface.point_translate` and
  `Published3.Links.CyclicSurface.point_rotate`: the shifts of the numbers are realisations of
  simplicial maps.
-/

open Knot.CassonGordon Published2

namespace Published3.Links.CyclicSurface

variable {N : ℕ} [NeZero N]

/-- **The triangulated Fermat surface is the realisation of the triangular embedding of the complete
tripartite graph**: the weights of a point are its barycentric coordinates. -/
noncomputable def homeo : CyclicSurface N ≃ₜ (tripartiteSurface N).stdRealization :=
  FermatSurface.exists_homeomorph.choose

/-- The barycentric coordinates of a point of the surface. -/
theorem homeo_apply (p : CyclicSurface N) (v : Fin 3 × ZMod N) : (homeo p).1 v = p.1 v.1 v.2 :=
  FermatSurface.exists_homeomorph.choose_spec p v

/-- The points of the surface as points of the geometric realisation. -/
noncomputable def point : CyclicSurface N ≃ₜ
    SimplicialRealization (tripartiteSurface N).toPreAbstractSimplicialComplex :=
  homeo.trans (SimplicialRealization.stdHomeomorph _).symm

/-- The barycentric coordinates of a point of the surface. -/
theorem weights_point (p : CyclicSurface N) (v : Fin 3 × ZMod N) :
    (point p).1.weights v = p.1 v.1 v.2 :=
  homeo_apply p v

/-- The map of the vertices that adds `u`, `w` and `- u - w` to the numbers of the three classes. -/
def shift (u w : ZMod N) (v : Fin 3 × ZMod N) : Fin 3 × ZMod N :=
  (v.1, v.2 + ![u, w, -u - w] v.1)

omit [NeZero N] in
/-- The shift of the numbers is a simplicial map. -/
theorem isCombinatorial_shift (u w : ZMod N) :
    (tripartiteSurface N).IsCombinatorial (tripartiteSurface N).toPreAbstractSimplicialComplex
      (shift u w) := by
  rintro s ⟨hs, a, ha, h⟩
  refine ⟨hs.image _, fun k => a k + ![u, w, -u - w] k, ?_, fun v hv => ?_⟩
  · simpa [Finset.sum_add_distrib, Fin.sum_univ_three (f := ![u, w, -u - w])] using ha
  · obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
    simp [shift, h v' hv']

/-- **The translations of the surface are realisations of simplicial maps**: of the maps that add
`u`, `w` and `- u - w` to the numbers of the vertices of the three classes. -/
theorem point_translate (u w : ZMod N) (p : CyclicSurface N) :
    point (CyclicSurface.translate u w p) =
      SimplicialRealization.map (shift u w) (isCombinatorial_shift u w) (point p) := by
  refine Subtype.ext (Convexity.StdSimplex.ext (Finsupp.ext fun v => ?_))
  have h : ({v' | shift u w v' = v} : Finset (Fin 3 × ZMod N)) =
      {(v.1, v.2 - ![u, w, -u - w] v.1)} := by
    ext v'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, shift,
      Prod.ext_iff]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨h, by rw [← h', h, add_sub_cancel_right]⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, by rw [h', h, sub_add_cancel]⟩
  rw [SimplicialRealization.weights_map _ _ (Finset.subset_univ _), h, Finset.sum_singleton,
    weights_point, weights_point]
  rfl

/-- **The rotations of the surface are realisations of simplicial maps**: of the maps that subtract
`j` from the numbers of the first class, add it to those of the second and fix the third class. -/
theorem point_rotate (j : ZMod N) (p : CyclicSurface N) :
    point (CyclicSurface.rotate j p) =
      SimplicialRealization.map (shift (-j) j) (isCombinatorial_shift (-j) j) (point p) :=
  point_translate (-j) j p

end Published3.Links.CyclicSurface
