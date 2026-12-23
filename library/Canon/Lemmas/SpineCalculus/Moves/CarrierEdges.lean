/-
The edges of a linked triangulation are told by its link as a set of points.
-/
import Canon.Lemmas.SpineCalculus.Derived.LinkCurves
import Canon.Lemmas.SpineCalculus.Moves.LinkedIsotopy

/-!
# Link edges from the points of the link

A point inside an edge lies on the link exactly when the edge is a link edge. So a homeomorphism
that carries the tetrahedra of one linked triangulation onto those of another and the one link onto
the other carries link edges onto link edges.

## Main results

* `SpineCalculus.LinkedTriangulation.mem_carrier_iff_of_inside`: a point inside an edge.
* `SpineCalculus.LinkedTriangulation.Carrying.ofImageCarrier`: carrying from maps and links.
-/

open TuraevViro

noncomputable section

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- The middle of the edge between two corners. -/
def edgeMiddle {a b : Fin 4} (h : a ≠ b) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => if i = a ∨ i = b then 1 / 2 else 0, fun i => by positivity,
    by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show Finset.univ.filter (fun i => i = a ∨ i = b) = {a, b} by ext i; simp,
      Finset.card_pair h]; norm_num⟩

/-- The middle of an edge has weight at its two corners only. -/
theorem edgeMiddle_ne_zero_iff {a b : Fin 4} (h : a ≠ b) (i : Fin 4) :
    (edgeMiddle h : Fin 4 → ℝ) i ≠ 0 ↔ i = a ∨ i = b := by
  show (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) ≠ 0 ↔ _
  simp [or_iff_not_imp_left]

namespace LinkedTriangulation

/-- A point with weight at two corners only is on the link exactly when their edge is a link
edge. -/
theorem mem_carrier_iff_of_inside (X : LinkedTriangulation M) {t : X.tri.Tet} {a b : Fin 4}
    (hab : a ≠ b) {x : stdSimplex ℝ (Fin 4)}
    (hx : ∀ i, (x : Fin 4 → ℝ) i ≠ 0 ↔ i = a ∨ i = b) :
    X.tri.tetrahedronMap t (simplexPoint X.quasiRegular t x) ∈ X.carrier ↔
      edgeOf X.tri t a b ∈ X.linkEdges := by
  classical
  have hx0 : ∀ i, i ∉ ({a, b} : Finset (Fin 4)) → (x : Fin 4 → ℝ) i = 0 := fun i hi =>
    by_contra fun h => hi (by simpa using (hx i).1 h)
  rw [edgeOf_eq hab]
  constructor
  · intro hp
    obtain ⟨e, he, u, s, y, rfl, hy, hyp⟩ := Set.mem_iUnion₂.1 hp
    have hin := insideEdge_eq_of_eq (p := ⟨u, y⟩) (q := ⟨t, simplexPoint X.quasiRegular t x⟩) hyp
    have hsupp : Finset.univ.filter (fun i => (x : Fin 4 → ℝ) i ≠ 0) = {a, b} := by
      ext i
      simp [hx i]
    have hsub : Finset.univ.filter (fun i => (y : Fin 4 → ℝ) i ≠ 0) ⊆ s.1 := fun i hi =>
      by_contra fun h => (Finset.mem_filter.1 hi).2 (hy i h)
    unfold insideEdge at hin
    rw [dif_pos (c := (Finset.univ.filter fun i =>
      (simplexPoint X.quasiRegular t x : Fin 4 → ℝ) i ≠ 0).card = 2)
        (hsupp.symm ▸ Finset.card_pair hab)] at hin
    split_ifs at hin with h
    have hs : X.tri.edge u ⟨_, h⟩ = X.tri.edge u s :=
      congrArg _ (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [h, s.2])))
    have := Option.some.inj hin
    rw [hs] at this
    refine (show X.tri.edge u s = X.tri.edge t ⟨{a, b}, Finset.card_pair hab⟩ from
      this.trans (congrArg (X.tri.edge t) (Subtype.ext ?_))) ▸ he
    exact hsupp
  · intro he
    exact Set.mem_biUnion he ⟨t, _, _, rfl, hx0, rfl⟩

variable {f : M ≃ₜ M} {X Y : LinkedTriangulation M}

/-- A homeomorphism that maps tetrahedra onto tetrahedra, affinely in renamed vertices, and the
link onto the link carries the linked triangulation. -/
def Carrying.ofImageCarrier (tet : X.tri.Tet ≃ Y.tri.Tet) (vertex : X.tri.Tet → Equiv.Perm (Fin 4))
    (map_eq : ∀ t x, f (X.tri.tetrahedronMap t (simplexPoint X.quasiRegular t x)) =
      Y.tri.tetrahedronMap (tet t) (simplexPoint Y.quasiRegular (tet t) (renamePoint (vertex t) x)))
    (hlink : f '' X.carrier = Y.carrier) : Carrying f X Y where
  tet := tet
  vertex := vertex
  map_eq := map_eq
  link_iff t a b hab := by
    have hY : ∀ i, (renamePoint (vertex t) (edgeMiddle hab) : Fin 4 → ℝ) i ≠ 0 ↔
        i = vertex t a ∨ i = vertex t b := fun i => by
      show (edgeMiddle hab : Fin 4 → ℝ) ((vertex t).symm i) ≠ 0 ↔ _
      rw [edgeMiddle_ne_zero_iff, Equiv.symm_apply_eq, Equiv.symm_apply_eq]
    rw [← mem_carrier_iff_of_inside X hab (edgeMiddle_ne_zero_iff hab),
      ← mem_carrier_iff_of_inside Y ((vertex t).injective.ne hab) hY, ← map_eq, ← hlink,
      f.injective.mem_set_image]

end LinkedTriangulation

end SpineCalculus
