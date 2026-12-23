import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.EdgeFlags
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Move
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotImage

/-!
# The map of a positive letter

Let two webs differ in the strand of one index. The map of a negative letter leads from the
cohomology of the first web to that of the second one. The same correspondence gives a map in the
other direction: the inverse image to the web in which the index is split off, the direct image for
a closed substack, and the direct image for the two bundles of projective spaces that forget the
index on the left and on the right. Between the webs of two levels of a positive letter in a
coloured braid, this is the differential.

The direct image for the closed substack is taken where all strands on the left have the colour one.
It comes from the web in which only one index is split off.

## Main definitions

* `WebsterWilliamson.Web.Move.raise`: the map of the cohomology. It raises the degree.
-/

noncomputable section

universe w

namespace WebsterWilliamson.Web.Move

open QuotientStack

variable {N : ℕ} {W W' : Web N} (m : W.Move W')

/-- The edge on the left of the vertex where the index is moved. -/
abbrev leftEdge : W.Edge :=
  W.left (m.vertex m.center)

/-- The edge on the right of the vertex where the index is moved. -/
abbrev rightEdge : W.Edge :=
  W.right (m.vertex m.center)

/-- The web in which the index is split off both edges, and the edge on the left has flags. -/
abbrev flagWeb : Web N :=
  m.web.flagsAt {m.leftEdge}

/-- The index as a pivot, if all strands on the left have the colour one. -/
abbrev flagPivot : m.flagWeb.Pivot :=
  m.pivot.pullback (m.web.fromFlagsAt {m.leftEdge})

theorem injective_edge_flagPivot :
    Function.Injective (m.flagWeb.edge (m.flagWeb.left m.flagPivot.vertex)) := by
  have h : m.flagWeb.edge (m.flagWeb.left m.flagPivot.vertex) = id :=
    flagsAt_edge_of_mem (W := m.web) (Set.mem_singleton m.leftEdge)
  exact h ▸ Function.injective_id

/-- The index merges with its new strand. -/
abbrev flagTarget : m.flagPivot.web.Hom W' :=
  m.target.comp (m.pivot.webMap (f := m.web.fromFlagsAt {m.leftEdge}) Function.injective_id)

variable {k R : Type} [Field k] [CommRing R]

theorem isSmooth_flagTarget : (m.flagTarget.map k).IsSmooth := by
  rw [← Hom.map_comp]
  exact m.isMerge_target.isSmooth.comp
    (m.pivot.isSmooth_webMap Function.injective_id k fun _ _ _ ↦ id)

variable {T : FlagTheory.{w} k R} (I : T.PivotImage) [Finite W.Vertex] [Finite W.Edge]

instance : Finite m.web.Vertex := inferInstanceAs (Finite W.Vertex)

instance : Finite m.web.Edge := inferInstanceAs (Finite W.Edge)

/-- The inverse image, the direct image for a closed substack, and the direct image for the two
bundles of projective spaces. -/
def raise : T.H (W'.stack k) →ₗ[R] T.H (W.stack k) :=
  T.splitImage W m.leftEdge m.index ∘ₗ T.splitImage m.leftWeb m.rightEdge m.index ∘ₗ
    T.constantTerm m.web m.leftEdge ∘ₗ
      I.push m.flagPivot m.injective_edge_flagPivot ∘ₗ T.pull m.isSmooth_flagTarget

end WebsterWilliamson.Web.Move
