/-
The two filtrations by Y-graphs of the free module on the integral homology spheres agree.
-/
import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight
import Canon.HomologySphere.FiniteType

/-!
# The two filtrations by Y-graphs agree

The Y-graph filtration of the free module on the integral homology 3-spheres is spanned by the
alternating sums of surgeries on disjoint Y-graphs.  In `HomologySphere.yGraphFiltration` a Y-graph
is a graph clasper with one node and three leaves, with solid tori around its associated framed
link; in `Canon.yGraphFiltration` it is an embedding of a standard handlebody, in which a framed
link with six components is drawn.  Both span the same submodules, for the bijection of the classes
of homology spheres.
-/

noncomputable section

namespace SharedLemmasB

/-- The bijection between the classes of integral homology 3-spheres carries the term of index `d`
of the Y-graph filtration, by Y-graphs as claspers, onto the term of index `d` of the filtration by
embedded handlebodies with a six-component link. -/
theorem map_yGraphFiltration_eq (A : Type) [CommRing A] (d : ℕ) :
    (HomologySphere.yGraphFiltration A d).map
        (Finsupp.lmapDomain A A Manifold3.HomologySphereClass.otherEquiv) =
      Canon.yGraphFiltration A d :=
  Clasper.map_yFiltration_eq A d

end SharedLemmasB

end
