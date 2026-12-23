/-
The two filtrations by algebraically split links of the free module on the integral homology
spheres agree.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.HomologySphere.FiniteType

/-!
# The two filtrations by algebraically split links agree

The algebraically split filtration of the free module on the integral homology 3-spheres is
spanned by the alternating sums of surgeries on algebraically split unit-framed links.  In
`HomologySphere.algebraicallySplitFiltration` a framed link is a link with a tube around it; in
`Canon.algebraicallySplitFiltration` it is a family of solid tori parametrised by the circle, whose
framing is measured against the Seifert framing.  Both span the same submodules, for the bijection
of the classes of homology spheres.
-/

noncomputable section

namespace SharedLemmasB

/-- The bijection between the classes of integral homology 3-spheres carries the term of index `d`
of the algebraically split filtration, by links with a tube, onto the term of index `d` of the
filtration by solid tori with a unit framing. -/
theorem map_algebraicallySplitFiltration_eq (A : Type) [CommRing A] (d : ℕ) :
    (HomologySphere.algebraicallySplitFiltration A d).map
        (Finsupp.lmapDomain A A Manifold3.HomologySphereClass.otherEquiv) =
      Canon.algebraicallySplitFiltration A d :=
  Manifold3.map_asFiltration_eq A d

end SharedLemmasB

end
