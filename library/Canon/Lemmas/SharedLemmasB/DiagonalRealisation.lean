import Canon.AlgebraicTopology.Bordism.GMTW.Extended
import Canon.CobordismProgram.Realisation

/-!
# The two diagonals of an n-uple simplicial space

The realisation of an n-uple simplicial space is its diagonal. It is written twice: level by level
in `CobordismProgram.realisation`, and as a composite of functors in
`HigherCat.NUpleSimplicialSpace.realization`. The identity maps of the sets of simplices are an
isomorphism between the two functors.
-/

universe u

open CategoryTheory Opposite HigherCat

namespace SharedLemmasB

/-- The diagonal written level by level is naturally isomorphic to the diagonal written as a
composite of functors, by the identity on simplices. -/
def realisationIso (n : ℕ) :
    CobordismProgram.realisation.{u} n ≅ NUpleSimplicialSpace.realization n :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents
      (fun q => Iso.refl ((X.obj ((CobordismProgram.diagonalIndex n).op.obj q)).obj q))
      fun f => (X.map ((CobordismProgram.diagonalIndex n).op.map f)).naturality f)
    fun _ => NatTrans.ext (funext fun _ => (Category.comp_id _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The isomorphism of the two diagonals does not move a simplex. -/
theorem realisationIso_hom_app_app {n : ℕ} (X : NUpleSimplicialSpace.{u} n)
    (q : SimplexCategoryᵒᵖ) (x : ((CobordismProgram.realisation n).obj X).obj q) :
    ((realisationIso n).hom.app X).app q x = x :=
  rfl

end SharedLemmasB
