import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwoCocycle

/-!
# The product of a two-cochain and a one-cochain modulo two

A proof of the library multiplies the value of a two-cochain on the front triangle of a singular
three-simplex by the value of a one-cochain on its back edge. This is the official cup product of
singular cochains in degrees two and one, with coefficients in the integers modulo two.

## Main result

* `Published3.Links.FrontBack.frontBack_eq_singularCupProduct`
-/

noncomputable section

open CategoryTheory Simplicial

namespace Published3.Links.FrontBack

variable {X : Type} [TopologicalSpace X]

/-- A cochain given on continuous maps from the standard simplex, as a cochain on the simplices of
the singular simplicial set. -/
def toCochain {n : ℕ} (f : Canon.SingularSimplex X n → ZMod 2) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → ZMod 2 :=
  fun σ => f ((TopCat.of X).toSSetObjEquiv _ σ)

/-- The product of the value on the front triangle and the value on the back edge is the official
cup product of a two-cochain and a one-cochain. -/
theorem frontBack_eq_singularCupProduct (h : Canon.SingularSimplex X 2 → ZMod 2)
    (a : Canon.SingularSimplex X 1 → ZMod 2) :
    toCochain (Canon.LinkHomology.frontBack h a) =
      AlgebraicTopology.singularCupProduct (TopCat.of X) (toCochain h) (toCochain a) := by
  funext σ
  refine congrArg₂ (· * ·) (congrArg h ?_) (congrArg a ?_)
  · refine ContinuousMap.ext fun z => Eq.trans ?_
      (TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.subinterval 0 2 _) σ z).symm
    refine congrArg (fun f => (TopCat.of X).toSSetObjEquiv _ σ (stdSimplex.map f z)) ?_
    funext i
    fin_cases i <;> rfl
  · refine ContinuousMap.ext fun z => Eq.trans ?_
      (TopCat.toSSetObjEquiv_naturality_apply (SimplexCategory.subinterval 2 1 _) σ z).symm
    refine congrArg (fun f => (TopCat.of X).toSSetObjEquiv _ σ (stdSimplex.map f z)) ?_
    funext i
    fin_cases i <;> rfl

end Published3.Links.FrontBack
