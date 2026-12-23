import Canon.ClassicalLanglands.BunStack
import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.DualNumbers

/-!
# Values of covectors of the stack of bundles on deformations

## Main definitions

* `SatakeTheory.CoarseFunctor.bunPoint`, `SatakeTheory.CoarseFunctor.bunHom`: torsors and their maps as
  points of the stack of bundles.
* `SatakeTheory.CoarseFunctor.deformationValue`: the value of a covector on a deformation.

## Main results

* `SatakeTheory.CoarseFunctor.deformationValue_eq`: the value on a deformation that comes from a
  family.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor

section Values

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R A : CommAlgCat.{u} k}

/-- A torsor as a point of the stack of bundles. -/
def bunPoint (R : CommAlgCat.{u} k) (P : SchemeTorsor G (X ⊗ testScheme R)) : (bunStack X G).obj :=
  BunPoint.mk (k := CommRingCat.of k) R P

/-- A map of torsors as a map of points of the stack of bundles. -/
def bunHom (q : A ⟶ R) {P : SchemeTorsor G (X ⊗ testScheme R)}
    {E : SchemeTorsor G (X ⊗ testScheme A)} (n : MapOver (X ◁ testHom q) P E) :
    bunPoint A E ⟶ bunPoint R P :=
  BunPoint.Hom.mk (k := CommRingCat.of k) (A := bunPoint A E) (C := bunPoint R P) q n

/-- The tangent vector of a map to the dual numbers. -/
def dualTangent {q : A ⟶ R} (d : A ⟶ dual R) (hd : d ≫ dualπ R = q) : tangentVectors q.hom :=
  ⟨((TrivSqZeroExt.sndHom R R).restrictScalars k) ∘ₗ d.hom.toLinearMap, fun a b => by
    have h (a) : (d.hom a).fst = q.hom a := congrArg (fun f => f.hom a) hd
    simp [h, mul_comm]⟩

variable {P : SchemeTorsor G (X ⊗ testScheme R)} (ξ : Covector (X := bunStack X G) (bunPoint R P))

/-- The value of a covector on a tangent vector of a family of bundles. -/
def familyValue {F : SchemeTorsor G (X ⊗ testScheme A)} {q : A ⟶ R}
    (n : MapOver (X ◁ testHom q) P F) : tangentVectors q.hom →ₗ[R] R :=
  ξ.toFun (bunHom q n)

/-- **The value of a covector on a deformation** of a bundle over the dual numbers. -/
def deformationValue {E : SchemeTorsor G (X ⊗ testScheme (dual R))}
    (n : MapOver (X ◁ testHom (dualπ R)) P E) : R :=
  familyValue ξ n (dualTangent (𝟙 _) (Category.id_comp _))

/-- The value of a covector on a deformation that comes from a family. -/
theorem deformationValue_eq {F : SchemeTorsor G (X ⊗ testScheme A)}
    {E : SchemeTorsor G (X ⊗ testScheme (dual R))}
    (n : MapOver (X ◁ testHom (dualπ R)) P E) (d : A ⟶ dual R) (N : MapOver (X ◁ testHom d) E F)
    {q : A ⟶ R} (hd : d ≫ dualπ R = q) {n' : MapOver (X ◁ testHom q) P F}
    (h : n.hom ≫ N.hom = n'.hom) :
    deformationValue ξ n = familyValue ξ n' (dualTangent d hd) := by
  refine (ξ.map_comp (bunHom d N) (bunHom (dualπ R) n) _).symm.trans ?_
  exact ξ.toFun_congr (BunPoint.Hom.ext hd h) rfl

end Values

end SatakeTheory.CoarseFunctor
