import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.Gluing
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.OfAlgebra
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Family

/-!
# Torsor algebras are torsors on affine schemes

For a finitely presented Hopf algebra `H` a torsor algebra over `B` is a torsor on `Spec B` under
`Spec H`, every torsor on `Spec B` is of this form, and maps of torsor algebras over `φ : B → B'`
are the same as equivariant maps of torsors over `Spec φ`.

## Main definitions

* `HopfAlgebra.AffineTorsor.torsor`: the torsor of a torsor algebra.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory WithConv Limits
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open scoped MonObj TensorProduct

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']

/-- The torsor on `Spec B` of a torsor algebra. -/
def torsor (T : AffineTorsor k H B) :
    SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) ((Spec (.of B)).asOver (Spec (.of k))) :=
  haveI := T.isTorsor.finitePresentation
  SchemeTorsor.ofAlgebra T.isAlgebraCoaction T.isTorsor

variable {φ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}

/-- The map of torsors of a map of torsor algebras. -/
def Hom.specMap (f : Hom φ T T') : T'.torsor.tot ⟶ T.torsor.tot :=
  algHomEquivSpec f.toAlgHom

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
