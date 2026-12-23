import Canon.Lemmas.SatakeTheory.CasselmanShalika.JetOrbits
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FamilyLoops

/-!
# Families of lattices over a base, moved by all jets

## Main definitions

* `SatakeTheory.HeckeSlices.jets`: the functions on the jets that act on the lattices of a level.
* `SatakeTheory.HeckeSlices.jetFamily`: the moved points of a family, over the product with a base.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement Opposite
open SatakeTheory.OneLabel (jetOrbit jetProduct)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The functions on the jets that act on the lattices of a level. -/
def jets (N : ℕ) : CommAlgCat.{u} k := .of k (JetAlgebra k H (2 * N))

variable (A B : CommAlgCat.{u} k) {ρ : MatrixRealisation k H} {N : ℕ}

variable (H N) in
/-- The projection of the product of a scheme, the jets and another scheme to the last two. -/
def jetProductMap : jetProduct k H N B ⟶ prodAlgebra (prodAlgebra A (jets k H N)) B :=
  CommAlgCat.ofHom (Algebra.TensorProduct.map (prodSnd A (jets k H N)).hom (.id k B))

variable {B}

/-- **The points of a family of lattices, moved by all jets**, over the product with a base. -/
def jetFamily (y : (algSpec (.of k)).obj (op B) ⟶ ρ.latticeAmbient N k) :
    testScheme (prodAlgebra (prodAlgebra A (jets k H N)) B) ⟶
      testScheme A ⨯ ρ.latticeAmbient N k :=
  Limits.prod.lift (testHom (prodFst A (jets k H N) ≫ prodFst _ B))
    (testHom (jetProductMap H A B N) ≫ jetOrbit y)

end SatakeTheory.HeckeSlices

end
