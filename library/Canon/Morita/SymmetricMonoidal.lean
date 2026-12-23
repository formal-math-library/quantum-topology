/-
The Morita bicategory as a symmetric monoidal bicategory under the tensor product over the
ground ring.
-/
import Canon.Morita.StructureCells
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat

/-!
# The symmetric monoidal Morita bicategory

Let `k` be a commutative ring. The tensor product over `k` makes the bicategory `Morita.Alg2 k`
of `k`-algebras, bimodules and maps of bimodules a symmetric monoidal bicategory, constructed
here from the symmetric monoidal category of `k`-algebras.

* The associator, the two unitors and the braiding are the adjoint equivalences whose components
  are the bimodules of the isomorphisms `(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)`, `k ⊗ A ≃ A`, `A ⊗ k ≃ A`
  and `A ⊗ B ≃ B ⊗ A` of algebras; their naturality squares at bimodules rearrange the factors,
  `((m ⊗ n) ⊗ p) ⊗ 1 ↦ 1 ⊗ (m ⊗ (n ⊗ p))` and so on.
* The pentagonator, the 2-unitors, the hexagonators and the syllepsis are the canonical
  isomorphisms between composites of such bimodules, `1 ⊗ ⋯ ⊗ 1 ↦ 1 ⊗ ⋯ ⊗ 1`.
* Both sides of each axiom send a generating element to the same element, so they are equal.

## Main definitions

* `Morita.Alg2.monoidalBicategory`: the monoidal structure.
* `Morita.Alg2.symMonBicat`: the symmetric monoidal bicategory.
-/

universe u

open CategoryTheory Bicategory
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace Morita

namespace Alg2

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable (k : Type u) [CommRing k]

/-- The pentagonator. -/
def pentagonator : Pentagonator (tensorAssociator k) where
  app A B C D := Marking.cell
    (Marking.comp (Marking.tensor (Marking.refl (assocEquiv A B C)) (Marking.id D))
      (Marking.comp (Marking.refl (assocEquiv A ((tensorAssociator k).tensorObj B C) D))
        (Marking.tensor (Marking.id A) (Marking.refl (assocEquiv B C D)))))
    (Marking.comp (Marking.refl (assocEquiv ((tensorAssociator k).tensorObj A B) C D))
      (Marking.refl (assocEquiv A B ((tensorAssociator k).tensorObj C D))))
    (pentagon_equiv A B C D)
  naturality f g h l := ext_tensor₄ fun m n o p => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    let : Based h := ⟨o⟩
    let : Based l := ⟨p⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

/-- The three 2-unitors. -/
def twoUnitors : TwoUnitors (tensorUnit k) where
  lambda A B := (Marking.cell
    (Marking.comp (Marking.refl (assocEquiv (tensorUnit k).unit A B))
      (Marking.refl (leftEquiv ((tensorAssociator k).tensorObj A B))))
    (Marking.tensor (Marking.refl (leftEquiv A)) (Marking.id B)) (twoUnitorLeft_equiv A B)).symm
  lambda_naturality f g := TwoUnitors.inverse_naturality (ext_unit_left fun m n => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    exact Preserves.map_base.trans Preserves.map_base.symm)
  mu A B := (Marking.cell
    (Marking.comp (Marking.refl (assocEquiv A (tensorUnit k).unit B))
      (Marking.tensor (Marking.id A) (Marking.refl (leftEquiv B))))
    (Marking.tensor (Marking.refl (rightEquiv A)) (Marking.id B)) (twoUnitorMiddle_equiv A B)).symm
  mu_naturality f g := TwoUnitors.inverse_naturality (ext_unit_middle fun m n => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    exact Preserves.map_base.trans Preserves.map_base.symm)
  rho A B := (Marking.cell
    (Marking.comp (Marking.refl (assocEquiv A B (tensorUnit k).unit))
      (Marking.tensor (Marking.id A) (Marking.refl (rightEquiv B))))
    (Marking.refl (rightEquiv ((tensorAssociator k).tensorObj A B))) (twoUnitorRight_equiv A B)).symm
  rho_naturality f g := TwoUnitors.inverse_naturality (ext_unit_right fun m n => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    exact Preserves.map_base.trans Preserves.map_base.symm)

/-- The two hexagonators. -/
def hexagonators : Hexagonators (braiding k) where
  hexR A B C := Marking.cell
    (Marking.comp (Marking.refl (assocEquiv A B C))
      (Marking.comp (Marking.refl (braidEquiv A ((tensorAssociator k).tensorObj B C)))
        (Marking.refl (assocEquiv B C A))))
    (Marking.comp (Marking.tensor (Marking.refl (braidEquiv A B)) (Marking.id C))
      (Marking.comp (Marking.refl (assocEquiv B A C))
        (Marking.tensor (Marking.id B) (Marking.refl (braidEquiv A C)))))
    (hexagonR_equiv A B C)
  hexR_naturality f g h := ext_tensor₃ fun m n o => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    let : Based h := ⟨o⟩
    exact Preserves.map_base.trans Preserves.map_base.symm
  hexS A B C := Marking.cell
    (Marking.comp (Marking.refl (assocEquiv A B C).symm)
      (Marking.comp (Marking.refl (braidEquiv ((tensorAssociator k).tensorObj A B) C))
        (Marking.refl (assocEquiv C A B).symm)))
    (Marking.comp (Marking.tensor (Marking.id A) (Marking.refl (braidEquiv B C)))
      (Marking.comp (Marking.refl (assocEquiv A C B).symm)
        (Marking.tensor (Marking.refl (braidEquiv A C)) (Marking.id B))))
    (hexagonS_equiv A B C)
  hexS_naturality f g h := ext_tensor₃' fun m n o => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    let : Based h := ⟨o⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

/-- The syllepsis. -/
def syllepsis : Syllepsis (braiding k) where
  app A B := Marking.cell (Marking.refl (braidEquiv A B))
    (Marking.refl (braidEquiv B A).symm) (syllepsis_equiv A B)
  naturality f g := ext_tensor₂ fun m n => by
    let : Based f := ⟨m⟩
    let : Based g := ⟨n⟩
    exact Preserves.map_base.trans Preserves.map_base.symm

namespace Preserves

variable {k} (A B C D : Alg2.{u} k)

instance pentagonator_app : Preserves ((Alg2.pentagonator k).app A B C D).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance twoUnitors_leftApp : Preserves ((Alg2.twoUnitors k).leftApp A B).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance twoUnitors_middleApp : Preserves ((Alg2.twoUnitors k).middleApp A B).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance twoUnitors_rightApp : Preserves ((Alg2.twoUnitors k).rightApp A B).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance hexagonators_hexR : Preserves ((Alg2.hexagonators k).hexR A B C).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance hexagonators_hexS : Preserves ((Alg2.hexagonators k).hexS A B C).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance syllepsis_app : Preserves ((Alg2.syllepsis k).app A B).hom :=
  ⟨(Preserves.markingCell _ _ _).map_base⟩

instance conjApp : Preserves ((Alg2.pentagonator k).conjApp A B C D).hom := by
  unfold Pentagonator.conjApp
  infer_instance

instance leftMate : Preserves ((Alg2.pentagonator k).leftMate A B C D) := by
  unfold Pentagonator.leftMate
  infer_instance

instance rightMate : Preserves ((Alg2.pentagonator k).rightMate A B C D) := by
  unfold Pentagonator.rightMate
  infer_instance

instance hexRConj : Preserves ((Alg2.hexagonators k).hexRConj A B C).hom := by
  unfold Hexagonators.hexRConj
  infer_instance

instance hexSConj : Preserves ((Alg2.hexagonators k).hexSConj A B C).hom := by
  unfold Hexagonators.hexSConj
  infer_instance

instance hexR₁ : Preserves ((Alg2.hexagonators k).hexR₁ A B C).hom := by
  unfold Hexagonators.hexR₁
  infer_instance

instance fullTwistIso : Preserves ((Alg2.syllepsis k).fullTwistIso A B).hom := by
  unfold Syllepsis.fullTwistIso
  infer_instance

end Preserves

/-- The associahedron axiom. -/
theorem associahedron : (pentagonator k).Associahedron := fun _ _ _ _ _ => eq_of_preserves _ _

/-- The prism axiom with the unit in the second place. -/
theorem unitPrism₂ : (twoUnitors k).UnitPrism₂ (pentagonator k) := fun _ _ _ =>
  eq_of_preserves _ _

/-- The prism axiom with the unit in the third place. -/
theorem unitPrism₃ : (twoUnitors k).UnitPrism₃ (pentagonator k) := fun _ _ _ =>
  eq_of_preserves _ _

/-- The axiom for braiding one object past three. -/
theorem shuffleOneThree : (hexagonators k).ShuffleOneThree (pentagonator k) := fun A B C D => by
  unfold Hexagonators.shuffleOneThreeA Hexagonators.shuffleOneThreeB
  exact eq_of_preserves _ _

/-- The axiom for braiding three objects past one. -/
theorem shuffleThreeOne : (hexagonators k).ShuffleThreeOne (pentagonator k) := fun A B C D => by
  unfold Hexagonators.shuffleThreeOneA Hexagonators.shuffleThreeOneB
  exact eq_of_preserves _ _

/-- The axiom for braiding two objects past two. -/
theorem shuffleTwoTwo : (hexagonators k).ShuffleTwoTwo (pentagonator k) := fun A B C D => by
  unfold Hexagonators.shuffleTwoTwoA Hexagonators.shuffleTwoTwoB
  exact eq_of_preserves _ _

/-- The Breen polytope axiom. -/
theorem breenPolytope : (hexagonators k).BreenPolytope := fun A B C => by
  unfold Hexagonators.breenA Hexagonators.breenB
  exact eq_of_preserves _ _

/-- The syllepsis is compatible with the first hexagonator. -/
theorem compatR : (syllepsis k).CompatR (hexagonators k) := fun A B C => by
  unfold Syllepsis.compatRSide
  exact eq_of_preserves _ _

/-- The syllepsis is compatible with the second hexagonator. -/
theorem compatS : (syllepsis k).CompatS (hexagonators k) := fun A B C => by
  unfold Syllepsis.compatSSide
  exact eq_of_preserves _ _

/-- The syllepsis is symmetric. -/
theorem syllepsis_symmetric : (syllepsis k).Symmetric := fun _ _ => eq_of_preserves _ _

/-- The monoidal structure of the Morita bicategory: the tensor product over `k`, the unit `k`,
the associator, the unitors, the pentagonator and the 2-unitors. -/
def monoidalBicategory : MonoidalBicategory (Alg2.{u} k) where
  toTensorAssociator := tensorAssociator k
  pentagonator := pentagonator k
  associahedron := associahedron k
  tensorUnit := tensorUnit k
  twoUnitors := twoUnitors k
  unitPrism₂ := unitPrism₂ k
  unitPrism₃ := unitPrism₃ k

/-- The *symmetric monoidal Morita bicategory* over a commutative ring `k`: the bicategory
`Morita.Alg2 k` of `k`-algebras, bimodules (composed by the relative tensor product) and maps of
bimodules, with the tensor product over `k` of algebras, of bimodules and of maps of bimodules as
monoidal product and `k` as unit. The associator, unitors and braiding are the bimodules of the
isomorphisms of algebras of the symmetric monoidal category of `k`-algebras, with naturality
2-cells rearranging the tensor factors; the pentagonator, 2-unitors, hexagonators and syllepsis
are the isomorphisms of bimodules carrying `1 ⊗ ⋯ ⊗ 1` to `1 ⊗ ⋯ ⊗ 1`.

See more: bdsv-modular-categories-bordism p.57
See more: schommer-pries-thesis-2d-extended-tqft p.264
Convention: a 1-cell `A ⟶ B` is an `(A, B)`-bimodule (the thesis takes `(B, A)`-bimodules, its entry `(A, B)`); the inverse of each structure 1-cell is the bimodule of the inverse isomorphism of algebras. -/
def symMonBicat : SymMonBicat.{u, u + 1, u + 1} where
  carrier := Alg2.{u} k
  monoidal := monoidalBicategory k
  sylleptic :=
    { braiding := braiding k
      hexagonators := hexagonators k
      shuffleOneThree := shuffleOneThree k
      shuffleThreeOne := shuffleThreeOne k
      shuffleTwoTwo := shuffleTwoTwo k
      breenPolytope := breenPolytope k
      syllepsis := syllepsis k
      compatR := compatR k
      compatS := compatS k }
  isSymmetric := syllepsis_symmetric k

end Alg2

end Morita
