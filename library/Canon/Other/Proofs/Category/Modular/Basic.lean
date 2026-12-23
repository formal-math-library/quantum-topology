import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.SphericalDimension

/-!
# Pre-modular and modular categories

A pre-modular category is a fusion category with a ribbon structure; this is the class
`IsPremodularCategory`, which every ribbon fusion category satisfies by an instance. We define
its numerical invariants over the set `SimpleClass C` of classes of simple objects, namely the
dimensions, twists, `S`- and `T`-matrix and Gauss sums, and the property of being modular.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C]

noncomputable instance [Limits.HasZeroMorphisms C] : DecidableEq (SimpleClass C) :=
  Classical.decEq _

noncomputable instance [Limits.HasZeroMorphisms C] [Finite (SimpleClass C)] :
    Fintype (SimpleClass C) :=
  Fintype.ofFinite _

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [HasScalarEnd_o k (𝟙_ C)]

section Pivotal

variable [RightRigidCategory C] [PivotalCategory C]

variable [BraidedCategory C]

/-- The trace of the double braiding of two objects as a scalar: the invariant of the Hopf link
whose components are coloured by `X` and `Y`.


-/
noncomputable def hopfLinkScalar (X Y : C) : k :=
  endScalar k (catTrace ((β_ X Y).hom ≫ (β_ Y X).hom))

variable (C) in
/-- The S-matrix: rows and columns are indexed by the classes of simple objects, and the entry at
two classes is the trace of the double braiding of their representatives.


-/
noncomputable def sMatrix : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of fun s t => hopfLinkScalar k s.rep t.rep

variable (C) in
/-- The S-matrix with a dual in the row index, as Rowell and Wang define it: the entry at two
classes is the trace of the double braiding of the dual of the first representative with the
second one.


-/
noncomputable def sMatrixDual : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.of fun s t => hopfLinkScalar k (s.rep)ᘁ t.rep

variable (C) in
/-- The normalised S-matrix for a choice `D` of square root of the global dimension: the S-matrix
divided by `D`.


-/
noncomputable def normalizedSMatrix [IsSpherical C] [Finite (SimpleClass C)] (D : k)
    (_hD : D ^ 2 = sphericalDim k C) : Matrix (SimpleClass C) (SimpleClass C) k :=
  D⁻¹ • sMatrix k C

end Pivotal

section Ribbon

variable [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]

/-- The scalar by which the twist acts on an object with scalar endomorphisms, for example on a
simple object over an algebraically closed field.

-/
noncomputable def twistScalar (X : C) [HasScalarEnd_o k X] : k :=
  endScalar k (RibbonCategory.twist X).hom

variable (C) [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]

/-- The T-matrix: the diagonal matrix of the twists of the simple objects.


-/
noncomputable def tMatrix : Matrix (SimpleClass C) (SimpleClass C) k :=
  Matrix.diagonal fun s => twistScalar k s.rep

variable [Finite (SimpleClass C)]

/-- The Gauss sum `τ⁺`: the sum over the classes of simple objects of the twist times the square
of the dimension.

-/
noncomputable def gaussSum : k :=
  ∑ s : SimpleClass C, twistScalar k s.rep * qdim k s.rep ^ 2

/-- The Gauss sum `τ⁻`: the sum over the classes of simple objects of the inverse twist times the
square of the dimension.

-/
noncomputable def gaussSumInv : k :=
  ∑ s : SimpleClass C, (twistScalar k s.rep)⁻¹ * qdim k s.rep ^ 2

end Ribbon

end Canon

namespace Canon

universe w v u

/-- A modular category: a pre-modular category (a fusion category with a ribbon structure) whose
S-matrix is invertible.


-/
class IsModularCategory (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [BraidedCategory C] [RibbonCategory C] : Prop
    extends IsFusionCategory k C where
  /-- The S-matrix is invertible. -/
  isUnit_sMatrix : ∀ [Finite (SimpleClass C)], IsUnit (sMatrix k C)

end Canon
