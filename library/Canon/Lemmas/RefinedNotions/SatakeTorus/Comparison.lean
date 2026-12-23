import Canon.LanglandsStatement.SatakeTorus.Fusion

/-!
# The Satake category of a torus is symmetric monoidal, and so is its comparison with stalks

The equivariant D-modules on the affine Grassmannian of a torus, with convolution and with the
commutativity constraint given by fusion, are a symmetric monoidal category, and taking stalks at
the rational points is a symmetric monoidal equivalence.

## Main definitions

* `RefinedNotions.TorusDModule.symmetricConvolution`: the symmetric monoidal category.
* `RefinedNotions.TorusDModule.stalksBraided`: the comparison with stalks is symmetric monoidal.
* `RefinedNotions.TorusDModule.stalksDeltaIso`: it respects the delta modules.
* `RefinedNotions.TorusDModule.deRhamStalksIso`: it respects de Rham cohomology.

## Main results

* `RefinedNotions.TorusDModule.braiding_eq_fusionConstraint`: the symmetry is the constraint of fusion
  for every curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open StatementNotions.SatakeTorus LanglandsSatake.Torus RefinedNotions.SatakeTorus

namespace RefinedNotions.TorusDModule

open scoped Classical

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (M : Type u) [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

/-- **The symmetric monoidal category** of equivariant D-modules on the affine Grassmannian of a
torus: convolution with the exchange of the factors. -/
@[instance_reducible]
def symmetricConvolution :
    letI := convolutionMonoidal k M
    SymmetricCategory (TorusDModule k M) :=
  letI := LanglandsSatake.Torus.convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  (inferInstance : SymmetricCategory (Monoidal.Transported (dModuleEquivalence k M).symm))

/-- **The comparison with stalks is symmetric monoidal.** -/
@[instance_reducible]
def stalksBraided :
    letI := convolutionMonoidal k M
    letI := symmetricConvolution k M
    letI := LanglandsSatake.Torus.convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    (dModuleEquivalence k M).functor.Braided :=
  letI := LanglandsSatake.Torus.convolutionMonoidal k M
  letI := plainConvolutionSymmetric k M
  (inferInstance : (Monoidal.equivalenceTransported (dModuleEquivalence k M).symm).inverse.Braided)

/-- **De Rham cohomology is that of the stalks.** -/
def deRhamStalksIso :
    deRhamCohomology k M ≅ (dModuleEquivalence k M).functor ⋙ TorusSatakeCat.deRhamCohomology :=
  .symm <| NatIso.ofComponents
    (fun A => Sigma.mapIso fun y => (GradedObject.eval y).mapIso (stalksDModuleIso A))
    fun φ => (Sigma.map_comp_map _ _).trans <|
      (congrArg Limits.Sigma.map (funext (stalksDModuleIso_naturality φ))).trans
        (Sigma.map_comp_map _ _).symm

variable {k M}

/-- **The delta module at a point is that of the stalks.** -/
def stalksDeltaIso (y : TorusGrassmannianPoints k M) :
    (dModuleEquivalence k M).functor.obj (delta y) ≅ TorusSatakeCat.delta y :=
  (familyEquivalence k M).functor.mapIso (rationalValuesOfFamilyIso _)

variable {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [ConnectedSpace X.left]

omit [CharZero k] in
/-- The constraint of fusion of the stalks is the plain exchange. -/
theorem braiding_eq_stalks_fusionConstraint (A B : TorusSatakeCat k M) :
    letI := LanglandsSatake.Torus.convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    β_ A B = LanglandsStatement.fusionConstraint X A B :=
  LanglandsStatement.eq_fusionConstraint X (pairToConvolution_comp_exchangeFactors A B).symm

variable (X) in
/-- **The symmetry is the constraint given by fusion**, for every curve. -/
theorem braiding_eq_fusionConstraint (A B : TorusDModule k M) :
    letI := convolutionMonoidal k M
    letI := symmetricConvolution k M
    β_ A B = fusionConstraint X A B :=
  congrArg (dModuleEquivalence k M).inverse.mapIso (braiding_eq_stalks_fusionConstraint _ _)

end RefinedNotions.TorusDModule

end
