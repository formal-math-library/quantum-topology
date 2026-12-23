import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.FaithfulSections
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.SpectralKernel
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.TupleKernel

/-!
# Sheaves on tuples with bundles of a reductive group

For the classifying stack of a connected reductive group, the morphisms of sheaves on the tuples
with bundles that vanish at the trivial bundles are nilpotent, over every tuple of colours.

## Main results

* `SatakeTheory.faithful_trivialBundle`: sheaves on products with the classifying stack.
* `SatakeTheory.isNilpotentClass_trivialBundles`: sheaves on tuples with bundles.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  ClassicalLanglands
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- The homotopy category of a stable infinity-category satisfies the octahedral axiom. -/
instance StableHomotopy.isTriangulated {C : SSet.{u}} (hC : IsStableCategory C) :
    IsTriangulated (StableHomotopy hC) :=
  letI := hoPreadditive hC
  letI := suspensionHasShift hC
  have := hC.quasicategory
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  letI := cofiberPretriangulated hC (suspensionShiftIso hC)
  isTriangulated_of_isCofiberTriangle hC (φ := suspensionShiftIso hC) fun _ => Iff.rfl

/-- Pullback of sheaves is faithful when it is on the monoidal homotopy categories. -/
theorem faithful_sheafHomotopyMap {U V : Prestack k} {φ : U ⟶ V} (h : (colourPullback φ).Faithful) :
    (sheafHomotopyMap φ).Faithful := by
  have : (toSheafColours U).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor U)
  have : (toSheafColours V).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor V)
  have : (sheafPullback φ ⋙ toSheafColours U).Faithful :=
    Functor.Faithful.of_iso (F := toSheafColours V ⋙ colourPullback φ)
      (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ))
  exact Functor.Faithful.of_comp (sheafPullback φ) (toSheafColours U)

section

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) {π : point k ⟶ Z}
  (hπ : IsTrivialTorsorPoint k H η π)
include hH hη hπ

/-- Pullback along the trivial bundle of products with a classifying stack is faithful. -/
theorem faithful_trivialBundle (K : Prestack k) :
    (sheafHomotopyMap (prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful := by
  refine faithful_sheafHomotopyMap (faithful_colourPullback_section hH hη hπ (q := prod.fst Z K)
    (p := prod.snd Z K) ?_ ?_ (prod.lift_fst _ _))
  · rw [show prod.lift (prod.fst Z K) (prod.snd Z K) = 𝟙 _ from prod.hom_ext
      (by rw [Prestack.prod.lift_fst, Category.id_comp])
      (by rw [Prestack.prod.lift_snd, Category.id_comp])]
    exact isPointwiseEquivalence_id _
  · rw [Prestack.prod.lift_snd]
    exact isPointwiseEquivalence_id K

variable (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  [InnerFibration (sheafFamily.proj (spectralSpace.toOperation X Z) (spectralSpace.toAlgebras X Z))]
  [InnerFibration (sheafFamily.proj ((operationTuples X).hom ≫ fst _ _)
    (operationTuples.toAlgebras X))] (Y : FactorisationOperad.{u + 1})

/-- **The morphisms of sheaves that vanish at trivial bundles are nilpotent**, over all tuples of
colours. -/
theorem isNilpotentClass_trivialBundles : IsNilpotentClass (kernelClass
    (tuplePullbackHo (spectralSpace.ofPoint_toOperation (X := X) π)
      (spectralSpace.ofPoint_toAlgebras π) Y)) :=
  isNilpotentClass_tuplePullbackHo (leftFibrations_lift_spectralSpace X Z)
    (leftFibrations_lift_operationTuples X) _ _ fun i => isNilpotentClass_ofPoint (X := X) π
      (colourIdentity Y i) (faithful_trivialBundle hH hη hπ) hη.2.1.2.1

end

end SatakeTheory

end
