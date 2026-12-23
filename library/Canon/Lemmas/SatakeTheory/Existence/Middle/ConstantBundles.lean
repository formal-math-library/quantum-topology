import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantSections
import Canon.Lemmas.SatakeTheory.Existence.TrivialBundles

/-!
# Trivial bundles are constant

A map of operations that keeps the output keeps the classes of linked labels of a tuple.  So the
section of the spectral space with one point of `W` at all classes is constant over it, and so is
the section of the middle space of kernels that it gives.

## Main results

* `SatakeTheory.isConstantSectionAlong_ofPoint`
* `SatakeTheory.isConstantSectionOver_middleSpace`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory Simplicial
  InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (π : Prestack.point k ⟶ W) {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} (hf : KeepsOutput f)

include hf

/-- **The bundles given by one point are constant** along homotopies over a map of operations that
keeps the output. -/
theorem isConstantSectionAlong_ofPoint {K : SSet.{u + 1}}
    {t : K ⊗ Δ[1] ⟶ (operationTuples X).left} {b : K ⟶ animatedAlgebras k}
    (ht : t ≫ (operationTuples X).hom ≫ fst _ _ =
      snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hb : t ≫ operationTuples.toAlgebras X = fst _ _ ≫ b) :
    IsConstantSectionAlong (spectralSpace X W).hom (spectralSpace.ofPoint X π) t :=
  let ⟨_, d, J, hJ, hs⟩ := variablePower.exists_isPullback_constant (q := W.proj)
    (isConstantAlong_classesOver (keepsOutput_homotopyEdge hf ht) hb) hb
  ⟨_, _, J, variablePower.constant d b (Prestack.Hom.points π) (Over.w π.hom), hJ, rfl, hs _ _⟩

/-- **The section of the middle space given by one point is constant** over maps of operations that
keep the output. -/
theorem isConstantSectionOver_middleSpace (H : Type u) [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [IsProper X.hom] :
    IsConstantSectionOver (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)
      (middleSpace.toChains k H (spectralSpace X W))
      (middleSpace.ofSection k H (spectralSpace.ofPoint_hom X π)) f := fun K L b hω hb => by
  have e := automorphicPoints.toTuples_hom k H X
  refine IsConstantSectionAlong.of_isPullback (IsPullback.of_hasPullback _ _)
    (middleSpace.ofSection_toChains k H _) (pullback.lift_fst _ _ _)
    (isConstantSectionAlong_ofPoint π hf (b := b) ?_ ?_)
  · rw [Category.assoc, ← Category.assoc (automorphicPoints.toTuples k H X), e]
    exact hω
  · rw [Category.assoc, ← Category.assoc (automorphicPoints.toTuples k H X), e]
    exact hb

end SatakeTheory

end
