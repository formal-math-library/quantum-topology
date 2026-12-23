/-
A diagram of the unknot that is read at both of its basepoints.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered.Sanity
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereAxes
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Basic

/-!
# A diagram of the unknot with its two readings

The mapping cones of the surgery formulas end in a homotopy equivalence from `C{j ≥ 0}` to
`C{i ≥ 0}`.  In the sources it is one that Heegaard moves induce; in `KnotFloer.coneDifferential`
it is any flip equivalence.  By `FurtherNotions.KnotFloer.HeegaardFlip.isHeegaardFlip_iff` these are the
same maps up to homotopy, for a diagram of a knot in the three-sphere that is read at both
basepoints.  Here is such a diagram.

## Main results

* `FurtherNotions.KnotFloer.HeegaardFlip.exists_isSecondReading_unknot`: the diagram of genus zero of
  the unknot.
-/

open Finsupp FloerAnalysis HeegaardFloer KnotFloer KnotFloer.SurgeryFormula SphereVertices
open Metric (sphere)
open scoped Manifold

noncomputable section

namespace FurtherNotions.KnotFloer.HeegaardFlip

/-- The complex of one generator in gradings zero. -/
def pointComplex (G : Type*) [Unique G] : KnotComplex G where
  differential := 0
  maslov := 0
  alexander := 0
  finite_generator := inferInstance
  differential_sq := LinearMap.zero_comp _
  maslov_differential x y m hm := by simp at hm
  alexander_differential x y m hm := by simp at hm

/-- It has exactly one flip equivalence up to homotopy. -/
theorem hasFlipEquivalence_pointComplex (G : Type*) [Unique G] :
    HasFlipEquivalence (pointComplex G) := by
  have h0 : constantPart (pointComplex G).differential = 0 := by
    ext1 x
    exact LinearMap.ext_ring (by simp [constantPart_single, pointComplex])
  have h1 : constantPart (pointComplex G).swap.differential = 0 :=
    Counts.ext_entries fun x y => by
      rw [constantPart_swap_differential_single_apply]
      simp [infinityDifferential, pointComplex]
  refine hasFlipEquivalence (hasSphereColumn_of_isSphereHomology _ ?_)
    (hasSphereRow_of_isSphereHomology _ ?_)
  · exact h0 ▸ (KnotFilteredSanity.isSphereHomology_zero_iff_of_unique _).2 rfl
  · exact h1 ▸ (KnotFilteredSanity.isSphereHomology_zero_iff_of_unique _).2 rfl

/-- The diagram of genus zero of the three-sphere with the points `0` and `∞` marked. -/
abbrev genusZero : AnalyticDiagram (Manifold.sphereOrientation 3) := twoMarked

/-- It is a diagram of the unknot, with the second basepoint at infinity. -/
theorem isKnotDiagram_genusZero : Manifold3.IsKnotDiagram genusZero.genus 1 genusZero.lowerBody
    genusZero.upperBody (fun i => genusZero.inclusion ∘ genusZero.lower i)
    (fun i => genusZero.inclusion ∘ genusZero.upper i)
    (fun _ => genusZero.inclusion genusZero.basepoint)
    (fun _ => genusZero.inclusion OnePoint.infty) Knot.unknot.toSphere := by
  have h := SphereDiagram.isKnotDiagram (fun i => SphereDiagram.embed ∘ i.elim0)
    fun i => SphereDiagram.embed ∘ i.elim0
  have hc : ∀ q, (fun _ : Fin 1 => SphereDiagram.embed q) = ![SphereDiagram.embed q] :=
    fun q => funext fun i => by fin_cases i; rfl
  rw [← hc, ← hc] at h
  exact h

/-- Without circles every class has Maslov index zero. -/
theorem maslovIndex_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (a b : Fin 0 → Set S) {x y : SymmetricProductSpace S 0}
    (φ : WhitneyClass (torus a) (torus b) x y) (μ : ℤ) :
    HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ ↔ μ = 0 :=
  have := SphereDiagram.subsingleton_symmetricProduct S
  PointModel.hasClassMaslovIndex_iff _ _ _ φ μ

/-- Without circles every class has multiplicity zero. -/
theorem multiplicity_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (a b : Fin 0 → Set S)
    {x y : SymmetricProductSpace S 0} (φ : WhitneyClass (torus a) (torus b) x y) (p : S) (k : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk a b p φ k ↔ k = 0 :=
  have := SphereDiagram.subsingleton_symmetricProduct S
  PointModel.hasClassMultiplicity_iff _ _ _ p φ k

/-- The diagram of genus zero of the unknot is read at both basepoints by vertices. -/
theorem exists_isSecondReading_unknot :
    ∃ (w p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : (sphereAt w).SpinClass)
      (n : FloerVertex (sphereAt w) .plus s)
      (m : FloerVertex { sphereAt w with basepoint := p } .plus s) (z : n.diagram.Surface)
      (C : KnotComplex n.diagram.Generator), IsSecondReading m n ∧ n.diagram.inclusion z = p ∧
        IsKnotComplex Knot.unknot.toSphere n.diagram z n.path C ∧ Nonempty (FlipEquivalence C) := by
  have : PreconnectedSpace genusZero.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_of_genus_eq_zero genusZero rfl
  have hD : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) genusZero.genus 1
      genusZero.lowerBody genusZero.upperBody (fun i => genusZero.inclusion ∘ genusZero.lower i)
      (fun i => genusZero.inclusion ∘ genusZero.upper i)
      (fun _ => genusZero.inclusion OnePoint.infty) genusZero.inclusion :=
    ⟨isKnotDiagram_genusZero.isPointed.2, genusZero.isDiagram.complexStructure,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let D' : AnalyticDiagram (Manifold.sphereOrientation 3) :=
    { genusZero with
      basepoint := OnePoint.infty
      isDiagram := hD
      basepoint_mem_marked := Or.inr rfl }
  have : PreconnectedSpace D'.Surface := inferInstanceAs (PreconnectedSpace (OnePoint ℂ))
  obtain ⟨hU⟩ : Nonempty (Unique genusZero.Generator) :=
    have := SphereDiagram.subsingleton_symmetricProduct (OnePoint ℂ)
    PointModel.nonempty_unique_generator (S := OnePoint ℂ) SymmetricProductSpace.mk _ _
  have : Finite genusZero.Generator := @Finite.of_subsingleton _ (@Unique.instSubsingleton _ hU)
  have hμ := fun (x y : genusZero.Generator) φ h =>
    one_ne_zero ((maslovIndex_iff (Set.range ∘ genusZero.lower) (Set.range ∘ genusZero.upper)
      (x := x.1) (y := y.1) φ 1).1 h)
  refine ⟨SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ), SphereDiagram.embed OnePoint.infty,
    frameClass, ⟨genusZero, J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _, hJ⟩,
    ⟨D', J, rfl, isAdmissibleFor_of_genus_eq_zero _ rfl _ _,
      (GenericPaths.eq_of_genus_eq_zero D' rfl).symm ▸ hJ.1⟩, OnePoint.infty,
    pointComplex genusZero.Generator, ⟨_, hD, Or.inr rfl, rfl⟩, rfl,
    ⟨maslovPiece 0, IsKnotFilteredComplex.level 0, SphereDiagram.exists_diagram _ _,
      (VanishingDifferential.minusDifferential_eq_zero J hμ _).symm,
      ⟨hJ.1.1, fun x y φ h => absurd h (hμ x y φ)⟩, fun x y φ h => absurd h (hμ x y φ),
      ⟨?_, ?_⟩, ?_, ?_, fun _ => rfl, fun _ => rfl⟩,
    ⟨hasFlipEquivalence_pointComplex genusZero.Generator⟩⟩
  · intro x y φ μ k h h'
    rw [(maslovIndex_iff _ _ φ μ).1 h, (multiplicity_iff _ _ φ _ k).1 h']
    rfl
  · intro x y φ k l h h'
    rw [(multiplicity_iff _ _ φ _ k).1 h, (multiplicity_iff _ _ φ _ l).1 h']
    rfl
  · have h0 : IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk
        (Set.range ∘ genusZero.lower) (Set.range ∘ genusZero.upper) genusZero.basepoint J = 0 :=
      VanishingDifferential.linearCombination_diskCount_eq_zero J hμ fun _ _ φ =>
        HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ genusZero.lower)
          (Set.range ∘ genusZero.upper) genusZero.basepoint φ 0
    exact h0 ▸
      (KnotFilteredSanity.isSphereHomology_zero_iff_of_unique (G := genusZero.Generator) _).2 rfl
  · refine (Alexander.NormalizedPolynomialSanity.isNormalizedAlexanderPolynomial_unknot_iff _).2 ?_
    refine (KnotFilteredSanity.eulerSum_unique (G := genusZero.Generator) _ _).trans ?_
    simp [pointComplex]

end FurtherNotions.KnotFloer.HeegaardFlip

end
