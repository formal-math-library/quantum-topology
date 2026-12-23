/-
The homogeneous generator over the integers is one element up to sign.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.GeneratorMultiple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ReducedSteps
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TripleValue

/-!
# The homogeneous generator up to sign

Over the integers a homogeneous hat class of the fibred manifold of a surgery on a binding that goes
to a generator of the plus group is unique up to sign at each diagram.  For systems of orientations
with the absolute signs, moves carry the one of a diagram to the one of another, up to sign.

## Main result

* `RefinedNotions.OpenBookClass.of_eq_of_isHomogeneousGenerator`: one element.
-/

open Set HeegaardFloer HeegaardFloer.AnalyticDiagram FloerAnalysis StatementNotions
open StatementNotions.SignedFloerLimit (HasAbsoluteClass)
open StatementNotions.StepParity RefinedNotions.SignedNaturality
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.ContactClass hiding integralGroup
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {n n' : FloerVertex (reversed S.result) .hat S.canonicalClass}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

/-- Generators of one degree have one parity. -/
theorem negOnePow_parity_eq {Y : BasedThreeManifold} {D : AnalyticDiagram Y.orientation}
    {G : Set D.Generator} (x y : G) (h : IsHomogeneousGenerator.sameDegree
      (fun (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x.1 : D.SymProduct) y.1) (n : ℤ) =>
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ n)
      (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper))) :
    (parity x.1).negOnePow = (parity y.1).negOnePow := by
  rw [negOnePow_parity, negOnePow_parity, torusSign_eq_of_sameDegree h]

/-- The differential of the plus complex over the integers squares to zero at a vertex of the fibred
manifold. -/
theorem levelDifferential_plus_vertex (n : FloerVertex (reversed S.result) .hat S.canonicalClass)
    (o : n.diagram.Orientations) :
    levelDifferential (diskCoefficient o n.path (n.diagram.spinGenerators S.canonicalClass))
        Flavour.plus.levels ∘ₗ
      levelDifferential (diskCoefficient o n.path (n.diagram.spinGenerators S.canonicalClass))
        Flavour.plus.levels = 0 :=
  have hd : 0 < n.diagram.genus + 1 - 1 := genus_pos_of_bindingSurgery S n.diagram
  levelDifferential_plus_comp_self_of_antichain
    (FloerTheory.GenericPaths.isRegular_of_mem hd n.mem_generic)
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n.isAdmissible) o

/-- The groups over the integers of the fibred manifold are not zero. -/
theorem nontrivial_integralGroup (hS : HasCyclicPlusGroup S)
    (n : FloerVertex (reversed S.result) .hat S.canonicalClass) (o : n.diagram.Orientations) :
    Nontrivial (integralGroup n o) := by
  have := AnalyticBridge.finite_generator n.diagram
  obtain ⟨a, ha⟩ := exists_isHomogeneousGenerator_vertex hS n o
  obtain ⟨g, hg, -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n o a
  obtain ⟨p⟩ := Supplements.ContactIndependence.nonempty_plusGroup_equiv hS n
    (genus_pos_of_bindingSurgery S n.diagram) o
  refine ⟨a, 0, fun h => ne_zero_of_isModTwoReduction
    (FloerTheory.ContactClass.countsReduce_vertex n o) (fun x y n hn => if_pos hn)
    (levelDifferential_plus_vertex n o) p ha hg ?_⟩
  exact (FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n o 0).unique (h ▸ hg)
    ⟨0, 0, rfl, by simp, rfl⟩

/-- **The homogeneous generator** is one element up to sign for all systems of orientations with the
absolute signs. -/
theorem of_eq_of_isHomogeneousGenerator
    (H : HasAbsoluteClass (X := reversed S.result) S.canonicalClass) (hS : HasCyclicPlusGroup S)
    (h : IsAbsoluteFor (X := reversed S.result) S.canonicalClass o)
    (h' : IsAbsoluteFor (X := reversed S.result) S.canonicalClass o')
    {a : integralGroup n o} {a' : integralGroup n' o'}
    (ha : n.diagram.IsHomogeneousGenerator o n.path (n.diagram.spinGenerators S.canonicalClass) a)
    (ha' : n'.diagram.IsHomogeneousGenerator o' n'.path
      (n'.diagram.spinGenerators S.canonicalClass) a') :
    SignedFloerLimit.of n o a = SignedFloerLimit.of n' o' a' := by
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator n'.diagram
  obtain ⟨e, he, hp, m, hm, hr⟩ := exists_companion H (nontrivial_integralGroup hS n o) h h'
  obtain ⟨g, hg, -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n o a
  obtain ⟨g', hg', -⟩ := FloerTheory.ContactClass.existsUnique_reducesModTwo_vertex n' o' a'
  obtain ⟨p⟩ := Supplements.ContactIndependence.nonempty_plusGroup_equiv hS n'
    (genus_pos_of_bindingSurgery S n'.diagram) o'
  have hgg : m g = g' := (bijective_floerLimit_of n').1 ((hm g).trans
    (floerLimit_of_eq_of_isPlusGenerator (isPlusGenerator_of_isHomogeneousGenerator hS ha hg)
      (isPlusGenerator_of_isHomogeneousGenerator hS ha' hg')))
  have key := eq_or_eq_neg_of_shiftsParts (c := diskCoefficient o n.path _)
    (c' := diskCoefficient o' n'.path _) (fun x y n hn => if_pos hn)
    (levelDifferential_plus_vertex n o) (fun x y n hn => if_pos hn)
    (levelDifferential_plus_vertex n' o') (lowersByOne n'.diagram n'.path _)
    (FloerTheory.ContactClass.countsReduce_vertex n' o') hp negOnePow_parity_eq negOnePow_parity_eq
    ha ha' p (hgg ▸ hr a g hg) hg'
  rcases key with h1 | h1
  · exact (he a).symm.trans (congrArg _ h1)
  · exact (he a).symm.trans ((congrArg _ h1).trans (signedFloerLimit_of_neg o' a'))

end RefinedNotions.OpenBookClass

end
