/-
The degree and the levels of the two generators of the sphere diagram with two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairClasses
import Canon.Models.FloerAnalysis.SpherePairLevels

/-!
# The two generators of the sphere diagram

In the diagram of the two great circles a bigon without a basepoint leads from the generator at
`1` to the generator at `-1`.  Its class has Maslov index one, so `1` lies one degree above `-1`;
and it has multiplicity one at the point in that bigon and zero at the point in the other, so the
levels for these two points differ by one on the two generators.

## Main results

* `FloerAnalysis.SpherePair.exists_bigonClass`: the class of the bigon.
* `FloerAnalysis.SpherePair.hasDegreeDifference_plus_minus`: the degree.
* `FloerAnalysis.SpherePair.sub_eq_one_of_isLevel`: the levels.
-/

open Set Topology OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.SpherePair

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold

/-- The bigon without a basepoint that holds the first filtering point gives a class from `1` to
`-1` of index one, with multiplicity one at that point and zero at the other three reference
points. -/
theorem exists_bigonClass {a b : Fin 1 → Set (OnePoint ℂ)} (ha : a = realCircle)
    (hb : b = unitCircle) :
    ∃ φ : WhitneyClass (torus a) (torus b) plusPoint minusPoint, IsMaslovIndex a b φ 1 ∧
      ∀ j, HasClassMultiplicity SymmetricProductSpace.mk a b (regionMark j) φ
        (if j = 1 then 1 else 0) := by
  subst ha hb
  have hW : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1)
      (pt (-1)) (bigon 1) := isWhitneyDisk_bigon 1
  refine ⟨MaslovTransport.classEquiv (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
    (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle _ _
    (bigonClass 1 hW), ?_, fun j => ?_⟩
  · exact (ComplexTransport.hasClassMaslovIndex_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ))
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle _ 1).2
      ((hasClassMaslovIndex_bigonClass_iff hW 1).2 rfl)
  · exact (ComplexTransport.hasClassMultiplicity_classEquiv_iff
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toHomeomorph
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle _ _ _).2
      ((hasClassMultiplicity_bigonClass_iff hW (im_regionPoint_ne_zero j)
        (norm_regionPoint_ne_one j) (sameRegion_regionPoint_iff.2 rfl) _).2 rfl)

/-- The generator at `1` lies one degree above the generator at `-1`. -/
theorem hasDegreeDifference_plus_minus : diagram.HasDegreeDifference plus minus 1 := by
  obtain ⟨φ, hμ, hn⟩ := exists_bigonClass curves_eq.1 curves_eq.2
  refine ⟨φ, 1, fun _ => 0, hμ, fun i => ?_, by simp [maslovDifference]⟩
  have h : ∀ m : Fin 2, (if (![0, 3] m : Fin 4) = 1 then (1 : ℤ) else 0) = 0 := by
    intro m; fin_cases m <;> rfl
  have h' := hn (![0, 3] i)
  rw [h i] at h'
  exact h'

/-- The levels for the two points in the bigons differ by one on the two generators. -/
theorem sub_eq_one_of_isLevel {L : diagram.Generator → ℤ} (hL : diagram.IsLevel bigonPoints L) :
    L plus - L minus = 1 := by
  classical
  obtain ⟨φ, -, hn⟩ := exists_bigonClass curves_eq.1 curves_eq.2
  have hne : regionMark 1 ≠ regionMark 2 := fun h => by
    have h' := congrArg bigonDifference h
    rw [bigonDifference_regionMark, bigonDifference_regionMark] at h'
    simp at h'
  have hw : ∀ i, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ diagram.lower)
      (Set.range ∘ diagram.upper) (diagram.w i) φ 0 := by
    intro i
    have h : ∀ m : Fin 2, (if (![0, 3] m : Fin 4) = 1 then (1 : ℤ) else 0) = 0 := by
      intro m; fin_cases m <;> rfl
    have h' := hn (![0, 3] i)
    rw [h i] at h'
    exact h'
  have hz : ∀ p ∈ bigonPoints, HasClassMultiplicity SymmetricProductSpace.mk
      (Set.range ∘ diagram.lower) (Set.range ∘ diagram.upper) p φ
      (if p = regionMark 1 then 1 else 0) := by
    intro p hp
    obtain h | h : p = regionMark 1 ∨ p = regionMark 2 :=
      (Finset.mem_insert.1 (show (p : OnePoint ℂ) ∈ ({regionMark 1, regionMark 2} :
        Finset (OnePoint ℂ)) from hp)).imp_right Finset.mem_singleton.1
    · subst h
      have h1 := hn 1
      rw [if_pos rfl] at h1
      exact (congrArg (HasClassMultiplicity _ _ _ (regionMark 1) φ) (if_pos rfl)).mpr h1
    · subst h
      have h2 := hn 2
      rw [if_neg (by decide)] at h2
      exact (congrArg (HasClassMultiplicity _ _ _ (regionMark 2) φ) (if_neg hne.symm)).mpr h2
  have h := hL plus minus φ 0 _ hw hz
  rw [h]
  refine (Finset.sum_pair (a := regionMark 1) (b := regionMark 2)
    (f := fun p => (if p = regionMark 1 then (1 : ℤ) else 0) - 0) hne).trans ?_
  simp [hne.symm]

/-- Every level for the two points is strictly higher at `1` than at `-1`, so a constant is no
level for them. -/
theorem not_isLevel_const (c : ℤ) : ¬ diagram.IsLevel bigonPoints (fun _ => c) := fun h => by
  have h1 := sub_eq_one_of_isLevel h
  simp at h1

end FloerAnalysis.SpherePair
