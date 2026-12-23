/-
The records of the torus with a moving complex structure, and their symmetric products.
-/
import Canon.Lemmas.FloerTheory.CorrectionTermTests.GenusOneValues
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedSigns
import Canon.Lemmas.StatementNotions.SignedPerturbation.MatchedGenerators
import Canon.Lemmas.StatementNotions.StepMap.MovingTorus

/-!
# A torus with a moving complex structure

The twists of the torus of two angles fix the two circles of the standard diagram of genus one of
the three-sphere.  So they identify the symmetric products of the records with different complex
structures.

## Main results

* `StatementNotions.carriedPath_mem_diagramPaths`: the complex structure after a twist is nearly
  symmetric.
* `StatementNotions.discCount_record`: no disc is counted on the records.
-/

open scoped Manifold ContDiff
open FurtherTheory.MovingTorus FloerTheory.TorusTwist FloerAnalysis HeegaardFloer Set
open FloerAnalysis.Orientation (diagramPaths)
open FurtherProofs.ContactClass (carriedPath)

noncomputable section

namespace StatementNotions

/-- The inverse of the map of a twist is the map of the opposite twist. -/
theorem symTwist_symm (a : ℝ) : (symTwist a).symm = symTwist (-a) :=
  Diffeomorph.ext fun x => pointDiffeo.injective <| (pointDiffeo.apply_symm_apply _).trans
    ((congrArg (fun b => twist b (pointDiffeo x)) (neg_neg a)).symm.trans
      (pointDiffeo_symTwist (-a) x).symm)

/-- The map of a twist fixes the points of both tori. -/
theorem symTwist_eq_self (a : ℝ) {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∪
      torus (range ∘ TorusSphereMaps.upperCircle)) : symTwist a x = x := by
  refine pointDiffeo.injective ((pointDiffeo_symTwist a x).trans ?_)
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨u, hu⟩ := hp 0
    exact (congrArg (twist (-a)) (pointDiffeo_mk p)).trans ((congrArg (twist (-a)) hu).symm.trans
      ((congrFun ((isTwist (-a)).lower (show Fin 1 from 0)) u).trans
        (hu.trans (pointDiffeo_mk p).symm)))
  · obtain ⟨u, hu⟩ := hp 0
    exact (congrArg (twist (-a)) (pointDiffeo_mk p)).trans ((congrArg (twist (-a)) hu).symm.trans
      ((congrFun ((isTwist (-a)).upper (show Fin 1 from 0)) u).trans
        (hu.trans (pointDiffeo_mk p).symm)))

/-- On the torus a map of points moves the tuple of one point as the point. -/
theorem pointDiffeo_of_carries {h : AngleTorus → AngleTorus}
    {x y : SymmetricProductSpace AngleTorus 1} (H : Carries h x y) :
    pointDiffeo y = h (pointDiffeo x) := by
  obtain ⟨p, σ, rfl, rfl⟩ := H
  rw [pointDiffeo_mk, pointDiffeo_mk]
  exact congrArg (h ∘ p) (Subsingleton.elim (σ 0) 0)

/-- The map of a twist from the symmetric product of the first record to that of another one. -/
abbrev recordTwist (a : ℝ) : (record 0).SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin ((record 0).genus + 1 - 1) → ℂ),
    𝓘(ℝ, Fin ((record a).genus + 1 - 1) → ℂ)⟯ (record a).SymProduct := symTwist a

/-- The complex structure after a twist is a nearly symmetric path of the first record. -/
theorem carriedPath_mem_diagramPaths (a : ℝ) :
    carriedPath (symTwist a).symm (complexStructurePath (SymmetricProductSpace AngleTorus 1)) ∈
      diagramPaths (record 0) := by
  rw [symTwist_symm]
  obtain ⟨-, ⟨-, -, -, -, -, -, hg⟩, -⟩ := (record 0).exists_isNearlySymmetric
  exact isNearlySymmetricPathFor_moved (-a) (V := (record 0).nearDiagonal) (by
    rintro _ ⟨q, hq, rfl⟩
    rw [pointDiffeo_mk]
    exact one_half_pos.trans hq.1) hg

open StabilisationExample (baseSphere) in
/-- On the records no disc is counted. -/
theorem discCount_record (a : ℝ) (o : (record a).Orientations) (J : (record a).StructurePath)
    (x y : (record a).Generator) (n : ℤ) :
    discCount (X := baseSphere) (record a) o J x y n = 0 := by
  unfold discCount AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · open FloerTheory.CorrectionTermTests in
    exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => one_ne_zero
      (eq_zero_of_hasClassMaslovIndex_genusOne x y φ 1 ((h.1 1).2 rfl))

end StatementNotions

end
