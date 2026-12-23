import Canon.Lemmas.StableMappingClass.ComplexLines.Theta
import Canon.Lemmas.StableMappingClass.RationalLoop.Rank
import Canon.Lemmas.StableMappingClass.Trace.Proofs.VertexInclusion
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.ClassifyingSpace
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.TowerBound

/-!
# The bound from a tower of surfaces with complex structures

For the cobordism category of surfaces with a complex line field, a group whose classifying space
is seen in a stage of a tower has rational cohomology bounded by the monomials, once the infinite
loop space of the Madsen–Tillmann spectrum has small spheres.

## Main results

* `StableMappingClass.UpperBound.rank_groupCohomology_le_of_tower`
-/

open CategoryTheory Simplicial Opposite
open HigherCat CobordismProgram CobordismProgram.Descent CobordismProgram.Bisimplicial
  StableMappingClass.GroupCompletion StableMappingClass.RationalLoop StableMappingClass.TimeBounded

noncomputable section

namespace StableMappingClass.UpperBound

/-- The simplicial space of chains of families with bounded times of surfaces with complex
lines. -/
abbrev complexNerve : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  boundedNerve ComplexModel ComplexFibre 2

/-- It has unique extensions by edges. -/
theorem hasExtensions_complexNerve : HasExtensions complexNerve :=
  hasExtensions_nerve (boundedCategory ComplexModel ComplexFibre 2)

/-- **A group seen in a stage of a tower of surfaces has bounded cohomology.** -/
theorem rank_groupCohomology_le_of_tower (T : Tower complexNerve)
    (hT : Trace.IsIncreasing T) (hT' : Trace.IsDiverging T)
    (hedge : ∀ f : Δ[0] ⟶ complexNerve.obj (op ⦋1⦌), IsHomologyIso ℚ
      (pairMap (q := (T.forget hasExtensions_complexNerve).app _)
        (q' := (T.forget hasExtensions_complexNerve).app _)
        ((T.total hasExtensions_complexNerve).map (SimplexCategory.δ 1).op)
        (complexNerve.map (SimplexCategory.δ 1).op)
        ((T.forget hasExtensions_complexNerve).naturality _) f))
    (hsurj : Function.Surjective
      (((T.forget hasExtensions_complexNerve).app (op ⦋0⦌)).app (op ⦋0⦌)))
    (hsmall : HasSmallSpheres (componentMonoid (madsenTillmann complexTheta)))
    (e : Δ[0] ⟶ (T.total hasExtensions_complexNerve).obj (op ⦋0⦌)) {d i : ℕ} {Q : SSet.{0}}
    (ι : Q ⟶ (T.fibreSequence hasExtensions_complexNerve (op ⦋0⦌)
      (e ≫ (T.forget hasExtensions_complexNerve).app (op ⦋0⦌))).obj i)
    (hι : ∀ j (hij : i ≤ j), IsHomologyInjectiveIn ℚ d
      (ι ≫ (T.fibreSequence hasExtensions_complexNerve (op ⦋0⦌)
        (e ≫ (T.forget hasExtensions_complexNerve).app (op ⦋0⦌))).map (homOfLE hij)))
    {G : Type} [Group G] {f : Q ⟶ Classifying.barSSet G} (hf : IsHomologyIso ℚ f) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ G ℚ) d) ≤ (monomialCount d : Cardinal) :=
  rank_groupCohomology_le_of_stage T hasExtensions_complexNerve
    (Trace.isHomologyIso_vertex hasExtensions_complexNerve hT hT' ℚ) hedge hsurj
    (areWeaklyEquivalent_boundedNerve le_rfl complexTheta)
    (hsmall.rank_homol_le d) e ι hι hf

end StableMappingClass.UpperBound
