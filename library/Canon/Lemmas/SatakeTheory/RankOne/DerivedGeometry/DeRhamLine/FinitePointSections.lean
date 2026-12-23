import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.SectionsOfUniversal
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ClassifiedPoints

/-!
# D-modules on the line as sections over the points of finite type

The points of finite type with their resolved algebras are dg points of the de Rham prestack of
the line, the point `k[X]` being the image of the identity point, and if the de Rham prestack
receives universally its points over algebras of finite type, restriction to them is an
equivalence on coCartesian sections of the family of modules.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory Limits SSet
  InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

open _root_.DerivedGeometry
open Prestack animatedAlgebras

variable (k : Type u) [Field k] [CharZero k]

variable {k}

/-- The restriction of coCartesian sections to a model of the universal points is an
equivalence. -/
theorem isEquivalence_restrict_of_model (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} {K N : SSet.{u + 1}} {i : N ⟶ animatedAlgebras k}
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point Y i) (restrictedPoints.point_proj _ _) :
        Over.mk (restrictedPoints.base Y i ≫ i) ⟶ Over.mk Y.proj))
    {θ : K ⟶ (restrictedPoints Y i : SSet.{u + 1})} (hθ : InfinityCat.IsEquivalence θ)
    {a : K ⟶ (dgPoints Y : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (θ ≫ restrictedPoints.point Y i) (a ≫ (dgPoints Y).ι ≫ fst _ _)) :
    InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1}) a) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hDG, -, -⟩ := id hT
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensorObj _ _
  have := isEquivalence_coCartesianSectionsRestrict_of_isUniversalMapTo_model
    (χ := 𝟙 (DGAlgebra k ⊗ NFin.{u + 1})) (isCoCartesianFibration_moduleFamilyProj k) hT
    (dgPoints.algebra Y) (isEquivalence_dgPoints_fst hT Y) (isPullback_dgPoints Y).w hU hθ h
  rwa [Category.comp_id] at this

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine

end
