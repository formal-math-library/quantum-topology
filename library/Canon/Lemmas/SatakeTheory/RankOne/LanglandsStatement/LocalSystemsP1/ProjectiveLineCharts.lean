import Canon.DerivedGeometry.QuotientPrestack
import Canon.DerivedGeometry.SchemePoints
import Canon.Lemmas.RingTheory.Nilpotent.Log
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints
import Canon.RingTheory.ReducedQuotient

/-!
# The two charts of the projective line over the base

The two affine lines of the projective line are opens that cover it, and on their intersection
the coordinate is a unit, naturally in the point.  Read on reduced quotients this is the unit
along which the universal connection is defined.

## Main results

* `LanglandsStatement.ProjectiveLine.range_chartIncl_union`: the two charts cover.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry MvPolynomial
  HomogeneousLocalization Opposite

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine

variable (k : Type u) [CommRing k]

/-- The image of a point of the first chart lies in the second one where the coordinate is
invertible. -/
theorem chart_zero_mem_opensRange_one_iff (v : Spec (.of (MvPolynomial (Fin 1) k))) :
    projectiveLine.chart k 0 v ∈ (projectiveLine.chart k 1).opensRange ↔
      (X 0 : MvPolynomial (Fin 1) k) ∉ v.asIdeal := by
  rw [projectiveLine.opensRange_chart]
  change (Spec.map (projectiveLine.chartEquiv k 0).symm.toCommRingCatIso.hom ≫
    Proj.awayι (grading 1 k) (X 0) (coordinate_mem 1 k 0) one_pos) v ∈
      Proj.basicOpen (grading 1 k) (X 1) ↔ _
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage,
    Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k 0) one_pos
      (coordinate_mem 1 k 1) one_pos]
  have e : Away.isLocalizationElem (coordinate_mem 1 k 0) (coordinate_mem 1 k 1) =
      projectiveLine.chartEquiv k 0 (X 0) := by
    rw [show projectiveLine.chartEquiv k 0 (X 0) = projectiveLine.chartHom k 0 (X 0) from rfl,
      projectiveLine.chartHom, eval₂Hom_X', coordinateFraction]
    rfl
  change (projectiveLine.chartEquiv k 0).symm _ ∉ v.asIdeal ↔ _
  rw [e, RingEquiv.symm_apply_apply]

/-- The affine line over the base. -/
def chartLine : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 1) k))))

/-- The two inclusions of the affine line in the projective line. -/
def chartIncl (i : Fin 2) : chartLine k ⟶ projectiveLine k :=
  Over.homMk (projectiveLine.chart k i) (projectiveLine.chart_hom k i)

instance isOpenImmersion_chartIncl (i : Fin 2) : IsOpenImmersion (chartIncl k i).left :=
  inferInstanceAs (IsOpenImmersion (projectiveLine.chart k i))

/-- The two charts cover. -/
theorem range_chartIncl_union :
    Set.range (chartIncl k 0).left ∪ Set.range (chartIncl k 1).left = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((projectiveLine.iSup_opensRange_chart k).ge (Set.mem_univ x))
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

variable {k}

/-- The coordinate of a point of the first chart. -/
def chartCoordinateAt {R : CommAlgCat.{u} k}
    (q : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k) : R :=
  (Spec.preimage (show Spec (CommRingCat.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) from
    q.left)).hom (X 0)

/-- The coordinate is natural in the algebra. -/
theorem chartCoordinateAt_map {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (q : (algSpec (CommRingCat.of k)).obj (op R) ⟶ chartLine k) :
    chartCoordinateAt ((algSpec (CommRingCat.of k)).map f.op ≫ q) = f.hom (chartCoordinateAt q) :=
      by
  have h : Spec.preimage (show Spec (CommRingCat.of S) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) from
      ((algSpec (CommRingCat.of k)).map f.op ≫ q).left) =
        Spec.preimage (show Spec (CommRingCat.of R) ⟶ Spec (.of (MvPolynomial (Fin 1) k)) from
          q.left) ≫ CommRingCat.ofHom f.hom.toRingHom := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
    rfl
  exact congrArg (fun g ↦ g.hom (X 0)) h

end SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine
