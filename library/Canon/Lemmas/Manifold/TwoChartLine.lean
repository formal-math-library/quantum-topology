import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The two-chart line

The real line with an atlas of two global charts, the identity and the reflection `x ↦ -x`, and
with a preferred chart that changes at the origin: the identity on the negative half line and
the reflection elsewhere. It is diffeomorphic to the standard line by the identity map, but the
orientation that a preferred chart carries over from `ℝ` is not the same on the two sides of
the origin. Definitions that record data against preferred charts are tested on it.
-/

open Set Manifold Topology
open scoped Manifold ContDiff

noncomputable section

/-- The points of the two-chart line: those of the real line. -/
def TwoChartLine : Type := EuclideanSpace ℝ (Fin 1)

namespace TwoChartLine

instance : TopologicalSpace TwoChartLine :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 1)))

instance : T2Space TwoChartLine := inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 1)))

instance : PreconnectedSpace TwoChartLine :=
  inferInstanceAs (PreconnectedSpace (EuclideanSpace ℝ (Fin 1)))

/-- The identity chart of the two-chart line. -/
def idChart : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)) :=
  OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 1))

/-- The reflection chart `x ↦ -x` of the two-chart line. -/
def negChart : OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)) :=
  (Homeomorph.neg (EuclideanSpace ℝ (Fin 1))).toOpenPartialHomeomorph

/-- The coordinate of a point of the two-chart line. -/
def coord (x : TwoChartLine) : ℝ := (show EuclideanSpace ℝ (Fin 1) from x) 0

/-- The point of the two-chart line with coordinate `t`. -/
def ofCoord (t : ℝ) : TwoChartLine := (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1))

/-- The point `ofCoord t` has the coordinate `t`. -/
@[simp]
theorem coord_ofCoord (t : ℝ) : coord (ofCoord t) = t := by
  simp [coord, ofCoord]

/-- The two charts; the preferred chart is the identity where the coordinate is negative and the
reflection elsewhere. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) TwoChartLine where
  atlas := {idChart, negChart}
  chartAt x := if coord x < 0 then idChart else negChart
  mem_chart_source x := by split_ifs <;> exact mem_univ _
  chart_mem_atlas x := by split_ifs <;> simp

/-- At a point with negative coordinate, the preferred chart of the two-chart line is the identity
chart. -/
theorem chartAt_of_neg {x : TwoChartLine} (hx : coord x < 0) :
    chartAt (EuclideanSpace ℝ (Fin 1)) x = idChart :=
  if_pos hx

/-- At a point with non-negative coordinate, the preferred chart of the two-chart line is the
reflection chart. -/
theorem chartAt_of_nonneg {x : TwoChartLine} (hx : 0 ≤ coord x) :
    chartAt (EuclideanSpace ℝ (Fin 1)) x = negChart :=
  if_neg (not_lt.2 hx)

instance : IsManifold (𝓡 1) ∞ TwoChartLine :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    have h1 : ∀ c ∈ ({idChart, negChart} :
        Set (OpenPartialHomeomorph TwoChartLine (EuclideanSpace ℝ (Fin 1)))),
        ContDiff ℝ ∞ (show EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) from c) ∧
          ContDiff ℝ ∞
            (show EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) from c.symm) := by
      rintro c (rfl | rfl)
      · exact ⟨contDiff_id, contDiff_id⟩
      · exact ⟨contDiff_neg, contDiff_neg⟩
    exact ((h1 e' he').1.comp (h1 e he).2).contDiffOn

/-- The identity chart belongs to the maximal atlas of the two-chart line. -/
theorem idChart_mem_maximalAtlas : idChart ∈ IsManifold.maximalAtlas (𝓡 1) ∞ TwoChartLine :=
  IsManifold.subset_maximalAtlas (mem_insert _ _)

/-- The identity map from the two-chart line to the standard line is a diffeomorphism. -/
def toEuclidean : TwoChartLine ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ EuclideanSpace ℝ (Fin 1) where
  toEquiv := Equiv.refl (EuclideanSpace ℝ (Fin 1))
  contMDiff_toFun := contMDiffOn_univ.1 (contMDiffOn_of_mem_maximalAtlas idChart_mem_maximalAtlas)
  contMDiff_invFun :=
    contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas idChart_mem_maximalAtlas)

/-- The two-chart line satisfies `Manifold.IsFinitary 1`. -/
theorem isFinitary : Manifold.IsFinitary 1 TwoChartLine :=
  ⟨Unit, inferInstance, fun _ ↦ ⊤, iSup_const, fun S _ _ ↦ by
    rw [show S.inf (fun _ ↦ ⊤) = ⊤ from eq_top_iff.2 (Finset.le_inf fun _ _ ↦ le_rfl)]
    exact ⟨{ toEquiv := (Homeomorph.Set.univ _).toEquiv.trans toEuclidean.toEquiv
             contMDiff_toFun := toEuclidean.contMDiff.comp contMDiff_subtype_val
             contMDiff_invFun :=
               (ContMDiff.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens TwoChartLine)
                 ((Homeomorph.Set.univ TwoChartLine).symm ∘ toEuclidean.symm)).1
                   toEuclidean.symm.contMDiff }⟩⟩

/-- The derivative of the identity map from the two-chart line to the standard line, read in
the preferred charts: the identity where the coordinate is negative, minus the identity
elsewhere. -/
theorem mfderiv_toEuclidean (x : TwoChartLine) :
    (mfderiv (𝓡 1) (𝓡 1) toEuclidean x :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) =
      if coord x < 0 then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
      else -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  split_ifs with hx
  · refine HasMFDerivAt.mfderiv ⟨toEuclidean.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_of_neg hx]
    exact hasFDerivWithinAt_id _ _
  · refine HasMFDerivAt.mfderiv ⟨toEuclidean.continuous.continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_of_nonneg (not_lt.1 hx)]
    exact (hasFDerivWithinAt_id _ _).neg

/-- The Jacobian determinant of the identity map from the two-chart line to the standard line,
read in the preferred charts: `1` where the coordinate is negative and `-1` elsewhere. -/
theorem det_mfderiv_toEuclidean (x : TwoChartLine) :
    (mfderiv (𝓡 1) (𝓡 1) toEuclidean x :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)).det =
      if coord x < 0 then 1 else -1 := by
  have h := mfderiv_toEuclidean x
  have hneg : LinearMap.det ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) = -1 := by
    have h' : ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
        (-1 : ℝ) • LinearMap.id := by
      ext v
      simp
    rw [h', LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, pow_one]
  split_ifs at h ⊢
  · exact (congrArg
      (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => A.det) h).trans
        LinearMap.det_id
  · exact (congrArg
      (fun A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) => A.det) h).trans hneg

end TwoChartLine

namespace SmoothMfld

/-- The two-chart line as a smooth `1`-manifold. -/
def twoChartLine : SmoothMfld 1 where
  carrier := TwoChartLine
  isFinitary := TwoChartLine.isFinitary

/-- The identity map from the two-chart line to the standard line, as an embedding. -/
def twoChartLineToEuclidean : twoChartLine ⟶ euclidean 1 :=
  homMk TwoChartLine.toEuclidean TwoChartLine.toEuclidean.toHomeomorph.isOpenEmbedding
    TwoChartLine.toEuclidean.isLocalDiffeomorph

/-- The identity map from the standard line to the two-chart line, as an embedding. -/
def euclideanToTwoChartLine : euclidean 1 ⟶ twoChartLine :=
  homMk TwoChartLine.toEuclidean.symm
    TwoChartLine.toEuclidean.symm.toHomeomorph.isOpenEmbedding
    TwoChartLine.toEuclidean.symm.isLocalDiffeomorph

end SmoothMfld
