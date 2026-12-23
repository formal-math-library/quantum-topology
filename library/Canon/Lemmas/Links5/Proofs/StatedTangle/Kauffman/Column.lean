/-
The chart of a column in which the models of a crossing are the standard pictures.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Marked.SmoothingMove
import Canon.Lemmas.Links5.Proofs.StatedTangle.Kauffman.TripleBands
import Canon.Lemmas.Skein.DiagramPictures

/-!
# The standard pictures in a column

The middle lines of the standard pictures of ribbons, a crossing and its two smoothings, become the
models of framed curves in a column of a thickened surface when the cube is suitably deformed.  So
the pictures in a column are those of a coordinate ball, the transversals of which are vertical.

## Main definitions

* `Links5.cubePicture`: the model in the cube of a standard picture.
* `Links5.cubeChart`: the chart of the column.

## Main results

* `Links5.cubePicture_zero`, `Links5.cubePicture_one`, `Links5.cubePicture_two`: the three models.
* `Links5.cubeChart_add_vertical`: the chart carries short verticals to verticals.
* `Links5.isOrientedBall_cubeChart`: the chart is an oriented ball.
-/

noncomputable section

open Set Function Skein
open Canon.Skein (thickeningModel modelBox planePoint column IsPositivePlaneChart IsPlaneChartMap
  crossingModel)
open Skein.MarkedBridge (crossStrip cubeMap cubeGate cubeHeight cubeShift profileModel cubeExcess
  cubePlane)
open Skein.OtherBridge (smoothingCores)
open scoped Manifold ContDiff Topology

namespace Links5

/-! ### The pictures in the cube -/

/-- The picture in the cube whose change of coordinates is the `k`-th standard picture. -/
def cubePicture (l : ℝ) (k : Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) := cubeMap l '' pictureCores k

theorem cubePicture_zero {l : ℝ} (hl : l ≠ 0) : cubePicture l 0 = crossingModel := by
  ext p
  constructor
  · rintro ⟨_, ⟨w, X, rfl⟩, rfl⟩
    fin_cases w
    · exact .inl (by
        show cubeMap l (overStrip (X, 0)) ∈ _
        rw [MarkedBridge.cubeMap_over]; simp)
    · exact .inr (by
        show cubeMap l (underStrip (X, 0)) ∈ _
        rw [MarkedBridge.cubeMap_under]; simp)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨_, ⟨0, p 0 / l, rfl⟩, (MarkedBridge.cubeMap_over l _).trans ?_⟩
      ext i
      fin_cases i <;> simp [h1, h2, mul_div_cancel₀ _ hl]
    · refine ⟨_, ⟨1, p 1 / l, rfl⟩, (MarkedBridge.cubeMap_under l _).trans ?_⟩
      ext i
      fin_cases i <;> simp [h1, h2, mul_div_cancel₀ _ hl]

theorem cubePicture_one {l : ℝ} (hl : 0 < l) :
    cubePicture l 1 = profileModel 1 (cubeExcess l) (cubePlane l) :=
  MarkedBridge.cubeMap_image_smoothingCores hl 1

theorem cubePicture_two {l : ℝ} (hl : 0 < l) :
    cubePicture l 2 = profileModel (-1) (cubeExcess l) (cubePlane l) :=
  MarkedBridge.cubeMap_image_smoothingCores hl (-1)

/-- The gate is closed a little above the middle heights. -/
theorem cubeGate_of_le {Z : ℝ} (h : |Z| ≤ 5 / 4) : cubeGate Z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self Z, abs_nonneg Z])

/-- In the middle heights the change of coordinates contracts verticals by `32`. -/
theorem cubeMap_add_vertical (l : ℝ) {p : EuclideanSpace ℝ (Fin 3)} {z : ℝ} (hp : |p 2| ≤ 5 / 4)
    (hz : |p 2 + z| ≤ 5 / 4) :
    cubeMap l !₂[p 0, p 1, p 2 + z] =
      !₂[cubeMap l p 0, cubeMap l p 1, cubeMap l p 2 + z / 32] := by
  have e : ∀ Z, |Z| ≤ 5 / 4 → cubeHeight l (p 0) (p 1) Z = (Z - cubeShift l (p 0) (p 1)) / 32 :=
    fun Z h => by simp [cubeHeight, cubeGate_of_le h]
  ext i
  fin_cases i
  · rfl
  · rfl
  · show cubeHeight l (p 0) (p 1) (p 2 + z) = cubeHeight l (p 0) (p 1) (p 2) + z / 32
    rw [e _ hp, e _ hz]
    ring

/-- The points of the middle lines are in the middle heights. -/
theorem abs_two_le_of_mem_pictureCores {k : Fin 3} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ pictureCores k) : |p 2| ≤ 1 := by
  fin_cases k
  · obtain ⟨w, X, rfl⟩ := hp
    have h : |hill X| ≤ 1 := (abs_of_nonneg (hill_nonneg X)).trans_le (hill_le_one X)
    fin_cases w
    · exact h
    · exact (abs_neg _).trans_le h
  · have h : p 2 = 0 := hp.1
    simp [h]
  · have h : p 2 = 0 := hp.1
    simp [h]

/-- The cube of half side `1 / l` goes into the open cube. -/
theorem cubeMap_mem_modelBox {l : ℝ} (hl : 1 / 8 ≤ l) (hl' : l ≤ 1 / 2)
    {p : EuclideanSpace ℝ (Fin 3)} : cubeMap l p ∈ modelBox ↔ ∀ i, |p i| < 1 / l := by
  have hl0 : 0 < l := by linarith
  have h2 : (2 : ℝ) ≤ 1 / l := by
    rw [le_div_iff₀ hl0]
    linarith
  have hmul : ∀ x : ℝ, |l * x| < 1 ↔ |x| < 1 / l := fun x => by
    rw [abs_mul, abs_of_pos hl0, lt_div_iff₀ hl0, mul_comm]
  have hmono := MarkedBridge.strictMono_cubeHeight hl (p 0) (p 1)
  have e1 : cubeHeight l (p 0) (p 1) (1 / l) = 1 := by
    rw [MarkedBridge.cubeHeight_of_ge (h2.trans (le_abs_self _))]
    field_simp
  have e2 : cubeHeight l (p 0) (p 1) (-(1 / l)) = -1 := by
    rw [MarkedBridge.cubeHeight_of_ge (by rw [abs_neg]; exact h2.trans (le_abs_self _))]
    field_simp
  have hz : |cubeHeight l (p 0) (p 1) (p 2)| < 1 ↔ |p 2| < 1 / l := by
    rw [abs_lt, abs_lt, ← hmono.lt_iff_lt (a := -(1 / l)), ← hmono.lt_iff_lt (b := 1 / l), e1, e2]
  constructor
  · intro h i
    fin_cases i
    · exact (hmul _).1 (h 0)
    · exact (hmul _).1 (h 1)
    · exact hz.1 (h 2)
  · intro h i
    fin_cases i
    · exact (hmul _).2 (h 0)
    · exact (hmul _).2 (h 1)
    · exact hz.2 (h 2)

/-! ### The chart of the column -/

variable {F : Type*} {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r l : ℝ}

/-- The chart of the column over `ψ` in which the standard pictures are those of the cube. -/
def cubeChart (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r l : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    F × ℝ := column (ψ ∘ planePoint) c r (cubeMap l p)

/-- The chart carries verticals in the middle heights to verticals. -/
theorem cubeChart_add_vertical {p : EuclideanSpace ℝ (Fin 3)} {z : ℝ} (hp : |p 2| ≤ 5 / 4)
    (hz : |p 2 + z| ≤ 5 / 4) :
    cubeChart ψ c r l !₂[p 0, p 1, p 2 + z] =
      ((cubeChart ψ c r l p).1, (cubeChart ψ c r l p).2 + z / 32 * r) := by
  rw [cubeChart, cubeMap_add_vertical l hp hz]
  refine Prod.ext rfl ?_
  show c + r * (cubeMap l p 2 + z / 32) = c + r * cubeMap l p 2 + z / 32 * r
  ring

variable [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

theorem isOpenEmbedding_cubeChart (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (hl : 1 / 8 ≤ l) :
    Topology.IsOpenEmbedding (cubeChart ψ c r l) :=
  (MarkedBridge.isOpenEmbedding_columnChart hψ hr).1.comp
    (MarkedBridge.isPositiveEmbedding_cubeMap hl).1

theorem contMDiff_cubeChart (hψ : IsPlaneChartMap ψ) :
    ContMDiff (𝓡 3) thickeningModel ∞ (cubeChart ψ c r l) :=
  (MarkedBridge.contMDiff_columnChart hψ c r).comp (MarkedBridge.contDiff_cubeMap l).contMDiff

theorem bijective_mfderiv_cubeChart (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0) (hl : 1 / 8 ≤ l)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv (𝓡 3) thickeningModel (cubeChart ψ c r l) p) := by
  have h := mfderiv_comp p (g := column (ψ ∘ planePoint) c r) (f := cubeMap l)
    ((MarkedBridge.contMDiff_columnChart hψ c r).mdifferentiableAt (by simp))
    ((MarkedBridge.contDiff_cubeMap l).contMDiff.mdifferentiableAt (by simp))
  rw [show cubeChart ψ c r l = column (ψ ∘ planePoint) c r ∘ cubeMap l from rfl, h]
  exact ((MarkedBridge.isOpenEmbedding_columnChart hψ hr).2 _).comp
    ((MarkedBridge.isPositiveEmbedding_cubeMap hl).bijective_mfderiv p)

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- The chart of the column is an oriented ball. -/
theorem isOrientedBall_cubeChart (hψ : IsPositivePlaneChart o.toOther ψ) (hr : 0 < r)
    (hl : 1 / 8 ≤ l) (hl' : l ≤ 1) :
    IsOrientedBall (thickenedOrientation o) (cubeChart ψ c r l) := by
  have hdisc : IsOrientedDisc o ψ := by
    refine ⟨hψ.2.1, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
      hψ.1.injective.injOn⟩
    rw [Manifold.Orientation.toOther_euclidean]
    exact Canon.Skein.StatedClosed.IsPositivePlaneChart.isOrientationPreserving hψ
  have hcol : IsOrientedBall (thickenedOrientation o) (column (ψ ∘ planePoint) c r) :=
    hdisc.isOrientedBall_diagramChart (f := fun z => c + r * z) ⟨by fun_prop, fun z => by
      simp [hr]⟩
  have hc := MarkedBridge.isPositiveEmbedding_cubeMap hl
  refine hcol.comp_euclidean ⟨hc.2.1, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ?_,
    hc.1.injective.injOn⟩ ?_
  · rw [Manifold.Orientation.toOther_euclidean]
    exact hc.isOrientationPreserving
  · rw [MarkedBridge.cubeMap_image_standardBall hl]
    exact fun p hp i => (hp i).trans (by linarith)

end Links5
