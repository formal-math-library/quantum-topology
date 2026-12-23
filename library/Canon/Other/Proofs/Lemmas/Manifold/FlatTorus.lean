import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.FiniteGauge.TorusCover
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The flat torus as an oriented manifold

The `d`-torus with the charts that invert the projection from `ℝᵈ` on open unit boxes, whose changes
of chart are translations, so that the standard orientation of `ℝᵈ` descends to it.
-/

noncomputable section

open Module Set
open scoped Manifold Topology ContDiff

namespace Canon.FlatTorus

variable {d : ℕ}

/-- The flat `d`-torus. -/
abbrev Space (d : ℕ) : Type := FiniteGauge.TorusCover.Torus d

instance : T2Space (Space d) := inferInstanceAs (T2Space (Fin d → UnitAddCircle))

instance : CompactSpace (Space d) := inferInstanceAs (CompactSpace (Fin d → UnitAddCircle))

/-- The projection from `ℝᵈ`. -/
def quot (y : EuclideanSpace ℝ (Fin d)) : Space d :=
  fun i ↦ (y i : UnitAddCircle)

theorem isOpenQuotientMap_quot : IsOpenQuotientMap (quot (d := d)) :=
  (IsOpenQuotientMap.piMap fun _ : Fin d ↦
    (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap ((↑) : ℝ → UnitAddCircle))).comp
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isOpenQuotientMap

theorem quot_eq_iff {y z : EuclideanSpace ℝ (Fin d)} :
    quot y = quot z ↔ ∀ i, ∃ m : ℤ, y i = z i + m := by
  refine ⟨fun h i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp (congrFun h i))
    exact ⟨m, by simp at hm; linarith⟩
  · obtain ⟨m, hm⟩ := h i
    show (y i : UnitAddCircle) = (z i : UnitAddCircle)
    rw [hm]
    simp

/-- A chosen lift of a point. -/
def lift (x : Space d) : EuclideanSpace ℝ (Fin d) :=
  (isOpenQuotientMap_quot.surjective x).choose

theorem quot_lift (x : Space d) : quot (lift x) = x :=
  (isOpenQuotientMap_quot.surjective x).choose_spec

/-- The open unit box centred at `a`. -/
def box (a : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, |y i - a i| < 1 / 2}

theorem isOpen_box (a : EuclideanSpace ℝ (Fin d)) : IsOpen (box a) := by
  rw [box, setOf_forall]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
    ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)).sub
      continuous_const).abs) continuous_const

theorem injOn_quot (a : EuclideanSpace ℝ (Fin d)) : InjOn quot (box a) := by
  intro y hy z hz h
  ext i
  obtain ⟨m, hm⟩ := quot_eq_iff.mp h i
  have h1 := abs_lt.mp (hy i)
  have h2 := abs_lt.mp (hz i)
  have ha : (m : ℝ) < 1 := by linarith
  have hb : (-1 : ℝ) < m := by linarith
  have ha' : m < 1 := by exact_mod_cast ha
  have hb' : -1 < m := by exact_mod_cast hb
  have : m = 0 := by omega
  simpa [this] using hm

/-- The chart inverse to the projection on the box centred at `a`. -/
def chart (a : EuclideanSpace ℝ (Fin d)) :
    OpenPartialHomeomorph (Space d) (EuclideanSpace ℝ (Fin d)) :=
  (OpenPartialHomeomorph.ofContinuousOpen ((injOn_quot a).toPartialEquiv quot (box a))
    isOpenQuotientMap_quot.continuous.continuousOn isOpenQuotientMap_quot.isOpenMap
    (isOpen_box a)).symm

theorem chart_source (a : EuclideanSpace ℝ (Fin d)) : (chart a).source = quot '' box a := rfl

theorem chart_target (a : EuclideanSpace ℝ (Fin d)) : (chart a).target = box a := rfl

theorem chart_symm_apply (a y : EuclideanSpace ℝ (Fin d)) : (chart a).symm y = quot y := rfl

theorem chart_quot {a y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ box a) :
    chart a (quot y) = y := by
  have h := (chart a).right_inv (x := y) hy
  rwa [chart_symm_apply] at h

instance : ChartedSpace (EuclideanSpace ℝ (Fin d)) (Space d) where
  atlas := range chart
  chartAt x := chart (lift x)
  mem_chart_source x := by
    rw [chart_source]
    exact ⟨lift x, fun i ↦ by simp, quot_lift x⟩
  chart_mem_atlas x := mem_range_self _

/-- A change of chart is, near each point where it is defined, a translation. -/
theorem chart_change_eventuallyEq {a b y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ box a)
    (hb : quot y ∈ (chart b).source) :
    (fun z ↦ chart b (quot z)) =ᶠ[𝓝 y] fun z ↦ z + (chart b (quot y) - y) := by
  have hmem : chart b (quot y) ∈ box b := by
    rw [← chart_target]
    exact (chart b).map_source hb
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ z + (chart b (quot y) - y) :=
    continuous_id.add continuous_const
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    ((isOpen_box b).mem_nhds (by simpa using hmem))] with z hz
  have e : quot (z + (chart b (quot y) - y)) = quot z := by
    rw [quot_eq_iff]
    intro i
    have h : quot (chart b (quot y)) = quot y := by
      have := (chart b).left_inv hb
      rwa [chart_symm_apply] at this
    obtain ⟨m, hm⟩ := quot_eq_iff.mp h i
    exact ⟨m, by simp [hm]⟩
  rw [← e]
  exact chart_quot hz

instance : IsManifold (𝓡 d) ∞ (Space d) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  intro y hy
  obtain ⟨ha, hb⟩ := hy
  refine ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    (chart_change_eventuallyEq (a := a) (b := b) ha hb)).contDiffWithinAt

theorem tangentCoordChange_eq (x y : Space d)
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin d)) x).source) :
    tangentCoordChange (𝓡 d) y x y = ContinuousLinearMap.id ℝ _ := by
  rw [tangentCoordChange_def]
  have h : (fun z ↦ chart (lift x) (quot z)) =ᶠ[𝓝 (chart (lift y) y)] fun z ↦
      z + (chart (lift x) (quot (chart (lift y) y)) - chart (lift y) y) := by
    have e : quot (chart (lift y) y) = y := (chart (lift y)).left_inv (mem_chart_source _ y)
    exact chart_change_eventuallyEq ((chart (lift y)).map_source (mem_chart_source _ y))
      (by rw [e]; exact hy)
  have key : (extChartAt (𝓡 d) x ∘ (extChartAt (𝓡 d) y).symm) =
      fun z ↦ chart (lift x) (quot z) := rfl
  rw [key, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  show fderiv ℝ _ (chart (lift y) y) = _
  rw [h.fderiv_eq, fderiv_add_const, fderiv_id']

/-- The standard basis of `ℝᵈ`, indexed as orientations are. -/
def stdBasis (d : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The orientation descending from the standard orientation of `ℝᵈ`. -/
def orientation (d : ℕ) : ManifoldOrientation (𝓡 d) (Space d) where
  orient _ := (stdBasis d).orientation
  eventually_preserves x := by
    filter_upwards [(chartAt (EuclideanSpace ℝ (Fin d)) x).open_source.mem_nhds
      (mem_chart_source _ x)] with y hy
    rw [tangentCoordChange_eq x y hy]
    exact preservesOrientation_id _

/-- The arc of the circle from `a` to `b`. -/
def seg (a b : ℝ) : SingularSimplex (Space 1) 1 :=
  FiniteGauge.TorusCover.torusSimplex ![fun _ ↦ a, fun _ ↦ b]

theorem stdBasis_apply (k : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) (i : Fin 1) :
    stdBasis 1 k i = 1 := by
  simp [stdBasis, EuclideanSpace.single_apply, Subsingleton.elim i (Fin.cast _ k)]

/-- The frame of one vector is positive exactly if its coordinate is. -/
theorem isPositiveFrame_line (x : Space 1)
    (w : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) → EuclideanSpace ℝ (Fin 1)) :
    (IsPositiveFrame ((orientation 1).orient x) w ↔ ∀ k, 0 < w k 0) ∧
      (IsPositiveFrame (-(orientation 1).orient x) w ↔ ∀ k, w k 0 < 0) := by
  have hw : w = fun k ↦ w k 0 • stdBasis 1 k := by
    funext k
    ext i
    simp [Subsingleton.elim i 0, stdBasis_apply]
  have hu : ∀ a b : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))), a = b := fun a b ↦ by
    have := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
    exact Fin.ext (by omega)
  obtain ⟨k₀⟩ : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  have hd : (stdBasis 1).det w = w k₀ 0 := by
    conv_lhs => rw [hw, AlternatingMap.map_smul_univ, Basis.det_self]
    rw [smul_eq_mul, mul_one, Finset.prod_eq_single k₀ (fun b _ hb ↦ absurd (hu b k₀) hb)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  refine ⟨?_, ?_⟩
  · show IsPositiveFrame (stdBasis 1).orientation w ↔ _
    rw [Basis.isPositiveFrame_orientation, hd]
    exact ⟨fun h k ↦ hu k₀ k ▸ h, fun h ↦ h k₀⟩
  · show IsPositiveFrame (-(stdBasis 1).orientation) w ↔ _
    rw [Basis.orientation, isPositiveFrame_neg_rayOfNeZero, hd]
    exact ⟨fun h k ↦ hu k₀ k ▸ h, fun h ↦ h k₀⟩

end Canon.FlatTorus

end
