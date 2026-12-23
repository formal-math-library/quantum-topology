/-
The plane with a doubled closed half-plane.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homotopy.Contractible

/-!
# The plane with a doubled half-plane

Two copies of the plane glued along the open upper half-plane form a smooth surface, short of the
Hausdorff axiom, that is contractible: each point moves up into the common half-plane.

## Main results

* `Manifold.DoubledHalfPlane`: the surface, with its copies and its orientations.
* `Manifold.DoubledHalfPlane.contractibleSpace`: it is contractible.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Two copies of the plane, with the points of positive second coordinate identified with their
twins. -/
def doubledHalfPlaneSetoid : Setoid (EuclideanSpace ℝ (Fin 2) × Bool) where
  r p q := p.1 = q.1 ∧ (p.2 = q.2 ∨ 0 < p.1 1)
  iseqv :=
    ⟨fun _ => ⟨rfl, Or.inl rfl⟩,
      fun h => ⟨h.1.symm, h.2.imp Eq.symm fun hne => h.1 ▸ hne⟩,
      fun h h' => ⟨h.1.trans h'.1, by
        rcases h.2 with h2 | h2
        · rcases h'.2 with h3 | h3
          · exact Or.inl (h2.trans h3)
          · exact Or.inr (h.1 ▸ h3)
        · exact Or.inr h2⟩⟩

/-- The plane with a doubled closed lower half-plane. -/
def DoubledHalfPlane : Type :=
  Quotient doubledHalfPlaneSetoid

namespace DoubledHalfPlane

/-- The quotient topology. -/
instance : TopologicalSpace DoubledHalfPlane :=
  inferInstanceAs (TopologicalSpace (Quotient doubledHalfPlaneSetoid))

/-- The copy of index `k` of the plane. -/
def copy (k : Bool) (x : EuclideanSpace ℝ (Fin 2)) : DoubledHalfPlane :=
  Quotient.mk doubledHalfPlaneSetoid (x, k)

/-- Points of the copies agree exactly when they are the same point of the plane and lie in the
same copy or above the axis. -/
theorem copy_eq_copy_iff {k l : Bool} {x y : EuclideanSpace ℝ (Fin 2)} :
    copy k x = copy l y ↔ x = y ∧ (k = l ∨ 0 < x 1) :=
  Quotient.eq (r := doubledHalfPlaneSetoid)

/-- Each copy is continuous. -/
theorem continuous_copy (k : Bool) : Continuous (copy k) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_left k)

/-- Each copy is injective. -/
theorem copy_injective (k : Bool) : Function.Injective (copy k) := fun _ _ h =>
  (copy_eq_copy_iff.mp h).1

/-- The point of the plane under a point. -/
def coord : DoubledHalfPlane → EuclideanSpace ℝ (Fin 2) :=
  Quotient.lift Prod.fst fun _ _ h => h.1

/-- The point under `copy k x` is `x`. -/
@[simp]
theorem coord_copy (k : Bool) (x : EuclideanSpace ℝ (Fin 2)) : coord (copy k x) = x :=
  rfl

/-- The point of the plane under a point depends continuously on it. -/
theorem continuous_coord : Continuous coord :=
  continuous_fst.quotient_lift _

/-- Every point lies in one of the copies. -/
theorem exists_copy_eq (p : DoubledHalfPlane) : ∃ k x, copy k x = p := by
  induction p using Quotient.inductionOn with
  | _ a => exact ⟨a.2, a.1, rfl⟩

/-- The copies are open embeddings. -/
theorem isOpenEmbedding_copy (k : Bool) : IsOpenEmbedding (copy k) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_copy k)
    (copy_injective k) fun U hU => ?_
  change IsOpen (Quotient.mk doubledHalfPlaneSetoid ⁻¹' (copy k '' U))
  have h : Quotient.mk doubledHalfPlaneSetoid ⁻¹' (copy k '' U) =
      U ×ˢ {k} ∪ (U ∩ {x | 0 < x 1}) ×ˢ univ := by
    ext ⟨y, b⟩
    simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff,
      mem_ofPred_eq, mem_univ, and_true]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, h2⟩ := copy_eq_copy_iff.mp h
      rcases h2 with h2 | h2
      · exact Or.inl ⟨hx, h2.symm⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨hy, rfl⟩ | ⟨hy, hpos⟩)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨y, hy, copy_eq_copy_iff.mpr ⟨rfl, Or.inr hpos⟩⟩
  rw [h]
  exact (hU.prod (isOpen_discrete _)).union
    ((hU.inter (isOpen_lt continuous_const (by fun_prop))).prod isOpen_univ)

/-- The chart of index `k`: the inverse of the copy. -/
def chart (k : Bool) : OpenPartialHomeomorph DoubledHalfPlane (EuclideanSpace ℝ (Fin 2)) :=
  ((isOpenEmbedding_copy k).toOpenPartialHomeomorph (copy k)).symm

/-- The chart of index `k` is defined on the copy. -/
@[simp]
theorem chart_source (k : Bool) : (chart k).source = range (copy k) := by
  simp [chart]

/-- The chart of index `k` takes every value. -/
@[simp]
theorem chart_target (k : Bool) : (chart k).target = univ := by
  simp [chart]

/-- The inverse of the chart is the copy. -/
@[simp]
theorem chart_symm_apply (k : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    (chart k).symm x = copy k x :=
  rfl

/-- On its copy the chart reads off the point of the plane. -/
theorem chart_apply_of_mem {k : Bool} {p : DoubledHalfPlane} (hp : p ∈ range (copy k)) :
    chart k p = coord p := by
  obtain ⟨x, rfl⟩ := hp
  exact (isOpenEmbedding_copy k).toOpenPartialHomeomorph_left_inv (copy k)

/-- The two charts form an atlas. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) DoubledHalfPlane where
  atlas := range chart
  chartAt p := open Classical in if p ∈ range (copy false) then chart false else chart true
  mem_chart_source p := by
    split_ifs with h
    · simpa using h
    · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
      cases k
      · exact (h (mem_range_self x)).elim
      · simp
  chart_mem_atlas p := by
    split_ifs
    · exact mem_range_self false
    · exact mem_range_self true

/-- The charts change into each other by the identity: the surface is smooth. -/
instance : IsManifold (𝓡 2) ∞ DoubledHalfPlane := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
  refine contDiffOn_id.congr fun x hx => ?_
  have hx' : copy k x ∈ range (copy l) := by simpa using hx
  simp [chart_apply_of_mem hx']

/-- Each copy is smooth. -/
theorem contMDiff_copy (k : Bool) : ContMDiff (𝓡 2) (𝓡 2) ∞ (copy k) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞)
    (IsManifold.subset_maximalAtlas
      (show chart k ∈ atlas (EuclideanSpace ℝ (Fin 2)) DoubledHalfPlane from mem_range_self k))
  rw [chart_target, contMDiffOn_univ] at h
  exact h

/-- The preferred chart at a point is one of the two. -/
theorem exists_chartAt_eq (p : DoubledHalfPlane) :
    ∃ k, chartAt (EuclideanSpace ℝ (Fin 2)) p = chart k := by
  classical
  show ∃ k, (if p ∈ range (copy false) then chart false else chart true) = chart k
  split_ifs <;> exact ⟨_, rfl⟩

/-- The change of coordinates of tangent vectors is the identity. -/
theorem tangentCoordChange_eq_id {x y z : DoubledHalfPlane}
    (hx : z ∈ (extChartAt (𝓡 2) x).source) (hy : z ∈ (extChartAt (𝓡 2) y).source) :
    tangentCoordChange (𝓡 2) x y z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨k, hk⟩ := exists_chartAt_eq x
  obtain ⟨l, hl⟩ := exists_chartAt_eq y
  rw [extChartAt_source, hk, chart_source] at hx
  rw [extChartAt_source, hl, chart_source] at hy
  rw [tangentCoordChange_def]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, hk, hl, range_id, fderivWithin_univ, Function.id_comp,
    Function.comp_id]
  obtain ⟨v, rfl⟩ := hx
  have hev : (chart l ∘ (chart k).symm) =ᶠ[𝓝 (chart k (copy k v))] id := by
    rw [chart_apply_of_mem (mem_range_self v), coord_copy]
    filter_upwards [((isOpenEmbedding_copy l).isOpen_range.preimage (continuous_copy k)).mem_nhds
      hy] with w hw
    exact chart_apply_of_mem hw
  rw [hev.fderiv_eq, fderiv_id]

/-- The differential of a copy is the identity of the plane. -/
theorem mfderiv_copy (k : Bool) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 2) (𝓡 2) (copy k) v = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨l, hl⟩ := exists_chartAt_eq (copy k v)
  have hmem : copy k v ∈ range (copy l) := by
    rw [← chart_source l, ← hl]
    exact mem_chart_source _ _
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (copy k) v :=
    (contMDiff_copy k v).mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  simp only [writtenInExtChartAt, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
    OpenPartialHomeomorph.refl_symm, hl, range_id, fderivWithin_univ, Function.id_comp,
    Function.comp_id, id_eq]
  have hev : (chart l ∘ copy k) =ᶠ[𝓝 v] id := by
    filter_upwards [((isOpenEmbedding_copy l).isOpen_range.preimage (continuous_copy k)).mem_nhds
      hmem] with w hw
    exact chart_apply_of_mem hw
  rw [hev.fderiv_eq, fderiv_id]

/-- An orientation of the plane, carried to the surface. -/
def orientation (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    Manifold.Orientation (𝓡 2) DoubledHalfPlane where
  toFun _ := o
  locally_const x₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 2) x₀).mem_nhds
      (mem_extChartAt_source (I := 𝓡 2) x₀)] with x hx
    refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun v => ?_,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin 2))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) o⟩
    rw [tangentCoordChange_eq_id (mem_extChartAt_source x) hx]
    rfl

/-- The displacement of the plane that ends above the axis. -/
def lift (t : unitInterval) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x + ((t : ℝ) * (1 + |x 1|)) • EuclideanSpace.single 1 1

/-- The displacement keeps the points above the axis there. -/
theorem lift_pos {t : unitInterval} {x : EuclideanSpace ℝ (Fin 2)} (h : 0 < x 1) : 0 < lift t x 1 := by
  have := t.2.1
  have := abs_nonneg (x 1)
  simp [lift]
  nlinarith

/-- The surface is contractible. -/
theorem contractibleSpace : ContractibleSpace DoubledHalfPlane := by
  let H : unitInterval × DoubledHalfPlane → DoubledHalfPlane := fun q =>
    Quotient.map (sa := doubledHalfPlaneSetoid) (sb := doubledHalfPlaneSetoid)
      (fun a : EuclideanSpace ℝ (Fin 2) × Bool => (lift q.1 a.1, a.2))
      (fun a b h => ⟨congrArg (lift q.1) h.1, h.2.imp id lift_pos⟩) q.2
  have hcopy : ∀ (t : unitInterval) (k : Bool) (x : EuclideanSpace ℝ (Fin 2)),
      H (t, copy k x) = copy k (lift t x) := fun _ _ _ => rfl
  have hH : Continuous H := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    obtain ⟨k, x, hx⟩ := exists_copy_eq q.2
    have hev : H =ᶠ[𝓝 q] fun r => copy k (lift r.1 (coord r.2)) := by
      filter_upwards [((isOpenEmbedding_copy k).isOpen_range.preimage continuous_snd).mem_nhds
        (show q.2 ∈ range (copy k) from ⟨x, hx⟩)] with r hr
      obtain ⟨y, hy⟩ := hr
      rw [show r = (r.1, copy k y) from Prod.ext rfl hy.symm, hcopy, coord_copy]
    refine ContinuousAt.congr ?_ hev.symm
    refine (continuous_copy k).continuousAt.comp (Continuous.continuousAt ?_)
    have hc : Continuous fun r : unitInterval × DoubledHalfPlane => coord r.2 :=
      continuous_coord.comp continuous_snd
    unfold lift
    fun_prop
  let g : C(EuclideanSpace ℝ (Fin 2), DoubledHalfPlane) :=
    ⟨fun x => copy false (lift 1 x), (continuous_copy false).comp (by unfold lift; fun_prop)⟩
  let c : C(DoubledHalfPlane, EuclideanSpace ℝ (Fin 2)) := ⟨coord, continuous_coord⟩
  have h1 : (ContinuousMap.id DoubledHalfPlane).Homotopic (g.comp c) := by
    refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := fun p => ?_,
              map_one_left := fun p => ?_ }⟩
    · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
      rw [hcopy]
      simp [lift]
    · obtain ⟨k, x, rfl⟩ := exists_copy_eq p
      rw [hcopy]
      refine copy_eq_copy_iff.2 ⟨rfl, Or.inr ?_⟩
      have := neg_abs_le (x 1)
      simp [lift]
      linarith
  have h2 : c.Homotopic (ContinuousMap.const _ 0) := by
    refine ⟨{ toFun := fun q => (1 - (q.1 : ℝ)) • coord q.2
              continuous_toFun := (continuous_const.sub
                (continuous_subtype_val.comp continuous_fst)).smul
                  (continuous_coord.comp continuous_snd)
              map_zero_left := fun p => by simp [c]
              map_one_left := fun p => by simp }⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨g 0, h1.trans
    ((ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl g) h2).trans
      (by rfl))⟩

end DoubledHalfPlane

end Manifold

end
