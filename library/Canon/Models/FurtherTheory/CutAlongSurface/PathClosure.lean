/-
The path-metric closure of the complement of a subset of a metric space.
-/
import Canon.Lemmas.Hyperbolic.Detour
import Canon.Lemmas.Topology.Variation.UnitInterval
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The path-metric closure

The complement of a subset `S` of a metric space `M` has a path metric: the distance of two points
is the infimum of the lengths of the paths that join them off `S`.  Its completion is the
path-metric closure of `M ∖ S`.

## Main definitions

* `FurtherTheory.OffSurface S`: the complement of `S` with its path metric.
* `FurtherTheory.PathClosure S`: the path-metric closure of the complement of `S`.
* `FurtherTheory.PathClosure.toSpace`: its map to the space.
-/

open Set Filter Topology unitInterval
open scoped ENNReal NNReal

noncomputable section

namespace FurtherTheory

variable {M : Type*} [MetricSpace M] {S : Set M}

/-- The infimum of the lengths of the paths off `S` that join two points off `S`; it is infinite if
there are none. -/
def pathEDist (S : Set M) (p q : ↥Sᶜ) : ℝ≥0∞ :=
  ⨅ c : Path p q, eVariationOn (fun t => (c t : M)) univ

/-- The path distance of a point to itself vanishes. -/
theorem pathEDist_self (p : ↥Sᶜ) : pathEDist S p p = 0 := by
  refine le_antisymm (iInf_le_of_le (Path.refl p) (le_of_eq ?_)) zero_le
  exact eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)

/-- The path distance is symmetric. -/
theorem pathEDist_comm (p q : ↥Sᶜ) : pathEDist S p q = pathEDist S q p := by
  have key : ∀ a b : ↥Sᶜ, pathEDist S a b ≤ pathEDist S b a := fun a b => le_iInf fun c => by
    refine iInf_le_of_le c.symm (le_of_eq ?_)
    exact eVariationOn.comp_eq_of_antitoneOn (fun t => (c t : M)) σ
      (fun x _ y _ hxy => symm_le_symm.2 hxy) |>.trans (by rw [image_univ_of_surjective
        (fun t => ⟨σ t, symm_symm t⟩)])
  exact le_antisymm (key p q) (key q p)

/-- The triangle inequality of the path distance. -/
theorem pathEDist_triangle (p q r : ↥Sᶜ) :
    pathEDist S p r ≤ pathEDist S p q + pathEDist S q r := by
  simp only [pathEDist, ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun b => le_iInf fun a => iInf_le_of_le (a.trans b) ?_
  have h := Path.eVariationOn_trans_le (a.map continuous_subtype_val) (b.map continuous_subtype_val)
  rwa [← Path.map_trans] at h

/-- The distance of two points is at most their path distance. -/
theorem edist_le_pathEDist (p q : ↥Sᶜ) : edist (p : M) q ≤ pathEDist S p q := by
  refine le_iInf fun c => ?_
  have h := eVariationOn.edist_le (fun t => (c t : M)) (mem_univ (0 : I)) (mem_univ (1 : I))
  rwa [c.source, c.target] at h

/-- Two points of a convex set are mapped off `S` to points that are joined off `S` by a path which
is at most as much longer as the map stretches distances. -/
theorem pathEDist_le_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E}
    (hD : Convex ℝ D) {f : ↥D → M} {K : ℝ≥0} (hf : LipschitzWith K f) (hS : ∀ x, f x ∉ S)
    (a b : ↥D) : pathEDist S ⟨f a, hS a⟩ ⟨f b, hS b⟩ ≤ K * edist a b := by
  let γ : I → ↥D := fun t => ⟨AffineMap.lineMap (a : E) (b : E) (t : ℝ),
    hD.lineMap_mem a.2 b.2 t.2⟩
  have hγ : Continuous γ := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
  refine iInf_le_of_le {
    toFun := fun t => ⟨f (γ t), hS _⟩
    continuous_toFun := (hf.continuous.comp hγ).subtype_mk _
    source' := Subtype.ext (congrArg f (Subtype.ext (by simp [γ])))
    target' := Subtype.ext (congrArg f (Subtype.ext (by simp [γ]))) } ?_
  refine (eVariationOn_univ_le_of_edist_le (K := K * dist a b) (by positivity)
    fun s t hst => ?_).trans ?_
  · refine (hf _ _).trans ?_
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg, mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [Subtype.dist_eq, Subtype.dist_eq]
    show dist (AffineMap.lineMap (a : E) (b : E) (t : ℝ)) (AffineMap.lineMap (a : E) b (s : ℝ)) ≤ _
    rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hst)),
      mul_comm]
  · rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, edist_dist]

/-- The complement of the subset `S` of a metric space, with the path metric. -/
def OffSurface (S : Set M) : Type _ := ↥Sᶜ

instance (S : Set M) : PseudoEMetricSpace (OffSurface S) where
  edist := pathEDist S
  edist_self := pathEDist_self
  edist_comm := pathEDist_comm
  edist_triangle := pathEDist_triangle

/-- The point of the space. -/
def OffSurface.val (p : OffSurface S) : M := Subtype.val p

/-- A point off `S` as a point of the complement with the path metric. -/
def OffSurface.mk (x : M) (h : x ∉ S) : OffSurface S := Subtype.mk x h

omit [MetricSpace M] in
/-- The points of the complement are off `S`. -/
theorem OffSurface.notMem (p : OffSurface S) : p.val ∉ S := Subtype.property p

/-- The **path-metric closure** of the complement of `S`: its completion for the path metric. -/
abbrev PathClosure (S : Set M) : Type _ := UniformSpace.Completion (OffSurface S)

/-- The inclusion of the complement of `S` does not increase distances. -/
theorem OffSurface.lipschitzWith_val : LipschitzWith 1 (OffSurface.val : OffSurface S → M) :=
  fun p q => by
    rw [ENNReal.coe_one, one_mul]
    exact edist_le_pathEDist p q

/-- The map of the path-metric closure to the space that extends the inclusion. -/
def PathClosure.toSpace : PathClosure S → M :=
  UniformSpace.Completion.extension OffSurface.val

end FurtherTheory
