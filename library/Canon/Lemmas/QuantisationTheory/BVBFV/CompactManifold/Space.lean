/-
The compactified configuration space of a closed manifold as a manifold with corners.
-/
import Canon.Lemmas.Jacobi.Compactification.SliceForm
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Slices

/-!
# The compactified configuration space of a closed manifold

The compactified space of configurations of points of a closed manifold of any dimension is a
compact manifold with corners.  Its interior consists of the configurations of distinct points, and
it has a smooth map to the configurations of points that may coincide.

## Main definitions

* `QuantisationTheory.BVBFV.EuclideanEmbedding`: an embedding of the manifold in a Euclidean space.
* `QuantisationTheory.BVBFV.CompactifiedConfigurations`: the manifold with corners.
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.points`: the points of a configuration.

## Main results

* `QuantisationTheory.BVBFV.CompactifiedConfigurations.isInteriorPoint_iff`
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.existsUnique_points_eq`
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.contMDiff_points`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV Jacobi.Compactification

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

variable (n N) in
/-- An embedding of a manifold in a Euclidean space. -/
structure EuclideanEmbedding where
  /-- The dimension of the space. -/
  dim : ℕ
  /-- The map. -/
  toFun : N → EuclideanSpace ℝ (Fin dim)
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ toFun
  isEmbedding : Topology.IsEmbedding toFun
  injective_mfderiv : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) toFun y)

/-- **The compactified configuration space** of `m` points of a manifold in a Euclidean space: the
closure of the configurations of distinct points with their normalised clusters. -/
def CompactifiedConfigurations (e : EuclideanEmbedding n N) (m : ℕ) : Type :=
  compactified e.toFun m

namespace CompactifiedConfigurations

variable {e : EuclideanEmbedding n N}

instance : TopologicalSpace (CompactifiedConfigurations e m) :=
  inferInstanceAs (TopologicalSpace (compactified e.toFun m))

instance : T2Space (CompactifiedConfigurations e m) :=
  inferInstanceAs (T2Space (compactified e.toFun m))

instance : SecondCountableTopology (CompactifiedConfigurations e m) :=
  inferInstanceAs (SecondCountableTopology (compactified e.toFun m))

variable [CompactSpace N]

instance : CompactSpace (CompactifiedConfigurations e m) :=
  isCompact_iff_compactSpace.1 (isCompact_closure_blowup e.contMDiff.continuous)

/-- The points of a compactified configuration. -/
def points (z : CompactifiedConfigurations e m) (i : Fin m) : N :=
  (exists_eq_of_mem_closure e.contMDiff.continuous z.2 i).choose

theorem toFun_points (z : CompactifiedConfigurations e m) (i : Fin m) :
    e.toFun (points z i) = z.1.1 i :=
  (exists_eq_of_mem_closure e.contMDiff.continuous z.2 i).choose_spec

variable [IsManifold (𝓡 n) ∞ N] [T2Space N]

/-- Corner parametrisations about all compactified configurations. -/
def slice (z : compactified e.toFun m) : CornerSlice (m * n) (compactified e.toFun m) (z : _) :=
  (exists_cornerSlice e.contMDiff e.isEmbedding e.injective_mfderiv z.2).choose

instance : ChartedSpace (EuclideanQuadrant (m * n)) (CompactifiedConfigurations e m) :=
  cornerChartedSpace fun z : compactified e.toFun m => slice z

instance : IsManifold (modelWithCornersEuclideanQuadrant (m * n)) ∞
    (CompactifiedConfigurations e m) :=
  isManifold_cornerChartedSpace fun z : compactified e.toFun m => slice z

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
theorem points_eq_of_val {z : CompactifiedConfigurations e m} {y : Fin m → N}
    (h : blowupMap (e.toFun ∘ y) = z.1) : points z = y :=
  funext fun i => e.isEmbedding.injective
    ((toFun_points z i).trans (congrArg (fun z : BlowupSpace e.dim m => z.1 i) h).symm)

/-- Distinct positions are an open condition. -/
theorem isOpen_injective_fst {D : ℕ} : IsOpen {z : BlowupSpace D m | Injective z.1} := by
  rw [show {z : BlowupSpace D m | Injective z.1} =
      ⋂ a, ⋂ b, ⋂ (_ : a ≠ b), {z | z.1 a ≠ z.1 b} from
    Set.ext fun z => by simp [Injective, not_imp_not]]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun ((continuous_apply a).comp continuous_fst)
      ((continuous_apply b).comp continuous_fst)

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- A compactified configuration of distinct points is their blow-up. -/
theorem blowupMap_points {z : CompactifiedConfigurations e m} (hz : Injective (points z)) :
    blowupMap (e.toFun ∘ points z) = z.1 := by
  have h1 : (z.1.1 : Fin m → EuclideanSpace ℝ (Fin e.dim)) = e.toFun ∘ points z :=
    funext fun i => (toFun_points z i).symm
  have h2 := eq_of_mem_closure_image z.2 isOpen_injective_fst (by
    show Injective z.1.1
    rw [h1]
    exact e.isEmbedding.injective.comp hz) (F := fun z => blowupMap z.1) (G := id)
    (fun z hz => ((contDiffAt_blowupMap hz).continuousAt.comp
      continuous_fst.continuousAt).continuousWithinAt) continuousOn_id fun y _ _ => rfl
  rwa [h1] at h2

/-- **The interior** of the compactified configuration space consists of the configurations of
distinct points. -/
theorem isInteriorPoint_iff (z : CompactifiedConfigurations e m) :
    (modelWithCornersEuclideanQuadrant (m * n)).IsInteriorPoint z ↔ Injective (points z) := by
  refine (isInteriorPoint_corner_iff (fun z : compactified e.toFun m => slice z) z).trans
    ((exists_cornerSlice e.contMDiff e.isEmbedding e.injective_mfderiv
      z.2).choose_spec.trans ⟨?_, fun h => ⟨points z, h, blowupMap_points h⟩⟩)
  rintro ⟨y, hy, h⟩
  rwa [points_eq_of_val h]

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- Every configuration of distinct points is one of the compactified configurations. -/
theorem existsUnique_points_eq {y : Fin m → N} (hy : Injective y) :
    ∃! z : CompactifiedConfigurations e m, points z = y := by
  refine ⟨⟨blowupMap (e.toFun ∘ y), subset_closure ⟨y, hy, rfl⟩⟩, points_eq_of_val rfl, ?_⟩
  rintro z rfl
  exact Subtype.ext (blowupMap_points hy).symm

/-- The inclusion in the space of blown-up configurations is smooth. -/
theorem contMDiff_val : ContMDiff (modelWithCornersEuclideanQuadrant (m * n))
    𝓘(ℝ, BlowupSpace e.dim m) ∞ fun z : CompactifiedConfigurations e m => z.1 :=
  contMDiff_corner_val fun z : compactified e.toFun m => slice z

/-- The inclusion in the space of blown-up configurations is an immersion. -/
theorem injective_mfderiv_val (z : CompactifiedConfigurations e m) :
    Injective (mfderiv (modelWithCornersEuclideanQuadrant (m * n)) 𝓘(ℝ, BlowupSpace e.dim m)
      (fun z : CompactifiedConfigurations e m => z.1) z) :=
  injective_mfderiv_corner_val (fun z : compactified e.toFun m => slice z) z

/-- **The points depend smoothly** on the compactified configuration. -/
theorem contMDiff_points (i : Fin m) :
    ContMDiff (modelWithCornersEuclideanQuadrant (m * n)) (𝓡 n) ∞
      fun z : CompactifiedConfigurations e m => points z i := by
  intro z
  have : Nonempty N := ⟨points z i⟩
  obtain ⟨U, r, hU, hr, hεU, hrε⟩ := Manifold.exists_smooth_retraction_of_embedding e.contMDiff
    e.isEmbedding.injective e.injective_mfderiv
  have hmem : z.1.1 i ∈ U := toFun_points z i ▸ hεU _
  have hval : ContMDiffAt (modelWithCornersEuclideanQuadrant (m * n))
      𝓘(ℝ, EuclideanSpace ℝ (Fin e.dim)) ∞
        (fun z : CompactifiedConfigurations e m => z.1.1 i) z :=
    (((contDiff_apply ℝ (EuclideanSpace ℝ (Fin e.dim)) i).comp contDiff_fst).contMDiff.contMDiffAt
      (x := z.1)).comp z (contMDiff_val z)
  refine ((hr.contMDiffAt (hU.mem_nhds hmem)).comp z hval).congr_of_eventuallyEq
    (Eventually.of_forall fun z => ?_)
  show points z i = r (z.1.1 i)
  rw [← toFun_points, hrε]

end CompactifiedConfigurations

end QuantisationTheory.BVBFV

end
