/-
Families of maps of one surface.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Families of maps of one surface

## Main definitions and results

* `SkeinsOnBranes.NodalMap.withMap`: the surface of a curve with another map.
* `SkeinsOnBranes.hasCurveTopology_withMap`: maps of one surface which depend continuously on a
  point, with their first derivatives, have the curve topology.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The surface of a curve with another map, and no nodes. -/
def NodalMap.withMap (u : NodalMap E X) (f : u.carrier → X) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) :
    NodalMap E X :=
  { u with
    toFun := f
    contMDiff_toFun := hf
    nodes := ∅
    isNodeSet := isNodeSet_empty _ }

/-- The identity preserves an orientation. -/
theorem preservesAt_id {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) 1 S] (o : Manifold.Orientation (𝓡∂ 2) S) (p : S) : o.PreservesAt o id p := by
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)), fun v => ?_,
    Manifold.Orientation.reindex_finCongr_map_refl (E := EuclideanSpace ℝ (Fin 2)) _ _⟩
  rw [mfderiv_id]
  rfl

/-- **Maps of one surface which depend continuously on a point**, with their first derivatives, have
the curve topology. -/
theorem hasCurveTopology_withMap [IsManifold 𝓘(ℝ, E) ∞ X] {Q : Type*} [TopologicalSpace Q]
    (u : NodalMap E X) {f : Q → u.carrier → X} (hf : ∀ q, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (f q))
    (hc : Continuous fun p : Q × TangentBundle (𝓡∂ 2) u.carrier =>
      tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (f p.1) p.2) :
    HasCurveTopology fun q => u.withMap (f q) (hf q) := by
  have key : ∀ (q₀ : Q) (K : Set (TangentBundle (𝓡∂ 2) u.carrier))
      (O : Set (TangentBundle 𝓘(ℝ, E) X)), IsCompact K → IsOpen O →
        tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (f q₀) '' K ⊆ O →
        ∀ᶠ q in 𝓝 q₀, ∀ v ∈ K, tangentMap (𝓡∂ 2) 𝓘(ℝ, E) (f q) v ∈ O := fun q₀ K O hK hO hKO =>
    hK.eventually_forall_of_forall_eventually fun v hv =>
      hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (hKO ⟨v, hv, rfl⟩))
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun q => .of_forall fun q' => rfl,
    fun q₀ U _ _ k K O hK => ?_⟩
  filter_upwards [eventually_all.2 fun i => key q₀ (K i) (O i) (hK i).1 (hK i).2.1 (hK i).2.2]
    with q hq
  refine ⟨univ, id, isOpen_univ, subset_univ _, contMDiffOn_id, injOn_id _,
    fun p _ => ⟨preservesAt_id u.orientation p, .rfl⟩, fun i v hv _ => hq i v hv, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact absurd ⟨x, trivial, rfl⟩ hx

end SkeinsOnBranes
