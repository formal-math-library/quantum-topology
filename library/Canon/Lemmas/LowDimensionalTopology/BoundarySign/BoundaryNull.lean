/-
Chains that vanish locally inside a manifold have boundaries that bound in the boundary.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.AlgebraicTopology.LocalDetectionExcision
import Canon.Lemmas.Duality.OrientationCycle
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Boundaries of locally null chains

On a compact manifold, a chain of the top degree that is null at every interior point is
homologous to a chain of a collar, relative to the compact set off the collar.  So its boundary,
when carried by the boundary of the manifold, bounds there.

## Main results

* `LowDimensionalTopology.BoundarySign.exists_boundary_eq_of_locally_null`.
-/

open AlgebraicTopology Set Topology
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.BoundarySign

/-- **The boundary of a locally null chain bounds in the boundary.** -/
theorem exists_boundary_eq_of_locally_null {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [CompactSpace M] {n : ℕ} (hM : TopManifold.IsTopologicalManifold (n + 1) M)
    (hint : ∀ x ∉ TopManifold.boundary (n + 1) M,
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source)
    (i : C(Y, M)) (hi : IsEmbedding i) (hrange : range i = TopManifold.boundary (n + 1) M)
    {W : singularChain M (n + 1)} {E : singularChain Y n}
    (hb : singularChainBoundary M (n + 1) W = singularChainPush n i E)
    (hloc : ∀ x ∉ TopManifold.boundary (n + 1) M, HomologousRel {x}ᶜ W 0) :
    ∃ e : singularChain Y (n + 1), singularChainBoundary Y (n + 1) e = E := by
  have := hM.t2Space
  obtain ⟨k, hk, hk0, -, hop⟩ := TopManifold.exists_boundaryCollar hM
  set V : Set M := k '' {p | (p.2 : ℝ) < 1}
  have hbV : ∀ x ∈ TopManifold.boundary (n + 1) M, x ∈ V := fun x hx =>
    ⟨(⟨x, hx⟩, 0), by simp, hk0 ⟨x, hx⟩⟩
  have hWb : singularChainBoundary M (n + 1) W ∈ singularChainsIn M V (n + 1 - 1) := by
    rw [hb]
    exact singularChainPush_mem_singularChainsIn_of_forall n i
      (fun y => hbV _ (hrange ▸ mem_range_self y)) E
  have hdet : IsLocallyDetected (n + 1) Vᶜ := isLocallyDetected_of_isCompact
    hop.isClosed_compl.isCompact fun x hx => by
      obtain ⟨e, he⟩ := hint x fun h => hx (hbV x h)
      exact exists_homeomorph_euclideanSpace_of_mem_source he
  obtain ⟨w, u, hu, hw⟩ := hdet.2 W (by rwa [compl_compl]) fun x hx =>
    hloc x fun h => hx (hbV x h)
  rw [compl_compl] at hu
  let val : C(V, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨c, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := val) IsEmbedding.subtypeVal
    (by rwa [show range val = V from Subtype.range_coe])
  let j : C(Y, V) := ⟨fun y => ⟨i y, hbV _ (hrange ▸ mem_range_self y)⟩,
    i.continuous.subtype_mk _⟩
  have hsub : V ⊆ range k := image_subset_range _ _
  let φ := hi.toHomeomorph.trans (Homeomorph.setCongr hrange)
  let r : C(V, Y) := ⟨fun v => φ.symm (hk.isEmbedding.toHomeomorph.symm (Set.inclusion hsub v)).1,
    φ.symm.continuous.comp (continuous_fst.comp
      (hk.isEmbedding.toHomeomorph.symm.continuous.comp (continuous_inclusion hsub)))⟩
  have hrj : r.comp j = ContinuousMap.id Y := ContinuousMap.ext fun y => by
    have h1 : hk.isEmbedding.toHomeomorph.symm (Set.inclusion hsub (j y)) = (φ y, 0) := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (hk0 (φ y)).symm
    show φ.symm (hk.isEmbedding.toHomeomorph.symm (Set.inclusion hsub (j y))).1 = y
    rw [h1]
    exact φ.symm_apply_apply y
  have hdd : singularChainBoundary M (n + 1) (singularChainBoundary M (n + 1 + 1) w) = 0 :=
    singularChainBoundary_singularChainBoundary n w
  rw [hw, map_sub, map_sub, map_zero, zero_sub, sub_eq_zero,
    singularChainBoundary_singularChainPush, hb] at hdd
  have hjc : singularChainPush n val (singularChainPush n j E) =
      singularChainPush n val (-singularChainBoundary V (n + 1) c) := by
    rw [map_neg, ← singularChainPush_comp, show val.comp j = i from rfl, ← neg_eq_iff_eq_neg]
    exact hdd
  have hE := congrArg (singularChainPush n r)
    (singularChainPush_injective n (f := val) Subtype.val_injective hjc)
  rw [← singularChainPush_comp, hrj, map_neg] at hE
  refine ⟨-singularChainPush (n + 1) r c, ?_⟩
  rw [map_neg, singularChainBoundary_singularChainPush]
  refine (hE.symm.trans ?_)
  rw [singularChainPush, Finsupp.lmapDomain_apply,
    show singularSimplexMap n (ContinuousMap.id Y) = id from
      funext fun τ => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]

end LowDimensionalTopology.BoundarySign
