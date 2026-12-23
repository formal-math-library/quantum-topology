/-
The compactified space of configurations.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Transition
import Canon.Lemmas.Manifold.CornerGluing.Separation

/-!
# The compactified space of configurations

The space of `m` distinct points of a three-manifold `M` is the interior of a manifold with corners
`M[V]`, glued from the pieces in which some of the points come close to each other.

## Main definitions

* `Manifold.CompactConfigurations m M`: the manifold with corners `M[V]`.

## Main results

* `Manifold.CompactConfigurations.t2Space`: it is Hausdorff.
-/

open Set Filter TopologicalSpace Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

universe u

/-- The quadrant on which the compactified space of configurations is modelled. -/
abbrev configurationModel (m : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (3 * m))) (EuclideanQuadrant (3 * m)) :=
  modelWithCornersEuclideanQuadrant (3 * m)

variable (m : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M]

/-- The pieces of the compactified space of configurations. -/
def configurationPieces : GluingPieces.{u} (EuclideanQuadrant (3 * m)) (Fin m → M) where
  Index := ConfigurationPiece m M
  dom P := ⟨Subtype.val ⁻¹' P.domain, P.isOpen_domain.preimage continuous_subtype_val⟩
  core P := {x | x.1 ∈ P.domain ∧ ∀ k, 0 < x.1 k}
  subset_closure P z hz := by
    let φ : ℝ → EuclideanQuadrant (3 * m) := fun t =>
      ⟨z.1 + |t| • WithLp.toLp 2 fun _ => 1, fun k => by
        simpa using add_nonneg (z.2 k) (abs_nonneg t)⟩
    have hφ : Continuous φ := Continuous.subtype_mk (by fun_prop) _
    have h0 : φ 0 = z := Subtype.ext (by simp [φ])
    have h1 : Tendsto φ (𝓝[>] 0) (𝓝 z) := by
      have h2 := hφ.tendsto 0
      rw [h0] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [h1.eventually ((P.isOpen_domain.preimage continuous_subtype_val).mem_nhds hz),
      self_mem_nhdsWithin] with t ht htp
    refine ⟨ht, fun k => ?_⟩
    simpa [φ] using add_pos_of_nonneg_of_pos (z.2 k) (abs_pos.2 (ne_of_gt htp))
  param P x := P.points x.1
  injOn P x hx y hy h := by
    refine Subtype.ext (P.chart.left_inv x.1 ▸ P.chart.left_inv y.1 ▸ congrArg P.chart.invFun ?_)
    refine ScreenFamily.eq_of_placement_eq (P.chart.isCoordinates _) (P.chart.isCoordinates _)
      (fun S => ?_) (funext fun i => ?_)
    · rw [P.chart.scale_toFun]
      exact hx.2 _
    · rw [← ConfigurationPiece.extChartAt_points hx.1, ← ConfigurationPiece.extChartAt_points hy.1]
      exact congrArg _ (congrFun h i)

/-- The **compactified space of configurations** `M[V]` of `m` points of a three-manifold. -/
def CompactConfigurations : Type _ :=
  (configurationPieces m M).Space (configurationModel m)

variable {m M}

/-- The changes of coordinates between pieces, on the quadrant. -/
theorem exists_carries {P P' : ConfigurationPiece m M}
    {z : (configurationPieces m M).dom P} {w : (configurationPieces m M).dom P'}
    (h : (map ((configurationPieces m M).param P) (𝓝[(configurationPieces m M).core P] z) ⊓
      map ((configurationPieces m M).param P') (𝓝[(configurationPieces m M).core P'] w)).NeBot) :
    ∃ G, (configurationPieces m M).Carries (configurationModel m) P P' G z ∧
      G z.1.1 = w.1.1 := by
  set l := (𝓝[(configurationPieces m M).core P] z.1 ×ˢ 𝓝[(configurationPieces m M).core P'] w.1) ⊓
    𝓟 {p | P.points p.1.1 = P'.points p.2.1}
  have hl : l.NeBot := by
    refine inf_principal_neBot_iff.2 fun A hA => ?_
    obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 hA
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ :=
      inf_neBot_iff.1 h (image_mem_map hS) (image_mem_map hT)
    exact ⟨(a, b), hST ⟨ha, hb⟩, hab.symm⟩
  have h1 : Tendsto (fun p => p.1) l (𝓝[(configurationPieces m M).core P] z.1) :=
    tendsto_fst.mono_left inf_le_left
  have h2 : Tendsto (fun p => p.2) l (𝓝[(configurationPieces m M).core P'] w.1) :=
    tendsto_snd.mono_left inf_le_left
  have hv : ∀ (A : Set (EuclideanQuadrant (3 * m))) x, Tendsto Subtype.val (𝓝[A] x) (𝓝 x.1) :=
    fun A x => continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  set φ : EuclideanQuadrant (3 * m) × EuclideanQuadrant (3 * m) →
      EuclideanSpace ℝ (Fin (3 * m)) × EuclideanSpace ℝ (Fin (3 * m)) := fun p => (p.1.1, p.2.1)
  have h3 : Tendsto Prod.fst (map φ l) (𝓝 z.1.1) := tendsto_map'_iff.2 ((hv _ _).comp h1)
  have h4 : Tendsto Prod.snd (map φ l) (𝓝 w.1.1) := tendsto_map'_iff.2 ((hv _ _).comp h2)
  obtain ⟨G, hGz, hG⟩ := ConfigurationPiece.exists_transition z.2 w.2 h3 h4 (by
      refine eventually_map.2 ?_
      filter_upwards [h1.eventually self_mem_nhdsWithin, h2.eventually self_mem_nhdsWithin,
        mem_inf_of_right (mem_principal_self _)] with p hp hp' he
      exact ⟨hp.2, hp'.2, he⟩)
  refine ⟨G, ?_, hGz⟩
  filter_upwards [continuous_subtype_val.continuousAt.eventually hG] with x ⟨hx, hd, hp, h0, hpos⟩
  have hr : G x.1 ∈ range (configurationModel m) := ⟨⟨G x.1, h0 x.2⟩, rfl⟩
  have hs : ((configurationModel m).symm (G x.1)).1 = G x.1 :=
    (configurationModel m).right_inv hr
  exact ⟨hx.contDiffWithinAt, hr, fun hc => ⟨⟨(congrArg (· ∈ P'.domain) hs).mpr hd, fun k =>
    (congrArg (fun y : EuclideanSpace ℝ (Fin (3 * m)) => 0 < y k) hs).mpr (hpos hc.2 k)⟩,
      (congrArg P'.points hs).trans hp⟩⟩

instance instT2SpaceEuclideanQuadrant {n : ℕ} : T2Space (EuclideanQuadrant n) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin n) // ∀ i, 0 ≤ x i})

/-- Points of pieces that are limits of the same configurations are glued. -/
theorem glued_of_neBot {P P' : ConfigurationPiece m M}
    {z : (configurationPieces m M).dom P} {w : (configurationPieces m M).dom P'}
    (h : (map ((configurationPieces m M).param P) (𝓝[(configurationPieces m M).core P] z) ⊓
      map ((configurationPieces m M).param P') (𝓝[(configurationPieces m M).core P'] w)).NeBot) :
    (configurationPieces m M).Glued (configurationModel m) ⟨P, z⟩ ⟨P', w⟩ := by
  obtain ⟨G, hG, hGz⟩ := exists_carries h
  rw [inf_comm] at h
  obtain ⟨G', hG', hGw⟩ := exists_carries h
  exact GluingPieces.glued_of_contDiff hG hG' hGz hGw

namespace CompactConfigurations

instance : TopologicalSpace (CompactConfigurations m M) :=
  inferInstanceAs (TopologicalSpace ((configurationPieces m M).Space _))

/-- The compactified space of configurations is Hausdorff. -/
instance t2Space : T2Space (CompactConfigurations m M) :=
  GluingPieces.t2Space_of_glued fun _ _ _ _ h => glued_of_neBot h

instance : ChartedSpace (EuclideanQuadrant (3 * m)) (CompactConfigurations m M) :=
  inferInstanceAs (ChartedSpace _ ((configurationPieces m M).Space _))

instance : IsManifold (configurationModel m) ∞ (CompactConfigurations m M) :=
  inferInstanceAs (IsManifold _ ∞ ((configurationPieces m M).Space _))

end CompactConfigurations

end Manifold

end
