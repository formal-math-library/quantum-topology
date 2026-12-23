/-
The sphere in the trace is connected and has loops of degree one near all of its points.
-/
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Coefficients
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Meridians
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces

/-!
# The sphere in the trace

The disc and the core of the handle are connected and meet in the knot, so their union is
connected.  A cocycle of the complement that is one on a meridian of the union is then one on some
loop near each of its points.

## Main results

* `FarTopology.CG.convexModel_topologicalManifold`: manifolds are modelled on convex sets.
* `FarTopology.CG.isPreconnected_traceSphere`, `FarTopology.CG.traceSphere_nonempty`.
* `FarTopology.CG.exists_traceLoop_value_one`: the loops.
-/

open Set Metric Topology Function Filter TopManifold TopManifold.SolidTorusGluing
open AlgebraicTopology SingularSimplex
open scoped Manifold unitInterval Real

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

/-- **Convex models.**  A topological manifold with boundary is modelled on a half-space. -/
theorem convexModel_topologicalManifold {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]
    (hX : IsTopologicalManifold n X) (x : X) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ C ∧
      ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source := by
  obtain ⟨Φ, hΦ⟩ := hX.exists_halfSpace_chart x
  exact ⟨{v | 0 ≤ v 0}, convex_halfSpace_ge (𝕜 := ℝ) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0,
    Φ, hΦ⟩

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

omit [CompactSpace Q] in
/-- The sphere in the trace is not empty. -/
theorem traceSphere_nonempty : (traceSphere T e D).Nonempty :=
  ⟨_, Or.inr ⟨⟨(0, 0), mem_closedBall_self zero_le_one⟩, rfl, rfl⟩⟩

omit [CompactSpace Q] in
/-- **The sphere in the trace is connected.** -/
theorem isPreconnected_traceSphere (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' L.carrier)) : IsPreconnected (traceSphere T e D) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  obtain ⟨d, -⟩ := hD.2
  have : PathConnectedSpace ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have hDc : IsPreconnected D := by
    rw [show D = range fun x => (d x : Q) from Set.ext fun x =>
      ⟨fun hx => ⟨d.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨a, rfl⟩; exact (d a).2⟩]
    exact isPreconnected_range (continuous_subtype_val.comp d.continuous)
  have : PathConnectedSpace ↥(closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  let c : ↥(closedBall (0 : ℂ) 1) → Handle := fun z =>
    ⟨(0, z.1), by simpa using mem_closedBall_zero_iff.1 z.2⟩
  have hc : {p : Handle | p.1.1 = 0} = range c := Set.ext fun p =>
    ⟨fun hp => ⟨⟨p.1.2, mem_closedBall_zero_iff.2 (norm_snd_handle p)⟩,
      Subtype.ext (Prod.ext (Eq.symm hp) rfl)⟩, by rintro ⟨z, rfl⟩; rfl⟩
  have hcore : IsPreconnected {p : Handle | p.1.1 = 0} := by
    rw [hc]
    exact isPreconnected_range (Continuous.subtype_mk (by fun_prop) _)
  refine (hDc.image _ (inlMap _ _).continuous.continuousOn).union'
    ?_ (hcore.image _ (inrMap _ _).continuous.continuousOn)
  -- the two parts meet in the knot
  let q : Circle × ℂ := (1, 0)
  refine ⟨inlMap _ _ (e (T.circleTubeMap q)),
    ⟨_, (circleTubeMap_mem_disc_iff he heb hD q).2 rfl, rfl⟩, handleTorus q, ?_,
    ((inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).2
      ⟨q, by simp [q], rfl, rfl⟩).symm⟩
  simp [q, handleTorus_of_norm_le (q := ((1 : Circle), (0 : ℂ))) (by simp)]

/-- **Loops of value one near the sphere.**  A cocycle of the complement that is `1` or `-1` on a
chart meridian of the sphere is `1` on a loop in every neighbourhood of each of its points. -/
theorem exists_traceLoop_value_one (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier))
    {aS : singularCochain ↥(traceSphere T e D)ᶜ ℤ 1}
    (ha : aS ∈ singularCocyclesB ℤ ↥(traceSphere T e D)ᶜ ℤ 1)
    {Φ : OpenPartialHomeomorph (Glued (e ∘ T.circleTubeMap) handleTorus)
      (EuclideanSpace ℝ (Fin 4))}
    (hΦ : Φ '' (Φ.source ∩ traceSphere T e D) = Φ.target ∩ coordPlane 4 2)
    (b : EuclideanSpace ℝ (Fin 2)) (ζ : ℂ)
    (hdisc : ∀ z : ℂ, ‖z‖ ≤ ‖ζ‖ → FoxMilnor.flatCoord 2 (b, z) ∈ Φ.target)
    {x₀ : ↥(traceSphere T e D)ᶜ} (c : Path x₀ x₀)
    (hc : ∀ s : I, (c s).1 =
      Φ.symm (FoxMilnor.flatCoord 2 (b, ζ * (Circle.exp (2 * π * s) : ℂ))))
    (hdeg : aS (ofPath c) = 1 ∨ aS (ofPath c) = -1) :
    ∀ x ∈ traceSphere T e D, ∀ U ∈ 𝓝 x, ∃ (y : ↥(traceSphere T e D)ᶜ) (γ : Path y y),
      (∀ t, (γ t : Glued (e ∘ T.circleTubeMap) handleTorus) ∈ U) ∧ aS (ofPath γ) = 1 := by
  let k : Fin 1 × Circle → Sphere₃ := fun v => T.circleTubeMap (v.2, 0)
  have hk : ∀ i t, k (i, Circle.exp t) = L i t := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show T.circleTubeMap (Circle.exp t, 0) = L 0 t
    rw [T.circleTubeMap_exp, T.core]
  rw [← range_eq_carrier_of_exp hk] at hD
  obtain ⟨hSc, hflat, -⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  rw [range_eq_carrier_of_exp hk] at hD
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hP := isTopologicalManifold_glued hQ hj ((range_comp_subset_range _ _).trans heb.subset)
    isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  exact fun x hx U hU => exists_loop_value_one (convexModel_topologicalManifold hP) hSc
    (isPreconnected_traceSphere he heb hD) hflat ha hΦ b ζ hdisc c hc hdeg hx hU

end FarTopology.CG

end
