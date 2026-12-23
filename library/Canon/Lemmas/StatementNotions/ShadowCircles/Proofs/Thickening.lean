/-
Regular neighbourhoods of compact polyhedra in Euclidean space.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.NeighbourhoodCollapse
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineSubdivision
import Canon.Lemmas.Links2.Proofs.PiecewiseLinear.Chart
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LocallyCube
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Regular.Boundary

/-!
# Thickenings of compact polyhedra

A regular neighbourhood of a compact polyhedron in `ℝⁿ` is a combinatorial manifold with boundary
that collapses onto the polyhedron.

## Main results

* `StatementNotions.ShadowCircles.exists_manifold_polyhedronCollapses`: the neighbourhood.
-/

noncomputable section

open Set Topology Geometry Geometry.SimplicialComplex HandleCalculus Canon Canon.Ends
  Canon.GluingSpines

namespace StatementNotions.ShadowCircles

/-- A finite complex is a combinatorial manifold exactly when its polyhedron has charts. -/
theorem isCombinatorialManifoldWithBoundary_iff_isPLManifoldSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E] {n : ℕ} [NeZero n]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.IsCombinatorialManifoldWithBoundary n ↔ IsPLManifoldSet n K.space :=
  (PLTopology.isCombinatorialManifoldWithBoundary_iff_isLocallyCube hK).trans
    ((forall₂_congr fun _ hx => (Published2.PiecewiseLinear.exists_chart_iff hx).symm).trans
      (Published2.Links.PLChart.isManifold_space_iff hK))

/-- A compact polyhedron in `ℝⁿ` has a neighbourhood which is a combinatorial manifold and collapses
onto it. -/
theorem exists_manifold_polyhedronCollapses {n : ℕ} [NeZero n] {X : Set (Fin n → ℝ)}
    (hX : IsCompactPolyhedron X) :
    ∃ W : SimplicialComplex ℝ (Fin n → ℝ), W.IsCombinatorialManifoldWithBoundary n ∧
      (∀ x ∈ X, W.space ∈ 𝓝 x) ∧ PolyhedronCollapses W.space X := by
  classical
  obtain ⟨L, hL, rfl⟩ := hX
  obtain ⟨R, hR⟩ := (isCompact_space_of_finite_faces hL).isBounded.exists_norm_le
  let b : Fin n → ℝ := fun _ => |R| + 1
  have hb : ∀ i, (-b) i < b i := fun i => by
    have := abs_nonneg R
    simp only [b, Pi.neg_apply]
    linarith
  have hLb : ∀ x ∈ L.space, Icc (-b) b ∈ 𝓝 x := fun x hx => by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      (((hR x hx).trans (le_abs_self R)).trans_lt (lt_add_one |R|)))) fun y hy => ?_
    have h := fun i => abs_le.1 ((norm_le_pi_norm y i).trans (mem_ball_zero_iff.1 hy).le)
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  obtain ⟨K, hK, hKb⟩ := isCompactPolyhedron_Icc (-b) b
  obtain ⟨K₁, hK₁, hsub, hfull, -⟩ := exists_subdivision_restrict hK hL
    (hKb ▸ fun x hx => mem_of_mem_nhds (hLb x hx))
  have hs := hsub.space_eq.trans hKb
  let P : (Fin n → ℝ) → ℝ := fun v => if v ∈ L.space then 1 else 0
  have hP : ∀ v, P v ≠ 1 / 2 := fun v => by
    simp only [P]
    split_ifs <;> norm_num
  choose! a ha using fun s (hs : s ∈ K₁.faces) => K₁.nonempty_of_mem_faces hs
  obtain ⟨c₀, hc₀, -⟩ := exists_centres K₁ (fun _ => 1) ha fun _ _ => one_ne_zero
  obtain ⟨c, hc, hlev, -⟩ := exists_levelCentres hc₀ P (1 / 2)
  have hN : derivedNhd K₁ c L.space = {y ∈ K₁.space | 1 / 2 ≤ vertexMap K₁ P y} := by
    rw [← derivedNhd_eq_superlevel hc (fun v _ => hP v) hlev]
    congr 1
    ext v
    simp only [P, mem_ofPred_eq]
    split_ifs with h <;> norm_num [h]
  obtain ⟨W, hW, hWs⟩ := isCompactPolyhedron_derivedNhd (c := c) (V := L.space) hK₁
  refine ⟨W, (isCombinatorialManifoldWithBoundary_iff_isPLManifoldSet hW).2 ?_, fun x hx => ?_,
    hWs ▸ polyhedronCollapses_derivedNhd hK₁ hc hfull⟩
  · rw [hWs, hN]
    refine (isPLManifoldSet_superlevel hK₁ (fun _ _ v _ => hP v) fun x hx _ => ?_).1
    refine (isCombinatorialManifoldWithBoundary_iff_isPLManifoldSet hK₁).1
      ((PLTopology.isCombinatorialManifoldWithBoundary_iff_isLocallyCube hK₁).2 fun y _ => ?_) x hx
    rw [hs]
    exact ⟨_, subset_rfl, self_mem_nhdsWithin, ⟨PLBlob.boxToCube hb⟩⟩
  · rw [hWs, hN]
    have hxK : K₁.space ∈ 𝓝 x := hs ▸ hLb x hx
    obtain ⟨s, ⟨hs, hsL⟩, hxs⟩ := mem_iUnion₂.1 (hfull.symm ▸ hx)
    have h1 := lt_vertexMap_of_forall_lt (P := P) (θ := 1 / 2) hs hxs fun v hv => by
      norm_num [P, hsL hv]
    filter_upwards [hxK, ((isPiecewiseAffineOn_vertexMap hK₁ P).1.continuousAt hxK).eventually
      (lt_mem_nhds h1)] with y hy hy'
    exact ⟨hy, hy'.le⟩

end StatementNotions.ShadowCircles
