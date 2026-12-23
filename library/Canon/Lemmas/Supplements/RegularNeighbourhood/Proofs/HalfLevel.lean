/-
The levels between a finite set of vertices and the others are surfaces.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.VertexMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Separation.Lemmas

/-!
# The half level of a subcomplex is a surface

In a triangulated 3-manifold let `u` be the sum of the barycentric coordinates at a finite set of
vertices.  The levels of `u` between `0` and `1` are surfaces.

Route: a point of the level has a vertex `v` of the set in its carrier.  The closed star of `v` has
piecewise affine coordinates in space, which are linear along the rays from `v` after the star has
been shrunk towards `v`.  Along each ray `u` falls strictly, so the direction of a point and its
value under `u` are coordinates on the open star without `v`, by invariance of domain, and the level
is an open part of the sphere of directions.

## Main results

* `Supplements.exists_linear_on_rays`: a piecewise affine map is linear on short rays.
* `Supplements.exists_planeChart_level`: the levels are surfaces.
-/

noncomputable section

open Set Filter Topology Function Metric TopologicalSpace
open Geometry (SimplicialComplex)
open Canon Manifold3

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A piecewise affine map is linear on short rays.** -/
theorem exists_linear_on_rays {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : E → F}
    {S : Set E} (hc : IsPiecewiseAffineOn c S) (hS : Convex ℝ S) {v : E} (hv : v ∈ S) :
    ∃ δ > 0, ∀ x ∈ S, dist x v < δ → ∀ t ∈ Icc (0 : ℝ) 1,
      c (v + t • (x - v)) - c v = t • (c x - c v) := by
  obtain ⟨U, hU, A, hA, hUA⟩ := hc.2 v hv
  -- near `v` only the affine maps with the right value at `v` occur
  have h1 : ∀ᶠ y in 𝓝[S] v, ∀ g ∈ A, g v ≠ c v → c y ≠ g y :=
    (eventually_all_finite hA).2 fun g _ => by
      by_cases hg : g v = c v
      · exact Eventually.of_forall fun _ h => absurd hg h
      · have h2 := (hc.1 v hv).sub (g.continuous.continuousWithinAt (x := v) (s := S))
        filter_upwards [h2.eventually_ne (sub_ne_zero.2 (Ne.symm hg))] with y hy _ h
        exact hy (sub_eq_zero.2 h)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hU h1)
  refine ⟨δ, hδ, fun x hx hxδ t ht => ?_⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, v + t • (x - v) ∈ S ∧ dist (v + t • (x - v)) v < δ :=
    fun t ht => by
      refine ⟨hS.add_smul_sub_mem hv hx ht, lt_of_le_of_lt ?_ hxδ⟩
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  -- the slope along the ray takes finitely many values
  set ψ : ℝ → F := fun t => t⁻¹ • (c (v + t • (x - v)) - c v)
  have hψ : ContinuousOn ψ (Ioc 0 1) := by
    refine (continuousOn_inv₀.mono fun t ht => ht.1.ne').smul (ContinuousOn.sub ?_
      continuousOn_const)
    exact hc.1.comp (by fun_prop) fun t ht => (hmem t ⟨ht.1.le, ht.2⟩).1
  have hfin : ψ '' Ioc 0 1 ⊆ (fun g : E →ᴬ[ℝ] F => g.contLinear (x - v)) '' A := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hS', hd⟩ := hmem t ⟨ht.1.le, ht.2⟩
    obtain ⟨hU', h'⟩ := hδU ⟨mem_ball.2 hd, hS'⟩
    obtain ⟨g, hg, hgy⟩ := hUA _ hU'
    have hgv : g v = c v := by
      by_contra h
      exact h' g hg h hgy
    refine ⟨g, hg, ?_⟩
    have h2 : g (v + t • (x - v)) = t • g.contLinear (x - v) + g v := by
      have := g.map_vadd v (t • (x - v))
      rw [vadd_eq_add, vadd_eq_add, map_smul, add_comm (t • (x - v)) v] at this
      exact this
    simp only [ψ]
    rw [hgy, h2, hgv, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul]
  have hsub : (ψ '' Ioc 0 1).Subsingleton :=
    (Set.Countable.isTotallyDisconnected ((hA.image _).subset hfin).countable) _ Subset.rfl
      (isPreconnected_Ioc.image ψ hψ)
  rcases ht.1.eq_or_lt with rfl | ht0
  · simp
  · have h2 := hsub (mem_image_of_mem ψ ⟨ht0, ht.2⟩) (mem_image_of_mem ψ ⟨one_pos, le_rfl⟩)
    simp only [ψ, inv_one, one_smul, add_sub_cancel] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]

variable {K : SimplicialComplex ℝ E} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : E → M}

/-- **Coordinates on a star that are linear along the rays.**  A vertex of a triangulated 3-manifold
has an injective map of its closed star to space, continuous on each simplex, which is linear along
the rays from the vertex. -/
theorem exists_rayCoordinates (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite)
    {v : E} (hv : {v} ∈ K.faces) :
    ∃ H : E → EuclideanSpace ℝ (Fin 3),
      (∀ s ∈ K.faces, v ∈ s → ContinuousOn H (convexHull ℝ (s : Set E))) ∧
        InjOn H (⋃ s ∈ {s ∈ K.faces | v ∈ s}, convexHull ℝ (s : Set E)) ∧
        ∀ s ∈ K.faces, v ∈ s → ∀ x ∈ convexHull ℝ (s : Set E), ∀ t ∈ Icc (0 : ℝ) 1,
          H (v + t • (x - v)) = t • H x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨c, hc, hinj, -, -⟩ := exists_starCoordinates hbij hcont hfin (fun p =>
    exists_halfSpace_chart_of_mem_manifoldInterior
      (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M) ▸ mem_univ p)) hv
  have hB : {s ∈ K.faces | v ∈ s}.Finite := isStarFinite_of_finite_meet hfin v hv
  have hvs : ∀ s : Finset E, v ∈ s → v ∈ convexHull ℝ (s : Set E) := fun s hs =>
    subset_convexHull ℝ _ hs
  choose! δ hδ hδc using fun (s : Finset E) (hs : s ∈ {s ∈ K.faces | v ∈ s}) =>
    exists_linear_on_rays (hc s hs.1 hs.2) (convex_convexHull ℝ _) (hvs s hs.2)
  -- one factor shrinks all simplices of the star
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε > (0 : ℝ), ε ≤ 1 ∧ ∀ s ∈ {s ∈ K.faces | v ∈ s},
      ∀ x ∈ convexHull ℝ (s : Set E), ε * dist x v < δ s := by
    have h1 : ∀ s ∈ {s ∈ K.faces | v ∈ s}, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ x ∈ convexHull ℝ (s : Set E), ε * dist x v < δ s := fun s hs => by
      obtain ⟨R, hR⟩ := (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded.subset_ball v
      have h2 : Tendsto (fun ε : ℝ => ε * R) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id.mul_const R).mono_left nhdsWithin_le_nhds |>.trans (by simp)
      filter_upwards [h2.eventually_lt_const (hδ s hs), self_mem_nhdsWithin] with ε h3 h4 x hx
      exact (mul_le_mul_of_nonneg_left (mem_ball.1 (hR hx)).le (le_of_lt h4)).trans_lt h3
    obtain ⟨ε, h2, h3, h4⟩ := (((eventually_all_finite hB).2 h1).and
      ((Ioc_mem_nhdsGT one_pos : Ioc (0 : ℝ) 1 ∈ 𝓝[>] 0))).exists
    exact ⟨ε, h3, h4, h2⟩
  have hmem : ∀ s : Finset E, v ∈ s → ∀ x ∈ convexHull ℝ (s : Set E), ∀ t ∈ Icc (0 : ℝ) 1,
      v + t • (x - v) ∈ convexHull ℝ (s : Set E) := fun s hs x hx t ht =>
    (convex_convexHull ℝ _).add_smul_sub_mem (hvs s hs) hx ht
  have hεI : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.le, hε1⟩
  refine ⟨fun x => c (v + ε • (x - v)) - c v, fun s hs hvs' => ?_, fun x hx y hy h => ?_,
    fun s hs hvs' x hx t ht => ?_⟩
  · exact ((hc s hs hvs').1.comp (by fun_prop) fun x hx => hmem s hvs' x hx ε hεI).sub
      continuousOn_const
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨s', hs', hys⟩ := mem_iUnion₂.1 hy
    have h1 := hinj (mem_iUnion₂.2 ⟨s, hs, hmem s hs.2 x hxs ε hεI⟩)
      (mem_iUnion₂.2 ⟨s', hs', hmem s' hs'.2 y hys ε hεI⟩) (sub_left_injective h)
    exact sub_left_injective (smul_right_injective E hε.ne' (add_right_injective v h1))
  · have h1 := hδc s ⟨hs, hvs'⟩ (v + ε • (x - v)) (hmem s hvs' x hx ε hεI) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le, ← dist_eq_norm]
      exact hεδ s ⟨hs, hvs'⟩ x hx) t ht
    simp only [add_sub_cancel_left] at h1 ⊢
    rwa [smul_comm]

/-- **The levels are surfaces.**  In a triangulated 3-manifold, with its barycentric weights, let
`A` be a finite set of vertices.  The points at which the sum of the weights at `A` has a given
value between `0` and `1` form a space with charts in the plane. -/
theorem exists_planeChart_level (hbij : BijOn f K.space univ)
    (hcont : ∀ s ∈ K.faces, ContinuousOn f (convexHull ℝ (s : Set E)))
    (hfin : ∀ C : Set M, IsCompact C →
      {s ∈ K.faces | (f '' convexHull ℝ (s : Set E) ∩ C).Nonempty}.Finite)
    {W : Weights M E} (hW : ∀ v, ∀ x ∈ K.space, W.weight v (f x) = bary K v x) (A : Finset E)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (p : {p : M | ∑ v ∈ A, W.weight v p = r}) :
    ∃ e : OpenPartialHomeomorph {p : M | ∑ v ∈ A, W.weight v p = r} ℂ, p ∈ e.source := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  set g := invFunOn f K.space
  have hfg : ∀ p, f (g p) = p := fun p => invFunOn_eq (hbij.surjOn (mem_univ p))
  have hg : ∀ p, g p ∈ K.space := fun p => invFunOn_mem (hbij.surjOn (mem_univ p))
  have hWg : ∀ v p, W.weight v p = bary K v (g p) := fun v p => by
    rw [← hW v _ (hg p), hfg]
  set u : M → ℝ := fun p => ∑ v ∈ A, W.weight v p with hu
  have huc : Continuous u := continuous_finsetSum _ fun v _ => W.continuous_weight v
  -- a vertex of the set in the carrier of the point
  obtain ⟨v, hvA, hvp⟩ : ∃ v ∈ A, 0 < W.weight v p := by
    by_contra! h
    exact h0.not_ge (p.2.symm.trans_le (Finset.sum_nonpos h))
  have hface : ∀ q, 0 < W.weight v q → ∃ s ∈ K.faces, v ∈ s ∧ g q ∈ convexHull ℝ (s : Set E) :=
    fun q hq => by
      obtain ⟨s, hs, hqs⟩ := exists_face_mem_openFace K (hg q)
      exact ⟨s, hs, (bary_pos_iff hs hqs v).1 (hWg v q ▸ hq), openFace_subset_convexHull s hqs⟩
  have hv : {v} ∈ K.faces := by
    obtain ⟨s, hs, hvs, -⟩ := hface p hvp
    exact K.down_closed hs (Finset.singleton_subset_iff.2 hvs) (Finset.singleton_nonempty v)
  have hvv : v ∈ convexHull ℝ (({v} : Finset E) : Set E) := subset_convexHull ℝ _ (by simp)
  obtain ⟨H, hHc, hHi, hHt⟩ := exists_rayCoordinates hbij hcont hfin hv
  have hH0 : H v = 0 := by
    simpa using hHt {v} hv (Finset.mem_singleton_self v) v hvv 0 ⟨le_rfl, zero_le_one⟩
  -- the sum of the weights along the rays
  have hUv : ∑ a ∈ A, bary K a v = 1 := by
    obtain ⟨-, h2, h3, -⟩ := bary_spec hv hvv
    rw [Finset.sum_eq_single_of_mem v hvA fun a _ ha => h2 a (by simpa using ha)]
    simpa using h3
  have hray : ∀ s ∈ K.faces, v ∈ s → ∀ x ∈ convexHull ℝ (s : Set E), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∑ a ∈ A, bary K a (v + t • (x - v)) = 1 - t + t * ∑ a ∈ A, bary K a x := by
    intro s hs hvs x hx t h0 h1
    have hvs' : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hvs
    have h : ∀ a, bary K a (v + t • (x - v)) = (1 - t) * bary K a v + t * bary K a x := fun a => by
      obtain ⟨b, hb⟩ := exists_affineMap_eq_bary hs a
      rw [hb ((convex_convexHull ℝ _).add_smul_sub_mem hvs' hx ⟨h0, h1⟩), hb hvs', hb hx]
      have := b.apply_lineMap v x t
      rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, vsub_eq_sub,
        vadd_eq_add, smul_eq_mul, add_comm] at this
      rw [this]
      ring
    rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hUv, mul_one]
  have hug : ∀ q, u q = ∑ a ∈ A, bary K a (g q) := fun q =>
    Finset.sum_congr rfl fun a _ => hWg a q
  -- the direction of a point
  set Φ : M → EuclideanSpace ℝ (Fin 3) := fun q => bary K v (g q) • H (g q)
  have hΦ : Continuous Φ := continuous_comp_invFunOn (φ := fun x => bary K v x • H x) hbij hcont
    hfin fun s hs => by
      by_cases hvs : v ∈ s
      · exact (continuousOn_bary hs v).smul (hHc s hs hvs)
      · refine continuousOn_const (c := 0) |>.congr fun x hx => ?_
        rw [(bary_spec hs hx).2.1 v hvs, zero_smul]
  set O : Set M := {q | 0 < W.weight v q ∧ u q < 1}
  have hO : IsOpen O := (isOpen_lt continuous_const (W.continuous_weight v)).inter
    (isOpen_lt huc continuous_const)
  have hpos : ∀ q ∈ O, 0 < u q := fun q hq => hq.1.trans_le
    (Finset.single_le_sum (f := fun a => W.weight a q) (fun a _ => W.weight_nonneg a q) hvA)
  have hHq : ∀ q ∈ O, H (g q) ≠ 0 := fun q hq h => by
    obtain ⟨s, hs, hvs, hqs⟩ := hface q hq.1
    have h2 := hHi (mem_iUnion₂.2 ⟨s, ⟨hs, hvs⟩, hqs⟩)
      (mem_iUnion₂.2 ⟨{v}, ⟨hv, Finset.mem_singleton_self v⟩, hvv⟩) (h.trans hH0.symm)
    exact hq.2.ne ((hug q).trans (h2 ▸ hUv))
  have hdir : ∀ q ∈ O, ‖Φ q‖⁻¹ • Φ q = ‖H (g q)‖⁻¹ • H (g q) := fun q hq => by
    have hb : 0 < bary K v (g q) := hWg v q ▸ hq.1
    simp only [Φ]
    rw [norm_smul, Real.norm_of_nonneg hb.le, smul_smul, mul_inv, mul_right_comm,
      inv_mul_cancel₀ hb.ne', one_mul]
  set Ψ : M → EuclideanSpace ℝ (Fin 3) := fun q => u q • (‖Φ q‖⁻¹ • Φ q)
  have hΨn : ∀ q ∈ O, ‖Ψ q‖ = u q := fun q hq => by
    simp only [Ψ]
    rw [norm_smul, hdir q hq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hHq q hq)), mul_one, Real.norm_of_nonneg (hpos q hq).le]
  have hΨc : ContinuousOn Ψ O := by
    refine huc.continuousOn.smul (ContinuousOn.smul (ContinuousOn.inv₀ hΦ.norm.continuousOn
      fun q hq => norm_ne_zero_iff.2 (smul_ne_zero ?_ (hHq q hq))) hΦ.continuousOn)
    exact (hWg v q ▸ hq.1).ne'
  have hΨi : InjOn Ψ O := by
    have key : ∀ q ∈ O, ∀ q' ∈ O, Ψ q = Ψ q' → ‖H (g q)‖ ≤ ‖H (g q')‖ → q = q' := by
      intro q hq q' hq' h hle
      have huu : u q = u q' := by rw [← hΨn q hq, ← hΨn q' hq', h]
      obtain ⟨s, hs, hvs, hqs⟩ := hface q hq.1
      obtain ⟨s', hs', hvs', hqs'⟩ := hface q' hq'.1
      have hn := norm_pos_iff.2 (hHq q hq)
      have hn' := norm_pos_iff.2 (hHq q' hq')
      simp only [Ψ] at h
      rw [huu, hdir q hq, hdir q' hq'] at h
      have h2 := smul_right_injective _ (hpos q' hq').ne' h
      set t := ‖H (g q)‖ / ‖H (g q')‖ with ht
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := (div_le_one hn').2 hle
      have h3 : H (g q) = H (v + t • (g q' - v)) := by
        rw [hHt s' hs' hvs' _ hqs' t ⟨ht0, ht1⟩, ht, div_eq_mul_inv, mul_smul, ← h2, smul_smul,
          mul_inv_cancel₀ hn.ne', one_smul]
      have h4 := hHi (mem_iUnion₂.2 ⟨s, ⟨hs, hvs⟩, hqs⟩) (mem_iUnion₂.2 ⟨s', ⟨hs', hvs'⟩,
        (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ hvs') hqs' ⟨ht0, ht1⟩⟩) h3
      have h5 := hray s' hs' hvs' _ hqs' t ht0 ht1
      rw [← h4, ← hug, ← hug, huu] at h5
      have h6 : (1 - t) * (1 - u q') = 0 := by linarith
      have h7 : t = 1 := by
        rcases mul_eq_zero.1 h6 with h | h
        · linarith
        · exact absurd hq'.2 (by linarith)
      rw [h7, one_smul, add_sub_cancel] at h4
      rw [← hfg q, h4, hfg]
    intro q hq q' hq' h
    rcases le_total ‖H (g q)‖ ‖H (g q')‖ with hle | hle
    · exact key q hq q' hq' h hle
    · exact (key q' hq' q hq h.symm hle).symm
  have : Nonempty M := ⟨p⟩
  obtain ⟨e, heO, heΨ⟩ := PLSmoothing.exists_openPartialHomeomorph_of_injOn (n := 3)
    (fun x => (manifoldInterior_eq_univ_of_chartedSpace (n := 3) (M := M)).symm ▸ mem_univ x)
    (fun y => (manifoldInterior_eq_univ_of_chartedSpace (n := 3)
      (M := EuclideanSpace ℝ (Fin 3))).symm ▸ mem_univ y) hO hΨc hΨi
  -- the points of the level near `p` are given by their directions
  have hS : ∀ q : {p : M | u p = r}, u q = r := fun q => q.2
  have hpO : (p : M) ∈ O := ⟨hvp, (hS p).trans_lt h1⟩
  let V : Opens {p : M | u p = r} := ⟨{q | (q : M) ∈ O}, hO.preimage continuous_subtype_val⟩
  let d : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun q => ⟨r⁻¹ • Ψ q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, hΨn _ q.2, hS, norm_inv, Real.norm_of_nonneg h0.le,
      inv_mul_cancel₀ h0.ne']⟩
  have hd : IsOpenEmbedding d := by
    refine .of_continuous_injective_isOpenMap ?_ (fun q q' h => ?_) fun T₀ hT₀ => ?_
    · have h2 : Continuous fun q : V => Ψ q := hΨc.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun q => q.2
      exact Continuous.subtype_mk (h2.const_smul r⁻¹) _
    · exact Subtype.ext (Subtype.ext (hΨi q.2 q'.2
        (smul_right_injective _ (inv_ne_zero h0.ne') (congrArg Subtype.val h))))
    · obtain ⟨T₁, hT₁, rfl⟩ := isOpen_induced_iff.1 hT₀
      obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.1 hT₁
      have h2 : IsOpen (Ψ '' (O ∩ T)) := by
        rw [← heΨ, ← heO]
        exact e.isOpen_image_source_inter hT
      have h3 : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => r • θ.1 :=
        continuous_subtype_val.const_smul r
      convert h2.preimage h3 using 1
      ext θ
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨q.2, hq⟩, (smul_inv_smul₀ h0.ne' _).symm⟩
      · rintro ⟨q, ⟨hq, hqT⟩, hqθ⟩
        have h3 : u q = r := by
          rw [← hΨn q hq, hqθ, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0.le]
        refine ⟨⟨⟨q, h3⟩, hq⟩, hqT, Subtype.ext ?_⟩
        simp only [d, hqθ, inv_smul_smul₀ h0.ne']
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Nonempty V := ⟨⟨p, hpO⟩⟩
  refine ⟨((V.openPartialHomeomorphSubtypeCoe this).symm.trans ((hd.toOpenPartialHomeomorph d).trans
    (chartAt (EuclideanSpace ℝ (Fin 2)) (d ⟨p, hpO⟩)))).transHomeomorph
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, ?_⟩
  have h2 : (V.openPartialHomeomorphSubtypeCoe this).symm p = ⟨p, hpO⟩ :=
    (V.openPartialHomeomorphSubtypeCoe this).left_inv (x := ⟨p, hpO⟩) (mem_univ _)
  simp only [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]
  refine ⟨hpO, ?_⟩
  rw [mem_preimage, h2]
  exact ⟨mem_univ _, mem_chart_source (EuclideanSpace ℝ (Fin 2)) (d ⟨p, hpO⟩)⟩

end Supplements
