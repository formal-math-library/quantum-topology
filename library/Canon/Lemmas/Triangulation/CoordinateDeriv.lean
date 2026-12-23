/-
Barycentric coordinates differentiated on a closed top simplex.
-/
import Canon.DefectTQFT.Orbifold.DualGraph
import Canon.Lemmas.Triangulation.Linearisation

/-!
# The differential of barycentric coordinates

On each closed top simplex of a triangulation of class `C¹`, also at the points of its faces,
barycentric coordinates have one differential within the simplex, and it is injective.  A top
simplex is a neighbourhood of the points at which all its coordinates are positive.

## Main definitions

* `FieldTheoryResults.Orbifold.coordDeriv`: the differential.

## Main results

* `FieldTheoryResults.Orbifold.hasMFDerivWithinAt_coordinates`: it is the differential.
* `FieldTheoryResults.Orbifold.uniqueMDiffWithinAt_simplex`: differentials within a simplex are unique.
* `FieldTheoryResults.Orbifold.simplex_mem_nhds`: inner points.
-/

open Set Filter Module AbstractSimplicialComplex DefectTQFT
open scoped Manifold Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {T : TriangulationB M} {s : Finset (Fin T.numVertices)} {x : M}

omit [ChartedSpace H M] [IsManifold I 1 M] in
/-- A point is in a closed simplex when its coordinates are in the closed face. -/
theorem mem_simplex_iff : x ∈ T.simplex s ↔ coordinates T x ∈ closedFace s := by
  refine ⟨?_, fun h => ⟨T.toHomeomorph.symm x, h, T.toHomeomorph.apply_symm_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [coordinates, T.toHomeomorph.symm_apply_apply]

omit [ChartedSpace H M] [IsManifold I 1 M] in
/-- Barycentric coordinates are continuous. -/
theorem continuous_coordinates : Continuous (coordinates T) :=
  continuous_subtype_val.comp T.toHomeomorph.symm.continuous

variable (I T) in
/-- The differential of the barycentric coordinates within a closed simplex. -/
def coordDeriv (s : Finset (Fin T.numVertices)) (x : M) :
    TangentSpace I x →L[ℝ] (Fin T.numVertices → ℝ) :=
  mfderivWithin I 𝓘(ℝ, Fin T.numVertices → ℝ) (coordinates T) (T.simplex s) x

/-- The coordinates in the chart at a point of a top simplex are a local inverse of a
parametrisation of the simplex by a convex set of full dimension. -/
theorem exists_parametrisation [FiniteDimensional ℝ E] (hT : T.IsOfClass I 1)
    (hs : s ∈ T.complex.faces) (hcard : s.card = finrank ℝ E + 1) (hx : x ∈ T.simplex s) :
    ∃ R : E →L[ℝ] (Fin T.numVertices → ℝ), Function.Injective R ∧
      (∀ v, (∀ i, i ∉ s → R v i = 0) ∧ ∑ i, R v i = 0) ∧
      HasMFDerivWithinAt I 𝓘(ℝ, Fin T.numVertices → ℝ) (coordinates T) (T.simplex s) x R ∧
      UniqueMDiffWithinAt I (T.simplex s) x ∧
      ((∀ i ∈ s, 0 < coordinates T x i) → T.simplex s ∈ 𝓝 x) := by
  classical
  obtain ⟨y, hy', rfl⟩ := hx
  set X : Fin T.numVertices → ℝ := (y : Fin T.numVertices → ℝ)
  have hy : X ∈ closedFace s := hy'
  set p := T.toHomeomorph y with hp
  set φ := extChartAt I p with hφ
  have hX : coordinates T p = X :=
    congrArg Subtype.val (T.toHomeomorph.symm_apply_apply y)
  obtain ⟨G, L, δ, hδ, hsrc, hGeq, hGC, hGd, hGinj⟩ := hT.exists_chartFun y hs hy
  obtain ⟨b, hb⟩ : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  obtain ⟨j, hj1, hjs, hjv⟩ := TriangulationB.exists_edgeParametrisation hb
  have hjinj : Function.Injective j := fun c c' h => funext fun i => by
    rw [← hj1 c i, h, hj1 c' i]
  have hA : Function.Injective (L.comp j) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => hjinj ?_
    rw [hGinj (j c) (hjs c).1 (hjs c).2 hc, map_zero]
  let e : (s.erase b → ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L.comp j).toLinearMap hA
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hb,
        hcard]; rfl)).toContinuousLinearEquiv
  let K : Set (s.erase b → ℝ) :=
    {c | X + j c ∈ closedFace s} ∩ j ⁻¹' Metric.ball 0 δ
  let f : (s.erase b → ℝ) → E := fun c => G (X + j c)
  have hmaps : MapsTo (fun c => X + j c) K (closedFace s ∩ Metric.ball X δ) := fun c hc =>
    ⟨hc.1, by simpa [Metric.mem_ball, dist_eq_norm] using hc.2⟩
  have h0 : (0 : s.erase b → ℝ) ∈ K :=
    ⟨by simpa using hy, by simp [Metric.mem_ball, hδ]⟩
  have hKc : Convex ℝ K :=
    (((convex_closedFace s).translate_preimage_right X).linear_preimage j.toLinearMap).inter
      ((convex_ball 0 δ).linear_preimage j.toLinearMap)
  have hfd : HasFDerivWithinAt f (e : (s.erase b → ℝ) →L[ℝ] E) K 0 := by
    have h1 : HasFDerivWithinAt (fun c => X + j c) j K 0 := j.hasFDerivWithinAt.const_add X
    have h2 : HasFDerivWithinAt G L (closedFace s) (X + j 0) := by
      rw [map_zero, add_zero]; exact hGd
    exact h2.comp (0 : s.erase b → ℝ) h1 fun c hc => hc.1
  have hf0 : f 0 = φ p := by
    simp only [f, map_zero, add_zero]
    exact hGeq y hy
  have hpt : ∀ {q : M}, q ∈ T.simplex s → coordinates T q ∈ closedFace s := fun hq =>
    mem_simplex_iff.1 hq
  have hfK : f '' K ⊆ φ.symm ⁻¹' T.simplex s ∩ range I := by
    rintro _ ⟨c, hc, rfl⟩
    let Y : T.complex.stdRealization := ⟨X + j c, mem_biUnion hs hc.1⟩
    have hsY : T.toHomeomorph Y ∈ φ.source := by
      rw [hφ, extChartAt_source]; exact hsrc Y (hmaps hc)
    have hYG : f c = φ (T.toHomeomorph Y) := hGeq Y hc.1
    rw [hYG]
    refine ⟨?_, extChartAt_target_subset_range p (φ.map_source hsY)⟩
    rw [mem_preimage, φ.left_inv hsY]
    exact ⟨Y, hc.1, rfl⟩
  -- the coordinates in the chart
  set S := φ.symm ⁻¹' T.simplex s ∩ range I
  let g : E → (s.erase b → ℝ) := fun z i => coordinates T (φ.symm z) i - X i
  have hjg : ∀ z ∈ S, j (g z) = coordinates T (φ.symm z) - X := fun z hz =>
    hjv (coordinates T (φ.symm z) - X)
      (fun i hi => by simp [(hpt hz.1).2 i hi, hy.2 i hi, X])
      (by simp [Finset.sum_sub_distrib, (hpt hz.1).1.2, X, hy.1.2])
  have hg0 : g (φ p) = 0 := by
    funext i
    show coordinates T (φ.symm (φ p)) i - X i = 0
    rw [extChartAt_to_inv, hX, sub_self]
  have hcont : Tendsto (fun z => coordinates T (φ.symm z)) (𝓝[S] φ p) (𝓝 X) := by
    have h1 := (continuousAt_extChartAt_symm (I := I) p).tendsto.mono_left
      (nhdsWithin_le_nhds (s := S))
    rw [extChartAt_to_inv] at h1
    exact hX ▸ ((continuous_coordinates (T := T)).tendsto p).comp h1
  have hgt : Tendsto g (𝓝[S] φ p) (𝓝[K] g (φ p)) := by
    have hc : Tendsto g (𝓝[S] φ p) (𝓝 0) := tendsto_pi_nhds.2 fun i => by
      simpa using ((tendsto_pi_nhds.1 hcont i).sub_const (X i))
    rw [hg0]
    refine tendsto_nhdsWithin_iff.2 ⟨hc, ?_⟩
    have hball : ∀ᶠ z in 𝓝[S] φ p, j (g z) ∈ Metric.ball (0 : Fin T.numVertices → ℝ) δ :=
      ((j.continuous.tendsto' 0 0 (map_zero j)).comp hc).eventually
        (Metric.ball_mem_nhds _ hδ)
    filter_upwards [eventually_mem_nhdsWithin, hball] with z hz hzb
    refine ⟨?_, hzb⟩
    rw [mem_ofPred_eq, hjg z hz, add_sub_cancel]
    exact hpt hz.1
  have htgt : ∀ᶠ z in 𝓝[S] φ p, z ∈ φ.target :=
    Filter.Eventually.filter_mono (nhdsWithin_mono _ inter_subset_right)
      (extChartAt_target_mem_nhdsWithin (I := I) p)
  have hfg : ∀ᶠ z in 𝓝[S] φ p, f (g z) = z := by
    filter_upwards [eventually_mem_nhdsWithin, htgt] with z hz hzt
    have hmem := hpt hz.1
    show G (X + j (g z)) = z
    rw [hjg z hz, add_sub_cancel]
    rw [show coordinates T (φ.symm z) =
      ((T.toHomeomorph.symm (φ.symm z) : T.complex.stdRealization) : _ → ℝ) from rfl,
      hGeq _ hmem, T.toHomeomorph.apply_symm_apply, φ.right_inv hzt]
  have hpS : φ p ∈ S :=
    ⟨by rw [mem_preimage, extChartAt_to_inv]; exact ⟨y, hy, rfl⟩,
      extChartAt_target_subset_range p (φ.map_source (mem_extChartAt_source p))⟩
  have hgd : HasFDerivWithinAt g (e.symm : E →L[ℝ] (s.erase b → ℝ)) S (φ p) :=
    HasFDerivWithinAt.of_local_left_inverse hgt (hg0.symm ▸ hfd) hpS hfg
  have hcd : HasFDerivWithinAt (fun z => coordinates T (φ.symm z))
      (j.comp (e.symm : E →L[ℝ] (s.erase b → ℝ))) S (φ p) := by
    have h1 := (j.hasFDerivAt.comp_hasFDerivWithinAt (φ p) hgd).const_add X
    exact h1.congr (fun z hz => by simp [hjg z hz]) (by simp [hjg _ hpS])
  have hudK : UniqueDiffWithinAt ℝ K 0 := by
    refine uniqueDiffWithinAt_convex hKc ?_ (subset_closure h0)
    -- a convex combination with the barycentre is inside
    have hpos : ∀ i ∈ s, (0 : ℝ) < (s.card : ℝ)⁻¹ := fun i hi =>
      inv_pos.2 (by exact_mod_cast Finset.card_pos.2 ⟨i, hi⟩)
    set w : Fin T.numVertices → ℝ := fun i => (if i ∈ s then (s.card : ℝ)⁻¹ else 0) - X i
    have hjw : j (fun i : s.erase b => w i) = w := hjv w (fun i hi => by simp [w, hi, hy.2 i hi, X])
      (by
        have hne : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨b, hb⟩).ne'
        simp [w, Finset.sum_sub_distrib, X, hy.1.2, hne])
    have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 ∧ ‖r • w‖ < δ := by
      refine eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds one_pos).and ?_)
      exact ((continuous_norm.comp (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) 0
        (by simp)).eventually_lt_const hδ
    obtain ⟨r, ⟨hr1, hrδ⟩, hr0⟩ := (hev.and eventually_mem_nhdsWithin).exists
    have hr0' : (0 : ℝ) < r := hr0
    refine ⟨r • fun i : s.erase b => w i, mem_interior_iff_mem_nhds.2 ?_⟩
    have hin : ∀ i ∈ s, 0 < (X + j (r • fun i : s.erase b => w i)) i := fun i hi => by
      simp only [map_smul, hjw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, if_pos hi]
      nlinarith [hy.1.1 i, hpos i hi, show (0 : ℝ) ≤ X i from hy.1.1 i]
    have h1 : ∀ᶠ c in 𝓝 (r • fun i : s.erase b => w i), ∀ i, i ∈ s → 0 < (X + j c) i :=
      eventually_all.2 fun i => by
        by_cases hi : i ∈ s
        · exact (((continuous_apply i).comp (continuous_const.add j.continuous)).tendsto _
            |>.eventually_const_lt (hin i hi)).mono fun c hc _ => hc
        · exact Eventually.of_forall fun _ h => absurd h hi
    have h2 : ∀ᶠ c in 𝓝 (r • fun i : s.erase b => w i),
        j c ∈ Metric.ball (0 : Fin T.numVertices → ℝ) δ :=
      j.continuous.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
        (by simpa [Metric.mem_ball, hjw] using hrδ))
    filter_upwards [h1, h2] with c hc hcb
    exact ⟨TriangulationB.add_mem_closedFace hy (hjs c).1 (hjs c).2 fun i hi => (hc i hi).le, hcb⟩
  refine ⟨j.comp (e.symm : E →L[ℝ] (s.erase b → ℝ)), hjinj.comp e.symm.injective,
    fun v => hjs _, ⟨continuous_coordinates.continuousWithinAt, ?_⟩, ?_, fun hpos => ?_⟩
  · simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
    exact hcd
  · exact (hf0 ▸ hfd.uniqueDiffWithinAt_of_continuousLinearEquiv e hudK).mono hfK
  · -- an inner point
    have hK0 : K ∈ 𝓝 (0 : s.erase b → ℝ) := by
      have h1 : ∀ᶠ c in 𝓝 (0 : s.erase b → ℝ), ∀ i, i ∈ s → 0 < (X + j c) i :=
        eventually_all.2 fun i => by
          by_cases hi : i ∈ s
          · exact (((continuous_apply i).comp (continuous_const.add j.continuous)).tendsto _
              |>.eventually_const_lt (show 0 < (X + j 0) i by
                simpa [X, ← hX] using hpos i hi)).mono fun c hc _ => hc
          · exact Eventually.of_forall fun _ h => absurd h hi
      have h2 : ∀ᶠ c in 𝓝 (0 : s.erase b → ℝ),
          j c ∈ Metric.ball (0 : Fin T.numVertices → ℝ) δ :=
        j.continuous.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
          (by simp [Metric.mem_ball, hδ]))
      filter_upwards [h1, h2] with c hc hcb
      exact ⟨TriangulationB.add_mem_closedFace hy (hjs c).1 (hjs c).2 fun i hi => (hc i hi).le,
        hcb⟩
    have hC : ContDiffAt ℝ 1 f 0 :=
      ((hGC.comp (contDiff_const.add j.contDiff).contDiffOn hmaps).contDiffAt hK0)
    have hst := hC.hasStrictFDerivAt' (hfd.hasFDerivAt hK0) one_ne_zero
    have hn : f '' K ∈ 𝓝 (φ p) := by
      rw [← hf0, ← hst.map_nhds_eq_of_equiv]
      exact image_mem_map hK0
    have h3 : ∀ᶠ q in 𝓝 p, φ q ∈ f '' K ∧ q ∈ φ.source :=
      ((continuousAt_extChartAt (I := I) p).eventually_mem hn).and
        (extChartAt_source_mem_nhds (I := I) p)
    filter_upwards [h3] with q hq
    have h4 := (hfK hq.1).1
    rwa [mem_preimage, φ.left_inv hq.2] at h4

variable [FiniteDimensional ℝ E] (hT : T.IsOfClass I 1) (hs : s ∈ T.complex.faces)
  (hcard : s.card = finrank ℝ E + 1) (hx : x ∈ T.simplex s)
include hT hs hcard hx

/-- The differential of the coordinates within a closed top simplex. -/
theorem hasMFDerivWithinAt_coordinates :
    HasMFDerivWithinAt I 𝓘(ℝ, Fin T.numVertices → ℝ) (coordinates T) (T.simplex s) x
      (coordDeriv I T s x) := by
  obtain ⟨R, -, -, hR, -⟩ := exists_parametrisation hT hs hcard hx
  exact hR.mdifferentiableWithinAt.hasMFDerivWithinAt

/-- Differentials within a closed top simplex are unique. -/
theorem uniqueMDiffWithinAt_simplex : UniqueMDiffWithinAt I (T.simplex s) x :=
  (exists_parametrisation hT hs hcard hx).choose_spec.2.2.2.1

/-- The differential of the coordinates is injective. -/
theorem injective_coordDeriv : Function.Injective (coordDeriv I T s x) := by
  obtain ⟨R, hinj, -, hR, hU, -⟩ := exists_parametrisation hT hs hcard hx
  rwa [coordDeriv, hR.mfderivWithin hU]

/-- The differential of the coordinates has its values in the directions of the simplex. -/
theorem coordDeriv_mem (v : TangentSpace I x) :
    (∀ i, i ∉ s → coordDeriv I T s x v i = 0) ∧ ∑ i, coordDeriv I T s x v i = 0 := by
  obtain ⟨R, -, hdir, hR, hU, -⟩ := exists_parametrisation hT hs hcard hx
  rw [coordDeriv, hR.mfderivWithin hU]
  exact hdir v

/-- A closed top simplex is a neighbourhood of a point with positive coordinates in it. -/
theorem simplex_mem_nhds (hpos : ∀ i ∈ s, 0 < coordinates T x i) : T.simplex s ∈ 𝓝 x :=
  (exists_parametrisation hT hs hcard hx).choose_spec.2.2.2.2 hpos

/-- At a point with positive coordinates the differential within the simplex is that of the
coordinates. -/
theorem hasMFDerivAt_coordinates (hpos : ∀ i ∈ s, 0 < coordinates T x i) :
    HasMFDerivAt I 𝓘(ℝ, Fin T.numVertices → ℝ) (coordinates T) x (coordDeriv I T s x) :=
  (hasMFDerivWithinAt_coordinates hT hs hcard hx).hasMFDerivAt
    (simplex_mem_nhds hT hs hcard hx hpos)

end FieldTheoryResults.Orbifold

end
