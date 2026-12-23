import Canon.EulerStructure.Canonical
import Canon.Lemmas.Triangulation.CompleteFan
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The linearisation of a `C¹` triangulation at a point

Near an interior point of the manifold, a triangulation of class `C¹` is governed by the
differentials of its simplices at the point, read in a chart: the differentials agree on common
directions, the images of the tangent cones of the simplices through the point cover the space, and
those of top-dimensional simplices have disjoint interiors.  So in a manifold without boundary every
simplex lies in one of top dimension, every ridge in two, and at a vertex the differentials form a
complete fan, linearly bijective on the cone over the link of the vertex.

## Main results

* `TriangulationB.IsOfClass.exists_linearisation`: the differentials at a point and their
  properties.
* `TriangulationB.IsOfClass.exists_top_superset`, `TriangulationB.IsOfClass.exists_ridge_mate`:
  purity and the second simplex at a ridge.
* `TriangulationB.IsOfClass.exists_ridge_mate_of_isInteriorPoint`: the same for a ridge at one of its
  interior points, the manifold having a boundary.
* `TriangulationB.IsOfClass.exists_vertexFan`: the complete fan at a vertex.
-/

open Set Filter Topology Module AbstractSimplicialComplex Asymptotics
open scoped Manifold

namespace TriangulationB

section Geometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The directions of the face `s` are parametrised by their coordinates off a vertex `b` of it. -/
theorem exists_edgeParametrisation {s : Finset ι} {b : ι} (hb : b ∈ s) :
    ∃ j : (s.erase b → ℝ) →L[ℝ] (ι → ℝ),
      (∀ (c : s.erase b → ℝ) (i : s.erase b), j c i = c i) ∧
      (∀ c, (∀ i, i ∉ s → j c i = 0) ∧ ∑ i, j c i = 0) ∧
      ∀ v : ι → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → j (fun i => v i) = v := by
  let j : (s.erase b → ℝ) →ₗ[ℝ] ι → ℝ :=
    { toFun := fun c k => if h : k ∈ s.erase b then c ⟨k, h⟩ else if k = b then -∑ i, c i else 0
      map_add' := fun c c' => funext fun k => by
        by_cases h : k ∈ s.erase b
        · simp only [Pi.add_apply, dif_pos h]
        · simp only [Pi.add_apply, dif_neg h]
          split_ifs <;> simp [Finset.sum_add_distrib, add_comm]
      map_smul' := fun r c => funext fun k => by
        by_cases h : k ∈ s.erase b
        · simp only [Pi.smul_apply, RingHom.id_apply, dif_pos h]
        · simp only [Pi.smul_apply, RingHom.id_apply, dif_neg h]
          split_ifs <;> simp [Finset.mul_sum] }
  have hin : ∀ (c : s.erase b → ℝ) (i : s.erase b), j c i = c i := fun c i => dif_pos i.2
  have hbb : ∀ c, j c b = -∑ i, c i := fun c =>
    (dif_neg (Finset.notMem_erase b s)).trans (if_pos rfl)
  have hout : ∀ c, ∀ i, i ∉ s → j c i = 0 := fun c i hi =>
    (dif_neg fun h => hi (Finset.mem_of_mem_erase h)).trans (if_neg (by rintro rfl; exact hi hb))
  refine ⟨j.toContinuousLinearMap, hin, fun c => ⟨hout c, ?_⟩, fun v hv hsum => ?_⟩
  · change ∑ i, j c i = 0
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hout c i hi,
      ← Finset.add_sum_erase s _ hb, hbb, ← Finset.sum_coe_sort (s.erase b)]
    simp [hin]
  · funext k
    change j (fun i => v i) k = v k
    by_cases hk : k ∈ s.erase b
    · exact hin (fun i => v i) ⟨k, hk⟩
    · rcases eq_or_ne k b with rfl | hkb
      · rw [hbb, Finset.sum_coe_sort (s.erase k) v, neg_eq_iff_eq_neg]
        rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hv i hi,
          ← Finset.add_sum_erase s _ hb] at hsum
        linarith
      · have : k ∉ s := fun h => hk (Finset.mem_erase.2 ⟨hkb, h⟩)
        rw [hout _ k this, hv k this]

/-- A point of a closed face moved by a vector with sum zero supported in the face is in the face
as long as its coordinates stay non-negative. -/
theorem add_mem_closedFace {s : Finset ι} {x v : ι → ℝ} (hx : x ∈ closedFace s)
    (hv : ∀ i, i ∉ s → v i = 0) (hsum : ∑ i, v i = 0) (hpos : ∀ i ∈ s, 0 ≤ x i + v i) :
    x + v ∈ closedFace s :=
  ⟨⟨fun i => if hi : i ∈ s then hpos i hi else by simp [hx.2 i hi, hv i hi],
    by simp [Finset.sum_add_distrib, hx.1.2, hsum]⟩, fun i hi => by simp [hx.2 i hi, hv i hi]⟩

end Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

omit [FiniteDimensional ℝ E] in
/-- A simplex of a `C¹` triangulation read in the chart at one of its points: a function that
agrees with the triangulation there, is `C¹` near the point within the simplex, and has at the
point a differential that is injective on the directions of the simplex. -/
theorem IsOfClass.exists_chartFun (hT : T.IsOfClass I 1) (x : T.complex.stdRealization)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s) :
    ∃ (G : (Fin T.numVertices → ℝ) → E) (L : (Fin T.numVertices → ℝ) →L[ℝ] E) (δ : ℝ),
      0 < δ ∧
      (∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) ∈ closedFace s ∩ Metric.ball (x : Fin T.numVertices → ℝ) δ →
          T.toHomeomorph y ∈ (chartAt H (T.toHomeomorph x)).source) ∧
      (∀ y : T.complex.stdRealization, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        G y = extChartAt I (T.toHomeomorph x) (T.toHomeomorph y)) ∧
      ContDiffOn ℝ 1 G (closedFace s ∩ Metric.ball (x : Fin T.numVertices → ℝ) δ) ∧
      HasFDerivWithinAt G L (closedFace s) x ∧
      ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  set p := T.toHomeomorph x with hp
  obtain ⟨g, hg, hsm, hinj⟩ := hT.2 s hs
  have hgx : g x = p := hg x hx
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hsm.continuousOn _
    (chartAt H p).open_source
  have hxU : (x : Fin T.numVertices → ℝ) ∈ U :=
    (hUeq.subset ⟨by simp [mem_preimage, hgx], hx⟩).1
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU _ hxU
  have hg' := ((hsm x hx).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  set L := mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s) x
  have hφ : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I p) (g x) (mfderiv I 𝓘(ℝ, E) (extChartAt I p)
      (g x)) :=
    (mdifferentiableAt_extChartAt (by rw [hgx]; exact mem_chart_source H p)).hasMFDerivAt
  have hcomp := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (hφ.comp_hasMFDerivWithinAt (x : Fin T.numVertices → ℝ) hg')
  refine ⟨extChartAt I p ∘ g, _, δ, hδ, fun y hy => ?_, fun y hy => congrArg _ (hg y hy), ?_, hcomp,
    fun v hv hsum h0 => hinj x hx L hg' v hv hsum ?_⟩
  · rw [← hg y hy.1]
    exact (hUeq.symm.subset ⟨hδU hy.2, hy.1⟩).1
  · refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := 1)).comp
      (hsm.mono inter_subset_left) fun y hy => ?_)
    exact (hUeq.symm.subset ⟨hδU hy.2, hy.1⟩).1
  · have hI : Function.Injective (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (g x)) :=
      (isInvertible_mfderiv_extChartAt (by rw [hgx]; exact mem_extChartAt_source p)).injective
    exact hI (h0.trans (map_zero (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (g x))).symm)

/-- Near a point every point of the realisation lies in a simplex through that point. -/
theorem eventually_mem_closedFace_through (x : T.complex.stdRealization) :
    ∀ᶠ y : T.complex.stdRealization in 𝓝 x, ∃ t ∈ T.complex.faces,
      (x : Fin T.numVertices → ℝ) ∈ closedFace t ∧ (y : Fin T.numVertices → ℝ) ∈ closedFace t := by
  have h : ∀ᶠ y : T.complex.stdRealization in 𝓝 x, ∀ t : Finset (Fin T.numVertices),
      (x : Fin T.numVertices → ℝ) ∉ closedFace t → (y : Fin T.numVertices → ℝ) ∉ closedFace t :=
    eventually_all.2 fun t => by
      by_cases hx : (x : Fin T.numVertices → ℝ) ∈ closedFace t
      · exact Eventually.of_forall fun _ h => absurd hx h
      · exact ((continuous_subtype_val.tendsto x).eventually
          ((isClosed_closedFace t).isOpen_compl.mem_nhds hx)).mono fun y hy _ => hy
  filter_upwards [h] with y hy
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  exact ⟨t, ht, not_not.1 fun hx => hy t hx hyt, hyt⟩

omit [FiniteDimensional ℝ E] in
/-- Two functions that agree on a closed face through a point have differentials there with the
same values on the directions of a segment of the common part. -/
theorem fderiv_eq_on_common {n : ℕ} {s t : Finset (Fin n)}
    {G G' : (Fin n → ℝ) → E} {L L' : (Fin n → ℝ) →L[ℝ] E} {x d : Fin n → ℝ}
    (hG : HasFDerivWithinAt G L (closedFace s) x) (hG' : HasFDerivWithinAt G' L' (closedFace t) x)
    (heq : ∀ y ∈ closedFace s ∩ closedFace t, G y = G' y)
    (hxs : x ∈ closedFace s) (hxt : x ∈ closedFace t)
    (hds : x + d ∈ closedFace s) (hdt : x + d ∈ closedFace t) : L d = L' d := by
  have hline : ∀ {r : Finset (Fin n)}, x ∈ closedFace r → x + d ∈ closedFace r →
      ∀ c ∈ Icc (0 : ℝ) 1, x + c • d ∈ closedFace r := fun hx hd c hc =>
    (convex_closedFace _).add_smul_mem hx hd hc
  have hγ : HasDerivWithinAt (fun c : ℝ => x + c • d) d (Icc (0 : ℝ) 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x).hasDerivWithinAt
  have h1 := hG.comp_hasDerivWithinAt_of_eq 0 hγ (hline hxs hds) (by simp)
  have h2 := hG'.comp_hasDerivWithinAt_of_eq 0 hγ (hline hxt hdt) (by simp)
  exact (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _ h1
    (h2.congr (fun c hc => heq _ ⟨hline hxs hds c hc, hline hxt hdt c hc⟩)
      (heq _ ⟨hline hxs hds 0 (left_mem_Icc.2 zero_le_one),
        hline hxt hdt 0 (left_mem_Icc.2 zero_le_one)⟩))

/-- **The linearisation of a `C¹` triangulation at an interior point.**  There are linear maps, one
for each simplex through the point, that are injective on the directions of the simplices and agree
on common ones; every vector is the image of a direction into any family of simplices that fills a
neighbourhood of the point; and two simplices of top dimension have no images of interior
directions in common. -/
theorem IsOfClass.exists_linearisation (hT : T.IsOfClass I 1) (x : T.complex.stdRealization)
    (hint : I.IsInteriorPoint (T.toHomeomorph x)) :
    ∃ L : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) →L[ℝ] E,
      (∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s →
        ∀ v, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L s v = 0 → v = 0) ∧
      (∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces,
        (x : Fin T.numVertices → ℝ) ∈ closedFace s → (x : Fin T.numVertices → ℝ) ∈ closedFace t →
          ∀ d, (x : Fin T.numVertices → ℝ) + d ∈ closedFace s →
            (x : Fin T.numVertices → ℝ) + d ∈ closedFace t → L s d = L t d) ∧
      (∀ F : Finset (Finset (Fin T.numVertices)), (∀ s ∈ F, s ∈ T.complex.faces) →
        (∀ᶠ y : T.complex.stdRealization in 𝓝 x,
          ∃ s ∈ F, (y : Fin T.numVertices → ℝ) ∈ closedFace s) →
        ∀ w : E, ∃ s ∈ F, (x : Fin T.numVertices → ℝ) ∈ closedFace s ∧
          ∃ u, (∀ i, i ∉ s → u i = 0) ∧ ∑ i, u i = 0 ∧
            (∀ i, (x : Fin T.numVertices → ℝ) i = 0 → 0 ≤ u i) ∧ L s u = w) ∧
      ∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces, s.card = finrank ℝ E + 1 →
        t.card = finrank ℝ E + 1 → (x : Fin T.numVertices → ℝ) ∈ closedFace s →
        (x : Fin T.numVertices → ℝ) ∈ closedFace t →
        ∀ u v, (∀ i, i ∉ s → u i = 0) → ∑ i, u i = 0 →
          (∀ i ∈ s, (x : Fin T.numVertices → ℝ) i = 0 → 0 < u i) →
          (∀ i, i ∉ t → v i = 0) → ∑ i, v i = 0 →
          (∀ i ∈ t, (x : Fin T.numVertices → ℝ) i = 0 → 0 < v i) → L s u = L t v → s = t := by
  classical
  set X : Fin T.numVertices → ℝ := (x : Fin T.numVertices → ℝ) with hX
  set p := T.toHomeomorph x with hpdef
  set φ := extChartAt I p with hφdef
  choose G L δ hδ hsrc hGeq hGC hGd hGinj using
    fun s : {s // s ∈ T.complex.faces ∧ X ∈ closedFace s} =>
    hT.exists_chartFun x s.2.1 s.2.2
  let L' : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) →L[ℝ] E := fun s =>
    if h : s ∈ T.complex.faces ∧ X ∈ closedFace s then L ⟨s, h⟩ else 0
  have hL' : ∀ s (h : s ∈ T.complex.faces ∧ X ∈ closedFace s), L' s = L ⟨s, h⟩ :=
    fun s h => dif_pos h
  have hmem : ∀ {s}, s ∈ T.complex.faces → closedFace s ⊆ T.complex.stdRealization := fun hs y hy =>
    mem_biUnion hs hy
  have htarget : φ.target ∈ 𝓝 (φ p) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint hint)] at this
  refine ⟨L', fun s hs hx => ?_, fun s hs t ht hxs hxt d hds hdt => ?_, fun F hF hcov w => ?_,
    fun s hs t ht hcs hct hxs hxt u v hu hu0 hup hv hv0 hvp huv => ?_⟩
  · rw [hL' s ⟨hs, hx⟩]; exact hGinj ⟨s, hs, hx⟩
  · rw [hL' s ⟨hs, hxs⟩, hL' t ⟨ht, hxt⟩]
    exact fderiv_eq_on_common (hGd _) (hGd _) (fun y hy =>
      (hGeq ⟨s, hs, hxs⟩ ⟨y, hmem hs hy.1⟩ hy.1).trans
        (hGeq ⟨t, ht, hxt⟩ ⟨y, hmem hs hy.1⟩ hy.2).symm)
      hxs hxt hds hdt
  · -- the tangent cones fill the space
    let y : ℝ → T.complex.stdRealization := fun c => T.toHomeomorph.symm (φ.symm (φ p + c • w))
    have hline : Tendsto (fun c : ℝ => φ p + c • w) (𝓝 0) (𝓝 (φ p)) := by
      simpa using (continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ)
        (f := fun c : ℝ => φ p + c • w)
    have hy : Tendsto y (𝓝 0) (𝓝 x) := by
      have h1 := (continuousAt_extChartAt_symm (I := I) p).tendsto.comp hline
      rw [extChartAt_to_inv] at h1
      have h2 := (T.toHomeomorph.symm.continuous.tendsto p).comp h1
      rwa [hpdef, Homeomorph.symm_apply_apply] at h2
    obtain ⟨s, hsF, hfreq⟩ : ∃ s ∈ F, ∃ᶠ c in 𝓝[>] (0 : ℝ),
        (y c : Fin T.numVertices → ℝ) ∈ closedFace s := by
      have h := (eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
        (hy.eventually hcov)).frequently
      simpa using h
    have hcont : Tendsto (fun c => (y c : Fin T.numVertices → ℝ)) (𝓝[>] 0) (𝓝 X) :=
      ((continuous_subtype_val.tendsto x).comp hy).mono_left nhdsWithin_le_nhds
    have hxs : X ∈ closedFace s := (isClosed_closedFace s).mem_of_frequently_of_tendsto hfreq hcont
    set q : {s // s ∈ T.complex.faces ∧ X ∈ closedFace s} := ⟨s, hF s hsF, hxs⟩
    obtain ⟨b, hb⟩ : s.Nonempty := (T.complex.isRelLowerSet_faces (hF s hsF)).1
    obtain ⟨j, hjin, hjs, hjv⟩ := exists_edgeParametrisation hb
    obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective ((L q).comp j).toLinearMap (by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      have h0 := hGinj q (j c) (hjs c).1 (hjs c).2 hc
      funext i
      simpa [hjin] using congrFun h0 i)
    set B' := B.toContinuousLinearMap
    have hB' : ∀ c, B' (L q (j c)) = c := fun c => LinearMap.congr_fun hB c
    set l := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {c | (y c : Fin T.numVertices → ℝ) ∈ closedFace s}
    have : l.NeBot := frequently_mem_iff_neBot.1 hfreq
    let r : ℝ → E := fun c => G q (y c) - G q X - L q ((y c : Fin T.numVertices → ℝ) - X)
    have hlim : Tendsto (fun c => (y c : Fin T.numVertices → ℝ)) l (𝓝[closedFace s] X) :=
      tendsto_inf.2 ⟨hcont.mono_left inf_le_left, tendsto_principal.2
        (mem_inf_of_right (mem_principal_self _))⟩
    have hr0 : r =o[l] fun c => (y c : Fin T.numVertices → ℝ) - X :=
      (hGd q).isLittleO.comp_tendsto hlim
    let d : ℝ → (s.erase b → ℝ) := fun c i => ((y c : Fin T.numVertices → ℝ) - X) i
    have hins : ∀ᶠ c in l, ∀ i, i ∉ s → ((y c : Fin T.numVertices → ℝ) - X) i = 0 :=
      Eventually.filter_mono inf_le_right (eventually_principal.2 fun c hc i hi => by
        simp [Set.mem_ofPred_eq.mp hc |>.2 i hi, hxs.2 i hi])
    have hjd : ∀ᶠ c in l, j (d c) = (y c : Fin T.numVertices → ℝ) - X := hins.mono fun c hc => by
      obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 (y c).2
      exact hjv _ hc (by simp [Finset.sum_sub_distrib, ht.1.2, hxs.1.2])
    have hkey : ∀ᶠ c in l, d c + B' (r c) = c • B' w := by
      have htgt : ∀ᶠ c in l, φ p + c • w ∈ φ.target :=
        Eventually.filter_mono inf_le_left
          (eventually_nhdsWithin_of_eventually_nhds (hline.eventually htarget))
      filter_upwards [htgt, hjd, Eventually.filter_mono inf_le_right
        (eventually_principal.2 fun c hc => hc)] with c hc hjc hyc
      have h1 : G q (y c) = φ p + c • w := by
        rw [hGeq q (y c) hyc]
        simp only [y, Homeomorph.apply_symm_apply]
        exact φ.right_inv hc
      have h2 : G q X = φ p := hGeq q x hxs
      simp only [r, h1, h2, add_sub_cancel_left, ← hjc]
      rw [map_sub, map_smul, hB', add_sub_cancel]
    have hr1 : (fun c => B' (r c)) =o[l] d :=
      ((B'.isBigO_comp r l).trans_isLittleO hr0).trans_isBigO
        ((EventuallyEq.isBigO (hjd.mono fun c hc => hc.symm)).trans (j.isBigO_comp d l))
    have hd : d =O[l] fun c : ℝ => c := by
      have h1 : d =O[l] fun c => c • B' w := hr1.right_isBigO_add.congr' (EventuallyEq.refl _ _)
        (hkey.mono fun c hc => show B' (r c) + d c = c • B' w by rw [add_comm]; exact hc)
      refine h1.trans (IsBigO.of_bound ‖B' w‖ (Eventually.of_forall fun c => ?_))
      rw [norm_smul, mul_comm]
    have hr : r =o[l] fun c : ℝ => c :=
      hr0.trans_isBigO (((EventuallyEq.isBigO (hjd.mono fun c hc => hc.symm)).trans
        (j.isBigO_comp d l)).trans hd)
    have hr' : Tendsto (fun c => c⁻¹ • r c) l (𝓝 0) := hr.tendsto_inv_smul_nhds_zero
    have hne : ∀ᶠ c in l, (0 : ℝ) < c :=
      Eventually.filter_mono inf_le_left eventually_mem_nhdsWithin
    have hu : Tendsto (fun c => c⁻¹ • ((y c : Fin T.numVertices → ℝ) - X)) l (𝓝 (j (B' w))) := by
      have h1 : Tendsto (fun c => j (B' (w - c⁻¹ • r c))) l (𝓝 (j (B' w))) := by
        have h := ((j.comp B').continuous.tendsto (w - 0)).comp (tendsto_const_nhds.sub hr')
        rw [sub_zero] at h
        exact h
      refine h1.congr' ?_
      filter_upwards [hkey, hjd, hne] with c hc hjc hc0
      rw [← hjc, eq_sub_of_add_eq hc]
      simp only [map_sub, map_smul, smul_sub, inv_smul_smul₀ hc0.ne']
    refine ⟨s, hsF, hxs, j (B' w), (hjs _).1, (hjs _).2, fun i hi => ?_, ?_⟩
    · refine ge_of_tendsto (((continuous_apply i).tendsto _).comp hu) ?_
      filter_upwards [hne] with c hc0
      obtain ⟨t, -, ht⟩ := mem_iUnion₂.1 (y c).2
      simpa [hi] using mul_nonneg (inv_nonneg.2 hc0.le) (ht.1.1 i)
    · rw [hL' s ⟨hF s hsF, hxs⟩]
      refine tendsto_nhds_unique (((L q).continuous.tendsto _).comp hu) ?_
      refine (show Tendsto (fun c => w - c⁻¹ • r c) l (𝓝 w) by
        simpa using tendsto_const_nhds.sub hr').congr' ?_
      filter_upwards [hne, Eventually.filter_mono inf_le_right
        (eventually_principal.2 fun c hc => hc), Eventually.filter_mono inf_le_left
          (eventually_nhdsWithin_of_eventually_nhds (hline.eventually htarget))] with c hc0 hyc hc
      have h1 : G q (y c) = φ p + c • w := by
        rw [hGeq q (y c) hyc]
        simp only [y, Homeomorph.apply_symm_apply]
        exact φ.right_inv hc
      have h2 : G q X = φ p := hGeq q x hxs
      simp only [Function.comp_apply, r, h1, h2, add_sub_cancel_left, smul_sub,
        inv_smul_smul₀ hc0.ne', sub_sub_cancel]
      rw [← smul_sub, map_smul]
  · -- interior directions of different top simplices have different images
    have key : ∀ s (hs : s ∈ T.complex.faces ∧ X ∈ closedFace s), s.card = finrank ℝ E + 1 →
        ∀ u, (∀ i, i ∉ s → u i = 0) → ∑ i, u i = 0 → (∀ i ∈ s, X i = 0 → 0 < u i) →
        ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ Y : T.complex.stdRealization,
          T.toHomeomorph Y ∈ (chartAt H p).source ∧
          φ (T.toHomeomorph Y) = φ p + c • L ⟨s, hs⟩ u ∧
          (∀ i, i ∈ s ↔ 0 < (Y : Fin T.numVertices → ℝ) i) := by
      intro s hs hcard u hu hu0 hup
      set q : {s // s ∈ T.complex.faces ∧ X ∈ closedFace s} := ⟨s, hs⟩
      obtain ⟨b, hb⟩ : s.Nonempty := (T.complex.isRelLowerSet_faces hs.1).1
      obtain ⟨j, hj1, hjs, hjv⟩ := exists_edgeParametrisation hb
      have hA : Function.Injective ((L q).comp j) := by
        refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => ?_
        have h0 := hGinj q (j c) (hjs c).1 (hjs c).2 hc
        simpa [hj1] using congrFun h0 i
      let e : (s.erase b → ℝ) ≃L[ℝ] E :=
        (LinearEquiv.ofInjectiveOfFinrankEq ((L q).comp j).toLinearMap hA
          (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hb,
            hcard]; rfl)).toContinuousLinearEquiv
      let a : s.erase b → ℝ := fun i => u i
      have hja : j a = u := hjv u hu hu0
      -- a ball around `c • a` lies in the face and consists of interior points
      obtain ⟨ρ, hρ, hρpos⟩ : ∃ ρ > 0, ∀ c' ∈ Metric.closedBall a ρ, ∀ i ∈ s, X i = 0 →
          0 < j c' i := by
        have hev : ∀ᶠ c' in 𝓝 a, ∀ i, i ∈ s → X i = 0 → 0 < j c' i := eventually_all.2 fun i => by
          by_cases h : i ∈ s ∧ X i = 0
          · exact ((((continuous_apply i).comp j.continuous).tendsto a).eventually_const_lt
              (show 0 < j a i by rw [hja]; exact hup i h.1 h.2)).mono fun c hc _ _ => hc
          · exact Eventually.of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ h
        obtain ⟨ρ, hρ, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
        exact ⟨ρ, hρ, fun c' hc' => h hc'⟩
      let D : Set (s.erase b → ℝ) := {c | X + j c ∈ closedFace s} ∩ j ⁻¹' Metric.ball 0 (δ q)
      let f : (s.erase b → ℝ) → E := fun c => G q (X + j c)
      have hDc : Convex ℝ D :=
        (((convex_closedFace s).translate_preimage_right X).linear_preimage j.toLinearMap).inter
          ((convex_ball 0 (δ q)).linear_preimage j.toLinearMap)
      have h0D : (0 : s.erase b → ℝ) ∈ D :=
        ⟨by simpa using hs.2, by simp [Metric.mem_ball, hδ q]⟩
      have hinD : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ c' ∈ Metric.closedBall a ρ,
          c • c' ∈ D ∧ ∀ i ∈ s, 0 < X i + j (c • c') i := by
        obtain ⟨R, hR⟩ := (((isCompact_closedBall a ρ).image j.continuous).isBounded).exists_norm_le
        have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * R < δ q ∧ ∀ i, 0 < X i → c * R < X i := by
          refine eventually_nhdsWithin_of_eventually_nhds ?_
          have hm : Tendsto (fun c : ℝ => c * R) (𝓝 0) (𝓝 0) := by
            simpa using (continuous_id.mul continuous_const).tendsto (0 : ℝ)
              (f := fun c : ℝ => c * R)
          refine (hm.eventually_lt_const (hδ q)).and (eventually_all.2 fun i => ?_)
          by_cases hi : 0 < X i
          · exact (hm.eventually_lt_const hi).mono fun c hc _ => hc
          · exact Eventually.of_forall fun _ h => absurd h hi
        filter_upwards [hev, eventually_mem_nhdsWithin] with c hc (hc0 : (0 : ℝ) < c) c' hc'
        have hnorm : ‖j (c • c')‖ ≤ c * R := by
          rw [map_smul, norm_smul, Real.norm_of_nonneg hc0.le]
          exact mul_le_mul_of_nonneg_left (hR _ (mem_image_of_mem j hc')) hc0.le
        have hpos : ∀ i ∈ s, 0 < X i + j (c • c') i := fun i hi => by
          rcases (hs.2.1.1 i).eq_or_lt with h | h
          · rw [← h, zero_add, map_smul, Pi.smul_apply, smul_eq_mul]
            exact mul_pos hc0 (hρpos c' hc' i hi h.symm)
          · have := (norm_le_pi_norm (j (c • c')) i).trans hnorm
            rw [Real.norm_eq_abs, abs_le] at this
            linarith [hc.2 i h]
        refine ⟨⟨add_mem_closedFace hs.2 (hjs _).1 (hjs _).2 fun i hi => (hpos i hi).le, ?_⟩, hpos⟩
        simpa [Metric.mem_ball] using hnorm.trans_lt hc.1
      have hDint : (interior D).Nonempty := by
        obtain ⟨c, hc, hc0⟩ := (hinD.and eventually_mem_nhdsWithin).exists
        refine ⟨c • a, mem_interior_iff_mem_nhds.2 ?_⟩
        have h := (smul_closedBall c a hρ.le).symm
        refine mem_of_superset (Metric.closedBall_mem_nhds (c • a)
          (mul_pos (norm_pos_iff.2 (ne_of_gt (mem_Ioi.1 hc0))) hρ)) ?_
        rw [h]
        rintro _ ⟨c', hc', rfl⟩
        exact (hc c' hc').1
      have hud : UniqueDiffOn ℝ D := uniqueDiffOn_convex hDc hDint
      have hmaps : MapsTo (fun c => X + j c) D (closedFace s ∩ Metric.ball X (δ q)) := fun c hc =>
        ⟨hc.1, by simpa [Metric.mem_ball, dist_eq_norm] using hc.2⟩
      have hfC : ContDiffOn ℝ 1 f D :=
        (hGC q).comp (contDiff_const.add j.contDiff).contDiffOn hmaps
      have hfd : HasFDerivWithinAt f (e : (s.erase b → ℝ) →L[ℝ] E) D 0 := by
        have h1 : HasFDerivWithinAt (fun c => X + j c) j D 0 := j.hasFDerivWithinAt.const_add X
        have h2 : HasFDerivWithinAt (G q) (L q) (closedFace s) (X + j 0) := by
          simpa using hGd q
        exact h2.comp (0 : s.erase b → ℝ) h1 fun c hc => hc.1
      set N := ‖(e.symm : E →L[ℝ] (s.erase b → ℝ))‖₊ + 1 with hN
      let rinv : (e : (s.erase b → ℝ) →L[ℝ] E).NonlinearRightInverse :=
        { toFun := e.symm
          nnnorm := N
          bound' := fun v => ((e.symm : E →L[ℝ] (s.erase b → ℝ)).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (by simp [hN]) (norm_nonneg v))
          right_inv' := e.apply_symm_apply }
      obtain ⟨ε, hε, hεN⟩ : ∃ ε : NNReal, 0 < ε ∧ (ε : ℝ) * (‖a‖ + ρ) * (N + 1) ≤ ρ :=
        ⟨⟨ρ / ((‖a‖ + ρ) * ((N : ℝ) + 1)), by positivity⟩, by
          exact NNReal.coe_pos.1 (show (0 : ℝ) < ρ / ((‖a‖ + ρ) * ((N : ℝ) + 1)) by
            positivity), le_of_eq (by
            change ρ / ((‖a‖ + ρ) * ((N : ℝ) + 1)) * (‖a‖ + ρ) * ((N : ℝ) + 1) = ρ
            field_simp)⟩
      obtain ⟨η, hη, happ⟩ : ∃ η > 0, ApproximatesLinearOn f (e : (s.erase b → ℝ) →L[ℝ] E)
          (D ∩ Metric.ball 0 η) ε := by
        have hc := (hfC.continuousOn_fderivWithin hud le_rfl) 0 h0D
        rw [ContinuousWithinAt, hfd.fderivWithin (hud 0 h0D), Metric.tendsto_nhdsWithin_nhds] at hc
        obtain ⟨η, hη, h⟩ := hc ε hε
        refine ⟨η, hη, fun c hc c' hc' => ?_⟩
        refine (hDc.inter (convex_ball 0 η)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
          (fun z hz => ((hfC.differentiableOn one_ne_zero) z hz.1).hasFDerivWithinAt.mono
            inter_subset_left) (fun z hz => ?_) hc' hc
        rw [← dist_eq_norm]
        exact (h hz.1 hz.2).le
      have hη' : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * (‖a‖ + ρ) < η :=
        eventually_nhdsWithin_of_eventually_nhds
          (((continuous_id.mul continuous_const).tendsto (0 : ℝ)).eventually_lt_const
            (by simpa using hη))
      filter_upwards [hinD, hη', eventually_mem_nhdsWithin] with c hc hcη (hc0 : (0 : ℝ) < c)
      have hball : Metric.closedBall (c • a) (c * ρ) = (c • ·) '' Metric.closedBall a ρ := by
        have h := smul_closedBall c a hρ.le
        rw [Real.norm_of_nonneg hc0.le] at h
        exact h.symm
      have hsub : Metric.closedBall (c • a) (c * ρ) ⊆ D ∩ Metric.ball 0 η := by
        rw [hball]
        rintro _ ⟨c', hc', rfl⟩
        refine ⟨(hc c' hc').1, ?_⟩
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc0.le]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc0.le) hcη
        exact (norm_le_norm_add_norm_sub' c' a).trans
          (by gcongr; rwa [norm_sub_rev, ← dist_eq_norm, dist_comm, ← Metric.mem_closedBall])
      have hca : c • a ∈ D ∩ Metric.ball 0 η :=
        hsub (Metric.mem_closedBall_self (mul_nonneg hc0.le hρ.le))
      have hmem : φ p + c • L q u ∈
          Metric.closedBall (f (c • a)) (((N : ℝ)⁻¹ - ε) * (c * ρ)) := by
        have h := happ (c • a) hca 0 ⟨h0D, Metric.mem_ball_self hη⟩
        have hf0 : f 0 = φ p := by
          simp only [f, map_zero, add_zero]
          exact hGeq q x hs.2
        rw [sub_zero, map_smul, hf0, show (e : (s.erase b → ℝ) →L[ℝ] E) a = L q u from
          (congrArg (L q) hja), norm_smul, Real.norm_of_nonneg hc0.le] at h
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, ← sub_sub]
        refine h.trans ?_
        rw [show (ε : ℝ) * (c * ‖a‖) = c * ((ε : ℝ) * ‖a‖) by ring,
          show ((N : ℝ)⁻¹ - ε) * (c * ρ) = c * (((N : ℝ)⁻¹ - ε) * ρ) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hc0.le
        have hN0 : (0 : ℝ) < N := by simp [hN]; positivity
        rw [sub_mul, le_sub_iff_add_le, ← mul_add, le_inv_mul_iff₀ hN0]
        nlinarith [hεN, ε.2, norm_nonneg a]
      obtain ⟨c'', hc'', hfc⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse rinv
        (mul_nonneg hc0.le hρ.le) hsub hmem
      obtain ⟨c', hc', rfl⟩ := hball.subset hc''
      obtain ⟨hD, hpos⟩ := hc c' hc'
      refine ⟨⟨X + j (c • c'), mem_biUnion hs.1 hD.1⟩, ?_, ?_, fun i => ?_⟩
      · exact hsrc q _ (hmaps hD)
      · exact (hGeq q ⟨X + j (c • c'), mem_biUnion hs.1 hD.1⟩ hD.1).symm.trans hfc
      · refine ⟨fun hi => hpos i hi, fun hi => ?_⟩
        by_contra his
        change 0 < X i + j (c • c') i at hi
        rw [hs.2.2 i his, (hjs (c • c')).1 i his, add_zero] at hi
        exact lt_irrefl 0 hi
    have hev := (key s ⟨hs, hxs⟩ hcs u hu hu0 hup).and (key t ⟨ht, hxt⟩ hct v hv hv0 hvp)
    obtain ⟨c, ⟨Y, hY, hYφ, hYs⟩, ⟨Z, hZ, hZφ, hZt⟩⟩ := hev.exists
    rw [hL' s ⟨hs, hxs⟩, hL' t ⟨ht, hxt⟩] at huv
    have : T.toHomeomorph Y = T.toHomeomorph Z :=
      φ.injOn (by simpa [hφdef] using hY) (by simpa [hφdef] using hZ) (by rw [hYφ, hZφ, huv])
    ext i
    rw [hYs, hZt, T.toHomeomorph.injective this]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
/-- The barycentre of a simplex lies exactly in the simplices that contain it. -/
theorem exists_barycentre {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    ∃ x : T.complex.stdRealization, (x : Fin T.numVertices → ℝ) ∈ closedFace s ∧
      (∀ i ∈ s, 0 < (x : Fin T.numVertices → ℝ) i) ∧
      ∀ t, (x : Fin T.numVertices → ℝ) ∈ closedFace t → s ⊆ t := by
  classical
  have hne : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  let y : Fin T.numVertices → ℝ := fun i => if i ∈ s then (s.card : ℝ)⁻¹ else 0
  have hy : y ∈ closedFace s := ⟨⟨fun i => by dsimp [y]; split_ifs <;> positivity,
    by simp [y, hne.ne_empty]⟩, fun i hi => if_neg hi⟩
  refine ⟨⟨y, mem_biUnion hs hy⟩, hy, fun i hi => ?_, fun t ht i hi => by_contra fun h => ?_⟩
  · simpa [y, hi] using hne.card_pos
  · have := ht.2 i h
    simp [y, hi, hne.ne_empty] at this

/-- A simplex of a `C¹` triangulation through an interior point has at most one vertex more than
the dimension of the manifold. -/
theorem IsOfClass.card_le_of_isInteriorPoint (hT : T.IsOfClass I 1)
    (x : T.complex.stdRealization) (hint : I.IsInteriorPoint (T.toHomeomorph x))
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s) : s.card ≤ finrank ℝ E + 1 := by
  obtain ⟨b, hb⟩ : s.Nonempty := (T.complex.isRelLowerSet_faces hs).1
  obtain ⟨L, hinj, -⟩ := hT.exists_linearisation x hint
  obtain ⟨j, hj1, hjs, -⟩ := exists_edgeParametrisation hb
  have hA : Function.Injective ((L s).comp j).toLinearMap :=
    (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => by
      simpa [hj1] using congrFun (hinj s hs hx (j c) (hjs c).1 (hjs c).2 hc) i
  have := LinearMap.finrank_le_finrank_of_injective hA
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hb] at this
  omega

/-- In a manifold without boundary a simplex of a `C¹` triangulation has at most one vertex more
than the dimension. -/
theorem IsOfClass.card_le (hT : T.IsOfClass I 1)
    (hint : ∀ y : M, I.IsInteriorPoint y) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : s.card ≤ finrank ℝ E + 1 := by
  obtain ⟨x, hx, -, -⟩ := exists_barycentre hs
  exact hT.card_le_of_isInteriorPoint x (hint _) hs hx

/-- In a manifold without boundary every simplex of a `C¹` triangulation is a face of one of top
dimension. -/
theorem IsOfClass.exists_top_superset (hT : T.IsOfClass I 1) (hint : ∀ y : M, I.IsInteriorPoint y)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) :
    ∃ t ∈ T.complex.faces, t.card = finrank ℝ E + 1 ∧ s ⊆ t := by
  classical
  by_contra! hcon
  obtain ⟨x, -, -, hxs⟩ := exists_barycentre hs
  obtain ⟨L, -, -, hcov, -⟩ := hT.exists_linearisation x (hint _)
  let F : Finset (Finset (Fin T.numVertices)) :=
    Finset.univ.filter fun t => t ∈ T.complex.faces ∧ (x : Fin T.numVertices → ℝ) ∈ closedFace t
  have hne : ∀ t : F, ∃ b, b ∈ t.1 := fun t =>
    (T.complex.isRelLowerSet_faces (Finset.mem_filter.1 t.2).2.1).1
  choose b hb using hne
  choose j hj1 hjs hjv using fun t : F => exists_edgeParametrisation (hb t)
  obtain ⟨w, -, hw⟩ := LinearMap.nonempty_open_not_subset_biUnion (Finset.univ : Finset F)
    (fun t => LinearMap.range ((L t.1).comp (j t)).toLinearMap) (fun t _ htop => by
      have h := LinearMap.finrank_range_le ((L t.1).comp (j t)).toLinearMap
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
        Finset.card_erase_of_mem (hb t)] at h
      obtain ⟨ht, hxt⟩ := (Finset.mem_filter.1 t.2).2
      have h1 := hT.card_le hint ht
      have h2 : t.1.card ≠ finrank ℝ E + 1 := fun he => hcon t ht he (hxs t hxt)
      have := (T.complex.isRelLowerSet_faces ht).1.card_pos
      omega)
    isOpen_univ univ_nonempty
  obtain ⟨t, ht, hxt, u, hu, hu0, -, hLu⟩ := hcov F (fun t ht => (Finset.mem_filter.1 ht).2.1)
    ((eventually_mem_closedFace_through x).mono fun y ⟨t, ht, hxt, hyt⟩ =>
      ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht, hxt⟩, hyt⟩) w
  exact hw ⟨t, ht⟩ (Finset.mem_univ _) ⟨_, (congrArg (L t) (hjv ⟨t, ht⟩ u hu hu0)).trans hLu⟩

/-- At an interior point of a ridge of a top simplex, and of no smaller simplex, a second top
simplex lies on the ridge. -/
theorem IsOfClass.exists_ridge_mate_of_isInteriorPoint (hT : T.IsOfClass I 1)
    {σ : Finset (Fin T.numVertices)} (hσ : σ ∈ T.complex.faces)
    (hσc : σ.card = finrank ℝ E + 1) {i : Fin T.numVertices} (hi : i ∈ σ)
    (x : T.complex.stdRealization) (hint : I.IsInteriorPoint (T.toHomeomorph x))
    (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace (σ.erase i))
    (hxs : ∀ t, (x : Fin T.numVertices → ℝ) ∈ closedFace t → σ.erase i ⊆ t) :
    ∃ τ ∈ T.complex.faces, τ.card = finrank ℝ E + 1 ∧ τ ≠ σ ∧ σ.erase i ⊆ τ := by
  classical
  obtain ⟨L, hinj, -, hcov, -⟩ := hT.exists_linearisation x hint
  have hxσ := closedFace_mono (Finset.erase_subset i σ) hx
  set d : Fin T.numVertices → ℝ := Pi.single i 1 - (x : Fin T.numVertices → ℝ) with hd
  obtain ⟨τ, hτ, hxτ, u, hu, hu0, hpos, hLu⟩ := hcov (Finset.univ.filter fun t =>
      t ∈ T.complex.faces ∧ t.card = finrank ℝ E + 1 ∧ (x : Fin T.numVertices → ℝ) ∈ closedFace t)
    (fun t ht => (Finset.mem_filter.1 ht).2.1)
    ((eventually_mem_closedFace_through x).mono fun y ⟨t, ht, hxt, hyt⟩ => by
      by_cases hc : t.card = finrank ℝ E + 1
      · exact ⟨t, by simp [ht, hc, hxt], hyt⟩
      · have hle := hT.card_le_of_isInteriorPoint x hint ht hxt
        have hte := Finset.eq_of_subset_of_card_le (hxs t hxt)
          (by rw [Finset.card_erase_of_mem hi, hσc]; omega)
        exact ⟨σ, by simp [hσ, hσc, hxσ],
          closedFace_mono (hte ▸ Finset.erase_subset i σ) hyt⟩)
    (-(L σ d))
  obtain ⟨hτf, hτc, -⟩ := (Finset.mem_filter.1 hτ).2
  refine ⟨τ, hτf, hτc, ?_, hxs τ hxτ⟩
  rintro rfl
  have h0 := hinj τ hσ hxσ (u + d) (fun l hl => by
    rw [Pi.add_apply, hu l hl, hd, Pi.sub_apply, hxσ.2 l hl,
      Pi.single_eq_of_ne (show l ≠ i by rintro rfl; exact hl hi)]
    simp)
    (by simp [hd, Finset.sum_add_distrib, hu0, hxσ.1.2])
    (by rw [map_add, hLu, neg_add_cancel])
  have hxi : (x : Fin T.numVertices → ℝ) i = 0 := hx.2 i (Finset.notMem_erase i τ)
  have h1 := hpos i hxi
  have h2 := congrFun h0 i
  simp [hd, hxi] at h2
  linarith

/-- In a manifold without boundary a ridge of a top simplex lies in a second top simplex. -/
theorem IsOfClass.exists_ridge_mate (hT : T.IsOfClass I 1) (hint : ∀ y : M, I.IsInteriorPoint y)
    {σ : Finset (Fin T.numVertices)} (hσ : σ ∈ T.complex.faces) {i : Fin T.numVertices}
    (hi : i ∈ σ) (hne : (σ.erase i).Nonempty) :
    ∃ τ ∈ T.complex.faces, τ.card = finrank ℝ E + 1 ∧ τ ≠ σ ∧ σ.erase i ⊆ τ := by
  classical
  obtain ⟨τ, hτ, hτc, hsub⟩ := hT.exists_top_superset hint hσ
  by_cases h : τ = σ
  · obtain ⟨x, hx, -, hxs⟩ :=
      exists_barycentre ((T.complex.isRelLowerSet_faces hσ).2 (Finset.erase_subset _ _) hne)
    exact hT.exists_ridge_mate_of_isInteriorPoint hσ (h ▸ hτc) hi x (hint _) hx hxs
  · exact ⟨τ, hτ, hτc, h, (Finset.erase_subset i σ).trans hsub⟩

/-- **The fan at a vertex.**  In a manifold without boundary the differentials at a vertex `v` of a
`C¹` triangulation give vectors `a w` such that `z ↦ ∑ w, z w • a w` is a bijection from the
non-negative coefficient vectors supported in a simplex of the link of `v` onto the space. -/
theorem IsOfClass.exists_vertexFan (hT : T.IsOfClass I 1) (hint : ∀ y : M, I.IsInteriorPoint y)
    (v : Fin T.numVertices) :
    ∃ a : Fin T.numVertices → E,
      InjOn (fun z : Fin T.numVertices → ℝ => ∑ i, z i • a i)
          {z | (∀ i, 0 ≤ z i) ∧ ∃ t ∈ T.complex.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0} ∧
        SurjOn (fun z : Fin T.numVertices → ℝ => ∑ i, z i • a i)
          {z | (∀ i, 0 ≤ z i) ∧ ∃ t ∈ T.complex.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0} univ := by
  classical
  have hxt : ∀ {t}, v ∈ t → (Pi.single v 1 : Fin T.numVertices → ℝ) ∈ closedFace t :=
    fun h => single_mem_closedFace h
  let x : T.complex.stdRealization := ⟨Pi.single v 1,
    mem_biUnion (T.complex.singleton_mem v) (hxt (Finset.mem_singleton_self v))⟩
  obtain ⟨L, hinj, hcompat, -, hdisj⟩ := hT.exists_linearisation x (hint _)
  let e : Fin T.numVertices → Fin T.numVertices → ℝ := fun w => Pi.single w 1 - Pi.single v 1
  let a : Fin T.numVertices → E := fun w => L {v, w} (e w)
  let S : Finset (Finset (Fin T.numVertices)) :=
    (Finset.univ.filter fun t => t ∈ T.complex.faces ∧ t.card = finrank ℝ E + 1 ∧ v ∈ t).image
      (·.erase v)
  have hS : ∀ {q}, q ∈ S → ∃ t ∈ T.complex.faces, t.card = finrank ℝ E + 1 ∧ v ∈ t ∧
      t.erase v = q := fun hq => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨t, (Finset.mem_filter.1 ht).2.1, (Finset.mem_filter.1 ht).2.2.1,
      (Finset.mem_filter.1 ht).2.2.2, rfl⟩
  have hsupp : ∀ {t : Finset (Fin T.numVertices)}, v ∈ t → ∀ z : Fin T.numVertices → ℝ,
      (∀ i ∉ t.erase v, z i = 0) → (∀ l, l ∉ t → (∑ i, z i • e i) l = 0) ∧
        (∑ l, (∑ i, z i • e i) l = 0) ∧ ∀ l, l ≠ v → (∑ i, z i • e i) l = z l := by
    intro t hv z hz
    have hval : ∀ l, (∑ i, z i • e i) l = z l -
        (Pi.single v 1 : Fin T.numVertices → ℝ) l * ∑ i, z i :=
      fun l => by
        simp [e, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
    refine ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩
    · rw [hval, hz l fun h => hl (Finset.mem_of_mem_erase h),
        Pi.single_eq_of_ne (show l ≠ v by rintro rfl; exact hl hv)]
      simp
    · simp only [hval, Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp
    · rw [hval, Pi.single_eq_of_ne hl]
      simp
  have hlin : ∀ {t}, t ∈ T.complex.faces → v ∈ t → ∀ z : Fin T.numVertices → ℝ,
      (∀ i ∉ t.erase v, z i = 0) → ∑ i, z i • a i = L t (∑ i, z i • e i) := by
    intro t ht hv z hz
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ t.erase v
    · have hit := Finset.mem_of_mem_erase hi
      rw [map_smul]
      refine congrArg (z i • ·) (hcompat _ ((T.complex.isRelLowerSet_faces ht).2
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hit))
        (Finset.insert_nonempty _ _)) t ht (hxt (Finset.mem_insert_self _ _)) (hxt hv) _ ?_ ?_)
      all_goals simp only [e, x, add_sub_cancel]
      exacts [single_mem_closedFace (by simp), single_mem_closedFace hit]
    · simp [hz i hi]
  obtain ⟨t₀, ht₀, hc₀, hv₀⟩ := hT.exists_top_superset hint (T.complex.singleton_mem v)
  have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
    ⟨Finset.mem_univ _, ht₀, hc₀, Finset.singleton_subset_iff.1 hv₀⟩)⟩
  have h := Fan.injOn_and_surjOn_of_ridges a S hSne (fun q hq => ?_) (fun q hq z hz h0 => ?_)
    (fun q hq r hr y z hy hy0 hz hz0 hyz => ?_) (fun q hq i hi => ?_)
  · have heq : {z : Fin T.numVertices → ℝ | (∀ i, 0 ≤ z i) ∧
        ∃ t ∈ T.complex.faces, v ∈ t ∧ ∀ i ∉ t.erase v, z i = 0} =
        {z | (∀ i, 0 ≤ z i) ∧ ∃ q ∈ S, ∀ i ∉ q, z i = 0} := by
      ext z
      refine and_congr_right fun _ => ⟨fun ⟨t, ht, hv, hz⟩ => ?_, fun ⟨q, hq, hz⟩ => ?_⟩
      · obtain ⟨t', ht', hc, hsub⟩ := hT.exists_top_superset hint ht
        exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
          ⟨Finset.mem_univ _, ht', hc, hsub hv⟩),
          fun i hi => hz i fun h => hi (Finset.erase_subset_erase v hsub h)⟩
      · obtain ⟨t, ht, -, hv, rfl⟩ := hS hq
        exact ⟨t, ht, hv, hz⟩
    exact ⟨a, heq ▸ h.1, heq ▸ h.2⟩
  · obtain ⟨t, -, hc, hv, rfl⟩ := hS hq
    rw [Finset.card_erase_of_mem hv, hc]
    rfl
  · obtain ⟨t, ht, -, hv, rfl⟩ := hS hq
    obtain ⟨h1, h2, h3⟩ := hsupp hv z hz
    have h4 := hinj t ht (hxt hv) _ h1 h2 (by rw [← hlin ht hv z hz, h0])
    funext i
    rcases eq_or_ne i v with rfl | hiv
    · exact hz i (Finset.notMem_erase i t)
    · rw [← h3 i hiv, h4]
  · obtain ⟨t, ht, hc, hv, rfl⟩ := hS hq
    obtain ⟨t', ht', hc', hv', rfl⟩ := hS hr
    rw [hlin ht hv y hy0, hlin ht' hv' z hz0] at hyz
    obtain ⟨h1, h2, h3⟩ := hsupp hv y hy0
    obtain ⟨k1, k2, k3⟩ := hsupp hv' z hz0
    refine congrArg (·.erase v) (hdisj t ht t' ht' hc hc' (hxt hv) (hxt hv') _ _ h1 h2
      (fun i hi hxi => ?_) k1 k2 (fun i hi hxi => ?_) hyz)
    · have hiv : i ≠ v := by rintro rfl; simp [x] at hxi
      rw [h3 i hiv]; exact hy i (Finset.mem_erase.2 ⟨hiv, hi⟩)
    · have hiv : i ≠ v := by rintro rfl; simp [x] at hxi
      rw [k3 i hiv]; exact hz i (Finset.mem_erase.2 ⟨hiv, hi⟩)
  · obtain ⟨t, ht, hc, hv, rfl⟩ := hS hq
    obtain ⟨hiv, hit⟩ := Finset.mem_erase.1 hi
    obtain ⟨τ, hτ, hτc, hne, hsub⟩ :=
      hT.exists_ridge_mate hint ht hit ⟨v, Finset.mem_erase.2 ⟨hiv.symm, hv⟩⟩
    have hvτ : v ∈ τ := hsub (Finset.mem_erase.2 ⟨hiv.symm, hv⟩)
    refine ⟨τ.erase v, Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hτ, hτc, hvτ⟩), fun he => hne ?_, ?_⟩
    · rw [← Finset.insert_erase hvτ, he, Finset.insert_erase hv]
    · intro l hl
      obtain ⟨hli, hl⟩ := Finset.mem_erase.1 hl
      exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hl,
        hsub (Finset.mem_erase.2 ⟨hli, Finset.mem_of_mem_erase hl⟩)⟩

end TriangulationB
