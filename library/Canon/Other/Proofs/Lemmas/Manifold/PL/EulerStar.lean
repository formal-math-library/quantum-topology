import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Other.Proofs.Lemmas.Manifold.PL.LocalStructure
import Canon.Other.Proofs.Lemmas.Manifold.PL.RelOpen

/-!
# The Euler sum of the star of a face

Near a point a chart is affine on finitely many convex cells and maps those of the open star onto
a cube or a half cube, so the alternating count of the faces at an inner point is that of an open
cell of the dimension, and at a boundary point it is zero.
-/

open Set Topology Module

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E} {n : ℕ} [NeZero n] {U : Set E}
  {f : E → Fin n → ℝ} {v : E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Near a point, on the part of each face around it where finitely many linear forms have given
signs seen from the point, a chart agrees with an affine map which agrees with it at the point
too. -/
theorem exists_affine_on_signs (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    (hvU : v ∈ U) :
    ∃ ε > (0 : ℝ), Metric.closedBall v ε ⊆ U ∧ ∃ Φ : Finset (E →L[ℝ] ℝ),
      ∀ t ∈ K.faces, v ∈ convexHull ℝ (t : Set E) → ∀ y ∈ openFace t ∩ Metric.ball v ε,
        ∃ g : E →ᴬ[ℝ] (Fin n → ℝ),
        g v = f v ∧ ∀ z ∈ openFace t ∩ Metric.ball v ε,
          (∀ φ ∈ Φ, SignType.sign (φ (z - v)) = SignType.sign (φ (y - v))) → f z = g z := by
  classical
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hf.isOpen.mem_nhds hvU)
  let T := hK.toFinset.filter fun t : Finset E ↦ v ∈ convexHull ℝ (t : Set E)
  have hT : ∀ t : T, (t : Finset E) ∈ K.faces ∧ v ∈ convexHull ℝ ((t : Finset E) : Set E) := fun t ↦
    ⟨hK.mem_toFinset.1 (Finset.mem_filter.1 t.2).1, (Finset.mem_filter.1 t.2).2⟩
  choose P hPfin hPcov hPg using fun t : T ↦
    IsPiecewiseAffineOn.exists_polyhedral_cover
      (C := convexHull ℝ ((t : Finset E) : Set E) ∩ Metric.closedBall v ε₀)
      (hf.isPiecewiseAffineOn.mono fun y hy ↦
        ⟨K.convexHull_subset_space (hT t).1 hy.1, hball hy.2⟩)
      ((convex_convexHull ℝ _).inter (convex_closedBall v ε₀))
      (((t : Finset E).finite_toSet.isCompact_convexHull ℝ).inter_right Metric.isClosed_closedBall)
  let Ls : Finset (E →ᴬ[ℝ] ℝ) := Finset.univ.biUnion fun t ↦ (hPfin t).toFinset.biUnion id
  have hev : ∀ᶠ y in 𝓝 v, ∀ ℓ ∈ Ls, (0 < ℓ v → 0 < ℓ y) ∧ (ℓ v < 0 → ℓ y < 0) := by
    rw [Finset.eventually_all]
    intro ℓ _
    refine Filter.Eventually.and ?_ ?_
    · by_cases h : 0 < ℓ v
      · filter_upwards [(ℓ.continuous.tendsto v).eventually_const_lt h] with y hy _ using hy
      · exact Filter.Eventually.of_forall fun _ h' ↦ absurd h' h
    · by_cases h : ℓ v < 0
      · filter_upwards [(ℓ.continuous.tendsto v).eventually_lt_const h] with y hy _ using hy
      · exact Filter.Eventually.of_forall fun _ h' ↦ absurd h' h
  obtain ⟨ε₁, hε₁, hsign⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball,
    Ls.image fun ℓ ↦ ℓ.contLinear, fun t ht hvt y hy ↦ ?_⟩
  let t' : T := ⟨t, Finset.mem_filter.2 ⟨hK.mem_toFinset.2 ht, hvt⟩⟩
  have hC : ∀ z ∈ openFace t ∩ Metric.ball v (min ε₀ ε₁),
      z ∈ convexHull ℝ (t : Set E) ∩ Metric.closedBall v ε₀ := fun z hz ↦
    ⟨openFace_subset_convexHull t hz.1,
      Metric.mem_closedBall.2 ((Metric.mem_ball.1 hz.2).le.trans (min_le_left _ _))⟩
  obtain ⟨Q, hQ, hyQ⟩ := hPcov t' y (hC y hy)
  have hmem : ∀ ℓ ∈ Q, ℓ ∈ Ls := fun ℓ hℓ ↦ Finset.mem_biUnion.2
    ⟨t', Finset.mem_univ _, Finset.mem_biUnion.2 ⟨Q, (hPfin t').mem_toFinset.2 hQ, hℓ⟩⟩
  have hd : ∀ (ℓ : E →ᴬ[ℝ] ℝ) z, ℓ z = ℓ.contLinear (z - v) + ℓ v := fun ℓ z ↦ by
    have h : ∀ z, ℓ z = ℓ.contLinear z + ℓ 0 := congrFun ℓ.decomp
    rw [h z, h v, map_sub]
    ring
  have hv0 : ∀ ℓ ∈ Q, 0 ≤ ℓ v := fun ℓ hℓ ↦ not_lt.1 fun hlt ↦
    ((hsign ((Metric.mem_ball.1 hy.2).trans_le (min_le_right _ _)) ℓ (hmem ℓ hℓ)).2 hlt).not_ge
      (hyQ ℓ hℓ)
  obtain ⟨g, hg⟩ := hPg t' Q hQ
  refine ⟨g, (hg ⟨⟨hvt, Metric.mem_closedBall_self hε₀.le⟩, hv0⟩).symm,
    fun z hz hzσ ↦ hg ⟨hC z hz, fun ℓ hℓ ↦ ?_⟩⟩
  rcases (hv0 ℓ hℓ).eq_or_lt with h0 | h0
  · have hy0 := hyQ ℓ hℓ
    rw [hd, ← h0, add_zero] at hy0 ⊢
    have hs := hzσ ℓ.contLinear (Finset.mem_image_of_mem _ (hmem ℓ hℓ))
    refine not_lt.1 fun hlt ↦ ?_
    rw [sign_neg hlt, eq_comm] at hs
    exact (sign_eq_neg_one_iff.1 hs).not_ge hy0
  · exact ((hsign ((Metric.mem_ball.1 hz.2).trans_le (min_le_right _ _)) ℓ (hmem ℓ hℓ)).1 h0).le

open Classical in
/-- The alternating count of the faces around the face of a point with a chart in dimension `n` is
`(-1)ⁿ` inside and `0` on the boundary. -/
theorem euler_star_eq (hK : K.faces.Finite) (hf : IsPLChartOn n K.space U f)
    {s : Finset E} (hv : s ∈ K.faces) (hvo : v ∈ openFace s) (hvU : v ∈ U) :
    ∑ t ∈ hK.toFinset.filter (s ⊆ ·), (-1 : ℤ) ^ (t.card - 1) =
      if v ∈ plBoundary n K.space then 0 else (-1) ^ n := by
  have hvX : v ∈ K.space ∩ U := ⟨openFace_subset_space hv hvo, hvU⟩
  obtain ⟨V, hV, hvV, hVs⟩ := exists_star_nhds hK hv hvo
  obtain ⟨ε, hε, hεU, Φ, hΦ⟩ := exists_affine_on_signs hK hf hvU
  obtain ⟨O, hO, hvO, -, h, -, -, hm, -, hval⟩ := hf.exists_param
    (hV.inter (Metric.isOpen_ball (x := v) (ε := ε))) ⟨hvX, hvV, Metric.mem_ball_self hε⟩
    (c := fun p : {y : Fin n → ℝ // 0 ≤ y 0} ↦ p.1) continuous_subtype_val Subtype.val_injective
    isOpen_univ (z₀ := ⟨f v, hf.nonneg hvX⟩) trivial rfl fun z _ ↦ z.2
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨δ₀, hδ₀, hδO⟩ := Metric.isOpen_iff.1 hO' _ hvO
  obtain ⟨δ, hδ, hδle, hδpos⟩ :
      ∃ δ > (0 : ℝ), δ ≤ δ₀ ∧ (0 < f v 0 → δ ≤ f v 0) := by
    by_cases h0 : 0 < f v 0
    · exact ⟨min δ₀ (f v 0), lt_min hδ₀ h0, min_le_left _ _, fun _ ↦ min_le_right _ _⟩
    · exact ⟨δ₀, hδ₀, le_rfl, fun h ↦ absurd h h0⟩
  let T := hK.toFinset.filter (s ⊆ ·)
  have hT : ∀ {t}, t ∈ T → t ∈ K.faces ∧ v ∈ convexHull ℝ (t : Set E) := fun ht ↦
    ⟨hK.mem_toFinset.1 (Finset.mem_filter.1 ht).1,
      convexHull_mono (Finset.coe_subset.2 (Finset.mem_filter.1 ht).2)
        (openFace_subset_convexHull s hvo)⟩
  let cell' : Finset E × (Φ → SignType) → Set E := fun i ↦
    openFace i.1 ∩ Metric.ball v ε ∩ {y | ∀ φ : Φ, SignType.sign (φ.1 (y - v)) = i.2 φ}
  let I := (T ×ˢ (Finset.univ : Finset (Φ → SignType))).filter fun i ↦ (cell' i).Nonempty
  have hmem : ∀ i ∈ I, i.1 ∈ K.faces ∧ v ∈ convexHull ℝ (i.1 : Set E) := fun i hi ↦
    hT (Finset.mem_product.1 (Finset.mem_filter.1 hi).1).1
  have hex : ∀ i ∈ I, ∃ g : E →ᴬ[ℝ] (Fin n → ℝ), g v = f v ∧ EqOn f g (cell' i) := by
    intro i hi
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨g, hgv, hg⟩ := hΦ i.1 (hmem i hi).1 (hmem i hi).2 y hy.1
    exact ⟨g, hgv, fun z hz ↦ hg z hz.1 fun φ hφ ↦ (hz.2 ⟨φ, hφ⟩).trans (hy.2 ⟨φ, hφ⟩).symm⟩
  choose! g hgv hgeq using hex
  let cell : Finset E × (Φ → SignType) → Set E := fun i ↦
    cell' i ∩ g i ⁻¹' Metric.ball (f v) δ
  have hcell' : ∀ i, IsRelOpenConvex (cell' i) := fun i ↦
    ((isRelOpenConvex_openFace i.1).inter_isOpen Metric.isOpen_ball
      (convex_ball v ε)).inter_signs_subtype Φ v i.2
  have hpre : ∀ i, IsOpen (g i ⁻¹' Metric.ball (f v) δ) ∧
      Convex ℝ (g i ⁻¹' Metric.ball (f v) δ) := fun i ↦
    ⟨Metric.isOpen_ball.preimage (g i).continuous,
      (convex_ball _ _).affine_preimage (g i : E →ᵃ[ℝ] Fin n → ℝ)⟩
  have hsub : ∀ i ∈ I, cell' i ⊆ K.space ∩ U := fun i hi y hy ↦
    ⟨openFace_subset_space (hmem i hi).1 hy.1.1, hεU (Metric.ball_subset_closedBall hy.1.2)⟩
  -- a cell at the point reaches into the preimage of the cube
  have hne : ∀ i ∈ I, (cell i).Nonempty := by
    intro i hi
    obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hi).2
    have hc : Continuous fun l : ℝ ↦ g i ((1 - l) • v + l • y) := by fun_prop
    have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ), g i ((1 - l) • v + l • y) ∈ Metric.ball (f v) δ :=
      eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 0).eventually_mem
        (by simpa [hgv i hi] using Metric.ball_mem_nhds (f v) hδ))
    obtain ⟨l, hlB, hl0, hl1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
    refine ⟨(1 - l) • v + l • y, ⟨⟨combo_mem_openFace (hmem i hi).2 hy.1.1 hl0 hl1.le, ?_⟩,
      fun φ ↦ ?_⟩, hlB⟩
    · exact (convex_ball v ε) (Metric.mem_ball_self hε) hy.1.2 (by linarith) hl0.le (by ring)
    · rw [← hy.2 φ, show (1 - l) • v + l • y - v = l • (y - v) by module, map_smul,
        smul_eq_mul, sign_mul, sign_pos hl0, one_mul]
  have hdim : ∀ i ∈ I, finrank ℝ (vectorSpan ℝ (g i '' cell i)) =
      finrank ℝ (vectorSpan ℝ (cell' i)) := fun i hi ↦ by
    rw [((hcell' i).inter_isOpen (hpre i).1 (hpre i).2).finrank_vectorSpan_image (g i)
      fun a ha b hb hab ↦ hf.injOn (hsub i hi ha.1) (hsub i hi hb.1)
        (by rwa [hgeq i hi ha.1, hgeq i hi hb.1]),
      (hcell' i).vectorSpan_inter_isOpen (hpre i).1 (hne i hi)]
  have hdisj : (I : Set _).PairwiseDisjoint fun i ↦ g i '' cell i := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [← hgeq j hj hb.1, ← hgeq i hi ha.1] at hab
    obtain rfl := hf.injOn (hsub j hj hb.1) (hsub i hi ha.1) hab
    exact hij (Prod.ext (face_eq_of_mem_openFace (hmem i hi).1 (hmem j hj).1 ha.1.1.1 hb.1.1.1)
      (funext fun φ ↦ (ha.1.2 φ).symm.trans (hb.1.2 φ)))
  have hcube : ∑ i ∈ I, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (g i '' cell i)) =
      if f v 0 = 0 then 0 else (-1) ^ n := by
    refine euler_sum_halfBall I _ (fun i hi ↦
      ⟨((hcell' i).inter_isOpen (hpre i).1 (hpre i).2).image (g i), (hne i hi).image _,
        Metric.isBounded_ball.subset (image_subset_iff.2 inter_subset_right)⟩)
      hdisj hδ (hf.nonneg hvX) hδpos (subset_antisymm ?_ ?_)
    · refine iUnion₂_subset fun i hi ↦ ?_
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨ha.2, ?_⟩
      show 0 ≤ g i a 0
      rw [← hgeq i hi ha.1]
      exact hf.nonneg (hsub i hi ha.1)
    · intro p hp
      have hp0 : 0 ≤ p 0 := hp.2
      have hpO : (⟨p, hp0⟩ : {y : Fin n → ℝ // 0 ≤ y 0}) ∈ (Subtype.val ⁻¹' O' : Set _) :=
        hδO (Metric.ball_subset_ball hδle hp.1)
      obtain ⟨⟨hyX, -⟩, hyV, hyB⟩ := hm hpO
      have hfy : f (h ⟨p, hp0⟩) = p := hval _ hpO
      obtain ⟨t, ht, hst, hyt⟩ := hVs _ ⟨hyX, hyV⟩
      let i : Finset E × (Φ → SignType) :=
        (t, fun φ ↦ SignType.sign (φ.1 (h ⟨p, hp0⟩ - v)))
      have hy' : h ⟨p, hp0⟩ ∈ cell' i := ⟨⟨hyt, hyB⟩, fun _ ↦ rfl⟩
      have hi : i ∈ I := Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hK.mem_toFinset.2 ht, hst⟩,
          Finset.mem_univ _⟩, _, hy'⟩
      refine mem_iUnion₂.2 ⟨i, hi, _, ⟨hy', ?_⟩, ?_⟩
      · rw [mem_preimage, ← hgeq i hi hy', hfy]
        exact hp.1
      · rw [← hgeq i hi hy', hfy]
  rw [hf.mem_plBoundary_iff hvX, ← hcube]
  refine ((Finset.sum_filter _ _).trans ((Finset.sum_product _ _ _).trans
    (Finset.sum_congr rfl fun t ht ↦ ?_)) |>.symm).trans
      (Finset.sum_congr rfl fun i hi ↦ by rw [hdim i hi])
  rw [← Finset.sum_filter]
  have hnear : (openFace t ∩ Metric.ball v ε).Nonempty :=
    (exists_mem_openFace_inter (hT ht).2 Metric.isOpen_ball
      (Metric.mem_ball_self hε)).imp fun _ h ↦ h
  rw [((isRelOpenConvex_openFace t).inter_isOpen Metric.isOpen_ball
      (convex_ball v ε)).euler_sum_signs hnear
        (Metric.isBounded_ball.subset inter_subset_right) Φ v,
    (isRelOpenConvex_openFace t).vectorSpan_inter_isOpen Metric.isOpen_ball hnear,
    finrank_vectorSpan_openFace (K.indep (hT ht).1) (K.nonempty_of_mem_faces (hT ht).1)]

end Canon
