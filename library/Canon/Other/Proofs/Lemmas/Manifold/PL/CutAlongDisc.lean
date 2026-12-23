import Canon.Other.Proofs.Lemmas.Manifold.PL.BandComplement
import Canon.Other.Proofs.Lemmas.Manifold.PL.CappedSide
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscZeroSet
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cutting a manifold along a disc

A polyhedral 3-manifold is cut along a piecewise-linear disc with essential rim in a component of
its boundary: what is left is a manifold, the band removed retracts onto the disc, and each new
boundary component coming from the old one has larger Euler characteristic.
-/

open Set Topology Geometry

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E}

open TriangleSurface in
/-- A piecewise-linear disc has Euler characteristic one and its rim zero. -/
theorem hasPLEulerChar_disc {j : (Fin 2 → ℝ) → E} (hj : IsPiecewiseAffineOn j (plBall 2))
    (hinj : InjOn j (plBall 2)) :
    HasPLEulerChar (j '' plBall 2) 1 ∧ HasPLEulerChar (j '' plSphere 1) 0 := by
  classical
  obtain ⟨M, -, hM, hspace, -, -⟩ := exists_complex_image_plBall hj hinj
  refine ⟨⟨M, hM, hspace, (manifold_and_euler_of_image_eq hM hj hinj hspace.symm).2.2⟩, ?_⟩
  obtain ⟨hT, hrim, hsimp⟩ := isDisc_topFaces_of_image_eq hM hj hinj hspace.symm
  set T := topFaces hM 2
  set R := j '' plSphere 1
  have hbd : ∀ e ∈ boundary T, e ∈ M.faces ∧ e.card = 2 ∧ convexHull ℝ (e : Set E) ⊆ R := by
    intro e he
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges he)
    refine ⟨hM.mem_toFinset.1 (hsimp ▸ mem_simplices.2
      ⟨Finset.card_pos.1 (by omega), t, ht, het⟩), hc, ?_⟩
    rw [← hrim]
    exact subset_biUnion_of_mem (u := fun e : Finset E ↦ convexHull ℝ (e : Set E)) he
  have hin : ∀ s ∈ M.faces, ∀ y ∈ openFace s, y ∈ R → ∃ e ∈ boundary T, s ⊆ e := by
    intro s hs y hy hyR
    rw [← hrim] at hyR
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hyR
    exact ⟨e, he, face_subset_of_mem hs (hbd e he).1 hy hye⟩
  have hR : IsCellUnion M R := by
    refine ⟨hspace ▸ image_mono (plSphere_subset_plBall 1), fun s hs ⟨y, hy, hyR⟩ ↦ ?_⟩
    obtain ⟨e, he, hse⟩ := hin s hs y hy hyR
    exact (convexHull_mono (Finset.coe_subset.2 hse)).trans (hbd e he).2.2
  have hface : ∀ s ∈ M.faces, convexHull ℝ (s : Set E) ⊆ R → ∃ e ∈ boundary T, s ⊆ e := by
    intro s hs hsR
    obtain ⟨y, hy⟩ := openFace_nonempty (M.nonempty_of_mem_faces hs)
    exact hin s hs y hy (hsR (openFace_subset_convexHull s hy))
  have h0 := hR.hasPLEulerChar hM
  rw [cellEulerSum_eq_card_sub (V := (vertices (boundary T)).image fun v ↦ ({v} : Finset E))
    (G := boundary T) hM (fun s ↦ ⟨fun hs ↦ ?_, fun ⟨hs, hsR, h1⟩ ↦ ?_⟩)
    (fun s ↦ ⟨fun hs ↦ ⟨(hbd s hs).1, (hbd s hs).2.2, (hbd s hs).2.1⟩, fun ⟨hs, hsR, h2⟩ ↦ ?_⟩)
    (fun s hs hsR ↦ ?_), Finset.card_image_of_injective _ Finset.singleton_injective,
    hT.card_vertices_boundary_eq, sub_self] at h0
  · exact h0
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    exact ⟨M.down_closed (hbd e he).1 (Finset.singleton_subset_iff.2 hve)
      (Finset.singleton_nonempty v),
      (convexHull_mono (by simpa using hve)).trans (hbd e he).2.2, Finset.card_singleton v⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨e, he, hse⟩ := hface _ hs hsR
    exact Finset.mem_image.2 ⟨v, mem_vertices.2 ⟨e, he, by simpa using hse⟩, rfl⟩
  · obtain ⟨e, he, hse⟩ := hface s hs hsR
    rwa [Finset.eq_of_subset_of_card_le hse (by rw [h2, (hbd e he).2.1])]
  · obtain ⟨e, he, hse⟩ := hface s hs hsR
    exact (Finset.card_le_card hse).trans (hbd e he).2.1.le

/-- In the boundary, a level which avoids the values at the vertices holds no triangle of a
subdivision. -/
theorem not_triangle_subset_level {L : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hX : IsPLManifoldSet 3 K.space) (hsub : IsSubdivision L K) {P : E → ℝ} {t : ℝ}
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, P v ≠ t) {u : Finset E} (hu : u ∈ L.faces) (hu3 : u.card = 3) :
    ¬ convexHull ℝ (u : Set E) ⊆ plBoundary 3 K.space ∩ {y | vertexMap K P y = t} := by
  classical
  intro hsubset
  obtain ⟨s, hs, hus⟩ := hsub.exists_openFace_subset hu
  have hhull := convexHull_subset_of_openFace_subset hus
  obtain ⟨y, hy⟩ := openFace_nonempty (L.nonempty_of_mem_faces hu)
  obtain ⟨T, hT, hsT⟩ := exists_boundaryTriangle_superset hK hX hs (hus hy)
    (hsubset (openFace_subset_convexHull u hy)).1
  have hs3 : s.card ≤ 3 :=
    (Finset.card_le_card hsT).trans ((mem_boundaryTriangles_topFaces hK).1 hT).2.1.le
  have hle : affineSpan ℝ (u : Set E) ≤ affineSpan ℝ (s : Set E) := affineSpan_le.2 fun v hv ↦
    convexHull_subset_affineSpan _ (hhull (subset_convexHull ℝ _ hv))
  have heq : affineSpan ℝ (u : Set E) = affineSpan ℝ (s : Set E) := by
    by_contra hne
    have := (L.indep hu).card_lt_card_of_affineSpan_lt_affineSpan (lt_of_le_of_ne hle hne)
    omega
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) P
  have hconst : affineSpan ℝ (u : Set E) ≤ (affineSpan ℝ {t}).comap g.toAffineMap :=
    affineSpan_le.2 fun v hv ↦ by
      have hv' := subset_convexHull ℝ _ hv
      rw [AffineSubspace.coe_comap, mem_preimage, SetLike.mem_coe,
        AffineSubspace.mem_affineSpan_singleton]
      exact (vertexMap_eq_affine hs (hhull hv') hg).symm.trans (hsubset hv').2
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hmem := hconst (heq ▸ subset_affineSpan ℝ (s : Set E) hv)
  rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton] at hmem
  exact hP s hs v hv ((hg v hv).symm.trans hmem)

variable {h : E → ℝ} {η r : ℝ} {L : SimplicialComplex ℝ E} {B₀ : Set E} {χ₀ : ℤ}
  {j : (Fin 2 → ℝ) → E}

/-- When a manifold is cut along a band at a disc with essential rim in a component of its
boundary, each component coming from that one has larger Euler characteristic. -/
theorem eulerChar_lt_of_cut (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |h v|) (hB : B₀ ⊆ plBoundary 3 K.space)
    (hBc : IsCompact B₀) (hBo : ∃ U, IsOpen U ∧ B₀ = U ∩ plBoundary 3 K.space)
    (hBn : _root_.IsConnected B₀) (hχ : HasPLEulerChar B₀ χ₀) (hj : IsPLDiscIn K.space B₀ j)
    (hess : IsEssential B₀ (ContinuousMap.id B₀) (j '' plSphere 1))
    (hD : ∃ U, IsOpen U ∧ j '' plBall 2 = U ∩ {y | y ∈ K.space ∧ vertexMap K h y = 0})
    (hr : 0 < r) (hrη : r < η) (hL : L.faces.Finite) (hsub : IsSubdivision L K)
    (hlev : ∀ t : ℝ, t = r ∨ t = -r →
      IsCellUnion L {x | x ∈ levelBand K h η (j '' plBall 2) ∧ vertexMap K h x = t})
    (hQ : IsCellUnion L {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| ≤ r})
    (hW : IsCellUnion L
      (K.space \ {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| < r}))
    (hWm : IsPLManifoldSet 3
      (K.space \ {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| < r}))
    (hWb : plBoundary 3
      (K.space \ {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| < r}) =
        {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| = r} ∪
          plBoundary 3 K.space \
            {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| < r}) :
    let Z := (K.space \ {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| < r}) ∩
      (B₀ ∪ {x | x ∈ levelBand K h η (j '' plBall 2) ∧ |vertexMap K h x| ≤ r})
    ∀ b ∈ Z, (∃ U, IsOpen U ∧ connectedComponentIn Z b = U ∩ Z) ∧
      ∃ χ, HasPLEulerChar (connectedComponentIn Z b) χ ∧ χ₀ < χ := by
  classical
  have hη : 0 < η := hr.trans hrη
  set D := j '' plBall 2 with hDdef
  set R := j '' plSphere 1 with hRdef
  set k := vertexMap K h with hkdef
  set fl := levelFlow K h with hfldef
  set band := levelBand K h η D with hbanddef
  set W := K.space \ {x | x ∈ band ∧ |k x| < r} with hWdef
  set Q := {x | x ∈ band ∧ |k x| ≤ r} with hQdef
  intro Z
  obtain ⟨U, hU, hDeq⟩ := hD
  obtain ⟨U₀, hU₀, hBeq⟩ := hBo
  have hDc : IsCompact D := (isCompact_plBall 2).image_of_continuousOn hj.isPiecewiseAffineOn.1
  have hD0 : ∀ y ∈ D, y ∈ K.space ∧ k y = 0 := fun y hy ↦ (hDeq.subset hy).2
  have hDband : ∀ y ∈ D, y ∈ band := fun y hy ↦ ⟨(hD0 y hy).1,
    by rw [← hkdef, (hD0 y hy).2, abs_zero]; exact hη,
    by rwa [← (hD0 y hy).2, hkdef, levelFlow_self]⟩
  have hslide : ∀ x ∈ band, ∀ t, |t| < η →
      fl x t ∈ band ∧ k (fl x t) = t ∧ ∀ t', fl (fl x t) t' = fl x t' := fun x hx t ht ↦ by
    obtain ⟨-, hkt, -⟩ := levelFlow_spec hP hx.1 hx.2.1 ht
    have h2 := levelFlow_levelFlow hP hx.1 hx.2.1 ht
    exact ⟨⟨levelFlow_mem hP hx.1 hx.2.1 ht, by rwa [hkt], by rw [h2]; exact hx.2.2⟩, hkt, h2⟩
  have hflcont : ContinuousOn (fun z : E × ℝ ↦ fl z.1 z.2) (band ×ˢ univ) :=
    (continuousOn_levelFlow hP hK).mono (prod_mono_left fun x hx ↦ ⟨hx.1, hx.2.1⟩)
  have hflA : ∀ A, IsCellUnion K A → ∀ x ∈ band, ∀ t, |t| < η → (x ∈ A ↔ fl x t ∈ A) := by
    intro A hA x hx t ht
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx.1
    have hst := (levelFlow_spec hP hx.1 hx.2.1 ht).1 s hs hxs
    exact ⟨fun h ↦ hA.openFace_subset hs hxs h hst, fun h ↦ hA.openFace_subset hs hst h hxs⟩
  have hbdK := isCellUnion_plBoundary hK hX
  have hBK : IsCellUnion K B₀ := hbdK.of_clopen hB hBc.isClosed ⟨U₀, hU₀, hBeq⟩
  have hBL := hBK.of_isSubdivision hsub
  have hDB : D ∩ B₀ = R :=
    ((inter_subset_inter_right D hB).trans hj.inter_plBoundary.subset).antisymm
      (subset_inter (image_mono (plSphere_subset_plBall 1)) hj.rim_subset)
  have hRD : R ⊆ D := image_mono (plSphere_subset_plBall 1)
  have hQB : Q ∩ plBoundary 3 K.space ⊆ B₀ := fun x hx ↦ by
    have h0 : |(0 : ℝ)| < η := by simpa using hη
    refine (hflA B₀ hBK x hx.1.1 0 h0).2 (hj.rim_subset ?_)
    rw [← hRdef, hRdef, ← hj.inter_plBoundary]
    exact ⟨hx.1.1.2.2, (hflA _ hbdK x hx.1.1 0 h0).1 hx.2⟩
  obtain ⟨hcD, hcR⟩ := hasPLEulerChar_disc hj.isPiecewiseAffineOn hj.injOn
  -- the two rims
  have habs : ∀ t, t = r ∨ t = -r → |t| = r := by
    rintro t (rfl | rfl) <;> simp [abs_of_pos hr]
  set lev : ℝ → Set E := fun t ↦ {x | x ∈ band ∧ k x = t}
  have hlev' : ∀ t, |t| < η → lev t = (fun y ↦ fl y t) '' D := by
    intro t ht
    refine subset_antisymm ?_ ?_
    · intro x hx
      refine ⟨fl x 0, hx.1.2.2, ?_⟩
      show fl (fl x 0) t = x
      rw [(hslide x hx.1 0 (by simpa using hη)).2.2, ← hx.2]
      exact levelFlow_self
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨(hslide y (hDband y hy) t ht).1, (hslide y (hDband y hy) t ht).2.1⟩
  have hlevR : ∀ t, |t| < η → B₀ ∩ lev t = (fun y ↦ fl y t) '' R := by
    intro t ht
    rw [hlev' t ht, ← hDB]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨hB', y, hy, rfl⟩
      exact ⟨y, ⟨hy, (hflA B₀ hBK y (hDband y hy) t ht).2 hB'⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, hyB⟩, rfl⟩
      exact ⟨(hflA B₀ hBK y (hDband y hy) t ht).1 hyB, y, hy, rfl⟩
  have hft : ∀ t, ContinuousOn (fun y ↦ fl y t) D := fun t ↦
    hflcont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hDband y hy, trivial⟩
  have hsph : plSphere 1 = Metric.sphere (0 : Fin 2 → ℝ) 1 := by
    ext w
    rw [mem_sphere_zero_iff_norm]
    refine ⟨fun ⟨hw, i, hi⟩ ↦ ?_, fun hw ↦ ⟨fun i ↦ hw ▸ norm_le_pi_norm w i, ?_⟩⟩
    · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hw) ?_
      exact hi.symm.le.trans (norm_le_pi_norm w i)
    · by_contra! hne
      refine ((pi_norm_lt_iff one_pos).2 fun i ↦ lt_of_le_of_ne ?_ (hne i)).ne hw
      exact hw ▸ norm_le_pi_norm w i
  have hRconn : _root_.IsConnected R := by
    rw [hRdef, hsph]
    refine IsConnected.image (isConnected_sphere ?_ 0 zero_le_one) j
      (hj.isPiecewiseAffineOn.1.mono (hsph ▸ plSphere_subset_plBall 1))
    rw [← Module.finrank_eq_rank, Module.finrank_fintype_fun_eq_card]
    simp
  have hDconn : _root_.IsConnected D :=
    ((convex_plBall 2).isConnected ⟨0, by simp [plBall]⟩).image j hj.isPiecewiseAffineOn.1
  have hlevconn : ∀ t, |t| < η →
      _root_.IsConnected (lev t) ∧ _root_.IsConnected (B₀ ∩ lev t) := fun t ht ↦
    ⟨hlev' t ht ▸ hDconn.image _ (hft t), hlevR t ht ▸ hRconn.image _ ((hft t).mono hRD)⟩
  -- the count on the levels
  have h0η : |(0 : ℝ)| < η := by simpa using hη
  have hlev0 : lev 0 = D := by
    rw [hlev' 0 h0η]
    exact (image_congr fun y hy ↦
      (by rw [← (hD0 y hy).2]; exact levelFlow_self : fl y 0 = y)).trans (image_id' D)
  have hlevcs : ∀ t, t = r ∨ t = -r → cellEulerSum hL (lev t) = 1 := fun t ht ↦ by
    have hhas := fun t (ht : |t| < η) ↦
      (hasPLEulerChar_level hK hP hD0 hDc ⟨U, hU, hDeq⟩ ht).1
    have h0 : HasPLEulerChar (lev 0) (crossingSum hK D) := hhas 0 h0η
    rw [hlev0] at h0
    have h1 : crossingSum hK D = 1 := h0.unique hcD
    exact ((hlev t ht).hasPLEulerChar hL).unique (h1 ▸ hhas t (habs t ht ▸ hrη))
  -- the count on the strip and its rims, from the complex on the old component
  obtain ⟨KB, hKB, hKBs, hKBf⟩ := exists_subcomplex_space hK hBK.subset hBK.convexHull_subset
  have hKBsub : KB.faces ⊆ K.faces := fun s hs ↦ ((hKBf s).1 hs).1
  have hkB : ∀ x ∈ B₀, vertexMap KB h x = k x ∧ levelFlow KB h x 0 = fl x 0 := fun x hx ↦
    ⟨vertexMap_eq_of_subset hKBsub (hKBs.symm ▸ hx),
      levelFlow_eq_of_subset hKBsub (hKBs.symm ▸ hx) h 0⟩
  have hbandB : levelBand KB h η R = B₀ ∩ band := by
    ext x
    constructor
    · rintro ⟨hx, hxη, hxR⟩
      rw [hKBs] at hx
      rw [(hkB x hx).1] at hxη
      rw [(hkB x hx).2] at hxR
      exact ⟨hx, hBK.subset hx, hxη, hRD hxR⟩
    · rintro ⟨hx, hxb⟩
      refine ⟨hKBs.symm ▸ hx, by rw [(hkB x hx).1]; exact hxb.2.1, ?_⟩
      rw [(hkB x hx).2, ← hDB]
      exact ⟨hxb.2.2, (hflA B₀ hBK x hxb 0 h0η).1 hx⟩
  have hPB : ∀ s ∈ KB.faces, ∀ v ∈ s, η ≤ |h v| := fun s hs ↦ hP s (hKBsub hs)
  have hR0 : ∀ y ∈ R, y ∈ KB.space ∧ vertexMap KB h y = 0 := fun y hy ↦
    ⟨hKBs.symm ▸ hj.rim_subset hy, (hkB y (hj.rim_subset hy)).1.trans (hD0 y (hRD hy)).2⟩
  have hRo : ∃ U, IsOpen U ∧ R = U ∩ {y | y ∈ KB.space ∧ vertexMap KB h y = 0} := by
    refine ⟨U, hU, subset_antisymm (fun y hy ↦ ⟨(hDeq.subset (hRD hy)).1, hR0 y hy⟩) ?_⟩
    rintro y ⟨hyU, hy, hy0⟩
    rw [hKBs] at hy
    rw [← hDB]
    exact ⟨hDeq.superset ⟨hyU, hBK.subset hy, (hkB y hy).1.symm.trans hy0⟩, hy⟩
  have hRc : IsCompact R :=
    (isCompact_plSphere 1).image_of_continuousOn
      (hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1))
  have hBlev : ∀ t, {x | x ∈ levelBand KB h η R ∧ vertexMap KB h x = t} = B₀ ∩ lev t := fun t ↦ by
    ext x
    rw [hbandB]
    exact ⟨fun ⟨⟨hx, hb⟩, e⟩ ↦ ⟨hx, hb, (hkB x hx).1 ▸ e⟩,
      fun ⟨hx, hb, e⟩ ↦ ⟨⟨hx, hb⟩, (hkB x hx).1.trans e⟩⟩
  have hBQ : {x | x ∈ levelBand KB h η R ∧ |vertexMap KB h x| ≤ r} = B₀ ∩ Q := by
    ext x
    rw [hbandB]
    exact ⟨fun ⟨⟨hx, hb⟩, e⟩ ↦ ⟨hx, hb, (hkB x hx).1 ▸ e⟩,
      fun ⟨hx, hb, e⟩ ↦ ⟨⟨hx, hb⟩, by rw [(hkB x hx).1]; exact e⟩⟩
  have hcB : crossingSum hKB R = 0 := by
    have := (hasPLEulerChar_level hKB hPB hR0 hRc hRo h0η).1
    rw [hBlev, hlev0, inter_comm, hDB] at this
    exact this.unique hcR
  have hrimcs : ∀ t, t = r ∨ t = -r → cellEulerSum hL (B₀ ∩ lev t) = 0 := fun t ht ↦ by
    have h1 := (hasPLEulerChar_level hKB hPB hR0 hRc hRo (habs t ht ▸ hrη)).1
    rw [hBlev, hcB] at h1
    exact ((hBL.inter (hlev t ht)).hasPLEulerChar hL).unique h1
  have hBQcs : cellEulerSum hL (B₀ ∩ Q) = 0 := by
    have h1 := (hasPLEulerChar_level hKB hPB hR0 hRc hRo (habs r (.inl rfl) ▸ hrη)).2 r hr hrη
    rw [hBQ, hcB] at h1
    exact ((hBL.inter hQ).hasPLEulerChar hL).unique h1
  -- the count on the new surface
  have hdisj : ∀ A B : Set E, IsCellUnion L A → IsCellUnion L B → A ∩ B = ∅ →
      cellEulerSum hL (A ∪ B) = cellEulerSum hL A + cellEulerSum hL B := fun A B hA hB' he ↦ by
    have := hA.cellEulerSum_union_add_inter hB' hL
    have h0 : cellEulerSum hL (∅ : Set E) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨hs, hs'⟩ := Finset.mem_filter.1 hs
      obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces (hL.mem_toFinset.1 hs)
      exact (hs' (subset_convexHull ℝ _ hv)).elim
    rw [he, h0] at this
    linarith
  have htb : lev r ∩ lev (-r) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
    have h1 : k x = r := hx.1.2
    have h2 : k x = -r := hx.2.2
    linarith
  have hZcell : IsCellUnion L Z := hW.inter (hBL.union hQ)
  have hlevW : ∀ t, t = r ∨ t = -r → lev t ⊆ W ∩ Q := fun t ht x hx ↦
    ⟨⟨hx.1.1, fun h' ↦ h'.2.ne (by rw [hx.2]; exact habs t ht)⟩, hx.1,
      (show |k x| = r by rw [hx.2]; exact habs t ht).le⟩
  have hWQ : W ∩ Q = lev r ∪ lev (-r) := by
    refine subset_antisymm (fun x hx ↦ ?_) (union_subset (hlevW r (.inl rfl)) (hlevW _ (.inr rfl)))
    have : |k x| = r := hx.2.2.antisymm (not_lt.1 fun h' ↦ hx.1.2 ⟨hx.2.1, h'⟩)
    exact (eq_or_eq_neg_of_abs_eq this).imp (⟨hx.2.1, ·⟩) (⟨hx.2.1, ·⟩)
  have hZeq : Z = B₀ ∩ W ∪ (lev r ∪ lev (-r)) := by
    rw [← hWQ]
    show W ∩ (B₀ ∪ Q) = _
    rw [inter_union_distrib_left, inter_comm W B₀]
  have hZsum : cellEulerSum hL Z = χ₀ + 2 := by
    have hlr := hlev r (.inl rfl)
    have hlr' := hlev (-r) (.inr rfl)
    have e1 := (hBL.inter hW).cellEulerSum_union_add_inter (hlr.union hlr') hL
    have e2 := (hBL.inter hW).cellEulerSum_union_add_inter (hBL.inter hQ) hL
    have hu : B₀ ∩ W ∪ B₀ ∩ Q = B₀ := by
      refine subset_antisymm (union_subset inter_subset_left inter_subset_left) fun x hx ↦ ?_
      by_cases h' : x ∈ band ∧ |k x| < r
      · exact .inr ⟨hx, h'.1, h'.2.le⟩
      · exact .inl ⟨hx, hBK.subset hx, h'⟩
    have hi : B₀ ∩ W ∩ (B₀ ∩ Q) = B₀ ∩ (lev r ∪ lev (-r)) := by
      rw [← hWQ]
      ext x; simp only [mem_inter_iff]; tauto
    have hi' : B₀ ∩ W ∩ (lev r ∪ lev (-r)) = B₀ ∩ (lev r ∪ lev (-r)) := by
      rw [← hWQ]
      ext x; simp only [mem_inter_iff]; tauto
    have he : cellEulerSum hL (B₀ ∩ (lev r ∪ lev (-r))) = 0 := by
      rw [inter_union_distrib_left, hdisj _ _ (hBL.inter hlr) (hBL.inter hlr')
        (by rw [← inter_inter_distrib_left, htb, inter_empty]),
        hrimcs r (.inl rfl), hrimcs (-r) (.inr rfl), add_zero]
    rw [← hZeq, hi', he, hdisj _ _ hlr hlr' htb, hlevcs r (.inl rfl),
      hlevcs (-r) (.inr rfl)] at e1
    rw [hu, hi, he, hBQcs, ((hBL.hasPLEulerChar hL).unique hχ : cellEulerSum hL B₀ = χ₀)] at e2
    linarith
  -- its components
  have hopen : ∀ x, x ∈ Z → ∃ V, IsOpen V ∧ connectedComponentIn Z x = V ∩ Z := by
    intro x hx
    have hc : IsCellUnion L (Z \ connectedComponentIn Z x) := by
      refine ⟨sdiff_subset.trans hZcell.subset, fun s hs ⟨y, hy, hyZ, hyn⟩ z hz ↦ ?_⟩
      have hs' := hZcell.convexHull_subset s hs ⟨y, hy, hyZ⟩
      refine ⟨hs' hz, fun hzC ↦ hyn ?_⟩
      rw [connectedComponentIn_eq hzC]
      exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hz hs'
        (openFace_subset_convexHull s hy)
    refine ⟨(Z \ connectedComponentIn Z x)ᶜ, (hc.isCompact hL).isClosed.isOpen_compl, ?_⟩
    ext y
    exact ⟨fun h ↦ ⟨fun h' ↦ h'.2 h, connectedComponentIn_subset _ _ h⟩,
      fun h ↦ by_contra fun h' ↦ h.1 ⟨h.2, h'⟩⟩
  obtain ⟨y₀, hy₀⟩ := hDconn.nonempty
  set p : ℝ → E := fun t ↦ fl y₀ t
  have hp : ∀ t, t = r ∨ t = -r → p t ∈ Z ∧ lev t ⊆ connectedComponentIn Z (p t) := by
    intro t ht
    have hη' : |t| < η := habs t ht ▸ hrη
    have hmem : p t ∈ lev t := by rw [hlev' t hη']; exact mem_image_of_mem _ hy₀
    have hsubZ : lev t ⊆ Z := fun x hx ↦ ⟨(hlevW t ht hx).1, .inr (hlevW t ht hx).2⟩
    exact ⟨hsubZ hmem, (hlevconn t hη').1.isPreconnected.subset_connectedComponentIn hmem hsubZ⟩
  have hmeets : ∀ b ∈ Z, connectedComponentIn Z b = connectedComponentIn Z (p r) ∨
      connectedComponentIn Z b = connectedComponentIn Z (p (-r)) := by
    intro b hb
    by_contra! hne
    set C := connectedComponentIn Z b
    have hCQ : ∀ x ∈ C, x ∉ Q := fun x hx hxQ ↦ by
      have hxW : x ∈ W := (connectedComponentIn_subset _ _ hx).1
      have hx' : x ∈ lev r ∪ lev (-r) := hWQ ▸ ⟨hxW, hxQ⟩
      rcases hx' with h' | h'
      · exact hne.1 ((connectedComponentIn_eq hx).trans
          (connectedComponentIn_eq ((hp r (.inl rfl)).2 h')).symm)
      · exact hne.2 ((connectedComponentIn_eq hx).trans
          (connectedComponentIn_eq ((hp (-r) (.inr rfl)).2 h')).symm)
    have hCB : C ⊆ B₀ := fun x hx ↦
      (connectedComponentIn_subset _ _ hx).2.resolve_right (hCQ x hx)
    obtain ⟨V, hV, hCV⟩ := hopen b hb
    obtain ⟨z, hzR⟩ := hRconn.nonempty
    have hzQ : z ∈ Q := ⟨hDband z (hRD hzR), by rw [(hD0 z (hRD hzR)).2, abs_zero]; exact hr.le⟩
    obtain ⟨w, hwB, ⟨hwV, hwQ⟩, hwC⟩ := hBn.isPreconnected (V ∩ Qᶜ) Cᶜ
      (hV.inter (hQ.isCompact hL).isClosed.isOpen_compl)
      ((hZcell.connectedComponentIn b).isCompact hL).isClosed.isOpen_compl
      (fun w _ ↦ (em (w ∈ C)).imp (fun h ↦ ⟨(hCV.subset h).1, hCQ w h⟩) id)
      ⟨b, hCB (mem_connectedComponentIn hb), (hCV.subset (mem_connectedComponentIn hb)).1,
        hCQ b (mem_connectedComponentIn hb)⟩
      ⟨z, hj.rim_subset hzR, fun h ↦ hCQ z h hzQ⟩
    exact hwC (hCV.superset ⟨hwV, ⟨hBK.subset hwB, fun h ↦ hwQ ⟨h.1, h.2.le⟩⟩, .inl hwB⟩)
  obtain ⟨K₁, hK₁, hK₁s, hK₁f⟩ := exists_subcomplex_space hL hW.subset hW.convexHull_subset
  have hto₁ : ∀ {A : Set E}, IsCellUnion L A → A ⊆ W →
      IsCellUnion K₁ A ∧ cellEulerSum hK₁ A = cellEulerSum hL A := fun {A} hA hAW ↦
    have h' : IsCellUnion K₁ A := ⟨hK₁s.symm ▸ hAW, fun s hs ↦
      hA.convexHull_subset s ((hK₁f s).1 hs).1⟩
    ⟨h', (h'.hasPLEulerChar hK₁).unique (hA.hasPLEulerChar hL)⟩
  have hside : ∀ t, t = r ∨ t = -r →
      connectedComponentIn Z (p r) ≠ connectedComponentIn Z (p (-r)) →
      cellEulerSum hL (connectedComponentIn Z (p t)) ≤ 1 := by
    intro t ht hne
    have hη' : |t| < η := habs t ht ▸ hrη
    set C := connectedComponentIn Z (p t) with hCdef
    have hCcell : IsCellUnion L C := hZcell.connectedComponentIn _
    have hCZ : C ⊆ Z := connectedComponentIn_subset _ _
    have hAcell := hCcell.inter hBL
    have hlt := hlev t ht
    have hCeq : C = C ∩ B₀ ∪ lev t := by
      refine subset_antisymm (fun x hx ↦ ?_) (union_subset inter_subset_left (hp t ht).2)
      rcases hZeq.subset (hCZ hx) with h' | h'
      · exact .inl ⟨hx, h'.1⟩
      · have key : ∀ t', t' = r ∨ t' = -r → x ∈ lev t' → t' = t := fun t' ht' hx' ↦ by
          have e : connectedComponentIn Z (p t') = C :=
            (connectedComponentIn_eq ((hp t' ht').2 hx')).trans (connectedComponentIn_eq hx).symm
          rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
          · rfl
          · exact absurd e.symm hne
          · exact absurd e hne
          · rfl
        rcases h' with h' | h'
        · exact .inr (key r (.inl rfl) h' ▸ h')
        · exact .inr (key (-r) (.inr rfl) h' ▸ h')
    have hADeq : C ∩ B₀ ∩ lev t = B₀ ∩ lev t :=
      subset_antisymm (fun x hx ↦ ⟨hx.1.2, hx.2⟩) fun x hx ↦ ⟨⟨(hp t ht).2 hx.2, hx.1⟩, hx.2⟩
    obtain ⟨hA₁, hAsum⟩ := hto₁ hAcell (inter_subset_left.trans (hCZ.trans inter_subset_left))
    obtain ⟨hD₁, -⟩ := hto₁ hlt fun x hx ↦ (hlevW t ht hx).1
    obtain ⟨-, hRsum⟩ := hto₁ (hBL.inter hlt) fun x hx ↦ (hlevW t ht hx.2).1
    have hZW : Z ⊆ plBoundary 3 W := fun x hx ↦ by
      rw [hWb]
      rcases hZeq.subset hx with h' | h'
      · exact .inr ⟨hB h'.1, h'.2.2⟩
      · refine .inl ?_
        rcases h' with h' | h'
        · exact ⟨h'.1, by rw [h'.2, abs_of_pos hr]⟩
        · exact ⟨h'.1, by rw [h'.2, abs_neg, abs_of_pos hr]⟩
    -- the component is open in the new boundary
    have hCo : ∃ V, IsOpen V ∧ C = V ∩ plBoundary 3 W := by
      obtain ⟨V, hV, hCV⟩ := hopen _ (hp t ht).1
      refine ⟨V ∩ (plBoundary 3 K.space ∩ U₀ᶜ)ᶜ, hV.inter ((hbdK.isCompact hK).isClosed.inter
        hU₀.isClosed_compl).isOpen_compl, subset_antisymm (fun x hx ↦ ?_) ?_⟩
      · refine ⟨⟨(hCV.subset hx).1, fun h' ↦ h'.2 (hBeq.subset ?_).1⟩, hZW (hCZ hx)⟩
        rcases (hCZ hx).2 with h'' | h''
        · exact h''
        · exact hQB ⟨h'', h'.1⟩
      · rintro x ⟨⟨hxV, hxF⟩, hx⟩
        rw [hWb] at hx
        refine hCV.superset ⟨hxV, ?_⟩
        rcases hx with h' | h'
        · exact ⟨⟨h'.1.1, fun h'' ↦ h''.2.ne h'.2⟩, .inr ⟨h'.1, h'.2.le⟩⟩
        · refine ⟨⟨h'.1.1, h'.2⟩, .inl (hBeq.superset ⟨?_, h'.1⟩)⟩
          by_contra hn
          exact hxF ⟨h'.1, hn⟩
    have hcl₁ : B₀ ∩ lev t ⊆ closure ((C ∩ B₀) \ lev t) := by
      intro y hy
      have hyb : y ∈ band := hy.2.1
      have hI : ∀ c ∈ Ico 1 (η / r), r ≤ |c * t| ∧ |c * t| < η := fun c hc ↦ by
        rw [abs_mul, habs t ht, abs_of_nonneg (zero_le_one.trans hc.1)]
        exact ⟨le_mul_of_one_le_left hr.le hc.1, (lt_div_iff₀ hr).1 hc.2⟩
      have hf : ContinuousOn (fun c ↦ fl y (c * t)) (Ico 1 (η / r)) :=
        hflcont.comp (continuousOn_const.prodMk (continuousOn_id.mul continuousOn_const))
          fun c _ ↦ ⟨hyb, trivial⟩
      have hf1 : fl y (1 * t) = y := by rw [one_mul, ← hy.2.2]; exact levelFlow_self
      have h1 : (1 : ℝ) < η / r := (one_lt_div hr).2 hrη
      have himg : (fun c ↦ fl y (c * t)) '' Ico 1 (η / r) ⊆ Z ∩ B₀ := by
        rintro _ ⟨c, hc, rfl⟩
        have hs := hslide y hyb (c * t) (hI c hc).2
        have hB' := (hflA B₀ hBK y hyb (c * t) (hI c hc).2).1 hy.1
        refine ⟨⟨⟨hs.1.1, fun h' ↦ ?_⟩, .inl hB'⟩, hB'⟩
        have := h'.2
        rw [hs.2.1] at this
        exact this.not_ge (hI c hc).1
      have hinC : (fun c ↦ fl y (c * t)) '' Ico 1 (η / r) ⊆ C := by
        rw [show C = connectedComponentIn Z y from connectedComponentIn_eq ((hp t ht).2 hy.2)]
        exact (isPreconnected_Ico.image _ hf).subset_connectedComponentIn
          ⟨1, left_mem_Ico.2 h1, hf1⟩ (himg.trans inter_subset_left)
      have hm := ((hf 1 (left_mem_Ico.2 h1)).mono Ioo_subset_Ico_self).mem_closure_image
        (by rw [closure_Ioo h1.ne]; exact left_mem_Icc.2 h1.le)
      rw [hf1] at hm
      refine closure_mono ?_ hm
      rintro _ ⟨c, hc, rfl⟩
      have hc' := Ioo_subset_Ico_self hc
      refine ⟨⟨hinC ⟨c, hc', rfl⟩, (himg ⟨c, hc', rfl⟩).2⟩, fun h' ↦ ?_⟩
      have := h'.2
      rw [(hslide y hyb (c * t) (hI c hc').2).2.1] at this
      have h2 : r = c * r := by
        calc r = |c * t| := by rw [this]; exact (habs t ht).symm
          _ = c * r := by rw [abs_mul, habs t ht, abs_of_nonneg (zero_le_one.trans hc'.1)]
      nlinarith [hc.1]
    have hcl₂ : B₀ ∩ lev t ⊆ closure (lev t \ (C ∩ B₀)) := by
      intro y hy
      rw [hlevR t hη'] at hy
      obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨w, hw, rfl⟩ := hq
      have hball : closure (Metric.ball (0 : Fin 2 → ℝ) 1) = plBall 2 := by
        rw [closure_ball _ one_ne_zero, plBall_eq_closedBall]
      have hc : ContinuousOn (fun w ↦ fl (j w) t) (closure (Metric.ball (0 : Fin 2 → ℝ) 1)) :=
        hball.symm ▸ (hft t).comp hj.isPiecewiseAffineOn.1 (mapsTo_image j _)
      have hm : fl (j w) t ∈ (fun w ↦ fl (j w) t) '' closure (Metric.ball 0 1) :=
        ⟨w, hball.symm ▸ plSphere_subset_plBall 1 hw, rfl⟩
      refine closure_mono ?_ (hc.image_closure hm)
      rintro _ ⟨v, hv, rfl⟩
      have hvb : v ∈ plBall 2 := hball ▸ subset_closure hv
      have hvD : j v ∈ D := mem_image_of_mem j hvb
      refine ⟨hlev' t hη' ▸ mem_image_of_mem _ hvD, fun h' ↦ ?_⟩
      have hvR : j v ∈ R :=
        hDB ▸ ⟨hvD, (hflA B₀ hBK (j v) (hDband _ hvD) t hη').2 h'.2⟩
      obtain ⟨v', hv', he⟩ := hvR
      rw [hj.injOn (plSphere_subset_plBall 1 hv') hvb he] at hv'
      rw [hsph] at hv'
      exact (Metric.mem_ball.1 hv).ne (Metric.mem_sphere.1 hv')
    obtain ⟨hle, hdisc⟩ := cappedSide_spec hK₁ (hK₁s.symm ▸ hWm) hA₁ hD₁
      (hK₁s.symm ▸ hCeq ▸ hCZ.trans hZW) (hK₁s.symm ▸ hCeq ▸ hCo)
      (hCeq ▸ isPreconnected_connectedComponentIn) (hADeq ▸ (hlevconn t hη').2)
      (by rw [hADeq, hRsum, hrimcs t ht])
      (fun u hu hu3 hsub' ↦ not_triangle_subset_level (P := h) hK hX hsub
        (fun s hs v hv e ↦ (hP s hs v hv).not_gt (e ▸ hη')) ((hK₁f u).1 hu).1 hu3
        fun z hz ↦ ⟨hB (hsub' hz).1.2, (hsub' hz).2.2⟩)
      (hADeq ▸ hcl₁) (hADeq ▸ hcl₂)
    rw [hAsum] at hle
    have hnot : cellEulerSum hL (C ∩ B₀) ≠ 1 := fun e1 ↦ by
      obtain ⟨j₁, hj₁⟩ := hdisc (hAsum.trans e1)
      obtain ⟨-, g, -, -, hg, hgj⟩ :=
        exists_complex_image_plBall hj₁.isPiecewiseAffineOn hj₁.bijOn.injOn
      rw [hj₁.bijOn.image_eq] at hg
      obtain ⟨hRB, hn⟩ := hess
      apply hn
      have hgm : MapsTo g (C ∩ B₀) (plBall 2) := fun x hx ↦ by
        obtain ⟨w, hw, rfl⟩ := hj₁.bijOn.surjOn hx
        rwa [hgj hw]
      have hfA : MapsTo (fun y ↦ fl y t) R (C ∩ B₀) := fun y hy ↦
        have h' : fl y t ∈ B₀ ∩ lev t := (hlevR t hη').symm ▸ mem_image_of_mem _ hy
        ⟨(hp t ht).2 h'.2, h'.1⟩
      have : ContractibleSpace (plBall 2) :=
        (convex_plBall 2).contractibleSpace ⟨0, by simp [plBall]⟩
      let f : C(R, plBall 2) := ⟨fun y ↦ ⟨g (fl y t), hgm (hfA y.2)⟩,
        (continuousOn_iff_continuous_domRestrict.1
          (hg.1.comp ((hft t).mono hRD) hfA)).subtype_mk _⟩
      let j₂ : C(plBall 2, B₀) := ⟨fun w ↦ ⟨j₁ w, (hj₁.bijOn.mapsTo w.2).2⟩,
        (continuousOn_iff_continuous_domRestrict.1 hj₁.isPiecewiseAffineOn.1).subtype_mk _⟩
      have hnull : (j₂.comp f).Nullhomotopic :=
        (((id_nullhomotopic _).comp_left f)).comp_right j₂
      let F : unitInterval × R → B₀ := fun z ↦ ⟨fl z.2 ((z.1 : ℝ) * t),
        (hflA B₀ hBK _ (hDband _ (hRD z.2.2)) _ (by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg t)
            (by rw [abs_of_nonneg z.1.2.1]; exact z.1.2.2)).trans_lt hη')).1
          (hj.rim_subset z.2.2)⟩
      have hF : Continuous F := (hflcont.comp_continuous
        (continuous_subtype_val.comp continuous_snd |>.prodMk
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
        fun z ↦ ⟨hDband _ (hRD z.2.2), trivial⟩).subtype_mk _
      obtain ⟨c, hc⟩ := hnull
      refine ⟨c, .trans ⟨⟨⟨F, hF⟩, fun y ↦ Subtype.ext ?_, fun y ↦ Subtype.ext ?_⟩⟩ hc⟩
      · show fl (y : E) (((0 : unitInterval) : ℝ) * t) = y
        rw [Icc.coe_zero, zero_mul, ← (hD0 _ (hRD y.2)).2]
        exact levelFlow_self
      · show fl (y : E) (((1 : unitInterval) : ℝ) * t) = j₁ (g (fl y t))
        obtain ⟨w, hw, hwe⟩ := hj₁.bijOn.surjOn (hfA y.2)
        have hwe' : j₁ w = fl y t := hwe
        rw [Icc.coe_one, one_mul, ← hwe', hgj hw]
    have e := hAcell.cellEulerSum_union_add_inter hlt hL
    rw [← hCeq, hADeq, hrimcs t ht, hlevcs t ht] at e
    omega
  intro b hb
  refine ⟨hopen b hb, _, (hZcell.connectedComponentIn b).hasPLEulerChar hL, ?_⟩
  have hC : ∀ t, t = r ∨ t = -r → p t ∈ connectedComponentIn Z (p t) := fun t ht ↦
    mem_connectedComponentIn (hp t ht).1
  have hZCC : Z = connectedComponentIn Z (p r) ∪ connectedComponentIn Z (p (-r)) :=
    subset_antisymm (fun x hx ↦ (hmeets x hx).imp (· ▸ mem_connectedComponentIn hx)
      (· ▸ mem_connectedComponentIn hx))
      (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
  by_cases heq : connectedComponentIn Z (p r) = connectedComponentIn Z (p (-r))
  · have e : connectedComponentIn Z b = Z := by
      conv_rhs => rw [hZCC, ← heq, union_self]
      exact (hmeets b hb).elim id fun h' ↦ h'.trans heq.symm
    rw [e, hZsum]
    omega
  · have hdj : connectedComponentIn Z (p r) ∩ connectedComponentIn Z (p (-r)) = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦
        heq ((connectedComponentIn_eq hx.1).trans (connectedComponentIn_eq hx.2).symm)
    have e := hdisj _ _ (hZcell.connectedComponentIn (p r)) (hZcell.connectedComponentIn (p (-r)))
      hdj
    rw [← hZCC, hZsum] at e
    have h1 := hside r (.inl rfl) heq
    have h2 := hside (-r) (.inr rfl) heq
    rcases hmeets b hb with h' | h' <;> rw [h'] <;> omega

/-- A polyhedral 3-manifold cut along a disc with essential rim in a component of its boundary:
the manifold left, and a band retracting onto the disc; the new components coming from the old one
have larger Euler characteristic. -/
theorem exists_cut_along_disc (hK : K.faces.Finite) (hX : IsPLManifoldSet 3 K.space)
    (hB : B₀ ⊆ plBoundary 3 K.space) (hBc : IsCompact B₀)
    (hBo : ∃ U, IsOpen U ∧ B₀ = U ∩ plBoundary 3 K.space) (hBn : _root_.IsConnected B₀)
    (hχ : HasPLEulerChar B₀ χ₀) (hj : IsPLDiscIn K.space B₀ j)
    (hess : IsEssential B₀ (ContinuousMap.id B₀) (j '' plSphere 1)) :
    ∃ (K₁ : SimplicialComplex ℝ E) (Q : Set E) (j' : (Fin 2 → ℝ) → E) (H : ℝ × E → E),
      K₁.faces.Finite ∧ IsPLManifoldSet 3 K₁.space ∧ IsCompact Q ∧ K₁.space ∪ Q = K.space ∧
      IsPLDiscIn K.space B₀ j' ∧ j' '' plBall 2 ⊆ Q ∧ Q ∩ plBoundary 3 K.space ⊆ B₀ ∧
      K₁.space \ plBoundary 3 K₁.space = K.space \ (plBoundary 3 K.space ∪ Q) ∧
      ContinuousOn H (Icc 0 1 ×ˢ Q) ∧
      (∀ x ∈ Q, H (0, x) = x ∧ H (1, x) ∈ j' '' plBall 2 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, H (t, x) ∈ Q ∧ (x ∈ B₀ → H (t, x) ∈ B₀)) ∧
      ∀ b ∈ K₁.space ∩ (B₀ ∪ Q),
        let B' := connectedComponentIn (K₁.space ∩ (B₀ ∪ Q)) b
        (∃ U, IsOpen U ∧ B' = U ∩ (K₁.space ∩ (B₀ ∪ Q))) ∧
          ∃ χ, HasPLEulerChar B' χ ∧ χ₀ < χ := by
  classical
  obtain ⟨U₀, hU₀, hBeq⟩ := hBo
  obtain ⟨K', h, j', hK', hsubd, hne, hj', hess', hD⟩ := exists_disc_eq_zero_set hK hX
    ⟨U₀, hU₀, hBeq.trans (inter_comm _ _)⟩ (ContinuousMap.id B₀) hj hess
  rw [← hsubd.space_eq] at hX hB hBeq hj' hD ⊢
  set S := insert (1 : ℝ) ((hK'.toFinset.biUnion id).image fun v ↦ |h v|)
  set η := S.min' ⟨1, Finset.mem_insert_self _ _⟩
  have hη : 0 < η := (Finset.lt_min'_iff _ _).2 fun y hy ↦ by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
      exact abs_pos.2 (hne v)
  have hP : ∀ s ∈ K'.faces, ∀ v ∈ s, η ≤ |h v| := fun s hs v hv ↦ Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨v, Finset.mem_biUnion.2 ⟨s, hK'.mem_toFinset.2 hs, hv⟩, rfl⟩))
  set D := j' '' plBall 2
  obtain ⟨r, hr, hrη, L, hL, hsub, hlev, hQ, hW, hWm, hWb⟩ := exists_band_complement hK' hX hη hP
    ((isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1) hD
  set band := levelBand K' h η D
  set k := vertexMap K' h
  set Q := {x | x ∈ band ∧ |k x| ≤ r}
  obtain ⟨K₁, hK₁, hK₁s, -⟩ := exists_subcomplex_space hL hW.subset hW.convexHull_subset
  have hBK := (isCellUnion_plBoundary hK' hX).of_clopen hB hBc.isClosed ⟨U₀, hU₀, hBeq⟩
  have hflA : ∀ A, IsCellUnion K' A → ∀ x ∈ band, ∀ t, |t| < η → x ∈ A →
      levelFlow K' h x t ∈ A := fun A hA x hx t ht hxA ↦ by
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K' hx.1
    exact hA.openFace_subset hs hxs hxA ((levelFlow_spec hP hx.1 hx.2.1 ht).1 s hs hxs)
  refine ⟨K₁, Q, j', fun z ↦ levelFlow K' h z.2 ((1 - z.1) * k z.2), hK₁, hK₁s.symm ▸ hWm,
    hQ.isCompact hL, ?_, hj', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK₁s]
    refine subset_antisymm (union_subset sdiff_subset fun x hx ↦ hx.1.1) fun x hx ↦ ?_
    by_cases h' : x ∈ band ∧ |k x| < r
    · exact .inr ⟨h'.1, h'.2.le⟩
    · exact .inl ⟨hx, h'⟩
  · obtain ⟨U, -, hDeq⟩ := hD
    intro y hy
    obtain ⟨-, hyK, hy0⟩ := hDeq.subset hy
    exact ⟨⟨hyK, by rw [show vertexMap K' h y = 0 from hy0, abs_zero]; exact hη,
      by rwa [← hy0, levelFlow_self]⟩,
      by rw [show k y = 0 from hy0, abs_zero]; exact hr.le⟩
  · intro x hx
    have h0 : |(0 : ℝ)| < η := by simpa using hη
    have hyR : levelFlow K' h x 0 ∈ j' '' plSphere 1 := hj'.inter_plBoundary ▸
      ⟨hx.1.1.2.2, hflA _ (isCellUnion_plBoundary hK' hX) x hx.1.1 0 h0 hx.2⟩
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K' hx.1.1.1
    exact hBK.openFace_subset hs ((levelFlow_spec hP hx.1.1.1 hx.1.1.2.1 h0).1 s hs hxs)
      (hj'.rim_subset hyR) hxs
  · rw [hK₁s, hWb]
    ext x
    simp only [mem_sdiff, mem_union, mem_ofPred_eq, Q]
    constructor
    · rintro ⟨⟨hx, hxO⟩, hn⟩
      refine ⟨hx, ?_⟩
      rintro (h' | ⟨hb, h'⟩)
      · exact hn (.inr ⟨h', hxO⟩)
      · rcases h'.lt_or_eq with h' | h'
        · exact hxO ⟨hb, h'⟩
        · exact hn (.inl ⟨hb, h'⟩)
    · rintro ⟨hx, hn⟩
      refine ⟨⟨hx, fun h' ↦ hn (.inr ⟨h'.1, h'.2.le⟩)⟩, ?_⟩
      rintro (h' | h')
      · exact hn (.inr ⟨h'.1, h'.2.le⟩)
      · exact hn (.inl h'.1)
  · exact (continuousOn_levelFlow hP hK').comp (continuousOn_snd.prodMk
      ((continuousOn_const.sub continuousOn_fst).mul
        ((isPiecewiseAffineOn_vertexMap hK' h).1.comp continuousOn_snd fun z hz ↦ hz.2.1.1)))
      fun z hz ↦ ⟨⟨hz.2.1.1, hz.2.1.2.1⟩, trivial⟩
  · intro x hx
    refine ⟨?_, ?_, fun t ht ↦ ?_⟩
    · simp only [sub_zero, one_mul]
      exact levelFlow_self
    · simp only [sub_self, zero_mul]
      exact hx.1.2.2
    · have hle : |(1 - t) * k x| ≤ r := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (by rw [abs_of_nonneg (sub_nonneg.2 ht.2)]; linarith [ht.1])).trans hx.2
      have ht' : |(1 - t) * k x| < η := hle.trans_lt hrη
      have hk := (levelFlow_spec hP hx.1.1 hx.1.2.1 ht').2.1
      refine ⟨⟨⟨levelFlow_mem hP hx.1.1 hx.1.2.1 ht', by rwa [hk], ?_⟩, ?_⟩,
        hflA B₀ hBK x hx.1 _ ht'⟩
      · rw [levelFlow_levelFlow hP hx.1.1 hx.1.2.1 ht']
        exact hx.1.2.2
      · show |k _| ≤ r
        rw [show k _ = (1 - t) * k x from hk]
        exact hle
  · rw [hK₁s]
    exact eulerChar_lt_of_cut hK' hX hP hB hBc ⟨U₀, hU₀, hBeq⟩ hBn hχ hj' hess' hD hr hrη hL hsub
      hlev hQ hW hWm hWb

end Canon
