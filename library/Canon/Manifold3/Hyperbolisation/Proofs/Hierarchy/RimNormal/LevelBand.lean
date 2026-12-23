/-
Polyhedral bands on discs given by the loop theorem.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Copies
import Canon.Manifold3.SufficientlyLarge.Proofs.Witnesses
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.Cover
import Canon.Other.Proofs.Lemmas.Manifold.PL.BandComplement
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscZeroSet

/-!
# Bands on discs with rims near a curve

A curve of the boundary of a polyhedral 3-manifold that is null-homotopic in it but not in the
boundary gives, by the loop theorem, a polyhedral disc with a band whose rim is as near the curve
as wanted and again not null-homotopic. The disc is a piece of the zero level of a function affine
on the faces of a triangulation with given graphs among the edges, and the band slides along it,
so it crosses the graphs transversally.

## Main results

* `Manifold3.Hyperbolisation.setBoundary_eq_plBoundary`
* `Manifold3.Hyperbolisation.isTransverseBand_level`: levels cross edges transversally.
* `Manifold3.Hyperbolisation.exists_levelBand_collar`: the collar of a level.
* `Manifold3.Hyperbolisation.exists_band_near_curve`: the band.
-/

noncomputable section

open Set Function Metric Topology Filter Geometry Geometry.SimplicialComplex Canon
open scoped unitInterval

namespace Manifold3.Hyperbolisation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The boundary of a polyhedral manifold is its piecewise-linear boundary. -/
theorem setBoundary_eq_plBoundary {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 3 K.space) :
    setBoundary K.space = plBoundary 3 K.space := by
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM.toOther
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_plBoundary_iff_mem_manifoldBoundary hX y).2 (TopManifold.boundary_subset_other hy)
  · intro hx
    have h := (mem_plBoundary_iff_mem_manifoldBoundary hX ⟨x, hx.1⟩).1 hx
    exact ⟨⟨x, hx.1⟩, hM.boundary_eq_other ▸ h, rfl⟩

/-- The zero level of a function affine on the faces and nonzero at the vertices crosses a union
of edges at finitely many points, from one side to the other. -/
theorem isTransverseBand_level {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {h : E → ℝ}
    (hne : ∀ v, h v ≠ 0) {S H B : Set E} (hS : ∀ z ∈ S, z ∈ K.space ∧ vertexMap K h z = 0)
    (hH : ∀ x ∈ H, 0 ≤ vertexMap K h x)
    (hnear : ∀ z ∈ S, ∀ᶠ x in 𝓝[K.space] z, 0 < vertexMap K h x → x ∈ H)
    (hedge : ∀ z ∈ B ∩ S, ∀ s ∈ K.faces, z ∈ openFace s →
      s.card ≤ 2 ∧ convexHull ℝ (s : Set E) ⊆ B) :
    IsTransverseBand S H B := by
  classical
  have key : ∀ z ∈ B ∩ S, ∃ a b : E, 0 < h a ∧ h b < 0 ∧ {a, b} ∈ K.faces ∧
      z ∈ segment ℝ a b ∧ segment ℝ a b ⊆ B := fun z hz => by
    obtain ⟨hzK, hz0⟩ := hS z hz.2
    obtain ⟨s, hs, hzs⟩ := exists_face_mem_openFace K hzK
    obtain ⟨hcard, hsB⟩ := hedge z hz s hs hzs
    have hzh := openFace_subset_convexHull s hzs
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) h
    have hgz : g z = 0 := (vertexMap_eq_affine hs hzh hg).symm.trans hz0
    have hsign : (∃ v ∈ s, 0 < h v) ∧ ∃ v ∈ s, h v < 0 := by
      constructor <;> by_contra! hno
      · have : convexHull ℝ (s : Set E) ⊆ {x | g x < 0} := convexHull_min (fun v hv => by
          show g v < 0
          rw [hg v hv]
          exact (hno v hv).lt_of_ne (hne v))
          ((convex_Iio (0 : ℝ)).affine_preimage g.toAffineMap)
        exact absurd hgz (this hzh).ne
      · have : convexHull ℝ (s : Set E) ⊆ {x | 0 < g x} := convexHull_min (fun v hv => by
          show 0 < g v
          rw [hg v hv]
          exact (hno v hv).lt_of_ne (hne v).symm)
          ((convex_Ioi (0 : ℝ)).affine_preimage g.toAffineMap)
        exact absurd hgz (this hzh).ne'
    obtain ⟨⟨a, ha, hha⟩, b, hb, hhb⟩ := hsign
    have hab : s = {a, b} := (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha,
      hb]) (hcard.trans_eq (Finset.card_pair (show a ≠ b by rintro rfl; exact lt_asymm hha hhb)).symm)).symm
    subst hab
    rw [Finset.coe_pair, convexHull_pair] at hzh hsB
    exact ⟨a, b, hha, hhb, hs, hzh, hsB⟩
  -- on one edge the level is one point
  have hone : ∀ a b, 0 < h a → h b < 0 → {a, b} ∈ K.faces →
      (segment ℝ a b ∩ S).Subsingleton := fun a b ha hb hf => by
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hf) h
    rintro z ⟨hz, hzS⟩ z' ⟨hz', hzS'⟩
    have h0 : ∀ x ∈ segment ℝ a b, vertexMap K h x = g x := fun x hx =>
      vertexMap_eq_affine hf (by rwa [Finset.coe_pair, convexHull_pair]) hg
    have hga : g a = h a := hg a (by simp)
    have hgb : g b = h b := hg b (by simp)
    rw [segment_eq_image_lineMap] at hz hz'
    obtain ⟨θ, hθ, rfl⟩ := hz
    obtain ⟨θ', hθ', rfl⟩ := hz'
    have e : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t ∈ S →
        t * (h b - h a) + h a = 0 := fun t ht hts => by
      rw [← (hS _ hts).2, h0 _ (segment_eq_image_lineMap ℝ a b ▸ mem_image_of_mem _ ht)]
      show _ = g.toAffineMap (AffineMap.lineMap a b t)
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring', ContinuousAffineMap.coe_toAffineMap,
        hga, hgb]
    have hd : h b - h a ≠ 0 := (by linarith : h b - h a < 0).ne
    rw [mul_left_injective₀ hd (by linarith [e θ hθ hzS, e θ' hθ' hzS'] :
      θ * (h b - h a) = θ' * (h b - h a))]
  refine ⟨?_, fun z hz => ?_⟩
  · refine ((hK.biUnion fun s _ => Finite.biUnion' s.finite_toSet fun a _ =>
      Finite.biUnion' s.finite_toSet fun b _ => ?_) : (⋃ s ∈ K.faces, ⋃ a ∈ (s : Set E),
        ⋃ b ∈ (s : Set E), {z | 0 < h a ∧ h b < 0 ∧ {a, b} ∈ K.faces ∧
          z ∈ segment ℝ a b ∩ S}).Finite).subset fun z hz => ?_
    · by_cases hyp : 0 < h a ∧ h b < 0 ∧ {a, b} ∈ K.faces
      · exact (hone a b hyp.1 hyp.2.1 hyp.2.2).finite.subset fun z hz => hz.2.2.2
      · exact finite_empty.subset fun z hz => hyp ⟨hz.1, hz.2.1, hz.2.2.1⟩
    · obtain ⟨a, b, ha, hb, hf, hzs, -⟩ := key z hz
      simp only [mem_iUnion]
      exact ⟨{a, b}, hf, a, by simp, b, by simp, ha, hb, hf, hzs, hz.2⟩
  obtain ⟨a, b, ha, hb, hf, hzs, hsB⟩ := key z hz
  obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hf) h
  have hgz : g z = 0 := by
    rw [← vertexMap_eq_affine hf (by rwa [Finset.coe_pair, convexHull_pair]) hg]
    exact (hS z hz.2).2
  -- points of the edge towards one of its ends
  have hside : ∀ v ∈ ({a, b} : Finset E), ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      AffineMap.lineMap z v θ ∈ B ∧ AffineMap.lineMap z v θ ∈ K.space ∧
        vertexMap K h (AffineMap.lineMap z v θ) = θ * h v := fun v hv => by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with θ hθ
    have hmem : AffineMap.lineMap z v θ ∈ segment ℝ a b :=
      (convex_segment a b).lineMap_mem hzs (by
        rw [← convexHull_pair, ← Finset.coe_pair]
        exact subset_convexHull ℝ _ hv) (Ioo_subset_Icc_self hθ)
    have hhull : AffineMap.lineMap z v θ ∈ convexHull ℝ ((({a, b} : Finset E)) : Set E) := by
      rwa [Finset.coe_pair, convexHull_pair]
    refine ⟨hsB hmem, K.convexHull_subset_space hf hhull, ?_⟩
    rw [vertexMap_eq_affine hf hhull hg]
    show g.toAffineMap _ = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring', ContinuousAffineMap.coe_toAffineMap,
      hgz, hg v hv]
    ring
  have hlim : ∀ v : E, Tendsto (fun θ : ℝ => AffineMap.lineMap z v θ) (𝓝[>] 0) (𝓝 z) := fun v =>
    ((AffineMap.lineMap_continuous : Continuous (AffineMap.lineMap (k := ℝ) z v)).tendsto' 0 z
      (by simp)).mono_left
      nhdsWithin_le_nhds
  constructor
  · refine mem_closure_of_tendsto (hlim a) ?_
    filter_upwards [hside a (by simp), ((hlim a).eventually
      (eventually_nhdsWithin_iff.1 (hnear z hz.2))), self_mem_nhdsWithin] with θ ⟨hB, hK', hv⟩ hn hθ
    have hpos : 0 < vertexMap K h (AffineMap.lineMap z a θ) := hv ▸ mul_pos hθ ha
    exact ⟨hB, hn hK' hpos, fun hS' => hpos.ne' (hS _ hS').2⟩
  · refine mem_closure_of_tendsto (hlim b) ?_
    filter_upwards [hside b (by simp), self_mem_nhdsWithin] with θ ⟨hB, hK', hv⟩ hθ
    exact ⟨hB, fun hH' => (hv ▸ mul_neg_of_pos_of_neg hθ hb :
      vertexMap K h (AffineMap.lineMap z b θ) < 0).not_ge (hH _ hH')⟩

/-- **The collar of a level.** An open piece of the zero level has a collar in the space along the
flow, of which the upper half is a compact polyhedron where the function lies in `[0, η / 2]`. -/
theorem exists_levelBand_collar {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) {h : E → ℝ}
    {A : Set E} (hA : K.space = A)
    {η : ℝ} (hη : 0 < η) (hP : ∀ s ∈ K.faces, ∀ v ∈ s, η ≤ |h v|) {S U : Set E} (hSc : IsCompact S)
    (hU : IsOpen U) (hSU : S = U ∩ {y | y ∈ K.space ∧ vertexMap K h y = 0}) :
    ∃ H : Set E, IsCompactPolyhedron H ∧ S ⊆ H ∧ H ⊆ A ∧
      (∀ x ∈ H, 0 ≤ vertexMap K h x) ∧
      (∀ z ∈ S, ∀ᶠ x in 𝓝[K.space] z, 0 < vertexMap K h x → x ∈ H) ∧
      ∃ c : (Subtype.val ⁻¹' S : Set A) × ℝ → A, IsOpenEmbedding c ∧
        (∀ y, c (y, 0) = y) ∧ Subtype.val '' (c '' {p | p.2 ∈ Icc (0 : ℝ) 1}) = H := by
  classical
  subst hA
  have hSo : ∃ U, IsOpen U ∧ S = U ∩ {y | y ∈ K.space ∧ vertexMap K h y = 0} := ⟨U, hU, hSU⟩
  have hmem : ∀ {y}, y ∈ S → y ∈ K.space ∧ vertexMap K h y = 0 := fun hy => (hSU.subset hy).2
  have h0 : ∀ {y}, y ∈ S → |vertexMap K h y| < η := fun hy => by simpa [(hmem hy).2] using hη
  set H : Set E := {x | x ∈ levelBand K h η S ∧ 0 ≤ vertexMap K h x ∧ vertexMap K h x ≤ η / 2}
    with hHdef
  have hSband : ∀ {y}, y ∈ S → y ∈ levelBand K h η S := fun {y} hy =>
    ⟨(hmem hy).1, h0 hy, by rwa [← (hmem hy).2, levelFlow_self]⟩
  -- the band is open in the space
  set D : Set K.space := {x | |vertexMap K h x.1| < η}
  have hk : Continuous fun x : K.space => vertexMap K h x.1 :=
    continuousOn_iff_continuous_domRestrict.1 (isPiecewiseAffineOn_vertexMap hK h).1
  have hDo : IsOpen D := isOpen_lt hk.abs continuous_const
  have hflow := continuousOn_levelFlow hP hK
  have hf0 : ContinuousOn (fun x : K.space => levelFlow K h x.1 0) D :=
    hflow.comp (continuous_subtype_val.prodMk continuous_const).continuousOn
      fun x hx => ⟨⟨x.2, hx⟩, trivial⟩
  have hbd : (Subtype.val ⁻¹' levelBand K h η S : Set K.space) =
      D ∩ (fun x : K.space => levelFlow K h x.1 0) ⁻¹' U := by
    ext x
    refine ⟨fun hx => ⟨hx.2.1, (hSU.subset hx.2.2).1⟩, fun hx => ⟨x.2, hx.1, hSU.symm.subset
      ⟨hx.2, levelFlow_mem hP x.2 hx.1 (by simpa using hη),
        (levelFlow_spec hP x.2 hx.1 (by simpa using hη)).2.1⟩⟩⟩
  have hbo : IsOpen (Subtype.val ⁻¹' levelBand K h η S : Set K.space) :=
    hbd ▸ hf0.isOpen_inter_preimage hDo hU
  refine ⟨H, ?_, fun y hy => ⟨hSband hy, (hmem hy).2.ge, ?_⟩, fun x hx => hx.1.1,
    fun x hx => hx.2.1, fun z hz => ?_, ?_⟩
  · obtain ⟨L, hL, hsub, hlev⟩ := exists_subdivision_levels hK h {0, η / 2}
    obtain ⟨L', hL', hL's, -⟩ := exists_subcomplex_space hL
      (A := H) (fun x hx => hsub.space_eq.superset hx.1.1) fun u hu ⟨y, hy, hyH⟩ z hz => by
      have hb : ∀ w ∈ convexHull ℝ (u : Set E),
          0 ≤ vertexMap K h w ∧ vertexMap K h w ≤ η / 2 := fun w hw =>
        ⟨(hlev u hu 0 (by simp) y hy).1 hyH.2.1 w hw,
          (hlev u hu (η / 2) (by simp) y hy).2 hyH.2.2 w hw⟩
      exact ⟨subset_levelBand_of_isPreconnected hK hP hSc.isClosed hSo
        (convex_convexHull ℝ _).isPreconnected (fun w hw =>
          ⟨hsub.space_eq ▸ L.convexHull_subset_space hu hw, abs_lt.2
            ⟨by linarith [(hb w hw).1], by linarith [(hb w hw).2]⟩⟩)
        ⟨y, openFace_subset_convexHull u hy, hyH.1⟩ hz, hb z hz⟩
    exact ⟨L', hL', hL's⟩
  · rw [(hmem hy).2]; linarith
  · have hz' : (⟨z, (hmem hz).1⟩ : K.space) ∈
        Subtype.val ⁻¹' levelBand K h η S ∩ {x | vertexMap K h x.1 < η / 2} :=
      ⟨hSband hz, by show vertexMap K h z < η / 2; rw [(hmem hz).2]; linarith⟩
    have := (hbo.inter (isOpen_lt hk continuous_const)).mem_nhds hz'
    rw [nhdsWithin_eq_map_subtype_coe (hmem hz).1, eventually_map]
    filter_upwards [this] with x hx hpos
    exact ⟨hx.1, hpos.le, hx.2.le⟩
  -- the collar
  have hlt : ∀ t : ℝ, |η * t / (1 + |t|)| < η := fun t => by
    rw [abs_div, abs_mul, abs_of_pos hη, abs_of_pos (by positivity : (0 : ℝ) < 1 + |t|),
      div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg t]
  let fwd : (Subtype.val ⁻¹' S : Set K.space) × ℝ →
      (Subtype.val ⁻¹' levelBand K h η S : Set K.space) := fun q =>
    ⟨⟨levelFlow K h q.1.1.1 (η * q.2 / (1 + |q.2|)),
      levelFlow_mem hP q.1.1.2 (h0 q.1.2) (hlt _)⟩,
      levelFlow_mem_levelBand hP q.1.2 q.1.1.2 (hmem q.1.2).2 (hlt _)⟩
  let back : (Subtype.val ⁻¹' levelBand K h η S : Set K.space) →
      (Subtype.val ⁻¹' S : Set K.space) × ℝ := fun x =>
    (⟨⟨levelFlow K h x.1.1 0, levelFlow_mem hP x.1.2 x.2.2.1 (by simpa using hη)⟩, x.2.2.2⟩,
      vertexMap K h x.1.1 / (η - |vertexMap K h x.1.1|))
  have hval : ∀ q, vertexMap K h (fwd q).1.1 = η * q.2 / (1 + |q.2|) := fun q =>
    (levelFlow_spec hP q.1.1.2 (h0 q.1.2) (hlt _)).2.1
  let e : (Subtype.val ⁻¹' S : Set K.space) × ℝ ≃ₜ
      (Subtype.val ⁻¹' levelBand K h η S : Set K.space) :=
    { toFun := fwd
      invFun := back
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
        · show levelFlow K h (levelFlow K h q.1.1.1 _) 0 = q.1.1.1
          rw [levelFlow_levelFlow hP q.1.1.2 (h0 q.1.2) (hlt _), ← (hmem q.1.2).2, levelFlow_self]
        · show vertexMap K h (fwd q).1.1 / (η - |vertexMap K h (fwd q).1.1|) = q.2
          rw [hval, abs_div, abs_mul, abs_of_pos hη,
            abs_of_pos (by positivity : (0 : ℝ) < 1 + |q.2|)]
          field_simp
          ring
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        set s := vertexMap K h x.1.1
        have hs : |s| < η := x.2.2.1
        have hd : 0 < η - |s| := by linarith
        have : η * (s / (η - |s|)) / (1 + |s / (η - |s|)|) = s := by
          rw [abs_div, abs_of_pos hd]
          field_simp
          ring
        show levelFlow K h (levelFlow K h x.1.1 0)
          (η * (s / (η - |s|)) / (1 + |s / (η - |s|)|)) = x.1.1
        rw [this, levelFlow_levelFlow hP x.1.2 hs (by simpa using hη), levelFlow_self]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hflow.comp_continuous
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
            ((continuous_const.mul continuous_snd).div (continuous_const.add continuous_snd.abs)
              fun q => (by positivity : (0 : ℝ) < 1 + |q.2|).ne'))
          fun q => ⟨⟨q.1.1.2, h0 q.1.2⟩, trivial⟩
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _) ?_
        · exact hflow.comp_continuous
            ((continuous_subtype_val.comp continuous_subtype_val).prodMk continuous_const)
            fun x => ⟨⟨x.1.2, x.2.2.1⟩, trivial⟩
        · exact (hk.comp continuous_subtype_val).div
            (continuous_const.sub (hk.comp continuous_subtype_val).abs)
            fun x => sub_ne_zero.2 x.2.2.1.ne' }
  refine ⟨fun q => (e q).1, hbo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, fun y =>
    Subtype.ext ?_, ?_⟩
  · show levelFlow K h y.1.1 (η * 0 / (1 + |0|)) = y.1.1
    rw [mul_zero, zero_div, ← (hmem y.2).2, levelFlow_self]
  · ext x
    constructor
    · rintro ⟨_, ⟨q, ⟨h1, h2⟩, rfl⟩, rfl⟩
      refine ⟨(e q).2, ?_⟩
      show 0 ≤ vertexMap K h (fwd q).1.1 ∧ _
      rw [show vertexMap K h (e q).1.1 = _ from hval q, hval q, abs_of_nonneg h1]
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    · rintro ⟨hx, h1, h2⟩
      refine ⟨⟨x, hx.1⟩, ⟨e.symm ⟨⟨x, hx.1⟩, hx⟩, ?_,
        congrArg Subtype.val (e.apply_symm_apply ⟨⟨x, hx.1⟩, hx⟩)⟩, rfl⟩
      show vertexMap K h x / (η - |vertexMap K h x|) ∈ Icc (0 : ℝ) 1
      rw [abs_of_nonneg h1]
      exact ⟨div_nonneg h1 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- **A band near a curve.** A curve of the boundary in an open set that is null-homotopic in the
manifold and not in the boundary gives a polyhedral disc with a band, transversal to the graph and
its two parts, whose rim lies in the open set and is not null-homotopic in the boundary. -/
theorem exists_band_near_curve {A P Q L : Set E} (hA : IsCompactPolyhedron A)
    (hM : TopManifold.IsTopologicalManifold 3 A) (hP : IsPolyhedralGraph P)
    (hPA : P ⊆ setBoundary A) (hQ : IsCompactPolyhedron Q) (hQP : Q ⊆ P)
    (hL : IsCompactPolyhedron L) (hLP : L ⊆ P) {V : Set E}
    (hV : IsOpen V) (γ : C(Circle, setBoundary A)) (hγV : ∀ u, (γ u : E) ∈ V)
    (hγn : ¬ γ.Nullhomotopic) {D : ℂ → E} (hD : ContinuousOn D (closedBall 0 1))
    (hDA : MapsTo D (closedBall 0 1) A) (hDγ : ∀ u : Circle, D u = γ u) :
    ∃ S H : Set E, IsPolyhedralBand A S H ∧ IsTransverseBand S H P ∧ IsTransverseBand S H Q ∧
      IsTransverseBand S H L ∧
      Nonempty (S ≃ₜ closedBall (0 : ℂ) 1) ∧
      ∃ c : C(Circle, setBoundary A), Injective c ∧
        range (fun u => (c u : E)) = S ∩ setBoundary A ∧ (∀ u, (c u : E) ∈ V) ∧
        ¬ c.Nullhomotopic := by
  classical
  have hbA : setBoundary A ⊆ A := setBoundary_subset _
  obtain ⟨K, hK, rfl, hfull⟩ := CommonTriangulation.exists_triangulation hA
    (B := fun i : Option Bool => i.elim L fun b => if b then P else Q)
    (fun i => by rcases i with _ | _ | _ <;> simp [hQ, hP.1, hL])
    (fun i => by
      rcases i with _ | _ | _ <;> simp [hQP.trans (hPA.trans hbA), hPA.trans hbA,
        hLP.trans (hPA.trans hbA)])
  have hPf : IsFullIn K P := hfull (some true)
  have hQf : IsFullIn K Q := hfull (some false)
  have hLf : IsFullIn K L := hfull none
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM.toOther
  have hF := setBoundary_eq_plBoundary hK hM
  -- the disc of the loop theorem
  let ι : setBoundary K.space ≃ₜ (plBoundary 3 K.space : Set E) := Homeomorph.setCongr hF
  let γ' : C(Circle, plBoundary 3 K.space) := (⟨ι, ι.continuous⟩ : C(_, _)).comp γ
  have hγ'n : ¬ γ'.Nullhomotopic := fun h => hγn (by
    convert h.comp_right ⟨ι.symm, ι.symm.continuous⟩ using 1
    exact ContinuousMap.ext fun u => (ι.symm_apply_apply (γ u)).symm)
  have hnull : ((⟨Set.inclusion fun _ hx => hx.1, continuous_inclusion _⟩ :
      C(plBoundary 3 K.space, K.space)).comp γ').Nullhomotopic := by
    have hin : ∀ q : I × Circle, (1 - ((q.1 : ℝ) : ℂ)) * q.2 ∈ closedBall (0 : ℂ) 1 := fun q => by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [q.1.2.1, q.1.2.2]
    refine ⟨⟨D 0, hDA (mem_closedBall_self zero_le_one)⟩, ⟨{
      toFun := fun q => ⟨D _, hDA (hin q)⟩
      continuous_toFun := (hD.comp_continuous (by fun_prop) hin).subtype_mk _
      map_zero_left := fun u => Subtype.ext ?_
      map_one_left := fun u => Subtype.ext (by simp) }⟩⟩
    simp [hDγ u, γ', ι]
    rfl
  obtain ⟨j, hj, hjV, hjess, hjn⟩ := NormalSurfaces.Haken.exists_essentialDisc hK hX hV
    (γ := γ') hγV hγ'n hnull
  set R : Set E := plBoundary 3 K.space ∩ V
  let ρ : C(R, plBoundary 3 K.space) := ⟨inclusion inter_subset_left, continuous_inclusion _⟩
  obtain ⟨K', h, j', hK', hsub, hne, hj', ⟨hess, hn⟩, U, hU, hDeq⟩ :=
    exists_disc_eq_zero_set hK hX ⟨V, hV, rfl⟩ ρ
      (⟨hj.isPiecewiseAffineOn, hj.injOn, hj.mapsTo, hj.inter_plBoundary,
        fun x hx => ⟨hj.rim_subset hx, hjV x hx⟩⟩ : IsPLDiscIn K.space R j)
      ⟨fun x hx => ⟨hj.rim_subset hx, hjV x hx⟩, hjn⟩
  set S := j' '' plBall 2
  rw [← hsub.space_eq] at hDeq
  have hSc : IsCompact S := (isCompact_plBall 2).image_of_continuousOn hj'.isPiecewiseAffineOn.1
  set T := insert (1 : ℝ) ((hK'.toFinset.biUnion id).image fun v => |h v|)
  set η := T.min' ⟨1, Finset.mem_insert_self _ _⟩
  have hη : 0 < η := (Finset.lt_min'_iff _ _).2 fun y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
      exact abs_pos.2 (hne v)
  have hPη : ∀ s ∈ K'.faces, ∀ v ∈ s, η ≤ |h v| := fun s hs v hv => Finset.min'_le _ _
    (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨v, Finset.mem_biUnion.2 ⟨s, hK'.mem_toFinset.2 hs, hv⟩, rfl⟩))
  obtain ⟨H, hHp, hSH, hHK, hH0, hnear, c, hc, hc0, hcH⟩ :=
    exists_levelBand_collar hK' hsub.space_eq hη hPη hSc hU hDeq
  have htrans : ∀ B, IsPolyhedralGraph B → IsFullIn K B → IsTransverseBand S H B :=
    fun B hB hBf => isTransverseBand_level hK' hne (fun z hz => (hDeq.subset hz).2) hH0 hnear
      fun z hz s hs hzs => by
        obtain ⟨c', hc'K, hsc'⟩ := hsub.exists_openFace_subset hs
        have hc'B := hBf.subset_of_mem hc'K (hsc' hzs) hz.1
        have hsc : (s : Set E) ⊆ convexHull ℝ (c' : Set E) := fun v hv => by
          by_contra hvc
          obtain ⟨w, hw, hwc⟩ := exists_mem_openFace_inter (subset_convexHull ℝ _ hv)
            (c'.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed.isOpen_compl hvc
          exact hwc (openFace_subset_convexHull c' (hsc' hw))
        have hsB : convexHull ℝ (s : Set E) ⊆ B :=
          (convexHull_min hsc (convex_convexHull ℝ _)).trans (hBf.convexHull_subset hc'K hc'B)
        obtain ⟨-, 𝒯, h𝒯, h2, hcov⟩ := hB
        exact ⟨card_le_two_of_subset_segments (K'.indep hs) h𝒯 h2 (hsB.trans hcov), hsB⟩
  -- the disc and its rim
  obtain ⟨e, he, hes⟩ := exists_homeomorph_disc_plBall
  have heB : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, e w ∈ plBall 2 :=
    fun w hw => he ▸ mem_image_of_mem e hw
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → K.space := fun w =>
    ⟨j' (e w), hj'.mapsTo (heB w w.2)⟩
  have hφc : Continuous φ := (hj'.isPiecewiseAffineOn.1.comp_continuous
    (e.continuous.comp continuous_subtype_val) fun w => heB w w.2).subtype_mk _
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have := hM.t2Space
  have hφ : IsEmbedding φ := (hφc.isClosedEmbedding fun v w hvw => Subtype.ext
    (e.injective (hj'.injOn (heB v v.2) (heB w w.2) (congrArg Subtype.val hvw)))).isEmbedding
  have hrange : range φ = Subtype.val ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_image_of_mem j' (heB w w.2)
    · rintro ⟨q, hq, hqx⟩
      obtain ⟨w, hw, rfl⟩ := he.symm.subset hq
      exact ⟨⟨w, hw⟩, Subtype.ext hqx⟩
  have hrim : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, j' (e w) ∈ j' '' plSphere 1 :=
    fun w => mem_image_of_mem j' (hes ▸ mem_image_of_mem e w.2)
  let rc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (j' '' plSphere 1 : Set E)) :=
    ⟨fun w => ⟨j' (e w), hrim w⟩, (hj'.isPiecewiseAffineOn.1.comp_continuous
      (e.continuous.comp continuous_subtype_val)
      fun w => heB w (sphere_subset_closedBall w.2)).subtype_mk _⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hrcb : Function.Bijective rc := by
    refine ⟨fun v w hvw => Subtype.ext (e.injective (hj'.injOn (heB v (sphere_subset_closedBall v.2))
      (heB w (sphere_subset_closedBall w.2)) (congrArg Subtype.val hvw))), fun y => ?_⟩
    obtain ⟨q, hq, hqy⟩ := y.2
    obtain ⟨w, hw, rfl⟩ := hes.symm.subset hq
    exact ⟨⟨w, hw⟩, Subtype.ext hqy⟩
  let rh := rc.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective rc hrcb)
  let toB : C((j' '' plSphere 1 : Set E), setBoundary K.space) :=
    (⟨ι.symm, ι.symm.continuous⟩ : C(_, _)).comp (ρ.comp ⟨inclusion hess, continuous_inclusion _⟩)
  have htoB : ¬ toB.Nullhomotopic := fun h => hn (by
    convert h.comp_right ⟨ι, ι.continuous⟩ using 1
    exact ContinuousMap.ext fun y => (ι.apply_symm_apply _).symm)
  let rim : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, setBoundary K.space) := toB.comp rc
  have hrimn : ¬ rim.Nullhomotopic := fun h => htoB (by
    convert h.comp_left ⟨rh.symm, rh.symm.continuous⟩ using 1
    exact ContinuousMap.ext fun y => congrArg toB (rh.apply_symm_apply y).symm)
  -- the rim in the topological boundary
  let β : setBoundary K.space ≃ₜ manifoldBoundary 3 K.space :=
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
      (Homeomorph.setCongr hM.boundary_eq_other)
  have hβ : ∀ x, ((β x : K.space) : E) = x := fun x =>
    congrArg Subtype.val ((IsEmbedding.subtypeVal.homeomorphImage
      (TopManifold.boundary 3 K.space)).apply_symm_apply x)
  let R' : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 K.space) :=
    (⟨β, β.continuous⟩ : C(_, _)).comp rim
  have h2 : Canon.IsTwoSided (range φ) := by
    let κ := Homeomorph.setCongr hrange
    refine ⟨fun p => c (κ p.1, p.2.1), hc.comp (κ.isOpenEmbedding.prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal), fun x => ?_⟩
    show c (κ x, 0) = x
    rw [hc0]
    rfl
  obtain ⟨-, -, hp, hside, hinc, -⟩ := isWitness_range_of_disc hM hφ h2 R'
    (fun w => Subtype.ext (hβ _)) fun h => hrimn (by
      convert h.comp_right ⟨β.symm, β.symm.continuous⟩ using 1
      exact ContinuousMap.ext fun y => (β.symm_apply_apply _).symm)
  let circ : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      change z ∈ sphere (0 : ℂ) 1 ↔ Complex.orthonormalBasisOneI.repr z ∈ sphere _ 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  refine ⟨S, H, ⟨hHK, hSH, hHp,
      GluingSpines.isCompactPolyhedron_image exists_complex_plBall_two hj'.isPiecewiseAffineOn,
      hrange ▸ ⟨hp, hside, hinc⟩, ?_, c, hc, hc0, hcH⟩, htrans P hP hPf,
    htrans Q (hP.mono hQ hQP) hQf, htrans L (hP.mono hL hLP) hLf, ?_,
    rim.comp ⟨circ, circ.continuous⟩,
    fun u v huv => circ.injective (hrcb.1 (Subtype.ext
      (congrArg Subtype.val huv :))), ?_,
    fun u => (hess (rc (circ u)).2).2, fun h => hrimn (by
      convert h.comp_left ⟨circ.symm, circ.symm.continuous⟩ using 1
      exact ContinuousMap.ext fun y => congrArg rim (circ.apply_symm_apply y).symm)⟩
  · exact ⟨⟨j' 0, mem_image_of_mem j' (by simp [plBall])⟩,
      (convex_plBall 2).isPreconnected.image _ hj'.isPiecewiseAffineOn.1⟩
  · have hSA : S ⊆ range (Subtype.val : K.space → E) :=
      Subtype.range_coe.symm ▸ image_subset_iff.2 fun q hq => hj'.mapsTo hq
    exact ⟨((Homeomorph.setCongr (image_preimage_eq_of_subset hSA)).symm.trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans ((Homeomorph.setCongr hrange).symm.trans
        hφ.toHomeomorph.symm))).trans Complex.closedBallHomeomorphEuclidean.symm⟩
  · refine Eq.trans ?_ (congrArg (S ∩ ·) hF).symm
    show range (fun u => j' (e (circ u))) = S ∩ plBoundary 3 K.space
    rw [hj'.inter_plBoundary]
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact hrim (circ u)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hes.symm.subset hq
      exact ⟨circ.symm ⟨w, hw⟩, by simp⟩

end Manifold3.Hyperbolisation

end
