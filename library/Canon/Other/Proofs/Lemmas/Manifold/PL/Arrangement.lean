import Canon.Other.Proofs.Lemmas.Manifold.PL.EulerSum
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.PL.SignComplex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Subdivisions along finitely many affine functions

Finitely many affine functions can be chosen so that given simplices are closed for their cells, so
that the cells are small, or so that a piecewise-affine map is affine on each closed cell. With
`signComplex` this subdivides a finite complex so as to make given polyhedra full subcomplexes, to
make the mesh small, or to make a map affine on the faces; the Euler relation then shows that the
Euler sum of a complex is invariant under injective piecewise-affine maps.
-/

open Set Topology Module

namespace Canon

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ E]

/-- A simplex is cut out by finitely many affine functions. -/
theorem exists_isSignClosed_of_affineIndependent {t : Finset E}
    (ht : AffineIndependent ℝ ((↑) : t → E)) :
    ∃ L : Finset (E →ᴬ[ℝ] ℝ), IsSignClosed L (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨B, htB, hB, hspan⟩ :=
    exists_subset_affineIndependent_affineSpan_eq_top (k := ℝ) (s := (t : Set E)) ht
  have := (finite_set_of_fin_dim_affineIndependent ℝ hB).fintype
  let b : AffineBasis B ℝ E := ⟨(↑), hB, by rwa [Subtype.range_coe]⟩
  let c : B → E →ᴬ[ℝ] ℝ := fun i ↦ ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  let Q : Finset (E →ᴬ[ℝ] ℝ) := Finset.univ.image c ∪
    (Finset.univ.filter fun i : B ↦ (i : E) ∉ t).image fun i ↦ -c i
  refine ⟨Q, ?_⟩
  have hcb : ∀ i j : B, c i (j : E) = if i = j then 1 else 0 := fun i j ↦ b.coord_apply i j
  have hQ : convexHull ℝ (t : Set E) = halfSpaceInter Q := by
    refine subset_antisymm (convexHull_min (fun v hv ↦ ?_) (convex_halfSpaceInter _)) fun x hx ↦ ?_
    · intro ℓ hℓ
      lift v to B using htB hv
      rcases Finset.mem_union.1 hℓ with hℓ | hℓ <;> obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hℓ
      · rw [hcb]; split_ifs <;> norm_num
      · have hne : i ≠ v := fun h ↦ (Finset.mem_filter.1 hi).2 (h ▸ hv)
        simp [hcb, hne]
    · have hnn : ∀ i, 0 ≤ b.coord i x := fun i ↦
        hx (c i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hzero : ∀ i : B, (i : E) ∉ t → b.coord i x = 0 := fun i hi ↦
        le_antisymm (show c i x ≤ 0 by
          simpa using hx (-c i) (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)))) (hnn i)
      rw [← b.linear_combination_coord_eq_self x,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : B ↦ (i : E) ∈ t))
          fun i _ hi ↦ by rw [hzero i fun h ↦ hi (by simp [h]), zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) ?_
        fun i hi ↦ subset_convexHull ℝ _ (Finset.mem_filter.1 hi).2
      rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ hzero i fun h ↦ hi (by simp [h]),
        b.sum_coord_apply_eq_one x]
  exact hQ ▸ isSignClosed_halfSpaceInter subset_rfl

/-- The hulls of finitely many finite sets are closed for the cells of suitable functions. -/
theorem exists_isSignClosed_convexHull {S : Set (Finset E)} (hS : S.Finite) :
    ∃ L : Finset (E →ᴬ[ℝ] ℝ), ∀ t ∈ S, IsSignClosed L (convexHull ℝ (t : Set E)) := by
  classical
  let T : Finset (Finset E) :=
    (hS.toFinset.biUnion Finset.powerset).filter fun u ↦ AffineIndependent ℝ ((↑) : u → E)
  choose L hL using fun u : T ↦
    exists_isSignClosed_of_affineIndependent (Finset.mem_filter.1 u.2).2
  refine ⟨Finset.univ.biUnion L, fun t ht ↦ ?_⟩
  intro y hy z hz
  rw [convexHull_eq_union] at hy ⊢
  simp only [mem_iUnion] at hy ⊢
  obtain ⟨u, hut, hu, hyu⟩ := hy
  have huT : u ∈ T := Finset.mem_filter.2 ⟨Finset.mem_biUnion.2
    ⟨t, hS.mem_toFinset.2 ht, Finset.mem_powerset.2 (Finset.coe_subset.1 hut)⟩, hu⟩
  exact ⟨u, hut, hu, ((hL ⟨u, huT⟩).mono
    (Finset.subset_biUnion_of_mem L (Finset.mem_univ _))) y hyu z hz⟩

/-- Functions can be chosen so that every closed cell in a given bounded set is small. -/
theorem exists_dist_le_of_isSignFace {U : Set E} (hU : Bornology.IsBounded U) {ε : ℝ}
    (hε : 0 < ε) : ∃ L : Finset (E →ᴬ[ℝ] ℝ),
      ∀ y ∈ U, ∀ z, IsSignFace (signVector L z) (signVector L y) → dist z y ≤ ε := by
  classical
  let b := Module.finBasis ℝ E
  let c : Fin (finrank ℝ E) → E →L[ℝ] ℝ := fun k ↦ LinearMap.toContinuousLinearMap (b.coord k)
  have hc : ∀ k x, c k x = b.repr x k := fun k x ↦ by simp [c]
  have hS : 0 ≤ ∑ k, ‖b k‖ := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  let δ := ε / (∑ k, ‖b k‖ + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hU
  let N : ℤ := ⌈(∑ k, ‖c k‖) * max R 0 / δ⌉ + 1
  let f : Fin (finrank ℝ E) × ℤ → E →ᴬ[ℝ] ℝ := fun i ↦
    (c i.1).toContinuousAffineMap - ContinuousAffineMap.const ℝ E ((i.2 : ℝ) * δ)
  let L := (Finset.univ ×ˢ Finset.Icc (-N) N).image f
  refine ⟨L, fun y hy z hz ↦ ?_⟩
  have hclose : ∀ k, |c k (z - y)| ≤ δ := by
    intro k
    have hyk : |c k y / δ| ≤ (∑ k, ‖c k‖) * max R 0 / δ := by
      rw [abs_div, abs_of_pos hδ]
      gcongr
      exact ((c k).le_opNorm y).trans (mul_le_mul (Finset.single_le_sum
        (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ k)) ((hR y hy).trans (le_max_left _ _))
        (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k)))
    set m := ⌊c k y / δ⌋
    have hm : -N ≤ m ∧ m + 1 ≤ N := by
      have h1 := abs_le.1 hyk
      have h2 := Int.le_ceil ((∑ k, ‖c k‖) * max R 0 / δ)
      have h3 : (m : ℝ) ≤ c k y / δ := Int.floor_le _
      have h4 : c k y / δ < m + 1 := Int.lt_floor_add_one _
      have h5 : (-N : ℝ) < m + 1 := by simp only [N]; push_cast; linarith [h1.1]
      have h6 : (m : ℝ) < N := by simp only [N]; push_cast; linarith [h1.2]
      exact ⟨Int.lt_add_one_iff.1 (by exact_mod_cast h5), by exact_mod_cast h6⟩
    have hlow : 0 ≤ c k y - m * δ := by
      have := Int.floor_le (c k y / δ); rw [le_div_iff₀ hδ] at this; linarith
    have hhigh : c k y - (m + 1 : ℤ) * δ < 0 := by
      have := Int.lt_floor_add_one (c k y / δ); rw [div_lt_iff₀ hδ] at this; push_cast; linarith
    have hmem : ∀ j, -N ≤ j → j ≤ N → f (k, j) ∈ L := fun j h₁ h₂ ↦ Finset.mem_image_of_mem f
      (Finset.mem_product.2 ⟨Finset.mem_univ k, Finset.mem_Icc.2 ⟨h₁, h₂⟩⟩)
    have hval : ∀ (j : ℤ) x, f (k, j) x = c k x - j * δ := fun j x ↦ by simp [f]
    have hzlow : 0 ≤ c k z - m * δ := by
      rcases hz ⟨_, hmem m hm.1 (by linarith [hm.2])⟩ with h | h
      · have h' : SignType.sign (f (k, m) z) = 0 := h
        rw [hval, sign_eq_zero_iff] at h'
        exact h'.ge
      · have h' : SignType.sign (f (k, m) z) = SignType.sign (f (k, m) y) := h
        rw [hval, hval] at h'
        refine not_lt.1 fun hlt ↦ not_lt.2 hlow ?_
        rwa [sign_neg hlt, eq_comm, sign_eq_neg_one_iff] at h'
    have hzhigh : c k z - (m + 1 : ℤ) * δ ≤ 0 := by
      rcases hz ⟨_, hmem (m + 1) (by linarith [hm.1]) hm.2⟩ with h | h
      · have h' : SignType.sign (f (k, m + 1) z) = 0 := h
        rw [hval, sign_eq_zero_iff] at h'
        exact h'.le
      · have h' : SignType.sign (f (k, m + 1) z) = SignType.sign (f (k, m + 1) y) := h
        rw [hval, hval, sign_neg hhigh, sign_eq_neg_one_iff] at h'
        exact h'.le
    push_cast at hzhigh hhigh
    rw [map_sub, abs_le]
    constructor <;> linarith
  rw [dist_eq_norm, ← b.sum_repr (z - y)]
  calc ‖∑ k, b.repr (z - y) k • b k‖ ≤ ∑ k, ‖b.repr (z - y) k • b k‖ := norm_sum_le _ _
    _ ≤ ∑ k, δ * ‖b k‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, ← hc]
        exact mul_le_mul_of_nonneg_right (hclose k) (norm_nonneg _)
    _ = δ * ∑ k, ‖b k‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ δ * (∑ k, ‖b k‖ + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ _ (by linarith)

omit [FiniteDimensional ℝ E] in
/-- The space of a finite complex is bounded. -/
theorem isBounded_space {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    Bornology.IsBounded K.space := by
  rw [Geometry.SimplicialComplex.space]
  exact (Bornology.isBounded_biUnion hK).2 fun s _ ↦
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded

/-- A finite complex has a finite subdivision on which given affine functions have constant sign on
open faces and each union of given simplices is, within the space, a full subcomplex. -/
theorem exists_subdivision {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) {S : Set (Finset E)} (hS : S.Finite) :
    ∃ K' : Geometry.SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      (∀ s ∈ K'.faces, ∀ φ ∈ Φ, ∀ x ∈ openFace s, ∀ y ∈ openFace s,
        SignType.sign (φ x) = SignType.sign (φ y)) ∧
      ∀ T ⊆ S, ∀ s ∈ K'.faces,
        (↑s ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) ∨
          (openFace s ∩ ⋃ t ∈ T, convexHull ℝ (t : Set E)).Nonempty) →
        convexHull ℝ (s : Set E) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull (hK.union hS)
  refine ⟨signComplex (L ∪ Φ) K.space, finite_faces_signComplex _ _,
    isSubdivision_signComplex (fun t ht ↦ (hL t (.inl ht)).mono Finset.subset_union_left)
      (isBounded_space hK), fun s hs φ hφ x hx y hy ↦
      sign_eq_of_mem_openFace hs hx hy (Finset.mem_union_right _ hφ), fun T hT s hs h ↦ ?_⟩
  have hU : IsSignClosed (L ∪ Φ) (⋃ t ∈ T, convexHull ℝ (t : Set E)) :=
    IsSignClosed.biUnion fun t ht ↦ (hL t (.inr (hT ht))).mono Finset.subset_union_left
  exact h.elim (convexHull_subset_of_vertices hU hs) (convexHull_subset_of_openFace_inter hU hs)

omit [FiniteDimensional ℝ E] in
/-- The faces of a complex of small cells are small. -/
theorem dist_le_of_mem_signComplex {L : Finset (E →ᴬ[ℝ] ℝ)} {U : Set E} {ε : ℝ}
    (h : ∀ y ∈ U, ∀ z, IsSignFace (signVector L z) (signVector L y) → dist z y ≤ ε)
    {s : Finset E} (hs : s ∈ (signComplex L U).faces) {x y : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E)) :
    dist x y ≤ 2 * ε := by
  obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs
  linarith [dist_triangle_right x y t, h t (hs.2.1 t ht).1 x (htop x hx),
    h t (hs.2.1 t ht).1 y (htop y hy)]

/-- Functions can be chosen so that a piecewise-affine map on a finite complex is affine on each
closed cell, the faces of the complex being closed for the cells. -/
theorem exists_eqOn_of_isSignFace [FiniteDimensional ℝ F] {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {f : E → F} (hf : IsPiecewiseAffineOn f K.space) :
    ∃ L : Finset (E →ᴬ[ℝ] ℝ), (∀ t ∈ K.faces, IsSignClosed L (convexHull ℝ (t : Set E))) ∧
      ∀ y ∈ K.space, ∃ g : E →ᴬ[ℝ] F,
        ∀ z, IsSignFace (signVector L z) (signVector L y) → f z = g z := by
  classical
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK
  choose P hP hcov haff using fun t : K.faces ↦
    (hf.mono (Geometry.SimplicialComplex.convexHull_subset_space t.2)).exists_polyhedral_cover
      (convex_convexHull ℝ _) (t.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  have := hK.fintype
  let L := L₀ ∪ Finset.univ.biUnion fun t : K.faces ↦ (hP t).toFinset.biUnion id
  have hL : ∀ t ∈ K.faces, IsSignClosed L (convexHull ℝ (t : Set E)) := fun t ht ↦
    (hL₀ t ht).mono Finset.subset_union_left
  refine ⟨L, hL, fun y hy ↦ ?_⟩
  obtain ⟨t, ht, hyt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hy
  obtain ⟨Q, hQ, hyQ⟩ := hcov ⟨t, ht⟩ y hyt
  obtain ⟨g, hg⟩ := haff ⟨t, ht⟩ Q hQ
  refine ⟨g, fun z hz ↦ hg ⟨hL t ht y hyt z hz,
    isSignClosed_halfSpaceInter (fun ℓ hℓ ↦ ?_) y hyQ z hz⟩⟩
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨⟨t, ht⟩, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨Q, (hP ⟨t, ht⟩).mem_toFinset.2 hQ, hℓ⟩⟩)

omit [FiniteDimensional ℝ E] in
/-- An open face is relatively open and convex. -/
theorem isRelOpenConvex_openFace (s : Finset E) : IsRelOpenConvex (openFace s) := by
  refine ⟨convex_openFace s, ?_⟩
  rintro _ ⟨w, hw, hw₁, rfl⟩ _ ⟨w', hw', hw₁', rfl⟩
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ v ∈ s, 0 < w v + e * (w v - w' v) := by
    rw [Finset.eventually_all]
    intro v hv
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    refine (continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
      |>.eventually_const_lt ?_
    simpa using hw v hv
  obtain ⟨e, he, hpos⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists
  refine ⟨e, he, fun v ↦ w v + e * (w v - w' v), hpos, ?_, ?_⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw₁, hw₁',
      sub_self, mul_zero, add_zero]
  · simp only [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib]

omit [FiniteDimensional ℝ E] in
/-- An open face on affinely independent points spans as many directions as its closed face. -/
theorem finrank_vectorSpan_openFace {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hne : s.Nonempty) : finrank ℝ (vectorSpan ℝ (openFace s)) = s.card - 1 := by
  classical
  obtain ⟨x, w, hw, hw₁, rfl⟩ := openFace_nonempty hne
  have hspan : vectorSpan ℝ (openFace s) = vectorSpan ℝ (s : Set E) := by
    refine le_antisymm ?_ ?_
    · refine (vectorSpan_mono ℝ (openFace_subset_convexHull s)).trans_eq ?_
      rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      obtain ⟨e, he, hpos⟩ : ∃ e > (0 : ℝ), ∀ v ∈ s,
          0 < w v + e * ((if v = a then 1 else 0) - if v = b then 1 else 0) := by
        have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ v ∈ s,
            0 < w v + e * ((if v = a then (1 : ℝ) else 0) - if v = b then 1 else 0) := by
          rw [Finset.eventually_all]
          intro v hv
          refine eventually_nhdsWithin_of_eventually_nhds ?_
          refine (continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
            |>.eventually_const_lt ?_
          simpa using hw v hv
        exact ((eventually_mem_nhdsWithin (a := (0 : ℝ))).and hev).exists.imp
          fun e h ↦ ⟨h.1, h.2⟩
      have ha' : a ∈ s := ha
      have hb' : b ∈ s := hb
      have hmem : ∑ v ∈ s, w v • v + e • (a - b) ∈ openFace s :=
        ⟨_, hpos, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, ha', hb'],
          by simp [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
            ha', hb']⟩
      have hdiff := vsub_mem_vectorSpan ℝ hmem
        (show ∑ v ∈ s, w v • v ∈ openFace s from ⟨w, hw, hw₁, rfl⟩)
      rw [vsub_eq_sub, add_sub_cancel_left] at hdiff
      simpa [smul_smul, inv_mul_cancel₀ he.ne'] using Submodule.smul_mem _ e⁻¹ hdiff
  rw [hspan]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hne.card_pos
  have := hs.finrank_vectorSpan (n := n) (by simp [hn])
  rw [Subtype.range_coe_subtype, Finset.setOfPred_mem] at this
  omega

omit [FiniteDimensional ℝ E] in
/-- Each open face of a subdivision lies in one open face of the subdivided complex. -/
theorem IsSubdivision.exists_openFace_subset {K K' : Geometry.SimplicialComplex ℝ E}
    (h : IsSubdivision K' K) {s : Finset E} (hs : s ∈ K'.faces) :
    ∃ t ∈ K.faces, openFace s ⊆ openFace t := by
  classical
  obtain ⟨t₀, ht₀, hst₀⟩ := h.exists_face s hs
  have hsub : openFace s ⊆ convexHull ℝ (t₀ : Set E) :=
    (openFace_subset_convexHull s).trans (convexHull_min hst₀ (convex_convexHull ℝ _))
  obtain ⟨x, hx⟩ := openFace_nonempty (Geometry.SimplicialComplex.nonempty_of_mem_faces hs)
  obtain ⟨t, htt₀, htne, hxt⟩ := exists_mem_openFace (hsub hx)
  have htK : t ∈ K.faces := K.down_closed ht₀ htt₀ htne
  refine ⟨t, htK, fun y hy ↦ ?_⟩
  -- both points lie beyond one another in the open face, so in the same faces of `t₀`
  have key : ∀ {a b : E}, a ∈ openFace s → b ∈ openFace s → ∀ {u : Finset E}, u ⊆ t₀ →
      a ∈ convexHull ℝ (u : Set E) → b ∈ convexHull ℝ (u : Set E) := by
    intro a b ha hb u hu hau
    obtain ⟨e, he, hmem⟩ := (isRelOpenConvex_openFace s).exists_extend a ha b hb
    refine ((isExtreme_convexHull_face (K.indep ht₀) hu).2 (hsub hb) (hsub hmem) hau ?_)
    refine ⟨e / (1 + e), 1 / (1 + e), by positivity, by positivity, by field_simp; ring, ?_⟩
    match_scalars <;> field_simp <;> ring
  obtain ⟨t', ht't₀, ht'ne, hyt'⟩ := exists_mem_openFace (hsub hy)
  have h1 := subset_of_mem_openFace (K.indep ht₀) ht't₀ htt₀ hyt'
    (key hx hy htt₀ (openFace_subset_convexHull t hxt))
  have h2 := subset_of_mem_openFace (K.indep ht₀) htt₀ ht't₀ hxt
    (key hy hx ht't₀ (openFace_subset_convexHull t' hyt'))
  rwa [Finset.Subset.antisymm h2 h1]

omit [FiniteDimensional ℝ E] in
/-- The open faces of a finite complex are bounded relatively open convex cells which partition
its space. -/
theorem openFace_cells {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    (∀ s ∈ hK.toFinset, IsRelOpenConvex (openFace s) ∧ (openFace s).Nonempty ∧
        Bornology.IsBounded (openFace s)) ∧
      (hK.toFinset : Set (Finset E)).PairwiseDisjoint openFace ∧
      ⋃ s ∈ hK.toFinset, openFace s = K.space ∧
      ∀ s ∈ hK.toFinset, finrank ℝ (vectorSpan ℝ (openFace s)) = s.card - 1 := by
  classical
  refine ⟨fun s hs ↦ ⟨isRelOpenConvex_openFace s,
    openFace_nonempty (Geometry.SimplicialComplex.nonempty_of_mem_faces (hK.mem_toFinset.1 hs)),
    (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isBounded.subset
      (openFace_subset_convexHull s)⟩,
    fun s hs t ht hne ↦ Set.disjoint_left.2 fun x hxs hxt ↦ hne (face_eq_of_mem_openFace
      (hK.mem_toFinset.1 hs) (hK.mem_toFinset.1 ht) hxs hxt), ?_,
    fun s hs ↦ finrank_vectorSpan_openFace (K.indep (hK.mem_toFinset.1 hs))
      (Geometry.SimplicialComplex.nonempty_of_mem_faces (hK.mem_toFinset.1 hs))⟩
  refine subset_antisymm (iUnion₂_subset fun s hs ↦
    openFace_subset_space (hK.mem_toFinset.1 hs)) fun x hx ↦ ?_
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace _ hx
  exact mem_iUnion₂.2 ⟨s, hK.mem_toFinset.2 hs, hxs⟩

/-- Finite complexes related by an injective piecewise-affine map of their spaces have equal Euler
sums; with the identity, so have all complexes on one space. -/
theorem euler_sum_eq_of_image_space_eq [FiniteDimensional ℝ F]
    {K : Geometry.SimplicialComplex ℝ E} {K₁ : Geometry.SimplicialComplex ℝ F}
    (hK : K.faces.Finite) (hK₁ : K₁.faces.Finite) {f : E → F}
    (hf : IsPiecewiseAffineOn f K.space) (hinj : InjOn f K.space)
    (himg : f '' K.space = K₁.space) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ s ∈ hK₁.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  classical
  obtain ⟨L, hL, haff⟩ := exists_eqOn_of_isSignFace hK hf
  have hb : Bornology.IsBounded K.space := isBounded_space hK
  have hsub := isSubdivision_signComplex hL hb
  have hK' := finite_faces_signComplex L K.space
  obtain ⟨c₀, d₀, u₀, n₀⟩ := openFace_cells hK
  obtain ⟨c', d', u', n'⟩ := openFace_cells hK'
  obtain ⟨c₁, d₁, u₁, n₁⟩ := openFace_cells hK₁
  have e₀ := euler_sum_eq_of_partition _ _ _ _ c₀ c' d₀ d' (by rw [u₀, u', hsub.space_eq])
  -- the images of the open faces of the subdivision
  have hcell : ∀ s ∈ hK'.toFinset, (IsRelOpenConvex (f '' openFace s) ∧
      (f '' openFace s).Nonempty ∧ Bornology.IsBounded (f '' openFace s)) ∧
      finrank ℝ (vectorSpan ℝ (f '' openFace s)) = finrank ℝ (vectorSpan ℝ (openFace s)) := by
    intro s hs
    have hs' := hK'.mem_toFinset.1 hs
    obtain ⟨t, ht, htop⟩ := exists_top_signComplex hs'
    obtain ⟨g, hg⟩ := haff t (hs'.2.1 t ht).1
    have hfg : EqOn f g (openFace s) := fun x hx ↦ hg x (htop x (openFace_subset_convexHull s hx))
    have hspace : openFace s ⊆ K.space := hsub.space_eq ▸ openFace_subset_space hs'
    rw [image_congr hfg]
    obtain ⟨x, hx⟩ := (c' s hs).2.1
    refine ⟨⟨⟨(convex_openFace s).affine_image (g : E →ᵃ[ℝ] F), ?_⟩, ⟨g x, x, hx, rfl⟩,
      ((s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image g.continuous).isBounded.subset
        (image_mono (openFace_subset_convexHull s))⟩, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨e, he, hmem⟩ := (isRelOpenConvex_openFace s).exists_extend a ha b hb
      refine ⟨e, he, _, hmem, ?_⟩
      have h : ∀ x, g x = g.contLinear x + g 0 := fun x ↦ congrFun g.decomp x
      simp only [h (a + _), h a, h b, map_add, map_smul, map_sub]
      module
    · rw [show (g '' openFace s : Set F) = (g : E →ᵃ[ℝ] F) '' openFace s from rfl,
        ← AffineMap.map_vectorSpan]
      refine LinearEquiv.finrank_eq (LinearEquiv.ofInjective
        ((g : E →ᵃ[ℝ] F).linear.domRestrict (vectorSpan ℝ (openFace s))) ?_ |>.trans
        (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))) |>.symm
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨v, hv⟩ hgv
      obtain ⟨e, he, hmem, -⟩ := (isRelOpenConvex_openFace s).exists_add_smul_mem hx hv
      have heq : f (x + e • v) = f x := by
        rw [hfg hmem, hfg hx, congrFun g.decomp (x + e • v), congrFun g.decomp x]
        simp [show (g : E →ᵃ[ℝ] F).linear v = 0 from hgv]
      have := hinj (hspace hmem) (hspace hx) heq
      simpa [he.ne'] using this
  have e₁ := euler_sum_eq_of_partition hK'.toFinset _ (fun s ↦ f '' openFace s) _
    (fun s hs ↦ (hcell s hs).1) c₁ (fun s hs t ht hne ↦ ?_) d₁ ?_
  · rw [Finset.sum_congr rfl fun s hs ↦ by rw [(hcell s hs).2]] at e₁
    calc ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1)
        = ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (openFace s)) :=
          Finset.sum_congr rfl fun s hs ↦ by rw [n₀ s hs]
      _ = ∑ s ∈ hK₁.toFinset, (-1 : ℤ) ^ finrank ℝ (vectorSpan ℝ (openFace s)) := e₀.trans e₁
      _ = _ := Finset.sum_congr rfl fun s hs ↦ by rw [n₁ s hs]
  · have hsub' : ∀ {s}, s ∈ (signComplex L K.space).faces → openFace s ⊆ K.space := fun h ↦
      (openFace_subset_space h).trans hsub.space_eq.subset
    simp only [Function.onFun]
    rw [Set.disjoint_iff_inter_eq_empty,
      ← hinj.image_inter (hsub' (hK'.mem_toFinset.1 hs)) (hsub' (hK'.mem_toFinset.1 ht)),
      (d' hs ht hne).inter_eq, image_empty]
  · rw [u₁, ← himg, ← image_iUnion₂, u', hsub.space_eq]

end Canon
