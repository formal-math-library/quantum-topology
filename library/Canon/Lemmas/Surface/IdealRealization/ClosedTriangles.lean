/-
The closed triangles of a glued space of ideal triangles in its compactification.
-/
import Canon.Lemmas.Surface.IdealRealization.PuncturedBordered
import Canon.Lemmas.Surface.PuncturedTriangulation
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealVertex

/-!
# Closed triangles in the compactification of a glued space of ideal triangles

A space glued from finitely many ideal triangles along all their sides is a closed surface minus
finitely many points (`Surface.IdealRealization.exists_compactification`).  This file shows that
the closed triangles triangulate the closed surface: the characteristic maps of the ideal
triangles extend continuously to the corners, which go to the added points.

The argument is one of general topology and uses the compactification only through its
properties.  Towards a missing vertex the points of a triangle leave every compact subset of the
glued space, so in a compact Hausdorff space containing the glued space as an open subset with
finite complement `P` their cluster points lie in `P`; the points near a missing vertex form
connected sets, so they have only one cluster point and converge to it.  Glued sides give the
same limit points, every point of `P` is such a limit when the glued space is dense, and a count
shows that corners with the same limit are glued.

## Main definitions and statements

* `Topology.IsOpenEmbedding.exists_tendsto_of_tendsto_cocompact`: an end with connected
  neighbourhoods has one limit point in a compactification with finitely many added points.
* `Surface.IdealRealization.exists_tendsto_mk_of_isOpenEmbedding`: the corners of the triangles
  have limits in such a compactification.
* `Surface.IdealRealization.exists_puncturedIdealTriangulation_of_isOpenEmbedding`: the closed
  triangles triangulate such a compactification, with the added points as vertices.

The closed surface of the same genus with this triangulation is in
`Canon.Lemmas.Surface.IdealRealization.ClosedTriangulation`.
-/

open Filter Topology Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

/-! ### Ends with connected neighbourhoods in a compactification -/

/-- **An end with connected neighbourhoods has one limit point.**  Let a space `X` be embedded
as an open subset of a compact Hausdorff space `K`, with finite complement `P`.  A map into `X`
that leaves every compact subset of `X` along a proper filter with a basis of sets with connected
images converges in `K` to a point of `P`: its cluster points lie in the finite set `P`, and two
different cluster points would be separated by the frontier of a neighbourhood, through which
the connected images would have to pass. -/
theorem Topology.IsOpenEmbedding.exists_tendsto_of_tendsto_cocompact {X K α ι : Type*}
    [TopologicalSpace X] [TopologicalSpace K] [CompactSpace K] [T2Space K] {P : Set K}
    (hP : P.Finite) {j : X → K} (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) {l : Filter α}
    [l.NeBot] {pι : ι → Prop} {s : ι → Set α} (hl : l.HasBasis pι s) {q : α → X}
    (hq : Tendsto q l (cocompact X)) (hconn : ∀ i, pι i → IsPreconnected (q '' s i)) :
    ∃ p ∈ P, Tendsto (fun a => j (q a)) l (𝓝 p) := by
  set g : α → K := fun a => j (q a)
  -- the cluster points lie in `P`
  have hcl : ∀ y, ClusterPt y (Filter.map g l) → y ∈ P := by
    intro y hy
    by_contra hyP
    have hyr : y ∈ range j := by rw [hr]; exact hyP
    obtain ⟨N, hN, hyN, hNr⟩ := exists_compact_subset hj.isOpen_range hyr
    have hQ : IsCompact (j ⁻¹' N) := (hj.isInducing.isCompact_preimage_iff hNr).2 hN
    have h1 : ∀ᶠ a in l, q a ∈ (j ⁻¹' N)ᶜ := hq hQ.compl_mem_cocompact
    have h2 : ∃ᶠ a in l, g a ∈ N :=
      frequently_map.1 (hy.frequently (mem_interior_iff_mem_nhds.1 hyN))
    obtain ⟨a, ha1, ha2⟩ := (h2.and_eventually h1).exists
    exact ha2 ha1
  obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (Filter.map g l)
  refine ⟨p, hcl p hp, ?_⟩
  intro W hW
  -- an open neighbourhood of `p` inside `W` whose closure meets `P` only in `p`
  have hfin : IsClosed (P \ {p}) := (hP.subset sdiff_subset).isClosed
  have hW' : W ∩ (P \ {p})ᶜ ∈ 𝓝 p :=
    inter_mem hW (hfin.isOpen_compl.mem_nhds (by simp))
  obtain ⟨t, ht, htc, htW⟩ := exists_mem_nhds_isClosed_subset hW'
  have hpW₀ : p ∈ interior t := mem_interior_iff_mem_nhds.2 ht
  have hW₀cl : closure (interior t) ⊆ t := closure_minimal interior_subset htc
  suffices h : ∀ᶠ a in l, g a ∈ interior t from
    mem_map.2 (h.mono fun a ha => (htW (interior_subset ha)).1)
  by_contra hnot
  rw [not_eventually] at hnot
  -- otherwise the points pass through the frontier of this neighbourhood
  have hfr : ∃ᶠ a in l, g a ∈ frontier (interior t) := by
    rw [hl.frequently_iff]
    intro i hi
    have hpre : IsPreconnected (g '' s i) := by
      have := (hconn i hi).image j hj.continuous.continuousOn
      rwa [image_image] at this
    obtain ⟨a₁, ha₁s, ha₁⟩ := hl.frequently_iff.1
      (frequently_map.1 (hp.frequently (isOpen_interior.mem_nhds hpW₀))) i hi
    obtain ⟨a₂, ha₂s, ha₂⟩ := hl.frequently_iff.1 hnot i hi
    by_contra hno
    push Not at hno
    have hout : ∀ a ∈ s i, g a ∉ interior t → g a ∈ (closure (interior t))ᶜ :=
      fun a ha hat hc => hno a ha ⟨hc, by rwa [isOpen_interior.interior_eq]⟩
    obtain ⟨y, -, hy1, hy2⟩ := hpre (interior t) (closure (interior t))ᶜ isOpen_interior
      isClosed_closure.isOpen_compl
      (by
        rintro _ ⟨a, ha, rfl⟩
        by_cases h : g a ∈ interior t
        · exact Or.inl h
        · exact Or.inr (hout a ha h))
      ⟨g a₁, ⟨a₁, ha₁s, rfl⟩, ha₁⟩ ⟨g a₂, ⟨a₂, ha₂s, rfl⟩, hout a₂ ha₂s ha₂⟩
    exact hy2 (subset_closure hy1)
  -- and have a cluster point on the frontier, which is not in `P`
  have hne : (l ⊓ 𝓟 {a | g a ∈ frontier (interior t)}).NeBot := frequently_mem_iff_neBot.1 hfr
  obtain ⟨y, hy, hyc⟩ := isClosed_frontier.isCompact.exists_clusterPt
    (f := Filter.map g (l ⊓ 𝓟 {a | g a ∈ frontier (interior t)}))
    (le_principal_iff.2 (mem_map.2 (mem_inf_of_right (mem_principal_self _))))
  have hyP : y ∈ P := hcl y (hyc.mono (Filter.map_mono inf_le_left))
  have hyp : y = p := by
    by_contra hne'
    exact (htW (hW₀cl (frontier_subset_closure hy))).2 ⟨hyP, hne'⟩
  rw [hyp] at hy
  exact hy.2 (by rwa [isOpen_interior.interior_eq])

namespace Surface

/-! ### The points of the ideal triangle near a missing vertex

The points of the ideal triangle near its missing vertex `i` are those whose barycentric
coordinate at `i` is close to `1`: they form the filter
`comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1)`. -/

/-- The points whose coordinate at `i` is more than `1 - ε` form a basis of the filter of the
points of the ideal triangle near the missing vertex `i`. -/
theorem hasBasis_comap_apply_idealTriangle (i : Fin 3) :
    (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1)).HasBasis (fun ε : ℝ => 0 < ε)
      fun ε => {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) i} := by
  have h := (nhds_basis_Ioo_pos (1 : ℝ)).comap fun x : idealTriangle => (x : Fin 3 → ℝ) i
  refine h.congr (fun _ => Iff.rfl) fun ε _ => ?_
  ext x
  simp only [mem_preimage, mem_Ioo, mem_ofPred_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith [idealTriangle_lt_one x.2 i]⟩⟩

/-- There are points of the ideal triangle arbitrarily near a missing vertex. -/
theorem neBot_comap_apply_idealTriangle (i : Fin 3) :
    (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1)).NeBot := by
  refine (hasBasis_comap_apply_idealTriangle i).neBot_iff.2 fun {ε} hε => ?_
  refine ⟨IdealRealization.nearVertex i (max (1 - ε / 2) (1 / 2)) (by positivity)
    (max_lt (by linarith) (by norm_num)), ?_⟩
  simp only [mem_ofPred_eq, IdealRealization.nearVertex_apply_self]
  exact lt_of_lt_of_le (by linarith) (le_max_left _ _)

/-- The points of the ideal triangle whose coordinate at `i` is more than `1 - ε` form a
connected set. -/
theorem isPreconnected_setOf_lt_idealTriangle (i : Fin 3) (ε : ℝ) :
    IsPreconnected {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) i} := by
  have hc : Convex ℝ (idealTriangle ∩ {x : Fin 3 → ℝ | 1 - ε < x i}) :=
    convex_idealTriangle.inter
      (convex_halfSpace_gt (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl) _)
  have himg : Subtype.val '' {x : idealTriangle | 1 - ε < (x : Fin 3 → ℝ) i} =
      idealTriangle ∩ {x : Fin 3 → ℝ | 1 - ε < x i} := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_inter_iff]
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, himg]
  exact hc.isPreconnected

/-! ### Corners of the closed triangle -/

/-- The coordinate of a corner of the closed triangle at its own vertex is `1`. -/
theorem triangleCorner_apply_self (i : Fin 3) :
    (triangleCorner i : Fin 3 → ℝ) i = 1 := by
  rw [triangleCorner_apply, if_pos rfl]

/-- The coordinates of a corner of the closed triangle at the other two vertices vanish. -/
theorem triangleCorner_apply_of_ne {i j : Fin 3} (h : j ≠ i) :
    (triangleCorner i : Fin 3 → ℝ) j = 0 := by
  rw [triangleCorner_apply, if_neg h]

/-- Two corners of closed triangles that are glued as corners of the ideal triangles are glued
as points of the closed triangles. -/
theorem CornerGlued.closedSideGlued {F E : Type*} {side : F → Fin 3 → E} {p q : F × Fin 3}
    (h : CornerGlued side p q) :
    ClosedSideGlued side ⟨p.1, triangleCorner p.2⟩ ⟨q.1, triangleCorner q.2⟩ := by
  have h1 : ∀ a : Fin 3, a + 2 ≠ a := by decide
  have h2 : ∀ a : Fin 3, a + 2 + 2 ≠ a := by decide
  have h3 : ∀ a : Fin 3, a + 1 ≠ a := by decide
  refine ⟨p.2, q.2 + 2, h.1, h.2, triangleCorner_apply_of_ne (h1 _),
    triangleCorner_apply_of_ne (h2 _), ?_, ?_⟩
  · change (triangleCorner q.2 : Fin 3 → ℝ) (q.2 + 2) = (triangleCorner p.2 : Fin 3 → ℝ) (p.2 + 1)
    rw [triangleCorner_apply_of_ne (h1 _), triangleCorner_apply_of_ne (h3 _)]
  · change (triangleCorner q.2 : Fin 3 → ℝ) (q.2 + 2 + 1) = (triangleCorner p.2 : Fin 3 → ℝ) p.2
    rw [fin_three_add_two_add_one', triangleCorner_apply_self, triangleCorner_apply_self]

namespace IdealRealization

/-! ### The corners in a compactification -/

section Topological

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The points of a triangle near a missing vertex leave every compact subset of the glued
space. -/
theorem tendsto_mk_comap_apply (f : F) (i : Fin 3) :
    Tendsto (mk side f) (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1))
      (cocompact (IdealRealization side)) := by
  refine tendsto_cocompact_of_tendsto_sumSq ?_
  have hlow := (tendsto_comap (f := fun x : idealTriangle => (x : Fin 3 → ℝ) i)
    (x := 𝓝 1)).pow 2
  rw [one_pow] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun x => ?_)
    fun x => (sumSq_lt_one _).le
  change _ ≤ sumSq side (mk side f x)
  rw [sumSq_mk]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg ((x : Fin 3 → ℝ) 0), sq_nonneg ((x : Fin 3 → ℝ) 1),
    sq_nonneg ((x : Fin 3 → ℝ) 2)]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] {P : Set K}
  {j : IdealRealization side → K}

/-- **The corners of the triangles in a compactification.**  Let the glued space of ideal
triangles be embedded as an open subset of a compact Hausdorff space, with finite complement
`P`.  Then the points of a triangle near a missing vertex converge to a point of `P`. -/
theorem exists_tendsto_mk_of_isOpenEmbedding (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) (f : F) (i : Fin 3) :
    ∃ p ∈ P, Tendsto (fun x => j (mk side f x))
      (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) i) (𝓝 1)) (𝓝 p) := by
  have hbot := neBot_comap_apply_idealTriangle i
  exact hj.exists_tendsto_of_tendsto_cocompact hP hr (hasBasis_comap_apply_idealTriangle i)
    (tendsto_mk_comap_apply f i) fun ε _ =>
      (isPreconnected_setOf_lt_idealTriangle i ε).image _ (continuous_mk side f).continuousOn

/-- **Closed triangles in a compactification.**  Let the glued space of finitely many ideal
triangles be embedded as a dense open subset of a compact Hausdorff space `K`, with finite
complement `P`, and let `P` have at least as many points as the triangles have vertices after the
gluing.  Then the closed triangles triangulate `K`, with the points of `P` as vertices: the
characteristic maps of the ideal triangles extend continuously to the corners. -/
theorem exists_puncturedIdealTriangulation_of_isOpenEmbedding [Finite F] (hs : SideLeTwo side)
    (hsurj : ∀ e, ∃ f k, side f k = e) (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) (hd : Dense (range j))
    (hcard : Nat.card (Quot (CornerGlued side)) ≤ P.ncard) :
    ∃ T : PuncturedIdealTriangulation K P F E, T.side = side ∧
      ∀ (f : F) (x : idealTriangle), T.faceMap f (toSimplex x) = j (mk side f x) := by
  classical
  -- the limit points of the corners
  choose c hcP hc using fun q : F × Fin 3 => exists_tendsto_mk_of_isOpenEmbedding hP hj hr q.1 q.2
  have hcε : ∀ (q : F × Fin 3) (W : Set K), W ∈ 𝓝 (c q) → ∃ ε > 0, ∀ x : idealTriangle,
      1 - ε < (x : Fin 3 → ℝ) q.2 → j (mk side q.1 x) ∈ W := fun q W hW =>
    ((hasBasis_comap_apply_idealTriangle q.2).tendsto_left_iff.1 (hc q)) W hW
  -- glued sides have the same ends
  have hG : ∀ (f g : F) (k l : Fin 3), (f, k) ≠ (g, l) → side f k = side g l →
      c (f, k) = c (g, l + 1) := by
    intro f g k l hne hside
    have hl₀ : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[>] 0)).NeBot :=
      comap_coe_neBot_of_le_principal (le_principal_iff.2 (Ioo_mem_nhdsGT zero_lt_one))
    have hval : Tendsto (fun t : Ioo (0 : ℝ) 1 => 1 - (t : ℝ))
        (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[>] 0)) (𝓝 1) := by
      have h1 : Tendsto (Subtype.val : Ioo (0 : ℝ) 1 → ℝ)
          (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[>] 0)) (𝓝 0) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      simpa using h1.const_sub 1
    let a : Ioo (0 : ℝ) 1 → idealTriangle := fun t => ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩
    let b : Ioo (0 : ℝ) 1 → idealTriangle := fun t =>
      ⟨sideAt l (1 - t), sideAt_mem l (by linarith [t.2.2]) (by linarith [t.2.1])⟩
    have ha := (hc (f, k)).comp (tendsto_comap_iff (f := a) |>.2
      (hval.congr fun t => (sideAt_self k t).symm))
    have hb := (hc (g, l + 1)).comp (tendsto_comap_iff (f := b) |>.2
      (hval.congr fun t => (sideAt_add_one l (1 - t)).symm))
    have hab : ∀ t, j (mk side f (a t)) = j (mk side g (b t)) := by
      intro t
      refine congrArg j (mk_eq_mk_of_glued ⟨k, l, hne, hside, sideAt_add_two k _,
        sideAt_add_two l _, ?_, ?_⟩)
      · change sideAt l (1 - t) l = sideAt k t (k + 1)
        rw [sideAt_self, sideAt_add_one]; ring
      · change sideAt l (1 - t) (l + 1) = sideAt k t k
        rw [sideAt_self, sideAt_add_one]
    exact tendsto_nhds_unique ha (hb.congr fun t => (hab t).symm)
  have hCG : ∀ p q, CornerGlued side p q → c p = c q := by
    rintro ⟨f, k⟩ ⟨g, m⟩ ⟨hne, hside⟩
    have := hG f g k (m + 2) hne hside
    rwa [fin_three_add_two_add_one'] at this
  -- every point of `P` is the end of a corner
  have hS : ∀ p ∈ P, ∃ q, c q = p := by
    intro p hp
    by_contra hne
    push Not at hne
    have hsep : ∀ q : F × Fin 3, ∃ ε > 0, ∃ W ∈ 𝓝 p, ∀ x : idealTriangle,
        1 - ε < (x : Fin 3 → ℝ) q.2 → j (mk side q.1 x) ∉ W := by
      intro q
      obtain ⟨u, v, hu, hv, hcu, hpv, huv⟩ := t2_separation (hne q)
      obtain ⟨ε, hε, hεu⟩ := hcε q u (hu.mem_nhds hcu)
      exact ⟨ε, hε, v, hv.mem_nhds hpv, fun x hx hxv =>
        disjoint_left.1 huv (hεu x hx) hxv⟩
    choose ε hε W hW hεW using hsep
    -- the part of the glued space away from the corners is compact
    have hcomp : ∀ f : F, IsCompact
        {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)} := by
      intro f
      have hδ : 0 < min (min (ε (f, 0)) (ε (f, 1))) (ε (f, 2)) :=
        lt_min (lt_min (hε _) (hε _)) (hε _)
      have hclosed : IsClosed {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_le ((continuous_apply i).comp continuous_subtype_val) continuous_const
      refine (isCompact_truncated hδ).of_isClosed_subset hclosed fun x hx i => (hx i).trans ?_
      have h0 := min_le_left (min (ε (f, 0)) (ε (f, 1))) (ε (f, 2))
      have h1 := min_le_right (min (ε (f, 0)) (ε (f, 1))) (ε (f, 2))
      have h2 := min_le_left (ε (f, 0)) (ε (f, 1))
      have h3 := min_le_right (ε (f, 0)) (ε (f, 1))
      fin_cases i <;> simp <;> linarith
    have hC : IsCompact (⋃ f : F, (fun x => j (mk side f x)) ''
        {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)}) :=
      isCompact_iUnion fun f => (hcomp f).image (hj.continuous.comp (continuous_mk side f))
    have hpC : p ∉ ⋃ f : F, (fun x => j (mk side f x)) ''
        {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)} := by
      intro h
      obtain ⟨f, x, -, hx⟩ := mem_iUnion.1 h
      have : p ∈ range j := ⟨_, hx⟩
      rw [hr] at this
      exact this hp
    have hnhds : (⋂ q, W q) ∩ (⋃ f : F, (fun x => j (mk side f x)) ''
        {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i)})ᶜ ∈ 𝓝 p :=
      inter_mem (iInter_mem.2 hW) (hC.isClosed.isOpen_compl.mem_nhds hpC)
    obtain ⟨_, ⟨z, rfl⟩, hzW, hzC⟩ := hd.inter_nhds_nonempty hnhds
    obtain ⟨f, x, rfl⟩ := exists_rep z
    have hx : ¬ ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - ε (f, i) := fun hx =>
      hzC (mem_iUnion.2 ⟨f, x, hx, rfl⟩)
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact hεW (f, i) x hi (mem_iInter.1 hzW (f, i))
  -- corners with the same end are glued
  have hI : ∀ p q, c p = c q → Relation.EqvGen (CornerGlued side) p q := by
    let cbar : Quot (CornerGlued side) → P :=
      Quot.lift (fun q => (⟨c q, hcP q⟩ : P)) fun a b h => Subtype.ext (hCG a b h)
    have hsurjc : Surjective cbar := by
      rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := hS p hp
      exact ⟨Quot.mk _ q, Subtype.ext hq⟩
    have hcard' : Nat.card (Quot (CornerGlued side)) ≤ Nat.card P := by
      rwa [Nat.card_coe_set_eq]
    have hbij := hsurjc.bijective_of_nat_card_le hcard'
    intro p q hpq
    exact Quot.eqvGen_exact (hbij.1 (Subtype.ext hpq))
  have hIc : ∀ p q : F × Fin 3, Relation.EqvGen (CornerGlued side) p q →
      Relation.EqvGen (ClosedSideGlued side) ⟨p.1, triangleCorner p.2⟩
        ⟨q.1, triangleCorner q.2⟩ := by
    intro p q h
    induction h with
    | rel a b hab => exact Relation.EqvGen.rel _ _ hab.closedSideGlued
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
  -- the characteristic maps of the closed triangles
  let φ : F → stdSimplex ℝ (Fin 3) → K := fun f x =>
    if h : ∃ i, (x : Fin 3 → ℝ) i = 1 then c (f, h.choose) else j (mk side f (ofSimplex x h))
  have hφc : ∀ f i, φ f (triangleCorner i) = c (f, i) := by
    intro f i
    have h : ∃ i', (triangleCorner i : Fin 3 → ℝ) i' = 1 := ⟨i, triangleCorner_apply_self i⟩
    have hi : h.choose = i := by
      by_contra hne
      have := h.choose_spec
      rw [triangleCorner_apply_of_ne hne] at this
      exact zero_ne_one this
    simp only [φ, dif_pos h, hi]
  have hφn : ∀ f (x : stdSimplex ℝ (Fin 3)) (h : ¬ ∃ i, (x : Fin 3 → ℝ) i = 1),
      φ f x = j (mk side f (ofSimplex x h)) := fun f x h => dif_neg h
  have hφs : ∀ f (x : idealTriangle), φ f (toSimplex x) = j (mk side f x) := fun f x =>
    hφn f (toSimplex x) (not_exists_toSimplex_eq_one x)
  have hφcont : ∀ f, Continuous (φ f) := by
    intro f
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : ∃ i, (x : Fin 3 → ℝ) i = 1
    · obtain ⟨i, hi⟩ := hx
      obtain rfl := eq_triangleCorner hi
      refine continuousWithinAt_compl_self.1 ?_
      intro W hW
      rw [hφc] at hW
      obtain ⟨ε, hε, hεW⟩ := hcε (f, i) W hW
      have hopen : IsOpen {x : stdSimplex ℝ (Fin 3) |
          1 - min ε (1 / 2) < (x : Fin 3 → ℝ) i} :=
        isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
      have hmem : triangleCorner i ∈ {x : stdSimplex ℝ (Fin 3) |
          1 - min ε (1 / 2) < (x : Fin 3 → ℝ) i} := by
        change 1 - min ε (1 / 2) < (triangleCorner i : Fin 3 → ℝ) i
        rw [triangleCorner_apply_self]
        have := lt_min hε (by norm_num : (0 : ℝ) < 1 / 2)
        linarith
      refine mem_map.2 (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds
        (hopen.mem_nhds hmem)) self_mem_nhdsWithin) ?_)
      rintro x ⟨hx1, hx2⟩
      have hx1' : 1 - min ε (1 / 2) < (x : Fin 3 → ℝ) i := hx1
      have hnc : ¬ ∃ i', (x : Fin 3 → ℝ) i' = 1 := by
        rintro ⟨i', hi'⟩
        obtain rfl := eq_triangleCorner hi'
        by_cases hii : i = i'
        · exact hx2 (by rw [hii]; rfl)
        · rw [triangleCorner_apply_of_ne hii] at hx1'
          have := min_le_right ε (1 / 2)
          linarith
      change φ f x ∈ W
      rw [hφn f x hnc]
      refine hεW (ofSimplex x hnc) ?_
      have := min_le_left ε (1 / 2)
      change 1 - ε < (x : Fin 3 → ℝ) i
      linarith
    · have hx' : x = toSimplex (ofSimplex x hx) := rfl
      rw [hx']
      refine (isOpenEmbedding_toSimplex.continuousAt_iff).1 ?_
      have : φ f ∘ toSimplex = fun y => j (mk side f y) := funext (hφs f)
      rw [this]
      exact (hj.continuous.comp (continuous_mk side f)).continuousAt
  have hcover : ∀ s : K, ∃ f x, φ f x = s := by
    intro s
    by_cases hsP : s ∈ P
    · obtain ⟨q, hq⟩ := hS s hsP
      exact ⟨q.1, triangleCorner q.2, (hφc _ _).trans hq⟩
    · have : s ∈ range j := by rw [hr]; exact hsP
      obtain ⟨z, rfl⟩ := this
      obtain ⟨f, x, rfl⟩ := exists_rep z
      exact ⟨f, toSimplex x, hφs f x⟩
  have hglue : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), ClosedSideGlued side p q →
      φ p.1 p.2 = φ q.1 q.2 := by
    rintro ⟨f, x⟩ ⟨g, y⟩ h
    by_cases hx : ∃ i, (x : Fin 3 → ℝ) i = 1
    · obtain ⟨b, hb⟩ := h.exists_eq_one_iff.1 hx
      obtain ⟨a, ha⟩ := hx
      obtain rfl := eq_triangleCorner ha
      obtain rfl := eq_triangleCorner hb
      change φ f (triangleCorner a) = φ g (triangleCorner b)
      rw [hφc, hφc]
      obtain ⟨k, l, hne, hside, hp0, hq0, h1, h2⟩ := h
      have key3 : ∀ a k : Fin 3, a ≠ k + 2 → a = k ∨ a = k + 1 := by decide
      have hak : a = k ∨ a = k + 1 := by
        have h' : a ≠ k + 2 := by
          intro e
          have h0 : (triangleCorner a : Fin 3 → ℝ) (k + 2) = 0 := hp0
          rw [e, triangleCorner_apply_self] at h0
          exact one_ne_zero h0
        exact key3 a k h'
      rcases hak with rfl | rfl
      · have h2' : (triangleCorner b : Fin 3 → ℝ) (l + 1) = (triangleCorner a : Fin 3 → ℝ) a :=
          h2
        rw [triangleCorner_apply_self] at h2'
        have hbl : b = l + 1 := by
          by_contra hbl
          rw [triangleCorner_apply_of_ne (Ne.symm hbl)] at h2'
          exact zero_ne_one h2'
        rw [hbl]
        exact hG f g a l hne hside
      · have h1' : (triangleCorner b : Fin 3 → ℝ) l =
            (triangleCorner (k + 1) : Fin 3 → ℝ) (k + 1) := h1
        rw [triangleCorner_apply_self] at h1'
        have hbl : b = l := by
          by_contra hbl
          rw [triangleCorner_apply_of_ne (Ne.symm hbl)] at h1'
          exact zero_ne_one h1'
        rw [hbl]
        exact (hG g f l k (Ne.symm hne) hside.symm).symm
    · have hy : ¬ ∃ i, (y : Fin 3 → ℝ) i = 1 := fun hy => hx (h.exists_eq_one_iff.2 hy)
      change φ f x = φ g y
      rw [hφn f x hx, hφn g y hy]
      exact congrArg j (mk_eq_mk_of_glued h)
  have hinj : ∀ p q : (_ : F) × stdSimplex ℝ (Fin 3), φ p.1 p.2 = φ q.1 q.2 →
      Relation.EqvGen (ClosedSideGlued side) p q := by
    rintro ⟨f, x⟩ ⟨g, y⟩ h
    change φ f x = φ g y at h
    by_cases hx : ∃ i, (x : Fin 3 → ℝ) i = 1 <;> by_cases hy : ∃ i, (y : Fin 3 → ℝ) i = 1
    · obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      obtain rfl := eq_triangleCorner ha
      obtain rfl := eq_triangleCorner hb
      rw [hφc, hφc] at h
      exact hIc (f, a) (g, b) (hI _ _ h)
    · obtain ⟨a, ha⟩ := hx
      obtain rfl := eq_triangleCorner ha
      rw [hφc, hφn g y hy] at h
      have h1 : c (f, a) ∈ range j := ⟨_, h.symm⟩
      rw [hr] at h1
      exact absurd (hcP _) h1
    · obtain ⟨b, hb⟩ := hy
      obtain rfl := eq_triangleCorner hb
      rw [hφc, hφn f x hx] at h
      have h1 : c (g, b) ∈ range j := ⟨_, h⟩
      rw [hr] at h1
      exact absurd (hcP _) h1
    · rw [hφn f x hx, hφn g y hy] at h
      exact Quot.eqvGen_exact (ClosedRealization.mk_toSimplex_eq_iff.2 (hj.injective h))
  have hPr : (range fun q : F × Fin 3 => φ q.1 (triangleCorner q.2)) = P := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      change φ q.1 (triangleCorner q.2) ∈ P
      rw [hφc]
      exact hcP _
    · intro hp
      obtain ⟨q, hq⟩ := hS p hp
      exact ⟨q, (hφc _ _).trans hq⟩
  exact ⟨PuncturedIdealTriangulation.ofFaceMaps side hsurj hs φ hφcont hcover hglue hinj hPr, rfl,
    fun f x => hφs f x⟩

end Topological

end IdealRealization

end Surface
