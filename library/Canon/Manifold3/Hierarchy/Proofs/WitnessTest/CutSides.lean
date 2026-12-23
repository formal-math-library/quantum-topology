/-
The sides of a cut list sorted by the boundary before the cut.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Manifold3.Hierarchy.Proofs.First.CutPieces
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.CutBoundary
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.SideSurfaces
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.Sides
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces

/-!
# The boundary of a cut list

The boundary of a manifold cut along a collared surface is the old boundary off the band and the
two ends of the band.  In a cut list the old sides fill the first part and the new sides the
second, and the two meet on marked lines only.  The open triangles of the old sides are
contractible, so the boundary without the marked lines is injective on fundamental groups when
the open ends are.

## Main results

* `NormalSurfaces.Haken.Hierarchy.mem_manifoldBoundary_band_compl`;
* `NormalSurfaces.Haken.Hierarchy.sides_of_markedPart`,
  `isPi1Injective_openRim_of_markedPart`;
* `NormalSurfaces.Haken.Hierarchy.exists_cutSides`.
-/

open Set Function Topology NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

section Band

variable {M : Type} [TopologicalSpace M] (C : Canon.TwoSidedCut M)

/-- The closed band and the two ends are closed. -/
theorem isClosed_collar_image [T2Space M] {I : Set ℝ} (hI : IsCompact I) :
    IsClosed (C.collar '' (univ ×ˢ I)) := by
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  exact ((isCompact_univ.prod hI).image C.isOpenEmbedding.continuous).isClosed

/-- **The boundary of what an open band leaves** is the old boundary and the two ends. -/
theorem mem_manifoldBoundary_band_compl (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (y : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) :
    y ∈ Canon.manifoldBoundary 3 ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ ↔
      (y : M) ∈ Canon.manifoldBoundary 3 M ∨ (y : M) ∈ C.collar '' (univ ×ˢ {-1, 1}) := by
  have := hM.t2Space
  by_cases hy : (y : M) ∈ C.collar '' (univ ×ˢ {-1, 1})
  · refine iff_of_true (fun hint => ?_) (Or.inr hy)
    refine closure_compl.subset ?_ (mem_interior_of_mem_manifoldInterior hM hint)
    rw [compl_compl]
    refine image_closure_subset_closure_image C.isOpenEmbedding.continuous (image_mono ?_ hy)
    rw [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)]
    exact prod_mono_right (insert_subset (by norm_num) (by norm_num))
  · have hO : (C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ ⊆ (C.collar '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ :=
      compl_subset_compl.2 (image_mono (prod_mono_right Ioo_subset_Icc_self))
    have hyO : (y : M) ∈ (C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := by
      rintro ⟨⟨s, t⟩, ⟨-, ht⟩, e⟩
      by_cases h1 : t = -1 ∨ t = 1
      · exact hy ⟨(s, t), ⟨trivial, h1⟩, e⟩
      · rw [not_or] at h1
        exact y.2 ⟨(s, t), ⟨trivial, ht.1.lt_of_ne' h1.1, ht.2.lt_of_ne h1.2⟩, e⟩
    have hopen := (isClosed_collar_image C (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).isOpen_compl
    have hi : IsOpenEmbedding (Set.inclusion hO) :=
      IsOpenEmbedding.inclusion hO (hopen.preimage continuous_subtype_val)
    rw [show y = Set.inclusion hO ⟨(y : M), hyO⟩ from rfl,
      Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hi,
      ← Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hopen.isOpenEmbedding_subtypeVal]
    exact ⟨Or.inl, fun h => h.resolve_right hy⟩

/-- The old boundary off the band is the closure of its part off the ends. -/
theorem subset_closure_boundary_sdiff_ends (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    {z : M} (hz : z ∈ Canon.manifoldBoundary 3 M)
    (hzZ : z ∈ (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) :
    z ∈ closure ((Canon.manifoldBoundary 3 M ∩ (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ) \
      C.collar '' (univ ×ˢ {-1, 1})) := by
  by_cases hy : z ∈ C.collar '' (univ ×ˢ {-1, 1})
  swap
  · exact subset_closure ⟨⟨hz, hzZ⟩, hy⟩
  obtain ⟨⟨s, σ⟩, ⟨-, hσ⟩, rfl⟩ := hy
  have hlim : Filter.Tendsto (fun δ : ℝ => C.collar (s, σ * (1 + δ))) (𝓝[>] 0)
      (𝓝 (C.collar (s, σ))) :=
    ((C.isOpenEmbedding.continuous.comp
      (by fun_prop : Continuous fun δ : ℝ => (s, σ * (1 + δ)))).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) =>
    ⟨⟨(collar_mem_boundary_iff C hS s _).2 ((collar_mem_boundary_iff C hS s σ).1 hz), ?_⟩, ?_⟩)
  all_goals
    rintro ⟨p, ⟨-, hp⟩, e⟩
    rw [C.isOpenEmbedding.injective e] at hp
  · rcases hσ with rfl | rfl <;> linarith [hp.1, hp.2]
  · rcases hσ with rfl | rfl <;> rcases hp with hp | hp <;> simp at hp <;> linarith

/-- The ends are the closure of their parts off the old boundary. -/
theorem subset_closure_ends_sdiff_boundary (hM : Canon.IsTopologicalManifoldWithBoundary 3 M)
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface) {z : M}
    (hz : z ∈ C.collar '' (univ ×ˢ {-1, 1})) :
    z ∈ closure (C.collar '' (univ ×ˢ {-1, 1}) \ Canon.manifoldBoundary 3 M) := by
  obtain ⟨⟨s, σ⟩, hσ, rfl⟩ := hz
  refine mem_closure_iff.2 fun O hO hsO => ?_
  let W : Set C.surface := (fun s' => C.collar (s', σ)) ⁻¹' O
  have hW : IsOpen W := hO.preimage (C.isOpenEmbedding.continuous.comp (by fun_prop))
  obtain ⟨_, ⟨⟨s', t⟩, ⟨hs', -⟩, rfl⟩, hint⟩ := hM.dense_manifoldInterior.inter_open_nonempty
    (C.collar '' (W ×ˢ univ)) (C.isOpenEmbedding.isOpenMap _ (hW.prod isOpen_univ))
    ⟨_, (s, σ), ⟨hsO, trivial⟩, rfl⟩
  exact ⟨_, hs', ⟨(s', σ), ⟨trivial, hσ.2⟩, rfl⟩, fun hb =>
    (collar_mem_boundary_iff C hS s' t).2 ((collar_mem_boundary_iff C hS s' σ).1 hb) hint⟩

end Band

variable {c : ℕ × List (List ℕ)}

/-- The space of listed members as the points with weights in one member. -/
theorem mem_tetrahedraSpace_members {L : List (List ℕ)} (p : tetrahedraSpace c) :
    (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (c.1, L) ↔
      ∃ u ∈ L, ∀ i : Fin (c.1 + 1), (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → (i : ℕ) ∈ u := by
  have hstd : (p : Fin (c.1 + 1) → ℝ) ∈ stdSimplex ℝ (Fin (c.1 + 1)) := by
    obtain ⟨l, -, hp⟩ := mem_iUnion₂.1 p.2
    exact hp.1
  constructor
  · intro h
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.1 h
    exact ⟨u, hu, fun i hi => by_contra fun hn =>
      hi (hpu.2 i fun hf => hn (Finset.mem_filter.1 hf).2)⟩
  · rintro ⟨u, hu, h⟩
    exact mem_iUnion₂.2 ⟨u, hu, hstd, fun i hi => by_contra fun hne =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h i hne⟩)⟩

/-- The space of listed members is closed. -/
theorem isClosed_tetrahedraSpace_members (L : List (List ℕ)) :
    IsClosed (tetrahedraSpace (c.1, L)) :=
  L.finite_toSet.isClosed_biUnion fun _ _ => AbstractSimplicialComplex.isClosed_closedFace _

/-- Beside a point of a side are points with weights on exactly the labels of the side. -/
theorem exists_support_eq_side (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    {a b e : Fin (c.1 + 1)} (hs : isSide c a b e = true) {p : tetrahedraSpace c}
    (hp : ∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → i = a ∨ i = b ∨ i = e)
    {W : Set (tetrahedraSpace c)} (hW : W ∈ 𝓝 p) :
    ∃ q ∈ W, q ∈ TopManifold.boundary 3 (tetrahedraSpace c) ∧
      ∀ i, (q : Fin (c.1 + 1) → ℝ) i ≠ 0 ↔ i = a ∨ i = b ∨ i = e := by
  classical
  set u : Finset (Fin (c.1 + 1)) := {a, b, e}
  set x := (p : Fin (c.1 + 1) → ℝ)
  have hu : ∀ i, i ∈ u ↔ i = a ∨ i = b ∨ i = e := fun i => by simp [u]
  obtain ⟨O, hO, hOW⟩ := mem_nhds_subtype _ p W |>.1 hW
  have hx : x ∈ stdSimplex ℝ (Fin (c.1 + 1)) := by
    obtain ⟨l, -, hp⟩ := mem_iUnion₂.1 p.2
    exact hp.1
  have hcard : (0 : ℝ) < u.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, (hu a).2 (Or.inl rfl)⟩)
  let m : Fin (c.1 + 1) → ℝ := fun i => if i ∈ u then (u.card : ℝ)⁻¹ else 0
  have hm : m ∈ stdSimplex ℝ (Fin (c.1 + 1)) := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [m]
      split_ifs <;> positivity
    · simp [m, Finset.sum_ite_mem, hcard.ne']
  have hlim : Filter.Tendsto (fun ε : ℝ => (1 - ε) • x + ε • m) (𝓝[>] 0) (𝓝 x) :=
    ((by fun_prop : Continuous fun ε : ℝ => (1 - ε) • x + ε • m).tendsto' 0 x
      (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hεO, hε0, hε1⟩ :=
    ((hlim.eventually hO).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set z := (1 - ε) • x + ε • m with hz
  have hsupp : ∀ i, z i ≠ 0 ↔ i ∈ u := fun i => by
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, m]
    by_cases hi : i ∈ u
    · refine iff_of_true (ne_of_gt ?_) hi
      have := mul_nonneg (sub_nonneg.2 hε1.le) (hx.1 i)
      have := mul_pos hε0 (inv_pos.2 hcard)
      simp only [if_pos hi]
      linarith
    · simp [hi, not_not.1 fun hne => hi ((hu i).2 (hp i hne))]
  have hzs : z ∈ Subtype.val '' TopManifold.boundary 3 (tetrahedraSpace c) := by
    rw [image_boundary_eq_sideSpace hM, space_spanComplex, mem_iUnion₂]
    exact ⟨u, Finset.mem_coe.2 (mem_boundaryTriangles_quadSets.2 ⟨a, b, e, hs, rfl⟩),
      convex_stdSimplex ℝ _ hx hm (sub_nonneg.2 hε1.le) hε0.le (sub_add_cancel 1 ε),
      fun i hi => not_not.1 fun hne => hi ((hsupp i).1 hne)⟩
  obtain ⟨q, hq, e⟩ := hzs
  exact ⟨q, hOW (show (q : Fin (c.1 + 1) → ℝ) ∈ O from e ▸ hεO), hq,
    fun i => by rw [e, hsupp, hu]⟩

/-- Marked pairs may be turned and doubled. -/
theorem pair_mem_cutBoundaryPairs {d : ℕ × List (List ℕ)} {l : List ℕ} {u v a b : ℕ}
    (h : (u, v) ∈ cutBoundaryPairs d l) (ha : a = u ∨ a = v) (hb : b = u ∨ b = v) :
    (a, b) ∈ cutBoundaryPairs d l := by
  obtain ⟨⟨hu, hv⟩, hside⟩ := mem_cutBoundaryPairs.1 h
  obtain ⟨i, j, k, hs, hkeys⟩ := inSomeSide_iff.1 hside
  refine mem_cutBoundaryPairs.2 ⟨⟨?_, ?_⟩, inSomeSide_iff.2
    ⟨i, j, k, hs, fun key hk => hkeys key ?_⟩⟩
  · rcases ha with rfl | rfl <;> assumption
  · rcases hb with rfl | rfl <;> assumption
  · rw [List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · rcases ha with rfl | rfl
      exacts [Or.inl hk, Or.inr hk]
    · rcases hb with rfl | rfl
      exacts [Or.inl hk, Or.inr hk]

/-- The points with weight where a given point has weight form an open set. -/
theorem isOpen_setOf_support_subset (p : tetrahedraSpace c) : IsOpen {q : tetrahedraSpace c |
    ∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → (q : Fin (c.1 + 1) → ℝ) i ≠ 0} := by
  have : {q : tetrahedraSpace c |
      ∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → (q : Fin (c.1 + 1) → ℝ) i ≠ 0} =
      ⋂ i : {i // (p : Fin (c.1 + 1) → ℝ) i ≠ 0}, {q : tetrahedraSpace c |
        (q : Fin (c.1 + 1) → ℝ) i ≠ 0} := by ext; simp
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply i.1).comp continuous_subtype_val) continuous_const

/-- A boundary point has no more weights than three. -/
theorem support_subset_of_mem_boundary
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {p q : tetrahedraSpace c}
    (hp : 2 < (Finset.univ.filter fun i : Fin (c.1 + 1) => (p : Fin (c.1 + 1) → ℝ) i ≠ 0).card)
    (hq : q ∈ TopManifold.boundary 3 (tetrahedraSpace c))
    (hpq : ∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → (q : Fin (c.1 + 1) → ℝ) i ≠ 0) :
    support (q : Fin (c.1 + 1) → ℝ) ⊆ support (p : Fin (c.1 + 1) → ℝ) := by
  classical
  intro i hi
  obtain ⟨a, b, e, -, hqs⟩ := (mem_boundary_tetrahedraSpace_iff hM q).1 hq
  have := Finset.eq_of_subset_of_card_le (s := Finset.univ.filter fun i : Fin (c.1 + 1) =>
      (p : Fin (c.1 + 1) → ℝ) i ≠ 0) (t := {a, b, e}) (fun j hj => by
    simpa using hqs j (hpq j (Finset.mem_filter.1 hj).2)) (Finset.card_le_three.trans hp)
  exact (Finset.mem_filter.1 (this.symm ▸ (by simpa using hqs i hi) :
    i ∈ Finset.univ.filter fun i : Fin (c.1 + 1) => (p : Fin (c.1 + 1) → ℝ) i ≠ 0)).2

/-- **The rim off the lines is injective on fundamental groups when its part off a marked part
is**: the rest consists of open triangles. -/
theorem isPi1Injective_openRim_of_markedPart
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {z : List (ℕ × ℕ)}
    {O N : Set (tetrahedraSpace c)}
    (hlines : ∀ p : tetrahedraSpace c, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z ↔
      p ∈ O ∧ (Finset.univ.filter fun a : Fin (c.1 + 1) =>
        (p : Fin (c.1 + 1) → ℝ) a ≠ 0).card ≤ 2)
    (hdown : ∀ p q : tetrahedraSpace c, support (q : Fin (c.1 + 1) → ℝ) ⊆
      support (p : Fin (c.1 + 1) → ℝ) → p ∈ O → q ∈ O)
    (hmeet : ∀ p ∈ O ∩ N, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z)
    (hOc : IsClosed O) (hNc : IsClosed N)
    (hcover : TopManifold.boundary 3 (tetrahedraSpace c) = O ∪ N)
    (hinj : Manifold3.IsPi1Injective (N \ O)) : Manifold3.IsPi1Injective (openRim c z) := by
  classical
  have hrim : ∀ q, q ∈ openRim c z ↔
      q ∈ O ∪ N ∧ (q : Fin (c.1 + 1) → ℝ) ∉ avoidedLines _ z := fun q => by
    rw [openRim, ← hM.boundary_eq_other, hcover]
    rfl
  refine TorusUniqueness.isPi1Injective_of_forall_isClopen fun x hx => ?_
  obtain ⟨hxb, hxz⟩ := (hrim x).1 hx
  by_cases hxO : x ∈ O
  swap
  · refine ⟨N \ O, fun q hq => (hrim q).2 ⟨Or.inr hq.1, fun h => hq.2 ((hlines q).1 h).1⟩,
      ⟨?_, ?_⟩, ⟨hxb.resolve_left hxO, hxO⟩, hinj⟩
    · have : (Subtype.val ⁻¹' (N \ O) : Set (openRim c z)) = Subtype.val ⁻¹' N := Set.ext fun q =>
        ⟨And.left, fun h => ⟨h, fun hO => ((hrim q).1 q.2).2 (hmeet q ⟨hO, h⟩)⟩⟩
      rw [this]
      exact hNc.preimage continuous_subtype_val
    · have : (Subtype.val ⁻¹' (N \ O) : Set (openRim c z)) = Subtype.val ⁻¹' Oᶜ := Set.ext fun q =>
        ⟨And.right, fun h => ⟨((hrim q).1 q.2).1.resolve_left h, h⟩⟩
      rw [this]
      exact hOc.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨a, b, e, hs, hxs⟩ := (mem_boundary_tetrahedraSpace_iff hM x).1 (hcover ▸ hxb)
  have hcard : 2 < (Finset.univ.filter fun i : Fin (c.1 + 1) =>
      (x : Fin (c.1 + 1) → ℝ) i ≠ 0).card := not_le.1 fun h => hxz ((hlines x).2 ⟨hxO, h⟩)
  let L : Set (tetrahedraSpace c) :=
    {q | ∀ i, (q : Fin (c.1 + 1) → ℝ) i ≠ 0 ↔ (x : Fin (c.1 + 1) → ℝ) i ≠ 0}
  have hLrim : L ⊆ openRim c z := fun q hq => (hrim q).2
    ⟨Or.inl (hdown x q (fun i hi => (hq i).1 hi) hxO), fun h => by
      have := ((hlines q).1 h).2
      rw [Finset.filter_congr fun i _ => hq i] at this
      omega⟩
  refine ⟨L, hLrim, ⟨?_, ?_⟩, fun i => Iff.rfl, ?_⟩
  · have : (Subtype.val ⁻¹' L : Set (openRim c z)) = Subtype.val ⁻¹'
        ⋂ i : {i // (x : Fin (c.1 + 1) → ℝ) i = 0},
          {q : tetrahedraSpace c | (q : Fin (c.1 + 1) → ℝ) i = 0} := by
      ext ⟨q, hq⟩
      simp only [mem_preimage, mem_iInter, mem_ofPred_eq, Subtype.forall, L]
      refine ⟨fun h i hi => not_not.1 fun hn => (h i).1 hn hi, fun h => ?_⟩
      have hsub : support (q : Fin (c.1 + 1) → ℝ) ⊆ support (x : Fin (c.1 + 1) → ℝ) :=
        fun i hi hxi => hi (h i hxi)
      have hq3 := not_le.1 fun hle =>
        ((hrim q).1 hq).2 ((hlines q).2 ⟨hdown x q hsub hxO, hle⟩)
      exact fun i => ⟨fun hi => hsub hi,
        fun hi => support_subset_of_mem_boundary hM hq3 (hcover ▸ hxb) (fun j hj => hsub hj) hi⟩
    rw [this]
    exact (isClosed_iInter fun i => isClosed_eq
      ((continuous_apply i.1).comp continuous_subtype_val) continuous_const).preimage
        continuous_subtype_val
  · have : (Subtype.val ⁻¹' L : Set (openRim c z)) = Subtype.val ⁻¹' {q : tetrahedraSpace c |
        ∀ i, (x : Fin (c.1 + 1) → ℝ) i ≠ 0 → (q : Fin (c.1 + 1) → ℝ) i ≠ 0} := by
      ext ⟨q, hq⟩
      simp only [mem_preimage, mem_ofPred_eq, L]
      exact ⟨fun h i => (h i).2, fun h i => ⟨fun hi =>
        support_subset_of_mem_boundary hM hcard (hcover ▸ ((hrim q).1 hq).1) h hi, h i⟩⟩
    rw [this]
    exact (isOpen_setOf_support_subset x).preimage continuous_subtype_val
  · let T : Set (Fin (c.1 + 1) → ℝ) :=
      {y | y ∈ stdSimplex ℝ (Fin (c.1 + 1)) ∧ ∀ i, y i ≠ 0 ↔ (x : Fin (c.1 + 1) → ℝ) i ≠ 0}
    have hTL : Subtype.val '' L = T := by
      refine subset_antisymm ?_ fun y hy => ?_
      · rintro _ ⟨q, hq, rfl⟩
        obtain ⟨l, -, hql⟩ := mem_iUnion₂.1 q.2
        exact ⟨hql.1, hq⟩
      · have hmem : y ∈ Subtype.val '' TopManifold.boundary 3 (tetrahedraSpace c) := by
          rw [image_boundary_eq_sideSpace hM, space_spanComplex, mem_iUnion₂]
          exact ⟨{a, b, e}, Finset.mem_coe.2
            (mem_boundaryTriangles_quadSets.2 ⟨a, b, e, hs, rfl⟩), hy.1, fun i hi =>
              not_not.1 fun hne => hi (by simpa using hxs i ((hy.2 i).1 hne))⟩
        obtain ⟨q, -, rfl⟩ := hmem
        exact ⟨q, hy.2, rfl⟩
    have hconv : Convex ℝ T := by
      refine convex_iff_forall_pos.2 fun u hu v hv s t hs ht hst =>
        ⟨convex_stdSimplex ℝ _ hu.1 hv.1 hs.le ht.le hst, fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : (x : Fin (c.1 + 1) → ℝ) i = 0
      · simp [hi, not_not.1 fun h => (hu.2 i).1 h hi, not_not.1 fun h => (hv.2 i).1 h hi]
      · have h1 := (hu.1.1 i).lt_of_ne' ((hu.2 i).2 hi)
        have h2 := (hv.1.1 i).lt_of_ne' ((hv.2 i).2 hi)
        exact iff_of_true (by positivity) hi
    have hne : (Subtype.val '' L).Nonempty := ⟨_, x, fun i => Iff.rfl, rfl⟩
    have := (hTL ▸ hconv : Convex ℝ (Subtype.val '' L)).contractibleSpace hne
    have := (IsEmbedding.subtypeVal.homeomorphImage L).contractibleSpace
    exact Canon.IsPi1Injective.of_simplyConnected

/-- A marked part marks all pairs of weighted labels of its points. -/
theorem pair_mem_of_mem_markedPart {z : List (ℕ × ℕ)}
    (hpair : ∀ {u v a b : ℕ}, (u, v) ∈ z → a = u ∨ a = v → b = u ∨ b = v → (a, b) ∈ z)
    {O : Set (tetrahedraSpace c)}
    (hlines : ∀ p : tetrahedraSpace c, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z ↔
      p ∈ O ∧ (Finset.univ.filter fun a : Fin (c.1 + 1) =>
        (p : Fin (c.1 + 1) → ℝ) a ≠ 0).card ≤ 2)
    (hdown : ∀ p q : tetrahedraSpace c, support (q : Fin (c.1 + 1) → ℝ) ⊆
      support (p : Fin (c.1 + 1) → ℝ) → p ∈ O → q ∈ O)
    {p : tetrahedraSpace c} (hp : p ∈ O) {a b : Fin (c.1 + 1)}
    (ha : (p : Fin (c.1 + 1) → ℝ) a ≠ 0) (hb : (p : Fin (c.1 + 1) → ℝ) b ≠ 0) :
    ((a : ℕ), (b : ℕ)) ∈ z := by
  classical
  obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 p.2
  let m : Fin (c.1 + 1) → ℝ := (2⁻¹ : ℝ) • Pi.single a 1 + (2⁻¹ : ℝ) • Pi.single b 1
  have hm : m ∈ AbstractSimplicialComplex.closedFace
      (Finset.univ.filter fun v : Fin (c.1 + 1) => (v : ℕ) ∈ l) :=
    AbstractSimplicialComplex.convex_closedFace _
      (AbstractSimplicialComplex.single_mem_closedFace
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hpl ha))
      (AbstractSimplicialComplex.single_mem_closedFace
        (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hpl hb))
      (by norm_num) (by norm_num) (by norm_num)
  let q : tetrahedraSpace c := ⟨m, mem_iUnion₂.2 ⟨l, hl, hm⟩⟩
  have hq : ∀ i, m i ≠ 0 → i = a ∨ i = b := fun i hi => by
    by_contra hn
    rw [not_or] at hn
    exact hi (by simp [m, Pi.single_eq_of_ne hn.1, Pi.single_eq_of_ne hn.2])
  have hma : m a ≠ 0 ∧ m b ≠ 0 := by
    by_cases h : a = b <;> simp [m, h, eq_comm]; norm_num
  obtain ⟨⟨u, v⟩, huv, hsupp⟩ := (hlines q).2 ⟨hdown p q (fun i hi => by
    rcases hq i hi with rfl | rfl <;> assumption) hp, (Finset.card_le_card (t := {a, b})
    fun i hi => by simpa using hq i (Finset.mem_filter.1 hi).2).trans Finset.card_le_two⟩
  exact hpair huv (hsupp a hma.1) (hsupp b hma.2)

/-- A point with weights on exactly three labels is in a marked part exactly when all their pairs
are marked. -/
theorem mem_iff_isMarkedMember {z : List (ℕ × ℕ)}
    (hpair : ∀ {u v a b : ℕ}, (u, v) ∈ z → a = u ∨ a = v → b = u ∨ b = v → (a, b) ∈ z)
    {O : Set (tetrahedraSpace c)}
    (hlines : ∀ p : tetrahedraSpace c, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z ↔
      p ∈ O ∧ (Finset.univ.filter fun a : Fin (c.1 + 1) =>
        (p : Fin (c.1 + 1) → ℝ) a ≠ 0).card ≤ 2)
    (hdown : ∀ p q : tetrahedraSpace c, support (q : Fin (c.1 + 1) → ℝ) ⊆
      support (p : Fin (c.1 + 1) → ℝ) → p ∈ O → q ∈ O)
    (hmark : ∀ p : tetrahedraSpace c, (∀ a b : Fin (c.1 + 1), (p : Fin (c.1 + 1) → ℝ) a ≠ 0 →
      (p : Fin (c.1 + 1) → ℝ) b ≠ 0 → ((a : ℕ), (b : ℕ)) ∈ z) → p ∈ O)
    {a b e : Fin (c.1 + 1)} (hlt : (a : ℕ) < b ∧ (b : ℕ) < e) {q : tetrahedraSpace c}
    (hq : ∀ i, (q : Fin (c.1 + 1) → ℝ) i ≠ 0 ↔ i = a ∨ i = b ∨ i = e) :
    q ∈ O ↔ isMarkedMember z [(a : ℕ), b, e] = true := by
  simp only [isMarkedMember, List.all_eq_true, Bool.or_eq_true, decide_eq_true_iff,
    List.any_eq_true, exists_eq_right]
  refine ⟨fun h i hi j hj => Or.inr ?_, fun h => hmark q fun i j hi hj => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      exact pair_mem_of_mem_markedPart hpair hlines hdown h ((hq _).2 (by simp))
        ((hq _).2 (by simp))
  · have hin : ∀ {i}, (q : Fin (c.1 + 1) → ℝ) i ≠ 0 → (i : ℕ) ∈ [(a : ℕ), b, e] := fun hi => by
      rcases (hq _).1 hi with rfl | rfl | rfl <;> simp
    by_cases hij : (i : ℕ) = j
    · obtain ⟨k, hk, hki⟩ : ∃ k, k ∈ [(a : ℕ), b, e] ∧ k ≠ i := by
        by_cases hia : (a : ℕ) = i
        · exact ⟨b, by simp, by omega⟩
        · exact ⟨a, by simp, hia⟩
      exact hpair ((h i (hin hi) k hk).resolve_left (fun h => hki h.symm)) (Or.inl rfl)
        (Or.inl hij.symm)
    · exact (h i (hin hi) j (hin hj)).resolve_left hij

/-- **Two closed parts of the boundary of a list, one told by marked pairs**, are filled by the
sides with all pairs marked and by the others. -/
theorem sides_of_markedPart {c : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c)) {z : List (ℕ × ℕ)}
    (hpair : ∀ {u v a b : ℕ}, (u, v) ∈ z → a = u ∨ a = v → b = u ∨ b = v → (a, b) ∈ z)
    {O N : Set (tetrahedraSpace c)}
    (hlines : ∀ p : tetrahedraSpace c, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z ↔
      p ∈ O ∧ (Finset.univ.filter fun a : Fin (c.1 + 1) =>
        (p : Fin (c.1 + 1) → ℝ) a ≠ 0).card ≤ 2)
    (hdown : ∀ p q : tetrahedraSpace c, support (q : Fin (c.1 + 1) → ℝ) ⊆
      support (p : Fin (c.1 + 1) → ℝ) → p ∈ O → q ∈ O)
    (hmark : ∀ p : tetrahedraSpace c, (∀ a b : Fin (c.1 + 1), (p : Fin (c.1 + 1) → ℝ) a ≠ 0 →
      (p : Fin (c.1 + 1) → ℝ) b ≠ 0 → ((a : ℕ), (b : ℕ)) ∈ z) → p ∈ O)
    (hOc : IsClosed O) (hNc : IsClosed N)
    (hcover : TopManifold.boundary 3 (tetrahedraSpace c) = O ∪ N)
    (hO : O ⊆ closure (O \ N)) (hN : N ⊆ closure (N \ O)) :
    (∀ p : tetrahedraSpace c,
        (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (oldSides c z) ↔ p ∈ O) ∧
      (∀ p : tetrahedraSpace c,
        (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (newSides c z) ↔ p ∈ N) ∧
      (∀ p ∈ O ∩ N, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z) ∧
      (Manifold3.IsPi1Injective (N \ O) → Manifold3.IsPi1Injective (openRim c z)) := by
  classical
  have hside : ∀ p ∈ O ∪ N, ∃ a b e : Fin (c.1 + 1), isSide c a b e = true ∧
      ∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → i = a ∨ i = b ∨ i = e := fun p hp =>
    (mem_boundary_tetrahedraSpace_iff hM p).1 (hcover ▸ hp)
  have hne : ∀ {a b e : Fin (c.1 + 1)}, isSide c a b e = true →
      (a : ℕ) < b ∧ (b : ℕ) < e := fun h => by
    simp only [isSide, Bool.and_eq_true, decide_eq_true_iff] at h
    exact ⟨h.1, h.2.1⟩
  have hOiff : ∀ {a b e : Fin (c.1 + 1)}, isSide c a b e = true → ∀ q : tetrahedraSpace c,
      (∀ i, (q : Fin (c.1 + 1) → ℝ) i ≠ 0 ↔ i = a ∨ i = b ∨ i = e) →
        (q ∈ O ↔ isMarkedMember z [(a : ℕ), b, e] = true) := fun hs q hq =>
    mem_iff_isMarkedMember hpair hlines hdown hmark (hne hs) hq
  have hold : ∀ {L : List (List ℕ)}, L ⊆ sideTriples c → ∀ p : tetrahedraSpace c,
      (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (c.1, L) → ∃ a b e : Fin (c.1 + 1),
        isSide c a b e = true ∧ [(a : ℕ), b, e] ∈ L ∧
          ∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → i = a ∨ i = b ∨ i = e := by
    intro L hL p hp
    obtain ⟨u, hu, hpu⟩ := (mem_tetrahedraSpace_members p).1 hp
    obtain ⟨a, b, e, ha, hb, he, hs, rfl⟩ := mem_sideTriples.1 (hL hu)
    exact ⟨⟨a, Nat.lt_succ_of_le ha⟩, ⟨b, Nat.lt_succ_of_le hb⟩, ⟨e, Nat.lt_succ_of_le he⟩, hs,
      hu, fun i hi => by simpa [Fin.ext_iff] using hpu i hi⟩
  have hput : ∀ {L : List (List ℕ)} {P : tetrahedraSpace c → Prop} {p : tetrahedraSpace c}
      {a b e : Fin (c.1 + 1)}, (∀ q, P q → [(a : ℕ), b, e] ∈ L) →
      (∀ i, (p : Fin (c.1 + 1) → ℝ) i ≠ 0 → i = a ∨ i = b ∨ i = e) → (∃ q, P q) →
        (p : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace (c.1, L) := by
    intro L P p a b e hL hp hP
    obtain ⟨q, hq⟩ := hP
    exact (mem_tetrahedraSpace_members p).2 ⟨_, hL q hq, fun i hi => by
      rcases hp i hi with rfl | rfl | rfl <;> simp⟩
  have htriple : ∀ {a b e : Fin (c.1 + 1)}, isSide c a b e = true →
      [(a : ℕ), b, e] ∈ sideTriples c := fun {a b e} hs =>
    mem_sideTriples.2 ⟨a, b, e, Nat.lt_succ_iff.1 a.isLt, Nat.lt_succ_iff.1 b.isLt,
      Nat.lt_succ_iff.1 e.isLt, hs, rfl⟩
  have hmeet : ∀ p ∈ O ∩ N, (p : Fin (c.1 + 1) → ℝ) ∈ avoidedLines _ z := by
    rintro p ⟨hpO, hpN⟩
    refine (hlines p).2 ⟨hpO, not_lt.1 fun hcard => ?_⟩
    obtain ⟨q, hq, hqN, hqO⟩ :=
      mem_closure_iff.1 (hN hpN) _ (isOpen_setOf_support_subset p) fun i hi => hi
    exact hqO (hdown p q
      (support_subset_of_mem_boundary hM hcard (hcover ▸ Or.inr hqN) hq) hpO)
  refine ⟨fun p => ⟨fun h => ?_, fun h => ?_⟩, fun p => ⟨fun h => ?_, fun h => ?_⟩, hmeet,
    fun hinj => isPi1Injective_openRim_of_markedPart hM hlines hdown hmeet hOc hNc hcover hinj⟩
  · obtain ⟨a, b, e, hs, hu, hp⟩ := hold (List.filter_subset_self _) p h
    obtain ⟨q, -, -, hq⟩ := exists_support_eq_side hM hs hp Filter.univ_mem
    exact hdown q p (fun i hi => (hq i).2 (hp i hi)) ((hOiff hs q hq).2 (List.mem_filter.1 hu).2)
  · refine (((isClosed_tetrahedraSpace_members _).preimage
      continuous_subtype_val).closure_subset_iff.2 ?_) (hO h)
    rintro q ⟨hqO, hqN⟩
    obtain ⟨a, b, e, hs, hq⟩ := hside q (Or.inl hqO)
    obtain ⟨r, hrN, hr, hrs⟩ := exists_support_eq_side hM hs hq (hNc.isOpen_compl.mem_nhds hqN)
    refine hput (P := fun r => r ∈ O ∧ ∀ i, (r : Fin (c.1 + 1) → ℝ) i ≠ 0 ↔ i = a ∨ i = b ∨ i = e)
      (fun r hr => List.mem_filter.2 ⟨htriple hs, (hOiff hs r hr.2).1 hr.1⟩) hq
      ⟨r, (hcover.subset hr).resolve_right hrN, hrs⟩
  · obtain ⟨a, b, e, hs, hu, hp⟩ := hold (List.filter_subset_self _) p h
    refine hNc.closure_subset (mem_closure_iff_nhds.2 fun W hW => ?_)
    obtain ⟨q, hqW, hqb, hq⟩ := exists_support_eq_side hM hs hp hW
    have hmk := (List.mem_filter.1 hu).2
    rw [Bool.not_eq_true'] at hmk
    exact ⟨q, hqW, (hcover.subset hqb).resolve_left fun hqO => by
      rw [(hOiff hs q hq).1 hqO] at hmk
      exact Bool.noConfusion hmk⟩
  · refine (((isClosed_tetrahedraSpace_members _).preimage
      continuous_subtype_val).closure_subset_iff.2 ?_) (hN h)
    rintro q ⟨hqN, hqO⟩
    obtain ⟨a, b, e, hs, hq⟩ := hside q (Or.inr hqN)
    obtain ⟨r, hrO, hr, hrs⟩ := exists_support_eq_side hM hs hq (hOc.isOpen_compl.mem_nhds hqO)
    refine hput (P := fun r => r ∉ O ∧ ∀ i, (r : Fin (c.1 + 1) → ℝ) i ≠ 0 ↔ i = a ∨ i = b ∨ i = e)
      (fun r hr => List.mem_filter.2 ⟨htriple hs, by
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        exact fun hm => hr.1 ((hOiff hs r hr.2).2 hm)⟩) hq ⟨r, hrO, hrs⟩

/-- **The boundary of a cut list, sorted by the marked pairs.** -/
theorem exists_cutSides {d : ℕ × List (List ℕ)}
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hcX : Canon.IsOrientableManifold 3 (tetrahedraSpace (cutList d (coordinateList y))))
    (C : Canon.TwoSidedCut (tetrahedraSpace d))
    (hS : TopManifold.IsProperSubmanifold 3 2 C.surface)
    (hCZ : Subtype.val '' (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ = cutComplement V y) :
    ∃ h : tetrahedraSpace (cutList d (coordinateList y)) ≃ₜ
        ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ,
      (∀ p : tetrahedraSpace (cutList d (coordinateList y)),
        (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ∈
            tetrahedraSpace (oldSides (cutList d (coordinateList y))
              (cutBoundaryPairs d (coordinateList y))) ↔
          (h p : tetrahedraSpace d) ∈ Canon.manifoldBoundary 3 (tetrahedraSpace d)) ∧
      (∀ p : tetrahedraSpace (cutList d (coordinateList y)),
        (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ∈
            tetrahedraSpace (newSides (cutList d (coordinateList y))
              (cutBoundaryPairs d (coordinateList y))) ↔
          (h p : tetrahedraSpace d) ∈ C.collar '' (univ ×ˢ {-1, 1})) ∧
      (Subtype.val ⁻¹' avoidedLines ((cutList d (coordinateList y)).1 + 1)
          (cutBoundaryPairs d (coordinateList y)) ⊆
        Canon.manifoldBoundary 3 (tetrahedraSpace (cutList d (coordinateList y)))) ∧
      (∀ p : tetrahedraSpace (cutList d (coordinateList y)),
        (h p : tetrahedraSpace d) ∈ Canon.manifoldBoundary 3 (tetrahedraSpace d) →
        (h p : tetrahedraSpace d) ∈ C.collar '' (univ ×ˢ {-1, 1}) →
        (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ∈ avoidedLines _
          (cutBoundaryPairs d (coordinateList y))) ∧
      (∀ p : tetrahedraSpace (cutList d (coordinateList y)),
        (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ∈ avoidedLines _
          (cutBoundaryPairs d (coordinateList y)) →
        (h p : tetrahedraSpace d) ∈ Canon.manifoldBoundary 3 (tetrahedraSpace d)) ∧
      (Manifold3.IsPi1Injective {q : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ |
          (q : tetrahedraSpace d) ∈ C.collar '' (univ ×ˢ {-1, 1}) \
            Canon.manifoldBoundary 3 (tetrahedraSpace d)} →
        Manifold3.IsPi1Injective (openRim (cutList d (coordinateList y))
          (cutBoundaryPairs d (coordinateList y)))) := by
  classical
  have hM := hX.1
  have := hM.t2Space
  have hcM := TopManifold.IsTopologicalManifold.ofOther hcX.1
  have hsub : cutComplement V y ⊆ tetrahedraSpace d := hCZ ▸ Subtype.coe_image_subset _ _
  obtain ⟨φ, h1, h2, h3⟩ :=
    exists_homeomorph_cutBoundaryPairs (TopManifold.IsTopologicalManifold.ofOther hM) hV hy hsub
  rw [TopManifold.boundary_eq_other_of_other hM] at h1 h2 h3
  have hpair : ∀ {u v a b : ℕ}, (u, v) ∈ cutBoundaryPairs d (coordinateList y) →
      a = u ∨ a = v → b = u ∨ b = v → (a, b) ∈ cutBoundaryPairs d (coordinateList y) :=
    pair_mem_cutBoundaryPairs
  generalize cutBoundaryPairs d (coordinateList y) = z at h1 h3 hpair ⊢
  let e : ↥(C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ ≃ₜ cutComplement V y :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hCZ)
  let h := φ.trans e.symm
  have hval : ∀ p, (h p : tetrahedraSpace d) = ⟨φ p, hsub (φ p).2⟩ := fun p =>
    Subtype.ext (congrArg Subtype.val (e.apply_symm_apply (φ p)) :)
  simp only [← hval] at h1 h2 h3
  let O : Set (tetrahedraSpace (cutList d (coordinateList y))) :=
    {p | (h p : tetrahedraSpace d) ∈ Canon.manifoldBoundary 3 (tetrahedraSpace d)}
  let N : Set (tetrahedraSpace (cutList d (coordinateList y))) :=
    {p | (h p : tetrahedraSpace d) ∈ C.collar '' (univ ×ˢ {-1, 1})}
  have hcont : Continuous fun p => (h p : tetrahedraSpace d) :=
    continuous_subtype_val.comp h.continuous
  have hclos : ∀ {A : Set (tetrahedraSpace d)} {p : tetrahedraSpace (cutList d (coordinateList y))},
      A ⊆ (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ → (h p : tetrahedraSpace d) ∈ closure A →
        p ∈ closure ((fun q => (h q : tetrahedraSpace d)) ⁻¹' A) := by
    intro A p hA hp
    show p ∈ closure (h ⁻¹' (Subtype.val ⁻¹' A))
    rw [← h.isOpenMap.preimage_closure_eq_closure_preimage h.continuous, mem_preimage,
      closure_subtype, image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
    exact hp
  have hends : C.collar '' (univ ×ˢ {-1, 1}) ⊆ (C.collar '' (univ ×ˢ Ioo (-1) 1))ᶜ := by
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨q', ⟨-, hq'⟩, e'⟩
    rw [C.isOpenEmbedding.injective e'] at hq'
    rcases hq with hq | (hq : q.2 = 1) <;> linarith [hq'.1, hq'.2]
  have hcover :
      TopManifold.boundary 3 (tetrahedraSpace (cutList d (coordinateList y))) = O ∪ N := by
    rw [hcM.boundary_eq_other]
    ext p
    rw [← h.injective.mem_set_image, Canon.image_manifoldBoundary h,
      mem_manifoldBoundary_band_compl C hM]
    rfl
  obtain ⟨hold, hnew, hmeet, hinj⟩ := sides_of_markedPart hcM hpair (O := O) (N := N)
    h1 h2 h3
    (Canon.isClosed_manifoldBoundary.preimage hcont)
    ((isClosed_collar_image C (Set.toFinite _).isCompact).preimage hcont) hcover
    (fun p hp => closure_mono (fun q hq => by exact ⟨hq.1.1, hq.2⟩)
      (hclos (sdiff_subset.trans inter_subset_right)
        (subset_closure_boundary_sdiff_ends C hS hp (h p).2)))
    (fun p hp => hclos (sdiff_subset.trans hends)
      (subset_closure_ends_sdiff_boundary C hM hS hp))
  refine ⟨h, hold, hnew, fun p hp => ?_, fun p hp hp' => hmeet p ⟨hp, hp'⟩,
    fun p hp => ((h1 p).1 hp).1, fun hC => hinj ?_⟩
  · exact hcM.boundary_eq_other ▸ hcover ▸ Or.inl ((h1 p).1 hp).1
  · refine Canon.IsPi1Injective.of_image h.isEmbedding ?_
    rw [show N \ O = h ⁻¹' {q | (q : tetrahedraSpace d) ∈ C.collar '' (univ ×ˢ {-1, 1}) \
      Canon.manifoldBoundary 3 (tetrahedraSpace d)} from rfl, h.image_preimage]
    exact hC

end NormalSurfaces.Haken.Hierarchy
