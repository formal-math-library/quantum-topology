import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.SplitSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Refine

/-!
# Cutting an embedded surface by planes

An embedded surface of triangles in space can be cut, by splitting edges, until none of its edges
crosses finitely many given planes. The new surface covers the old one, triangle by triangle and
boundary edge by boundary edge, and has the same Euler characteristic. If given simplices are
cut out by the planes, each triangle of the new surface meets each of them in the hull of some of
its own vertices.

## Main definitions

* `Canon.PLDisc.IsSurfaceRefinement`

## Main results

* `Canon.PLDisc.exists_isSurfaceRefinement_uncut`
* `Canon.PLDisc.exists_isSurfaceRefinement_convexHull_inter`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {T S : Finset (Finset E)}

/-- An embedded surface covering another one, triangle by triangle and boundary edge by boundary
edge. -/
structure IsSurfaceRefinement (S T : Finset (Finset E)) : Prop where
  isEmbedded : IsEmbedded S id
  isSurface : IsSurface S
  isConnected : IsConnected T → IsConnected S
  isDisc : IsDisc T → IsDisc S
  eulerChar_eq : eulerChar S = eulerChar T
  vertices_subset : vertices T ⊆ vertices S
  exists_superset : ∀ s ∈ S, ∃ t ∈ T,
    convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)
  subset_space : ∀ t ∈ T, convexHull ℝ (t : Set E) ⊆ ⋃ s ∈ S, convexHull ℝ (s : Set E)
  boundary_exists_superset : ∀ e ∈ boundary S, ∃ f ∈ boundary T,
    convexHull ℝ (e : Set E) ⊆ convexHull ℝ (f : Set E)
  boundary_subset_space : ∀ f ∈ boundary T,
    convexHull ℝ (f : Set E) ⊆ ⋃ e ∈ boundary S, convexHull ℝ (e : Set E)

omit [DecidableEq E] in
/-- A segment is covered by the two parts at one of its points. -/
private theorem segment_subset_union {a b w : E} (hw : w ∈ segment ℝ a b) :
    segment ℝ a b ⊆ segment ℝ w a ∪ segment ℝ w b := by
  rw [segment_eq_image'] at hw ⊢
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, rfl⟩ := hw
  rintro _ ⟨c, ⟨hc₀, hc₁⟩, rfl⟩
  rcases le_total c θ with hc | hc
  · refine .inl (segment_symm ℝ a (a + θ • (b - a)) ▸ ?_)
    rw [segment_eq_image']
    refine ⟨c / θ, ⟨div_nonneg hc₀ hθ₀, div_le_one_of_le₀ hc hθ₀⟩, ?_⟩
    rcases eq_or_ne θ 0 with rfl | hne
    · simp [le_antisymm hc hc₀]
    · match_scalars <;> field_simp; ring
  · refine .inr ?_
    rw [segment_eq_image']
    refine ⟨(c - θ) / (1 - θ), ⟨div_nonneg (by linarith) (by linarith),
      div_le_one_of_le₀ (by linarith) (by linarith)⟩, ?_⟩
    rcases eq_or_ne θ 1 with rfl | hne
    · simp [le_antisymm hc₁ hc]
    · have : 1 - θ ≠ 0 := sub_ne_zero.2 hne.symm
      match_scalars <;> field_simp <;> ring

namespace IsSurfaceRefinement

/-- A surface refines itself. -/
theorem refl (h : IsEmbedded T id) (hT : IsSurface T) : IsSurfaceRefinement T T :=
  ⟨h, hT, id, id, rfl, Subset.rfl, fun s hs => ⟨s, hs, subset_rfl⟩,
    fun _ ht => Set.subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E)) ht,
    fun e he => ⟨e, he, subset_rfl⟩,
    fun _ hf => Set.subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E)) hf⟩

/-- Splitting an edge refines further. -/
theorem splitEdge (h : IsSurfaceRefinement S T) {a b : E} (he : ({a, b} : Finset E) ∈ edges S)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsSplittable S a b ((1 - θ) • a + θ • b) ∧
      IsSurfaceRefinement (TriangleSurface.splitEdge S a b ((1 - θ) • a + θ • b)) T := by
  set w := (1 - θ) • a + θ • b with hw
  have hab : a ≠ b := fun e => by simpa [e] using (mem_edges.1 he).1
  have hs : IsSplittable S a b w :=
    ⟨h.isSurface.card_eq, hab, he, fun hwv => h.isEmbedded.edgePoint_ne he hθ hwv rfl⟩
  have hwseg : w ∈ segment ℝ a b :=
    ⟨1 - θ, θ, (sub_pos.2 hθ.2).le, hθ.1.le, sub_add_cancel 1 θ, rfl⟩
  have hwhull : ∀ {t : Finset E}, a ∈ t → b ∈ t → w ∈ convexHull ℝ (t : Set E) :=
    fun ha hb => segment_subset_convexHull (by simpa using ha) (by simpa using hb) hwseg
  refine ⟨hs, h.isEmbedded.splitEdge hs hθ rfl, hs.isSurface h.isSurface,
    fun hT => hs.isConnected (h.isConnected hT), fun hT => hs.isDisc (h.isDisc hT),
    hs.eulerChar_splitEdge.trans h.eulerChar_eq,
    h.vertices_subset.trans (hs.vertices_splitEdge ▸ subset_insert _ _), fun s hs' => ?_,
    fun t ht z hz => ?_, fun e he' => ?_, fun f hf => ?_⟩
  · obtain ⟨t, ht, hst⟩ := mem_splitEdge.1 hs'
    obtain ⟨u, hu, htu⟩ := h.exists_superset t ht
    refine ⟨u, hu, .trans (convexHull_min ?_ (convex_convexHull ℝ _)) htu⟩
    rcases hst with ⟨-, rfl⟩ | ⟨ha, hb, rfl | rfl⟩
    · exact subset_convexHull ℝ _
    all_goals
      rw [coe_insert, Set.insert_subset_iff]
      exact ⟨hwhull ha hb, (coe_subset.2 (erase_subset _ _)).trans (subset_convexHull ℝ _)⟩
  · obtain ⟨s, hs', hzs⟩ := Set.mem_iUnion₂.1 (h.subset_space t ht hz)
    obtain ⟨p, hp, hzp⟩ := exists_mem_splitEdge hs hθ (x := id) rfl hs' (by simpa using hzs)
    exact Set.mem_iUnion₂.2 ⟨p, hp, by simpa using hzp⟩
  · rw [hs.boundary_splitEdge] at he'
    split_ifs at he' with hb
    · rcases Finset.mem_union.1 he' with he' | he'
      · exact h.boundary_exists_superset e (mem_of_mem_erase he')
      · obtain ⟨g, hg, hgf⟩ := h.boundary_exists_superset _ hb
        refine ⟨g, hg, .trans (convexHull_min ?_ (convex_convexHull ℝ _)) hgf⟩
        have hw' : w ∈ convexHull ℝ (({a, b} : Finset E) : Set E) := hwhull (by simp) (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at he'
        rcases he' with rfl | rfl <;> rw [coe_pair, Set.insert_subset_iff] <;>
          exact ⟨hw', Set.singleton_subset_iff.2 (subset_convexHull ℝ _ (by simp))⟩
    · exact h.boundary_exists_superset e he'
  · refine (h.boundary_subset_space f hf).trans (Set.iUnion₂_subset fun g hg => ?_)
    rw [hs.boundary_splitEdge]
    split_ifs with hb
    swap
    · exact Set.subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E)) hg
    rcases eq_or_ne g {a, b} with rfl | hne
    swap
    · exact Set.subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E))
        (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hg⟩))
    rw [coe_pair, convexHull_pair]
    refine (segment_subset_union hwseg).trans (Set.union_subset ?_ ?_) <;>
      rw [← convexHull_pair, ← coe_pair] <;>
      exact Set.subset_biUnion_of_mem (u := fun s : Finset E => convexHull ℝ (s : Set E))
        (Finset.mem_union_right _ (by simp))

end IsSurfaceRefinement

/-- An embedded surface can be refined until finitely many planes cut none of its edges, keeping
what splitting an edge keeps. -/
theorem exists_isSurfaceRefinement_uncut_of_split (h : IsEmbedded T id) (hT : IsSurface T)
    (Λ : Finset (E →ᴬ[ℝ] ℝ)) {P : Finset (Finset E) → Prop} (hP₀ : P T)
    (hP : ∀ S a b θ, IsSurfaceRefinement S T → ({a, b} : Finset E) ∈ edges S →
      θ ∈ Set.Ioo (0 : ℝ) 1 → P S →
        P (TriangleSurface.splitEdge S a b ((1 - θ) • a + θ • b))) :
    ∃ S, IsSurfaceRefinement S T ∧ P S ∧ ∀ ℓ ∈ Λ, IsUncut S ℓ := by
  classical
  induction Λ using Finset.induction_on with
  | empty => exact ⟨T, .refl h hT, hP₀, by simp⟩
  | @insert ℓ Λ _ ih =>
    obtain ⟨S, hS, hPS, hΛ⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, (cutEdgesBy S ℓ).card = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing S with
    | _ k ihk =>
    by_cases hcut : cutEdgesBy S ℓ = ∅
    · refine ⟨S, hS, hPS, fun ℓ' hℓ' => ?_⟩
      rcases Finset.mem_insert.1 hℓ' with rfl | hℓ'
      · exact isUncut_of_cutEdgesBy_eq_empty hcut
      · exact hΛ ℓ' hℓ'
    obtain ⟨θ, hθ, a, b, he, hlt⟩ :=
      exists_card_cutEdgesBy_splitEdge_lt (nonempty_iff_ne_empty.2 hcut)
    obtain ⟨hs, hS'⟩ := hS.splitEdge he hθ
    exact ihk _ ((hlt hs).trans_eq hk) _ hS' (hP S a b θ hS he hθ hPS)
      (fun ℓ' hℓ' => (hΛ ℓ' hℓ').splitEdge hθ) rfl

/-- An embedded surface can be refined until finitely many planes cut none of its edges. -/
theorem exists_isSurfaceRefinement_uncut (h : IsEmbedded T id) (hT : IsSurface T)
    (Λ : Finset (E →ᴬ[ℝ] ℝ)) :
    ∃ S, IsSurfaceRefinement S T ∧ ∀ ℓ ∈ Λ, IsUncut S ℓ :=
  let ⟨S, hS, _, hΛ⟩ := exists_isSurfaceRefinement_uncut_of_split h hT Λ (P := fun _ => True)
    trivial fun _ _ _ _ _ _ _ _ => trivial
  ⟨S, hS, hΛ⟩

/-- A point of an uncut triangle lies in a set cut out by the planes only if the vertices that
carry it do. -/
theorem mem_of_weight_of_uncut {Λ : Finset (E →ᴬ[ℝ] ℝ)}
    (hS : ∀ ℓ ∈ Λ, IsUncut S ℓ) {U : Set E} (hU : IsSignClosed Λ U) {s : Finset E} (hs : s ∈ S)
    {W : E → ℝ} (hW : IsWeight s W) (hz : ∑ v ∈ s, W v • v ∈ U) {v : E} (hv : 0 < W v) :
    v ∈ U := by
  have hvs : v ∈ s := by_contra fun h => hv.ne' (hW.eq_zero v h)
  refine hU _ hz v fun ⟨ℓ, hℓ⟩ => ?_
  have hval : ℓ (∑ u ∈ s, W u • u) = ∑ u ∈ s, W u * ℓ u := by
    simpa [smul_eq_mul] using affine_map_finsetSum ℓ s hW.sum_eq id
  simp only [signVector]
  rcases (hS ℓ hℓ).forall_nonneg_or hs with hp | hn
  · rcases (hp v hvs).eq_or_lt with h0 | h0
    · exact .inl (by simp [← h0])
    · refine .inr ?_
      rw [sign_pos h0, eq_comm, sign_eq_one_iff, hval]
      exact sum_pos' (fun u hu => mul_nonneg (hW.nonneg u) (hp u hu)) ⟨v, hvs, mul_pos hv h0⟩
  · rcases (hn v hvs).eq_or_lt with h0 | h0
    · exact .inl (by simp [h0])
    · refine .inr ?_
      rw [sign_neg h0, eq_comm, sign_eq_neg_one_iff, hval]
      exact sum_neg' (fun u hu => mul_nonpos_of_nonneg_of_nonpos (hW.nonneg u) (hn u hu))
        ⟨v, hvs, mul_neg_of_pos_of_neg hv h0⟩

/-- An embedded surface can be refined so that finitely many affine functions change sign on none
of its triangles and each triangle meets each of finitely many given hulls in the hull of some of
its vertices. -/
theorem exists_isSurfaceRefinement_convexHull_inter (h : IsEmbedded T id) (hT : IsSurface T)
    (Φ : Finset (E →ᴬ[ℝ] ℝ)) {U : Set (Finset E)} (hU : U.Finite) :
    ∃ S, IsSurfaceRefinement S T ∧ (∀ ℓ ∈ Φ, IsUncut S ℓ) ∧ ∀ s ∈ S, ∀ u ∈ U,
      ∀ W, IsWeight s W → ∑ v ∈ s, W v • v ∈ convexHull ℝ (u : Set E) →
        ∀ v, 0 < W v → v ∈ convexHull ℝ (u : Set E) := by
  classical
  obtain ⟨L, hL⟩ := exists_isSignClosed_convexHull hU
  obtain ⟨S, hS, huncut⟩ := exists_isSurfaceRefinement_uncut h hT (L ∪ Φ)
  exact ⟨S, hS, fun ℓ hℓ => huncut ℓ (Finset.mem_union_right _ hℓ),
    fun s hs u hu W hW hz v hv => mem_of_weight_of_uncut huncut
      ((hL u hu).mono Finset.subset_union_left) hs hW hz hv⟩

/-- A triangle of such a refinement meets such a hull in the hull of its vertices there. -/
theorem convexHull_inter_eq {s : Finset E} {C : Set E} (hC : Convex ℝ C)
    [DecidablePred (· ∈ C)]
    (h : ∀ W, IsWeight s W → ∑ v ∈ s, W v • v ∈ C → ∀ v, 0 < W v → v ∈ C) :
    convexHull ℝ (s : Set E) ∩ C = convexHull ℝ ((s.filter (· ∈ C) : Finset E) : Set E) := by
  refine Set.Subset.antisymm (fun z ⟨hzs, hzC⟩ => ?_) (Set.subset_inter
    (convexHull_mono (coe_subset.2 (filter_subset _ _)))
    (convexHull_min (fun v hv => (mem_filter.1 hv).2) hC))
  obtain ⟨W, hW, rfl⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hzs)
  obtain ⟨hW', hWz⟩ := hW.restrict (x := id) (filter_subset (· ∈ C) s) fun v hvs hv =>
    le_antisymm (not_lt.1 fun h0 => hv (mem_filter.2 ⟨hvs, h W hW hzC v h0⟩)) (hW.nonneg v)
  rw [← hWz]
  simpa using hW'.sum_mem_convexHull id

end Canon.PLDisc
