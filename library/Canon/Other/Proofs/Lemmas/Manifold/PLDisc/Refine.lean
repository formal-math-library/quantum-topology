import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected
import Canon.Other.Proofs.Lemmas.Knot.Polygon.Refinement
import Canon.Other.Proofs.Lemmas.Manifold.PL.Cells
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Split

/-!
# Refining spanning discs

Splitting edges of a spanning disc at finitely many planes makes a map that is piecewise affine
affine on every triangle, so injective piecewise affine maps carry spanning discs to spanning
discs of refined polygons. Splitting also removes the chords between rim vertices and gives
every triangle a vertex off the rim.

## Main results

* `Canon.PLDisc.IsSpanningDisc.exists_uncut`
* `Canon.PLDisc.IsSpanningDisc.exists_map`
* `Canon.PLDisc.IsSpanningDisc.exists_noChord`
* `Canon.PLDisc.IsSpanningDisc.exists_offRim`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {α : Type*} [DecidableEq α] {T : Finset (Finset E)} {m n : ℕ}
  {p q : ℕ → E} {ℓ : E →ᴬ[ℝ] ℝ}

omit [DecidableEq E] in
/-- The boundary of a disc that spans a polygon is not empty. -/
theorem IsSpanningDisc.boundary_nonempty {S : Finset (Finset α)} {x : α → E}
    (h : IsSpanningDisc S x m p) (hm : 0 < m) : (boundary S).Nonempty := by
  obtain ⟨e, he, -⟩ := h.boundary_image.ge ⟨0, Set.mem_Iio.2 hm, rfl⟩
  exact ⟨e, mem_coe.1 he⟩

/-- A spanning disc may have its vertices renamed to the points where they are. -/
theorem IsSpanningDisc.image {S : Finset (Finset α)} {x : α → E} (h : IsSpanningDisc S x m p)
    (hm : 0 < m) : IsSpanningDisc (S.image (·.image x)) id m p := by
  have hr := h.injOn
  have h3 : ∀ t ∈ S.image (·.image x), t.card = 3 := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    rw [card_image_of_injOn (hr.mono fun v hv => subset_vertices hs hv), h.card_eq s hs]
  have hd : ∀ e ∈ edges (S.image (·.image x)), degree (S.image (·.image x)) e ≤ 2 := fun e he => by
    rw [edges_image hr] at he
    obtain ⟨f, hf, rfl⟩ := mem_image.1 he
    rw [degree_image hr hf]
    exact h.degree_le f hf
  have hb : boundary (S.image (·.image x)) = (boundary S).image (·.image x) :=
    TriangleSurface.boundary_image hr
  refine ⟨IsEmbedded.of_weight_eq h3 fun s hs t ht W W' hW hW' e => ?_, hd,
    h.connected.image hr, ?_, ?_⟩
  · -- a weight on the points is one on the vertices
    obtain ⟨s₀, hs₀, rfl⟩ := mem_image.1 hs
    obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 ht
    have pull : ∀ {u : Finset α}, u ∈ S → ∀ {V : E → ℝ}, IsWeight (u.image x) V →
        IsWeight u (fun v => if v ∈ u then V (x v) else 0) ∧
        ∑ v ∈ u, (if v ∈ u then V (x v) else 0) • x v = ∑ z ∈ u.image x, V z • z := by
      intro u hu V hV
      have hinj : Set.InjOn x u := hr.mono fun v hv => subset_vertices hu hv
      refine ⟨⟨fun v => by split_ifs <;> simp [hV.nonneg], fun v hv => if_neg hv, ?_⟩, ?_⟩
      · rw [sum_congr rfl fun v hv => if_pos hv, ← sum_image hinj]
        exact hV.sum_eq
      · rw [sum_image hinj]
        exact sum_congr rfl fun v hv => by rw [if_pos hv]
    obtain ⟨hw, hwe⟩ := pull hs₀ hW
    obtain ⟨hw', hwe'⟩ := pull ht₀ hW'
    have key := h.weight_eq hs₀ ht₀ hw hw' (by rw [hwe, hwe']; exact e)
    funext z
    by_cases hzs : z ∈ s₀.image x
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hzs
      have := congrFun key v
      by_cases hvt : v ∈ t₀
      · simpa [hv, hvt] using this
      · rw [hW'.eq_zero (x v) fun hz => by
          obtain ⟨u, hu, he⟩ := mem_image.1 hz
          exact hvt (hr (subset_vertices ht₀ hu) (subset_vertices hs₀ hv) he ▸ hu)]
        simpa [hv, hvt] using this
    · rw [hW.eq_zero z hzs]
      by_cases hzt : z ∈ t₀.image x
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hzt
        have hvs : v ∉ s₀ := fun hvs => hzs (mem_image_of_mem x hvs)
        simpa [hv, hvs] using congrFun key v
      · rw [hW'.eq_zero z hzt]
  · rw [isAcyclic_iff_eulerChar_eq_one h3 hd (h.connected.image hr)
      (by rw [hb]; exact (h.boundary_nonempty hm).image _), eulerChar_image hr]
    exact (isAcyclic_iff_eulerChar_eq_one h.card_eq h.degree_le h.connected
      (h.boundary_nonempty hm)).1 h.acyclic
  · rw [hb, coe_image, Set.image_image, ← h.boundary_image]
    exact Set.image_congr fun e _ => by simp

/-- Splitting an edge of a spanning disc gives a disc spanning a refinement of its polygon. -/
theorem IsSpanningDisc.exists_split (h : IsSpanningDisc T id n q) (hq : Polygon.IsEmbedded n q)
    {a b : E} (he : ({a, b} : Finset E) ∈ edges T) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsSplittable T a b ((1 - θ) • a + θ • b) ∧ ∃ n' q', Polygon.IsRefinement n q n' q' ∧
      IsSpanningDisc (TriangleSurface.splitEdge T a b ((1 - θ) • a + θ • b)) id n' q' := by
  set w := (1 - θ) • a + θ • b with hw
  have hab : a ≠ b := fun e => by simpa [e] using (mem_edges.1 he).1
  have hs : IsSplittable T a b w :=
    ⟨h.card_eq, hab, he, fun hwv => h.edgePoint_ne he hθ hwv rfl⟩
  refine ⟨hs, ?_⟩
  have hchi : eulerChar (TriangleSurface.splitEdge T a b w) = 1 := by
    rw [hs.eulerChar_splitEdge]
    exact (isAcyclic_iff_eulerChar_eq_one h.card_eq h.degree_le h.connected
      (h.boundary_nonempty hq.pos)).1 h.acyclic
  have finish : ∀ n' q', 0 < n' → (fun e : Finset E => id '' (e : Set E)) ''
      (boundary (TriangleSurface.splitEdge T a b w) : Set (Finset E)) =
        (fun i => ({q' i, q' (i + 1)} : Set E)) '' Set.Iio n' →
      IsSpanningDisc (TriangleSurface.splitEdge T a b w) id n' q' := by
    intro n' q' hn' himg
    refine ⟨h.toIsEmbedded.splitEdge hs hθ rfl, hs.degree_le h.degree_le,
      hs.isConnected h.connected, ?_, himg⟩
    refine (isAcyclic_iff_eulerChar_eq_one hs.card_eq_three (hs.degree_le h.degree_le)
      (hs.isConnected h.connected) ?_).2 hchi
    obtain ⟨e, he, -⟩ := himg.ge ⟨0, Set.mem_Iio.2 hn', rfl⟩
    exact ⟨e, mem_coe.1 he⟩
  have hB := h.boundary_image
  by_cases hb : ({a, b} : Finset E) ∈ boundary T
  swap
  · exact ⟨n, q, hq.isRefinement, finish n q hq.pos
      (by rw [hs.boundary_splitEdge, if_neg hb, hB])⟩
  obtain ⟨i, hi, hie⟩ := hB.le ⟨_, mem_coe.2 hb, rfl⟩
  simp only [Set.image_id, coe_pair] at hie
  obtain ⟨θ', hθ', hwq⟩ : ∃ θ' ∈ Set.Ioo (0 : ℝ) 1, q i + θ' • (q (i + 1) - q i) = w := by
    rcases Set.pair_eq_pair_iff.1 hie with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨θ, hθ, by rw [hw, e1, e2]; module⟩
    · exact ⟨1 - θ, ⟨sub_pos.2 hθ.2, sub_lt_self 1 hθ.1⟩, by rw [hw, e1, e2]; module⟩
  obtain ⟨q', hq', himg⟩ := hq.exists_insert_inEdge hi hθ'
  refine ⟨n + 1, q', hq', finish (n + 1) q' n.succ_pos ?_⟩
  rw [himg, hwq, hs.boundary_splitEdge, if_pos hb, coe_union, coe_erase, coe_pair, Set.image_union]
  have hinj : Set.InjOn (fun e : Finset E => id '' (e : Set E)) (boundary T : Set (Finset E)) :=
    fun e _ f _ hef => coe_injective (by simpa using hef)
  have hone : ({q i, w} : Set E) = {w, q i} := Set.pair_comm _ _
  rw [hinj.image_sdiff_subset (Set.singleton_subset_iff.2 hb), hB, Set.image_singleton,
    hq.injOn_pair.image_sdiff_subset (Set.singleton_subset_iff.2 hi), Set.image_singleton]
  congr 1
  · rw [Set.image_id, coe_pair, hie]
  · simp only [Set.image_pair, Set.image_id, coe_pair, hone]
    rcases Set.pair_eq_pair_iff.1 hie with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Set.pair_comm _ _

/-- No edge of the set has its ends strictly on opposite sides of the plane of `ℓ`. -/
def IsUncut (T : Finset (Finset E)) (ℓ : E →ᴬ[ℝ] ℝ) : Prop :=
  ∀ e ∈ edges T, ∀ a ∈ e, ∀ b ∈ e, ℓ a < 0 → ¬ 0 < ℓ b

/-- An uncut triangle is on one side. -/
theorem IsUncut.forall_nonneg_or (h : IsUncut T ℓ) {t : Finset E} (ht : t ∈ T) :
    (∀ v ∈ t, 0 ≤ ℓ v) ∨ ∀ v ∈ t, ℓ v ≤ 0 := by
  by_contra! hc
  obtain ⟨⟨a, ha, ha0⟩, b, hb, hb0⟩ := hc
  refine h {a, b} (mem_edges.2 ⟨card_pair fun e => ?_, t, ht, ?_⟩) a (by simp) b (by simp) ha0 hb0
  · exact (hb0.trans_le (e ▸ ha0.le)).false
  · simp [insert_subset_iff, ha, hb]

/-- Splitting keeps a plane uncut. -/
theorem IsUncut.splitEdge (h : IsUncut T ℓ) {a b : E} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    IsUncut (TriangleSurface.splitEdge T a b ((1 - θ) • a + θ • b)) ℓ := by
  set w := (1 - θ) • a + θ • b with hw
  have hℓw : ℓ w = (1 - θ) * ℓ a + θ * ℓ b := by
    simpa [hw, smul_eq_mul] using
      Convex.combo_affine_apply (f := (ℓ : E →ᵃ[ℝ] ℝ)) (x := a) (y := b) (sub_add_cancel 1 θ)
  intro f hf x hx y hy hx0 hy0
  obtain ⟨-, s, hs', hfs⟩ := mem_edges.1 hf
  obtain ⟨t, ht, hst⟩ := mem_splitEdge.1 hs'
  have side := h.forall_nonneg_or ht
  have hw' : s = t ∨ (a ∈ t ∧ b ∈ t) ∧ s ⊆ insert w t := by
    rcases hst with ⟨-, rfl⟩ | ⟨ha, hb, rfl | rfl⟩
    · exact .inl rfl
    all_goals exact .inr ⟨⟨ha, hb⟩, insert_subset_insert _ (erase_subset _ _)⟩
  rcases hw' with rfl | ⟨⟨ha, hb⟩, hsub⟩
  · rcases side with hp | hn
    exacts [(hp x (hfs hx)).not_gt hx0, (hn y (hfs hy)).not_gt hy0]
  · rcases side with hp | hn
    · refine hx0.not_ge ?_
      rcases mem_insert.1 (hsub (hfs hx)) with rfl | hxt
      · rw [hℓw]; nlinarith [hp a ha, hp b hb, hθ.1, hθ.2]
      · exact hp x hxt
    · refine hy0.not_ge ?_
      rcases mem_insert.1 (hsub (hfs hy)) with rfl | hyt
      · rw [hℓw]; nlinarith [hn a ha, hn b hb, hθ.1, hθ.2]
      · exact hn y hyt

/-- The edges cut by a plane. -/
def cutEdgesBy (T : Finset (Finset E)) (ℓ : E →ᴬ[ℝ] ℝ) : Finset (Finset E) :=
  {e ∈ edges T | ∃ a ∈ e, ∃ b ∈ e, ℓ a < 0 ∧ 0 < ℓ b}

/-- A plane that cuts none of the edges leaves them uncut. -/
theorem isUncut_of_cutEdgesBy_eq_empty (h : cutEdgesBy T ℓ = ∅) : IsUncut T ℓ := by
  intro e he a ha b hb ha0 hb0
  have : e ∈ cutEdgesBy T ℓ := mem_filter.2 ⟨he, a, ha, b, hb, ha0, hb0⟩
  simp [h] at this

/-- An edge cut by a plane can be split at the plane, and then fewer edges are cut. -/
theorem exists_card_cutEdgesBy_splitEdge_lt (hne : (cutEdgesBy T ℓ).Nonempty) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∃ a b : E, ({a, b} : Finset E) ∈ edges T ∧
      (IsSplittable T a b ((1 - θ) • a + θ • b) →
        (cutEdgesBy (TriangleSurface.splitEdge T a b ((1 - θ) • a + θ • b)) ℓ).card <
          (cutEdgesBy T ℓ).card) := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨he, a, ha, b, hb, ha0, hb0⟩ := mem_filter.1 he
  have hab : a ≠ b := fun e => (hb0.trans_le (e ▸ ha0.le)).false
  obtain rfl : e = {a, b} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hb])
    (by rw [(mem_edges.1 he).1, card_pair hab])).symm
  set θ := -ℓ a / (ℓ b - ℓ a)
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  refine ⟨θ, hθ, a, b, he, fun hs => ?_⟩
  set w := (1 - θ) • a + θ • b with hw
  have hw0 : ℓ w = 0 := by
    have := Convex.combo_affine_apply (f := (ℓ : E →ᵃ[ℝ] ℝ)) (x := a) (y := b)
      (sub_add_cancel 1 θ)
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at this
    rw [hw, this]
    have : ℓ b - ℓ a ≠ 0 := by linarith
    simp only [θ]
    field_simp
    ring
  refine card_lt_card ((Finset.ssubset_iff_of_subset fun f hf => ?_).2
    ⟨{a, b}, mem_filter.2 ⟨he, a, ha, b, hb, ha0, hb0⟩, fun hf => ?_⟩)
  · obtain ⟨hf, x, hx, y, hy, hx0, hy0⟩ := mem_filter.1 hf
    rw [hs.edges_splitEdge, mem_union, Finset.mem_erase, mem_image] at hf
    rcases hf with ⟨-, hf⟩ | ⟨v, -, rfl⟩
    · exact mem_filter.2 ⟨hf, x, hx, y, hy, hx0, hy0⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl
      · simp [hw0] at hx0
      rcases hy with rfl | rfl
      · simp [hw0] at hy0
      · exact absurd hy0 hx0.not_gt
  · have := (mem_edges.1 (mem_filter.1 hf).1)
    obtain ⟨hf2, s, hs', hes⟩ := this
    have hdeg := hs.degree_old hf2 fun hw' => hs.notMem
      (edge_subset_vertices he hw')
    rw [if_pos rfl, degree, card_eq_zero, filter_eq_empty_iff] at hdeg
    exact hdeg hs' hes

/-- A spanning disc can be refined until finitely many planes cut none of its edges, keeping any
property that splitting edges keeps. -/
theorem IsSpanningDisc.exists_uncut_invariant (h : IsSpanningDisc T id n q)
    (hq : Polygon.IsEmbedded n q) {P : Finset (Finset E) → Prop}
    (hP : ∀ S : Finset (Finset E), ∀ a b : E, ∀ θ ∈ Set.Ioo (0 : ℝ) 1, P S →
      ({a, b} : Finset E) ∈ edges S → IsSplittable S a b ((1 - θ) • a + θ • b) →
      P (TriangleSurface.splitEdge S a b ((1 - θ) • a + θ • b)))
    (hTP : P T) (Λ : Finset (E →ᴬ[ℝ] ℝ)) :
    ∃ T' n' q', Polygon.IsRefinement n q n' q' ∧ IsSpanningDisc T' id n' q' ∧
      P T' ∧ ∀ ℓ ∈ Λ, IsUncut T' ℓ := by
  classical
  induction Λ using Finset.induction_on with
  | empty => exact ⟨T, n, q, hq.isRefinement, h, hTP, by simp⟩
  | @insert ℓ Λ _ ih =>
    obtain ⟨T', n', q', hr, h', hPT, hΛ⟩ := ih
    obtain ⟨k, hk⟩ : ∃ k, (cutEdgesBy T' ℓ).card = k := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing T' n' q' with
    | _ k ihk =>
    by_cases hcut : cutEdgesBy T' ℓ = ∅
    · refine ⟨T', n', q', hr, h', hPT, fun ℓ' hℓ' => ?_⟩
      rcases Finset.mem_insert.1 hℓ' with rfl | hℓ'
      · exact isUncut_of_cutEdgesBy_eq_empty hcut
      · exact hΛ ℓ' hℓ'
    obtain ⟨θ, hθ, a, b, he, hlt⟩ :=
      exists_card_cutEdgesBy_splitEdge_lt (nonempty_iff_ne_empty.2 hcut)
    obtain ⟨hs, n'', q'', hr', h''⟩ := h'.exists_split hr.isEmbedded he hθ
    exact ihk _ ((hlt hs).trans_eq hk) _ _ _ (hr.trans hr') h'' (hP T' a b θ hθ hPT he hs)
      (fun ℓ' hℓ' => (hΛ ℓ' hℓ').splitEdge hθ) rfl

/-- A spanning disc can be refined until finitely many planes cut none of its edges. -/
theorem IsSpanningDisc.exists_uncut (h : IsSpanningDisc T id n q) (hq : Polygon.IsEmbedded n q)
    {H : Set E} (hH : Convex ℝ H) (hTH : (vertices T : Set E) ⊆ H) (Λ : Finset (E →ᴬ[ℝ] ℝ)) :
    ∃ T' n' q', Polygon.IsRefinement n q n' q' ∧ IsSpanningDisc T' id n' q' ∧
      (vertices T' : Set E) ⊆ H ∧ ∀ ℓ ∈ Λ, IsUncut T' ℓ :=
  h.exists_uncut_invariant hq (P := fun S => (vertices S : Set E) ⊆ H)
    (fun S a b θ hθ hS he hs => by
      rw [hs.vertices_splitEdge, coe_insert, Set.insert_subset_iff]
      exact ⟨hH (hS (edge_subset_vertices he (by simp : a ∈ _)))
        (hS (edge_subset_vertices he (by simp : b ∈ _))) (sub_pos.2 hθ.2).le hθ.1.le
        (sub_add_cancel 1 θ), hS⟩) hTH Λ

/-- An injective piecewise affine map carries a spanning disc to a disc spanning a polygon on the
image of its polygon, each edge inside the image of an edge and each vertex in the image of the
hull of the disc. -/
theorem IsSpanningDisc.exists_map (h : IsSpanningDisc T id n q) (hq : Polygon.IsEmbedded n q)
    {f : E → E} (hf : IsPiecewiseAffineOn f Set.univ) (hinj : Function.Injective f) :
    ∃ T' n' q', Polygon.IsEmbedded n' q' ∧ IsSpanningDisc T' id n' q' ∧
      Polygon.pointSet n' q' = f '' Polygon.pointSet n q ∧
      (∀ i < n', ∃ j < n, segment ℝ (q' i) (q' (i + 1)) ⊆ f '' segment ℝ (q j) (q (j + 1))) ∧
      (vertices T' : Set E) ⊆ f '' convexHull ℝ (vertices T : Set E) := by
  classical
  set H := convexHull ℝ (vertices T : Set E) with hHdef
  obtain ⟨P, hP, hcov, hPf⟩ := (hf.mono (Set.subset_univ H)).exists_polyhedral_cover
    (convex_convexHull ℝ _) ((vertices T).finite_toSet.isCompact_convexHull (𝕜 := ℝ))
  obtain ⟨T', n', q', hr, h', hH', huncut⟩ :=
    h.exists_uncut hq (convex_convexHull ℝ _) (subset_convexHull ℝ _) (hP.toFinset.biUnion id)
  -- on each triangle the map is one affine map
  have haff : ∀ t ∈ T', ∃ g : E →ᴬ[ℝ] E, Set.EqOn f g (convexHull ℝ (id '' (t : Set E))) := by
    intro t ht
    rw [Set.image_id]
    have htH : (t : Set E) ⊆ H := fun v hv => hH' (subset_vertices ht hv)
    let y := ∑ v ∈ t, (3 : ℝ)⁻¹ • v
    have h1 : ∑ _v ∈ t, (3 : ℝ)⁻¹ = 1 := by simp [h'.card_eq t ht]
    have hyH : y ∈ H :=
      (convex_convexHull ℝ _).sum_mem (fun _ _ => by norm_num) h1 fun v hv => htH hv
    obtain ⟨L, hL, hyL⟩ := hcov y hyH
    obtain ⟨g, hg⟩ := hPf L hL
    have hsub : (t : Set E) ⊆ halfSpaceInter L := by
      intro v hv ℓ hℓ
      rcases (huncut ℓ (mem_biUnion.2 ⟨L, hP.mem_toFinset.2 hL, hℓ⟩)).forall_nonneg_or ht with
        hp | hn
      · exact hp v hv
      · have hy : ℓ y = ∑ v ∈ t, (3 : ℝ)⁻¹ * ℓ v := by
          have := t.map_affineCombination (k := ℝ) id (fun _ => (3 : ℝ)⁻¹) h1 (ℓ : E →ᵃ[ℝ] ℝ)
          rw [t.affineCombination_eq_linear_combination _ _ h1,
            t.affineCombination_eq_linear_combination _ _ h1] at this
          simpa [y, smul_eq_mul] using this
        have h0 := hyL ℓ hℓ
        rw [hy, ← mul_sum] at h0
        have hsum : ∑ v ∈ t, ℓ v = 0 := le_antisymm (sum_nonpos fun v hv => hn v hv)
          (nonneg_of_mul_nonneg_right (by rwa [mul_comm] at h0) (by norm_num))
        exact ((sum_eq_zero_iff_of_nonpos fun v hv => hn v hv).1 hsum v hv).ge
    exact ⟨g, hg.mono (convexHull_min (Set.subset_inter htH hsub)
      ((convex_convexHull ℝ _).inter (convex_halfSpaceInter L)))⟩
  choose g hg using haff
  have haffw : ∀ t ∈ T', ∀ W, IsWeight t W →
      f (∑ v ∈ t, W v • id v) = ∑ v ∈ t, W v • f (id v) := by
    intro t ht W hW
    rw [hg t ht (hW.sum_mem_convexHull id),
      sum_congr rfl fun v hv => congrArg (W v • ·) (hg t ht (subset_convexHull ℝ _ ⟨v, hv, rfl⟩))]
    have := t.map_affineCombination (k := ℝ) id W hW.sum_eq (g t ht : E →ᵃ[ℝ] E)
    rw [t.affineCombination_eq_linear_combination _ _ hW.sum_eq,
      t.affineCombination_eq_linear_combination _ _ hW.sum_eq] at this
    exact this
  have hemb : IsEmbedded T' f := h'.toIsEmbedded.map haffw fun s _ t _ a _ b _ e => hinj e
  -- on each edge of the refined polygon too
  have hedge : ∀ i < n', ∀ c ∈ Set.Icc (0 : ℝ) 1,
      f (q' i + c • (q' (i + 1) - q' i)) = f (q' i) + c • (f (q' (i + 1)) - f (q' i)) := by
    intro i hi c hc
    obtain ⟨e, he, hei⟩ := h'.boundary_image.ge ⟨i, Set.mem_Iio.2 hi, rfl⟩
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 (boundary_subset_edges (mem_coe.1 he))
    have hmem : ∀ z ∈ ({q' i, q' (i + 1)} : Set E), z ∈ convexHull ℝ (id '' (t : Set E)) := by
      intro z hz
      rw [← show id '' (e : Set E) = {q' i, q' (i + 1)} from hei] at hz
      exact subset_convexHull ℝ _ (Set.image_mono (coe_subset.2 het) hz)
    have ha := hmem _ (Set.mem_insert _ _)
    have hb := hmem _ (Set.mem_insert_of_mem _ rfl)
    have hz : q' i + c • (q' (i + 1) - q' i) ∈ convexHull ℝ (id '' (t : Set E)) :=
      (convex_convexHull ℝ _).add_smul_sub_mem ha hb hc
    rw [hg t ht hz, hg t ht ha, hg t ht hb]
    have hlin := (g t ht).toAffineMap.apply_lineMap (q' i) (q' (i + 1)) c
    simpa [AffineMap.lineMap_apply_module', add_comm] using hlin
  have hq' := hr.isEmbedded.comp hedge hinj.injOn
  have hdisc : IsSpanningDisc T' f n' (f ∘ q') := by
    refine ⟨hemb, h'.degree_le, h'.connected, h'.acyclic, ?_⟩
    have := congrArg (fun A : Set (Set E) => Set.image f '' A) h'.boundary_image
    simpa [Set.image_image, Set.image_pair] using this
  refine ⟨_, n', f ∘ q', hq', hdisc.image hq'.pos,
    (Polygon.pointSet_comp hedge).trans (by rw [hr.pointSet_eq]), fun i hi => ?_, fun v hv => ?_⟩
  swap
  · obtain ⟨t, ht, hvt⟩ := mem_vertices.1 hv
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hvt
    exact ⟨u, hH' (subset_vertices hs hu), rfl⟩
  obtain ⟨j, hj, hij⟩ := hr.exists_edge i hi
  refine ⟨j, hj, fun z hz => ?_⟩
  simp only [Function.comp_apply, segment_eq_image'] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  refine ⟨_, hij ?_, hedge i hi c hc⟩
  rw [segment_eq_image']
  exact ⟨c, hc, rfl⟩

/-- Splitting an edge adds no vertex outside the hull. -/
theorem _root_.Canon.TriangleSurface.IsSplittable.vertices_splitEdge_subset {S : Finset (Finset E)}
    {a b : E} {θ : ℝ} (hs : IsSplittable S a b ((1 - θ) • a + θ • b))
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (he : ({a, b} : Finset E) ∈ edges S) :
    (vertices (TriangleSurface.splitEdge S a b ((1 - θ) • a + θ • b)) : Set E) ⊆
      convexHull ℝ (vertices S : Set E) := by
  rw [hs.vertices_splitEdge, coe_insert, Set.insert_subset_iff]
  exact ⟨convex_convexHull ℝ _ (subset_convexHull ℝ _ (edge_subset_vertices he (by simp : a ∈ _)))
    (subset_convexHull ℝ _ (edge_subset_vertices he (by simp : b ∈ _))) (sub_pos.2 hθ.2).le hθ.1.le
    (sub_add_cancel 1 θ), subset_convexHull ℝ _⟩

/-- A spanning disc can be refined until no edge but the rim edges joins two rim vertices. -/
theorem IsSpanningDisc.exists_noChord (h : IsSpanningDisc T id n q)
    (hq : Polygon.IsEmbedded n q) :
    ∃ T', IsSpanningDisc T' id n q ∧
      (∀ e ∈ edges T', e ⊆ vertices (boundary T') → e ∈ boundary T') ∧
      (vertices T' : Set E) ⊆ convexHull ℝ (vertices T : Set E) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, ((edges T).filter fun e =>
      e ⊆ vertices (boundary T) ∧ e ∉ boundary T).card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing T with
  | _ k ihk =>
  by_cases hgood : ∀ e ∈ edges T, e ⊆ vertices (boundary T) → e ∈ boundary T
  · exact ⟨T, h, hgood, subset_convexHull ℝ _⟩
  push Not at hgood
  obtain ⟨e, he, hev, heb⟩ := hgood
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hs, _, _, -, h'⟩ := h.exists_split hq he hθ
  set w := (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hbd : boundary (TriangleSurface.splitEdge T a b w) = boundary T := by
    rw [hs.boundary_splitEdge, if_neg heb]
  have h'' : IsSpanningDisc (TriangleSurface.splitEdge T a b w) id n q :=
    ⟨h'.toIsEmbedded, h'.degree_le, h'.connected, h'.acyclic, by rw [hbd]; exact h.boundary_image⟩
  have hw : (vertices (TriangleSurface.splitEdge T a b w) : Set E) ⊆
      convexHull ℝ (vertices T : Set E) := hs.vertices_splitEdge_subset hθ he
  suffices hlt : ((edges (TriangleSurface.splitEdge T a b w)).filter fun e =>
      e ⊆ vertices (boundary (TriangleSurface.splitEdge T a b w)) ∧
        e ∉ boundary (TriangleSurface.splitEdge T a b w)).card < k by
    obtain ⟨T', hT', hc, hsub⟩ := ihk _ hlt h'' rfl
    exact ⟨T', hT', hc, hsub.trans (convexHull_min hw (convex_convexHull ℝ _))⟩
  refine lt_of_lt_of_eq (card_lt_card ((Finset.ssubset_iff_of_subset fun f hf => ?_).2
    ⟨{a, b}, mem_filter.2 ⟨he, hev, heb⟩, fun hf => ?_⟩)) hk
  · rw [hbd, mem_filter, hs.edges_splitEdge, mem_union, Finset.mem_erase, mem_image] at hf
    obtain ⟨⟨-, hf⟩ | ⟨v, -, rfl⟩, hfv, hfb⟩ := hf
    · exact mem_filter.2 ⟨hf, hfv, hfb⟩
    · exact absurd (vertices_boundary_subset (hfv (Finset.mem_insert_self w {v}))) hs.notMem
  · rw [mem_filter, hs.edges_splitEdge, mem_union, Finset.mem_erase, mem_image] at hf
    obtain ⟨⟨hne, -⟩ | ⟨v, -, hv⟩, -⟩ := hf
    · exact hne rfl
    · have : w ∈ ({a, b} : Finset E) := hv ▸ Finset.mem_insert_self w {v}
      simp [hs.ne_ends.1, hs.ne_ends.2] at this

omit [DecidableEq E] in
/-- A spanning disc has as many rim edges as its polygon has edges. -/
theorem IsSpanningDisc.card_boundary {S : Finset (Finset α)} {x : α → E}
    (h : IsSpanningDisc S x m p) (hp : Polygon.IsEmbedded m p) : (boundary S).card = m := by
  have hinj : Set.InjOn (fun e : Finset α => x '' (e : Set α)) (boundary S : Set (Finset α)) := by
    intro e he f hf hef
    have sub : ∀ {g}, g ∈ boundary S → (g : Set α) ⊆ (vertices S : Set α) := fun hg v hv =>
      vertices_boundary_subset (mem_vertices.2 ⟨_, hg, hv⟩)
    exact coe_injective ((h.injOn.image_eq_image_iff (sub he) (sub hf)).1 hef)
  rw [← Set.ncard_coe_finset, ← hinj.ncard_image, h.boundary_image, hp.injOn_pair.ncard_image,
    ← coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- A spanning disc can be refined until no edge but the rim edges joins two rim vertices and
every triangle has a vertex off the rim. -/
theorem IsSpanningDisc.exists_offRim (h : IsSpanningDisc T id n q)
    (hq : Polygon.IsEmbedded n q) :
    ∃ T' n' q', Polygon.IsRefinement n q n' q' ∧ IsSpanningDisc T' id n' q' ∧
      (∀ e ∈ edges T', e ⊆ vertices (boundary T') → e ∈ boundary T') ∧
      (∀ t ∈ T', ∃ v ∈ t, v ∉ vertices (boundary T')) ∧
      (vertices T' : Set E) ⊆ convexHull ℝ (vertices T : Set E) := by
  classical
  -- at least four rim edges, then no chords
  obtain ⟨f, hf⟩ := h.boundary_nonempty hq.pos
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 (boundary_subset_edges hf)).1
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hs, n', q', hr, h'⟩ := h.exists_split hq (boundary_subset_edges hf) hθ
  set w := (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hfour : 4 ≤ n' := by
    have hnew : ∀ e ∈ ({{w, a}, {w, b}} : Finset (Finset E)), e ∉ (boundary T).erase {a, b} :=
      fun e he he' => hs.notMem (vertices_boundary_subset (mem_vertices.2
        ⟨e, (Finset.mem_erase.1 he').2, by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp⟩))
    have hne : ({w, a} : Finset E) ≠ {w, b} := fun e => by
      have : a ∈ ({w, b} : Finset E) := e ▸ by simp
      simp [hs.ne_ends.1.symm, hab] at this
    rw [← h'.card_boundary hr.isEmbedded, hs.boundary_splitEdge, if_pos hf,
      card_union_of_disjoint (disjoint_right.2 hnew), card_erase_of_mem hf,
      h.card_boundary hq, card_pair hne]
    have := hq.three_le
    omega
  obtain ⟨T', h'', hchord, hsub'⟩ := h'.exists_noChord hr.isEmbedded
  refine ⟨T', n', q', hr, h'', hchord, fun t ht => ?_, hsub'.trans (convexHull_min
    (hs.vertices_splitEdge_subset hθ (boundary_subset_edges hf)) (convex_convexHull ℝ _))⟩
  by_contra! hrim
  have hT := h''.connected.eq_singleton ht fun e het he2 => (TriangleSurface.mem_boundary.1
    (hchord e (mem_edges_of_subset ht he2 het) fun v hv => hrim v (het hv))).2
  have hsub : boundary T' ⊆ t.powersetCard 2 := fun e he => by
    obtain ⟨he2, s, hs', hes⟩ := mem_edges.1 (boundary_subset_edges he)
    rw [hT, Finset.mem_singleton] at hs'
    exact mem_powersetCard.2 ⟨hs' ▸ hes, he2⟩
  have := card_le_card hsub
  rw [h''.card_boundary hr.isEmbedded, card_powersetCard, h''.card_eq t ht,
    show Nat.choose 3 2 = 3 from rfl] at this
  omega

end Canon.PLDisc
