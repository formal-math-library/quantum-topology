import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.FrameCells
import Canon.Other.Proofs.Lemmas.Manifold.PL.SubdividedSurface
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Complex

/-!
# Finer cells of a frame

The triangles and chains of the cells of a frame can be cut along a subdivision of their complex:
the result is again cells of the frame, on the same sets and with the same sectors and parity.

## Main definitions

* `Canon.Flyping.FrameCells.IsImage`: the cells cover the image of other ones under a map.

## Main results

* `Canon.Flyping.FrameCells.exists_refine`
* `Canon.Flyping.FrameCells.exists_refine_vertices`, `exists_refine_full`: finer cells in which
  given points of the link are vertices and the link is a full subcomplex.
-/

noncomputable section

namespace Canon.Flyping

open Finset TriangleSurface PLDisc Filter Topology

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A point of a chain is on one of its edges. -/
theorem exists_mem_chainEdges {p : ℕ → E} {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    ∃ ρ ∈ chainEdges p n, p i ∈ ρ := by
  rcases hi.lt_or_eq with h | rfl
  · exact ⟨_, mem_image.2 ⟨i, mem_range.2 h, rfl⟩, by simp⟩
  · exact ⟨_, mem_image.2 ⟨i - 1, mem_range.2 (by omega), rfl⟩, by
      simp [show i - 1 + 1 = i by omega]⟩

namespace FrameCells

/-- The cells `S'` lie on the image of the cells `S` under `G`, piece by piece. -/
structure IsImage (G : E → E) (S S' : FrameCells F E) : Prop where
  white_space : ∀ k, ⋃ t ∈ S'.white k, convexHull ℝ (t : Set E) =
    G '' ⋃ t ∈ S.white k, convexHull ℝ (t : Set E)
  black_space : ∀ k, ⋃ t ∈ S'.black k, convexHull ℝ (t : Set E) =
    G '' ⋃ t ∈ S.black k, convexHull ℝ (t : Set E)
  axis_space : ∀ c, ⋃ e ∈ chainEdges (S'.axis c) (S'.axisLength c), convexHull ℝ (e : Set E) =
    G '' ⋃ e ∈ chainEdges (S.axis c) (S.axisLength c), convexHull ℝ (e : Set E)
  link_space : ∀ k, ⋃ e ∈ chainEdges (S'.link k) (S'.linkLength k), convexHull ℝ (e : Set E) =
    G '' ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E)
  axis_zero : ∀ c, S'.axis c 0 = G (S.axis c 0)
  axis_last : ∀ c, S'.axis c (S'.axisLength c) = G (S.axis c (S.axisLength c))
  parity_apply : ∀ x, S'.parity (G x) = S.parity x
  upper_eq : ∀ k, S'.upper k = G '' S.upper k
  lower_eq : ∀ k, S'.lower k = G '' S.lower k

variable (S : FrameCells F E)

/-- The triangles of a white face are among all of them. -/
theorem white_subset (k : C × Bool) : S.white k ⊆ S.triangles := fun t ht =>
  (S.mem_triangles t).2 (.inl ⟨k, ht⟩)

/-- The triangles of a black face are among all of them. -/
theorem black_subset (k : C × Bool) : S.black k ⊆ S.triangles := fun t ht =>
  (S.mem_triangles t).2 (.inr ⟨k, ht⟩)

/-- The space is the union of the faces. -/
theorem space_eq_iUnion : S.space = (⋃ k, ⋃ t ∈ S.white k, convexHull ℝ (t : Set E)) ∪
    ⋃ k, ⋃ t ∈ S.black k, convexHull ℝ (t : Set E) := by
  ext x
  simp only [space, Set.mem_iUnion, Set.mem_union, exists_prop, S.mem_triangles]
  constructor
  · rintro ⟨t, ⟨k, h⟩ | ⟨k, h⟩, hx⟩
    exacts [.inl ⟨k, t, h, hx⟩, .inr ⟨k, t, h, hx⟩]
  · rintro (⟨k, t, h, hx⟩ | ⟨k, t, h, hx⟩)
    exacts [⟨t, .inl ⟨k, h⟩, hx⟩, ⟨t, .inr ⟨k, h⟩, hx⟩]

namespace IsImage

variable {S} {S' S'' : FrameCells F E} {G H : E → E}

/-- The space of an image is the image of the space. -/
theorem space_eq (h : IsImage G S S') : S'.space = G '' S.space := by
  simp only [space_eq_iUnion, h.white_space, h.black_space, Set.image_union, Set.image_iUnion]

/-- The link of an image is the image of the link. -/
theorem linkSet_eq (h : IsImage G S S') : S'.linkSet = G '' S.linkSet := by
  simp only [linkSet, h.link_space, Set.image_iUnion]

/-- An image of an image is an image under the composite. -/
theorem comp (h : IsImage G S S') (h' : IsImage H S' S'') : IsImage (H ∘ G) S S'' where
  white_space k := by rw [h'.white_space, h.white_space, Set.image_comp]
  black_space k := by rw [h'.black_space, h.black_space, Set.image_comp]
  axis_space c := by rw [h'.axis_space, h.axis_space, Set.image_comp]
  link_space k := by rw [h'.link_space, h.link_space, Set.image_comp]
  axis_zero c := by rw [h'.axis_zero, h.axis_zero, Function.comp_apply]
  axis_last c := by rw [h'.axis_last, h.axis_last, Function.comp_apply]
  parity_apply x := (h'.parity_apply (G x)).trans (h.parity_apply x)
  upper_eq k := by rw [h'.upper_eq, h.upper_eq, Set.image_comp]
  lower_eq k := by rw [h'.lower_eq, h.lower_eq, Set.image_comp]

end IsImage

section Refine

variable [FiniteDimensional ℝ E] {K' : Geometry.SimplicialComplex ℝ E} (hK' : K'.faces.Finite)
  (hsub : IsSubdivision K' S.isEmbedded.complex)

omit [FiniteDimensional ℝ E] in
private theorem mem_complex {t : Finset E} (ht : t ∈ S.triangles) :
    t ∈ S.isEmbedded.complex.faces :=
  ⟨card_pos.1 (by rw [S.isEmbedded.card_eq t ht]; norm_num), t, ht, subset_rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_white_of_axis {c : C} {ρ : Finset E}
    (hρ : ρ ∈ chainEdges (S.axis c) (S.axisLength c)) (b : Bool) :
    ∃ t ∈ S.white (c, b), ρ ⊆ t := by
  obtain ⟨t, ht⟩ := card_pos.1 ((S.card_white_axis (c, b) ρ hρ).symm ▸ Nat.one_pos)
  exact ⟨t, mem_filter.1 ht⟩

omit [FiniteDimensional ℝ E] in
private theorem axis_mem_complex {c : C} {ρ : Finset E}
    (hρ : ρ ∈ chainEdges (S.axis c) (S.axisLength c)) : ρ ∈ S.isEmbedded.complex.faces := by
  obtain ⟨t, ht, hρt⟩ := exists_white_of_axis S hρ false
  obtain ⟨i, -, rfl⟩ := mem_image.1 hρ
  exact ⟨⟨_, mem_insert_self _ _⟩, t, S.white_subset _ ht, hρt⟩

omit [FiniteDimensional ℝ E] in
private theorem link_mem_complex {k : C × Bool} {ρ : Finset E}
    (hρ : ρ ∈ chainEdges (S.link k) (S.linkLength k)) : ρ ∈ S.isEmbedded.complex.faces := by
  obtain ⟨t, ht⟩ := card_pos.1 ((S.card_black_link k ρ hρ).symm ▸ Nat.one_pos)
  obtain ⟨ht', hρt⟩ := mem_filter.1 ht
  obtain ⟨i, -, rfl⟩ := mem_image.1 hρ
  exact ⟨⟨_, mem_insert_self _ _⟩, t, S.black_subset _ ht', hρt⟩

variable {S} {A : Finset (Finset E)} {τ e : Finset E} {v : E}

omit [FiniteDimensional ℝ E] in
private theorem mem_refined_iff {t : Finset E} (hτ : τ ∈ K'.faces) (h3 : τ.card = 3)
    (ht : t ∈ S.triangles) (hτt : openFace τ ⊆ openFace t) (hA : A ⊆ S.triangles) :
    τ ∈ refinedTriangles hK' A ↔ t ∈ A := by
  refine ⟨fun h => ?_, fun h => mem_refinedTriangles.2 ⟨⟨hτ, h3⟩, t, h, hτt⟩⟩
  obtain ⟨-, t', ht', hτt'⟩ := mem_refinedTriangles.1 h
  obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hτ)
  exact face_eq_of_mem_openFace (mem_complex S ht) (mem_complex S (hA ht')) (hτt hx) (hτt' hx) ▸ ht'

omit [FiniteDimensional ℝ E] in
include hsub in
private theorem exists_edge_carrier (he : e ∈ K'.faces) (he2 : e.card = 2) :
    ∃ ρ ∈ S.isEmbedded.complex.faces, openFace e ⊆ openFace ρ ∧
      (ρ.card = 2 ∧ ρ ∈ edges S.triangles ∨ ρ.card = 3 ∧ ρ ∈ S.triangles) := by
  obtain ⟨ρ, hρ, heρ⟩ := hsub.exists_openFace_subset he
  have h2 := he2 ▸ card_le_of_openFace_subset (K'.indep he) heρ
  have h3 := IsEmbedded.card_le_of_mem_complex hρ
  obtain ⟨-, t, ht, hρt⟩ := id hρ
  refine ⟨ρ, hρ, heρ, ?_⟩
  by_cases h : ρ.card = 2
  · exact .inl ⟨h, mem_edges.2 ⟨h, t, ht, hρt⟩⟩
  · refine .inr ⟨by omega, ?_⟩
    rwa [eq_of_subset_of_card_le hρt (by rw [S.isEmbedded.card_eq t ht]; omega)]

omit [FiniteDimensional ℝ E] in
include hK' hsub in
/-- The refinement of a chain of edges of the cells. -/
private theorem exists_refinedChain {p : ℕ → E} {n : ℕ} (hn : 0 < n)
    (hinj : Set.InjOn p (Set.Iic n))
    (hp : ∀ ρ ∈ chainEdges p n, ρ ∈ S.isEmbedded.complex.faces) :
    ∃ (q : ℕ → E) (m : ℕ), 0 < m ∧ q 0 = p 0 ∧ q m = p n ∧ Set.InjOn q (Set.Iic m) ∧
      (∀ e, e ∈ chainEdges q m ↔
        e ∈ K'.faces ∧ e.card = 2 ∧ ∃ ρ ∈ chainEdges p n, openFace e ⊆ openFace ρ) ∧
      (∀ v, {v} ∈ K'.faces → (∃ ρ ∈ chainEdges p n, v ∈ convexHull ℝ (ρ : Set E)) →
        ∃ j ≤ m, v = q j) ∧
      ⋃ e ∈ chainEdges q m, convexHull ℝ (e : Set E) =
        ⋃ ρ ∈ chainEdges p n, convexHull ℝ (ρ : Set E) := by
  obtain ⟨q, m, hm, h0, hm', hqinj, hedge, hvert⟩ := IsSubdivision.exists_chain hn hinj
    (fun i hi => hp _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)) hsub hK'
  have hedge' : ∀ e, e ∈ chainEdges q m ↔
      e ∈ K'.faces ∧ e.card = 2 ∧ ∃ ρ ∈ chainEdges p n, openFace e ⊆ openFace ρ := fun e => by
    simpa [chainEdges, eq_comm] using hedge e
  have hvert' : ∀ v, {v} ∈ K'.faces → (∃ ρ ∈ chainEdges p n, v ∈ convexHull ℝ (ρ : Set E)) →
      ∃ j ≤ m, v = q j := by
    rintro v hv ⟨ρ, hρ, hvρ⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hρ
    obtain ⟨j, hj, rfl⟩ := hvert v hv ⟨i, mem_range.1 hi, by simpa [convexHull_pair] using hvρ⟩
    exact ⟨j, hj, rfl⟩
  refine ⟨q, m, hm, h0, hm', hqinj, hedge', hvert', (Set.iUnion₂_subset fun e he => ?_).antisymm
    (Set.iUnion₂_subset fun ρ hρ x hx => ?_)⟩
  · obtain ⟨-, -, ρ, hρ, heρ⟩ := (hedge' e).1 he
    exact (convexHull_subset_of_openFace_subset heρ).trans
      (Set.subset_biUnion_of_mem (u := fun ρ : Finset E => convexHull ℝ (ρ : Set E)) hρ)
  · obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace (K := K') (x := x)
      (hsub.space_eq ▸ Geometry.SimplicialComplex.convexHull_subset_space (hp ρ hρ) hx)
    obtain ⟨σ, hσ, hsσ⟩ := hsub.exists_openFace_subset hs
    have hσρ := face_subset_of_mem hσ (hp ρ hρ) (hsσ hxs) hx
    have hρ2 : ρ.card ≤ 2 := by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hρ
      exact card_le_two
    have hsc := card_le_of_openFace_subset (K'.indep hs) hsσ
    have hσc := card_le_card hσρ
    have hs0 := (K'.nonempty_of_mem_faces hs).card_pos
    rcases Nat.lt_or_ge s.card 2 with h | h
    · obtain ⟨u, rfl⟩ := card_eq_one.1 (show s.card = 1 by omega)
      rw [openFace_singleton, Set.mem_singleton_iff] at hxs
      subst hxs
      obtain ⟨j, hj, rfl⟩ := hvert' x hs ⟨ρ, hρ, hx⟩
      obtain ⟨e, he, hje⟩ := exists_mem_chainEdges (p := q) hm hj
      exact Set.mem_iUnion₂.2 ⟨e, he, subset_convexHull ℝ _ hje⟩
    · refine Set.mem_iUnion₂.2 ⟨s, (hedge' s).2 ⟨hs, by omega, ρ, hρ, ?_⟩,
        openFace_subset_convexHull s hxs⟩
      rwa [← eq_of_subset_of_card_le hσρ (by omega)]

include hsub in
/-- An edge inside an edge of a chain of the cells lies in as many refined triangles as that
edge in the given ones. -/
private theorem card_filter_of_chain {p : ℕ → E} {n : ℕ} {ρ : Finset E}
    (hρ : ρ ∈ chainEdges p n) (hρK : ρ ∈ S.isEmbedded.complex.faces) (he : e ∈ K'.faces)
    (he2 : e.card = 2) (heρ : openFace e ⊆ openFace ρ) (hA : A ⊆ S.triangles) :
    ((refinedTriangles hK' A).filter (e ⊆ ·)).card = (A.filter (ρ ⊆ ·)).card := by
  rw [hsub.card_refinedTriangles_filter hK' (fun t ht => mem_complex S (hA ht))
    (fun t ht => S.isEmbedded.card_eq t (hA ht)) he he2 hρK heρ, if_neg]
  obtain ⟨i, -, rfl⟩ := mem_image.1 hρ
  have := card_le_two (a := p i) (b := p (i + 1))
  omega

omit [FiniteDimensional ℝ E] in
/-- The triangle that carries a refined one contains the face that carries a face of it. -/
private theorem exists_carrier_pair {a : Finset E} (ha : a ∈ K'.faces) {ρ : Finset E}
    (hρ : ρ ∈ S.isEmbedded.complex.faces) (haρ : openFace a ⊆ openFace ρ)
    (hA : A ⊆ S.triangles) (hτ : τ ∈ refinedTriangles hK' A) (haτ : a ⊆ τ) :
    ∃ t ∈ A, openFace τ ⊆ openFace t ∧ ρ ⊆ t := by
  obtain ⟨-, t, ht, hτt⟩ := mem_refinedTriangles.1 hτ
  exact ⟨t, ht, hτt, IsSubdivision.carrier_subset_of_subset ha hρ haρ
    (mem_complex S (hA ht)) haτ hτt⟩

omit [FiniteDimensional ℝ E] in
include hsub in
/-- Two white faces share a vertex of the subdivision only on an axis at both their corners. -/
private theorem white_meet_refined (k l : C × Bool)
    (hk : v ∈ vertices (refinedTriangles hK' (S.white k)))
    (hl : v ∈ vertices (refinedTriangles hK' (S.white l))) :
    Relation.EqvGen (fun a b => F.whiteNext a = b) k l ∨
      ∃ c, (∃ ρ ∈ chainEdges (S.axis c) (S.axisLength c), v ∈ convexHull ℝ (ρ : Set E)) ∧
        (∃ b, Relation.EqvGen (fun a b => F.whiteNext a = b) k (c, b)) ∧
        ∃ b, Relation.EqvGen (fun a b => F.whiteNext a = b) l (c, b) := by
  obtain ⟨σ, hσ, hvσ⟩ := mem_vertices.1 hk
  obtain ⟨τ, hτ, hvτ⟩ := mem_vertices.1 hl
  have hv : ({v} : Finset E) ∈ K'.faces :=
    K'.down_closed (mem_refinedTriangles.1 hσ).1.1 (singleton_subset_iff.2 hvσ) (by simp)
  obtain ⟨ρ, hρ, hvρ⟩ := hsub.exists_openFace_subset hv
  have hvρ' : v ∈ openFace ρ := hvρ (by rw [openFace_singleton]; rfl)
  obtain ⟨t, ht, -, hρt⟩ := exists_carrier_pair hK' hv hρ hvρ (S.white_subset k) hσ
    (singleton_subset_iff.2 hvσ)
  obtain ⟨s, hs, -, hρs⟩ := exists_carrier_pair hK' hv hρ hvρ (S.white_subset l) hτ
    (singleton_subset_iff.2 hvτ)
  have ht3 := S.isEmbedded.card_eq t (S.white_subset _ ht)
  have hs3 := S.isEmbedded.card_eq s (S.white_subset _ hs)
  have := (K'.nonempty_of_mem_faces hv).card_pos.trans_le
    (card_le_of_openFace_subset (K'.indep hv) hvρ)
  rcases (show ρ.card = 1 ∨ ρ.card = 2 ∨ 3 ≤ ρ.card by omega) with h | h | h
  · obtain ⟨u, rfl⟩ := card_eq_one.1 h
    rw [openFace_singleton, Set.mem_singleton_iff] at hvρ'
    subst hvρ'
    refine (S.white_meet k l v (mem_vertices.2 ⟨t, ht, singleton_subset_iff.1 hρt⟩)
      (mem_vertices.2 ⟨s, hs, singleton_subset_iff.1 hρs⟩)).imp id ?_
    rintro ⟨c, ⟨i, hi, rfl⟩, h'⟩
    obtain ⟨e, he, hie⟩ := exists_mem_chainEdges (p := S.axis c) (S.axisLength_pos c) hi
    exact ⟨c, ⟨e, he, subset_convexHull ℝ _ hie⟩, h'⟩
  · by_cases ha : ∃ c, ρ ∈ chainEdges (S.axis c) (S.axisLength c)
    · obtain ⟨c, hc⟩ := ha
      have key : ∀ {j : C × Bool} {r : Finset E}, r ∈ S.white j → ρ ⊆ r →
          ∃ b, Relation.EqvGen (fun a b => F.whiteNext a = b) j (c, b) := by
        intro j r hr hρr
        obtain ⟨b, hb | hb⟩ := S.exists_of_mem_axis c ρ hc r (S.white_subset _ hr) hρr
        · exact ⟨b, S.white_apart _ _ r hr hb⟩
        · exact absurd hb (Finset.disjoint_left.1 (S.disjoint_white_black _ _) hr)
      exact .inr ⟨c, ⟨ρ, hc, openFace_subset_convexHull ρ hvρ'⟩, key ht hρt, key hs hρs⟩
    refine .inl ?_
    by_cases hb : ∃ j, ρ ∈ chainEdges (S.link j) (S.linkLength j)
    · obtain ⟨j, hj⟩ := hb
      have key : ∀ {i : C × Bool} {r : Finset E}, r ∈ S.white i → ρ ⊆ r →
          Relation.EqvGen (fun a b => F.whiteNext a = b) i (F.under j) := fun {i r} hr hρr =>
        (S.mem_of_mem_link j ρ hj r (S.white_subset _ hr) hρr).elim (S.white_apart _ _ r hr)
          fun h => absurd h (Finset.disjoint_left.1 (S.disjoint_white_black _ _) hr)
      exact .trans _ _ _ (key ht hρt) (key hs hρs).symm
    push Not at ha hb
    exact S.white_apart k l s ((S.same_face ρ (mem_edges.2 ⟨h, t, S.white_subset _ ht, hρt⟩) ha hb
      t (S.white_subset _ ht) s (S.white_subset _ hs) hρt hρs k).1 ht) hs
  · obtain rfl := eq_of_subset_of_card_le hρt (by omega)
    obtain rfl := eq_of_subset_of_card_le hρs (by omega)
    exact .inl (S.white_apart k l ρ ht hs)

omit [FiniteDimensional ℝ E] in
include hK' hsub in
/-- Next to an open refined triangle there are only that triangle and what is next to the
triangle that carries it. -/
private theorem eventually_near {t : Finset E} (hτ : τ ∈ K'.faces) (h3 : τ.card = 3)
    (ht : t ∈ S.triangles) {x : E} (hx : x ∈ openFace τ) {Q : E → Prop}
    (h : ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ (t : Set E) ∨ Q y) :
    ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ (τ : Set E) ∨ Q y := by
  obtain ⟨U, hUo, hxU, hU⟩ := exists_star_nhds hK' hτ hx
  filter_upwards [h, hUo.mem_nhds hxU] with y hy hyU
  refine hy.imp (fun hy => ?_) id
  obtain ⟨s, hs, hτs, hys⟩ := hU y ⟨hsub.space_eq ▸
    Geometry.SimplicialComplex.convexHull_subset_space (mem_complex S ht) hy, hyU⟩
  obtain ⟨σ, hσ, hsσ⟩ := hsub.exists_openFace_subset hs
  obtain rfl := eq_of_subset_of_card_le hτs (h3 ▸
    (card_le_of_openFace_subset (K'.indep hs) hsσ).trans (IsEmbedded.card_le_of_mem_complex hσ))
  exact openFace_subset_convexHull τ hys

/-- A triangle inside another spans the same directions. -/
private theorem vectorSpan_eq_of_openFace_subset {t : Finset E} (hτ : τ ∈ K'.faces)
    (h3 : τ.card = 3) (ht : t ∈ S.triangles) (hτt : openFace τ ⊆ openFace t) :
    vectorSpan ℝ (τ : Set E) = vectorSpan ℝ (t : Set E) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · refine (vectorSpan_mono ℝ ((subset_convexHull ℝ _).trans
      (convexHull_subset_of_openFace_subset hτt))).trans_eq ?_
    rw [← direction_affineSpan, ← direction_affineSpan, affineSpan_convexHull]
  · have key : ∀ {r : Finset E}, AffineIndependent ℝ ((↑) : r → E) → r.card = 3 →
        Module.finrank ℝ (vectorSpan ℝ (r : Set E)) = 2 := fun {r} hr h => by
      have := hr.finrank_vectorSpan (n := 2) (by simp [h])
      rwa [Subtype.range_coe_subtype, setOfPred_mem] at this
    rw [key (K'.indep hτ) h3,
      key (S.isEmbedded.affineIndependent t ht) (S.isEmbedded.card_eq t ht)]

variable (S) in
include hK' hsub in
/-- The cells cut along a subdivision of their complex are cells on the same sets, the triangles
being faces of the subdivision. -/
theorem exists_refine :
    ∃ S' : FrameCells F E, (∀ t ∈ S'.triangles, t ∈ K'.faces) ∧ IsImage id S S' := by
  classical
  let R := refinedTriangles hK'
  choose qa ma hma ha0 ham hainj hae hav haU using fun c => exists_refinedChain hK' hsub
    (S.axisLength_pos c) (S.axis_injOn c) fun ρ => axis_mem_complex S
  choose ql ml hml hl0 hlm hlinj hle hlv hlU using fun k => exists_refinedChain hK' hsub
    (S.linkLength_pos k) (S.link_injOn k) fun ρ => link_mem_complex S
  have hR : ∀ {A τ}, τ ∈ R A → τ ∈ K'.faces ∧ τ.card = 3 ∧ ∃ t ∈ A, openFace τ ⊆ openFace t :=
    fun h => ⟨(mem_refinedTriangles.1 h).1.1, (mem_refinedTriangles.1 h).1.2,
      (mem_refinedTriangles.1 h).2⟩
  have hmono : ∀ {A B : Finset (Finset E)}, A ⊆ B → R A ⊆ R B := fun hAB τ h => by
    obtain ⟨hτ, h3, t, ht, hτt⟩ := hR h
    exact mem_refinedTriangles.2 ⟨⟨hτ, h3⟩, t, hAB ht, hτt⟩
  -- membership transfers to the carrying triangle
  have hiff : ∀ {τ A}, τ ∈ R S.triangles → A ⊆ S.triangles → ∀ t ∈ S.triangles,
      openFace τ ⊆ openFace t → (τ ∈ R A ↔ t ∈ A) := fun h hA t ht hτt =>
    mem_refined_iff hK' (hR h).1 (hR h).2.1 ht hτt hA
  have hspace : ∀ {A}, A ⊆ S.triangles → IsDisc A → IsDisc (R A) ∧
      ⋃ τ ∈ R A, convexHull ℝ (τ : Set E) = ⋃ t ∈ A, convexHull ℝ (t : Set E) := fun hA hd =>
    hsub.isDisc_refinedTriangles hK' (fun t ht => mem_complex S (hA ht)) hd
  have hcover : ∀ {t}, t ∈ S.triangles → ∀ x ∈ convexHull ℝ (t : Set E),
      ∃ τ ∈ R S.triangles, x ∈ convexHull ℝ (τ : Set E) := by
    intro t ht x hx
    have key : ∀ {A}, A ⊆ S.triangles → IsDisc A → t ∈ A →
        ∃ τ ∈ R S.triangles, x ∈ convexHull ℝ (τ : Set E) := fun hA hd htA => by
      obtain ⟨τ, hτ, hxτ⟩ := Set.mem_iUnion₂.1 ((hspace hA hd).2.symm.subset
        (Set.mem_iUnion₂.2 ⟨t, htA, hx⟩))
      exact ⟨τ, hmono hA hτ, hxτ⟩
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := (S.mem_triangles t).1 ht
    exacts [key (S.white_subset k) (S.isDisc_white k) hk,
      key (S.black_subset k) (S.isDisc_black k) hk]
  have hmeet := fun k l v => white_meet_refined hK' hsub (S := S) (v := v) k l
  let S' : FrameCells F E := {
    triangles := R S.triangles
    white := fun k => R (S.white k)
    black := fun k => R (S.black k)
    axis := qa
    axisLength := ma
    link := ql
    linkLength := ml
    parity := S.parity
    upper := S.upper
    lower := S.lower
    mem_triangles := fun τ => by
      constructor
      · intro h
        obtain ⟨-, -, t, ht, hτt⟩ := hR h
        exact ((S.mem_triangles t).1 ht).imp
          (fun ⟨k, hk⟩ => ⟨k, (hiff h (S.white_subset k) t ht hτt).2 hk⟩)
          (fun ⟨k, hk⟩ => ⟨k, (hiff h (S.black_subset k) t ht hτt).2 hk⟩)
      · rintro (⟨k, h⟩ | ⟨k, h⟩)
        exacts [hmono (S.white_subset k) h, hmono (S.black_subset k) h]
    isEmbedded := .of_subset_faces (fun t ht => (hR ht).2.1) fun t ht => (hR ht).1
    isDisc_white := fun k => (hspace (S.white_subset k) (S.isDisc_white k)).1
    isDisc_black := fun k => (hspace (S.black_subset k) (S.isDisc_black k)).1
    white_next := fun k => by rw [S.white_next]
    black_next := fun k => by rw [S.black_next]
    white_apart := fun k l τ hk hl => by
      obtain ⟨-, -, t, ht, hτt⟩ := hR hk
      exact S.white_apart k l t ht ((hiff (hmono (S.white_subset k) hk) (S.white_subset l) t
        (S.white_subset k ht) hτt).1 hl)
    black_apart := fun k l τ hk hl => by
      obtain ⟨-, -, t, ht, hτt⟩ := hR hk
      exact S.black_apart k l t ht ((hiff (hmono (S.black_subset k) hk) (S.black_subset l) t
        (S.black_subset k ht) hτt).1 hl)
    disjoint_white_black := fun k l => Finset.disjoint_left.2 fun τ hk hl => by
      obtain ⟨-, -, t, ht, hτt⟩ := hR hk
      exact Finset.disjoint_left.1 (S.disjoint_white_black k l) ht
        ((hiff (hmono (S.white_subset k) hk) (S.black_subset l) t (S.white_subset k ht) hτt).1 hl)
    white_meet := fun k l v hk hl => (hmeet k l v hk hl).imp id fun ⟨c, hρ, h⟩ => by
      obtain ⟨τ, hτ, hvτ⟩ := mem_vertices.1 hk
      exact ⟨c, hav c v (K'.down_closed (hR hτ).1 (singleton_subset_iff.2 hvτ) (by simp)) hρ, h⟩
    black_meet := fun k l v hk hl => by
      have h := white_meet_refined hK' (S := S.mirror) hsub (v := v) k l hk hl
      simp only [Frame.mirror_whiteNext] at h
      refine h.imp id fun ⟨c, ⟨ρ, hρ, hvρ⟩, h⟩ => ?_
      obtain ⟨τ, hτ, hvτ⟩ := mem_vertices.1 hk
      exact ⟨c, hav c v (K'.down_closed (hR hτ).1 (singleton_subset_iff.2 hvτ) (by simp))
        ⟨ρ, chainEdges_rev (S.axis c) _ ▸ hρ, hvρ⟩, h⟩
    axisLength_pos := hma
    linkLength_pos := hml
    axis_injOn := hainj
    link_injOn := hlinj
    link_zero := fun k => by rw [hl0, ha0, S.link_zero]
    link_last := fun k => by rw [hlm, ham, S.link_last]
    eq_of_mem_axis := fun c c' e he he' => by
      obtain ⟨hef, -, ρ, hρ, heρ⟩ := (hae c e).1 he
      obtain ⟨-, -, ρ', hρ', heρ'⟩ := (hae c' e).1 he'
      obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hef)
      exact S.eq_of_mem_axis c c' ρ hρ (face_eq_of_mem_openFace (axis_mem_complex S hρ)
        (axis_mem_complex S hρ') (heρ hx) (heρ' hx) ▸ hρ')
    eq_of_mem_link := fun k k' e he he' => by
      obtain ⟨hef, -, ρ, hρ, heρ⟩ := (hle k e).1 he
      obtain ⟨-, -, ρ', hρ', heρ'⟩ := (hle k' e).1 he'
      obtain ⟨x, hx⟩ := openFace_nonempty (K'.nonempty_of_mem_faces hef)
      exact S.eq_of_mem_link k k' ρ hρ (face_eq_of_mem_openFace (link_mem_complex S hρ)
        (link_mem_complex S hρ') (heρ hx) (heρ' hx) ▸ hρ')
    card_white_axis := fun k e he => by
      obtain ⟨hef, he2, ρ, hρ, heρ⟩ := (hae k.1 e).1 he
      exact (card_filter_of_chain hK' hsub hρ (axis_mem_complex S hρ) hef he2 heρ
        (S.white_subset k)).trans (S.card_white_axis k ρ hρ)
    card_black_axis := fun k e he => by
      obtain ⟨hef, he2, ρ, hρ, heρ⟩ := (hae k.1 e).1 he
      exact (card_filter_of_chain hK' hsub hρ (axis_mem_complex S hρ) hef he2 heρ
        (S.black_subset k)).trans (S.card_black_axis k ρ hρ)
    exists_of_mem_axis := fun c e he τ hτ heτ => by
      obtain ⟨hef, -, ρ, hρ, heρ⟩ := (hae c e).1 he
      obtain ⟨t, ht, hτt, hρt⟩ := exists_carrier_pair hK' hef (axis_mem_complex S hρ) heρ
        subset_rfl hτ heτ
      obtain ⟨b, hb⟩ := S.exists_of_mem_axis c ρ hρ t ht hρt
      exact ⟨b, hb.imp (hiff hτ (S.white_subset _) t ht hτt).2
        (hiff hτ (S.black_subset _) t ht hτt).2⟩
    card_white_link := fun k e he => by
      obtain ⟨hef, he2, ρ, hρ, heρ⟩ := (hle k e).1 he
      exact (card_filter_of_chain hK' hsub hρ (link_mem_complex S hρ) hef he2 heρ
        (S.white_subset _)).trans (S.card_white_link k ρ hρ)
    card_black_link := fun k e he => by
      obtain ⟨hef, he2, ρ, hρ, heρ⟩ := (hle k e).1 he
      exact (card_filter_of_chain hK' hsub hρ (link_mem_complex S hρ) hef he2 heρ
        (S.black_subset k)).trans (S.card_black_link k ρ hρ)
    mem_of_mem_link := fun k e he τ hτ heτ => by
      obtain ⟨hef, -, ρ, hρ, heρ⟩ := (hle k e).1 he
      obtain ⟨t, ht, hτt, hρt⟩ := exists_carrier_pair hK' hef (link_mem_complex S hρ) heρ
        subset_rfl hτ heτ
      exact (S.mem_of_mem_link k ρ hρ t ht hρt).imp (hiff hτ (S.white_subset _) t ht hτt).2
        (hiff hτ (S.black_subset _) t ht hτt).2
    card_inner := fun e he ha hl => by
      obtain ⟨he2, τ, hτ, heτ⟩ := mem_edges.1 he
      have hef : e ∈ K'.faces :=
        K'.down_closed (hR hτ).1 heτ (card_pos.1 (by omega))
      obtain ⟨ρ, hρ, heρ, ⟨hρ2, hρe⟩ | ⟨hρ3, hρt⟩⟩ := exists_edge_carrier (S := S) hsub hef he2
      · rw [hsub.card_refinedTriangles_filter hK' (fun t ht => mem_complex S ht)
          (fun t ht => S.isEmbedded.card_eq t ht) hef he2 hρ heρ, if_neg (by omega)]
        exact S.card_inner ρ hρe (fun c hc => ha c ((hae c e).2 ⟨hef, he2, ρ, hc, heρ⟩))
          fun k hk => hl k ((hle k e).2 ⟨hef, he2, ρ, hk, heρ⟩)
      · rw [hsub.card_refinedTriangles_filter hK' (fun t ht => mem_complex S ht)
          (fun t ht => S.isEmbedded.card_eq t ht) hef he2 hρ heρ, if_pos hρ3, if_pos hρt]
    same_face := fun e he ha hl σ hσ τ hτ heσ heτ k => by
      obtain ⟨he2, -⟩ := mem_edges.1 he
      have hef : e ∈ K'.faces := K'.down_closed (hR hσ).1 heσ (card_pos.1 (by omega))
      obtain ⟨ρ, hρ, heρ, hcase⟩ := exists_edge_carrier (S := S) hsub hef he2
      obtain ⟨s, hs, hσs, hρs⟩ := exists_carrier_pair hK' hef hρ heρ subset_rfl hσ heσ
      obtain ⟨t, ht, hτt, hρt⟩ := exists_carrier_pair hK' hef hρ heρ subset_rfl hτ heτ
      rw [hiff hσ (S.white_subset k) s hs hσs, hiff hτ (S.white_subset k) t ht hτt,
        hiff hσ (S.black_subset k) s hs hσs, hiff hτ (S.black_subset k) t ht hτt]
      rcases hcase with ⟨-, hρe⟩ | ⟨hρ3, -⟩
      · exact S.same_face ρ hρe (fun c hc => ha c ((hae c e).2 ⟨hef, he2, ρ, hc, heρ⟩))
          (fun j hj => hl j ((hle j e).2 ⟨hef, he2, ρ, hj, heρ⟩)) s hs t ht hρs hρt k
      · obtain rfl := eq_of_subset_of_card_le hρs (by rw [S.isEmbedded.card_eq s hs, hρ3])
        obtain rfl := eq_of_subset_of_card_le hρt (by rw [S.isEmbedded.card_eq t ht, hρ3])
        exact ⟨id, id⟩
    parity_eq := fun B hB hd => S.parity_eq B hB fun t ht => Set.disjoint_left.2 fun x hxB hx =>
      let ⟨τ, hτ, hxτ⟩ := hcover ht x hx
      Set.disjoint_left.1 (hd τ hτ) hxB hxτ
    parity_flip := fun τ hτ m hm _ d hd => by
      obtain ⟨hτf, h3, t, ht, hτt⟩ := hR hτ
      refine S.parity_flip t ht m (hτt hm) (fun t' ht' hne hm' => hne ?_) d
        (vectorSpan_eq_of_openFace_subset hτf h3 ht hτt ▸ hd)
      exact (eq_of_subset_of_card_le (face_subset_of_mem (mem_complex S ht) (mem_complex S ht')
        (hτt hm) hm') (by rw [S.isEmbedded.card_eq t ht, S.isEmbedded.card_eq t' ht'])).symm
    isOpen_upper := S.isOpen_upper
    isOpen_lower := S.isOpen_lower
    parity_upper := S.parity_upper
    parity_lower := S.parity_lower
    disjoint_upper := S.disjoint_upper
    disjoint_lower := S.disjoint_lower
    near_axis := fun c e he x hx => by
      obtain ⟨-, -, ρ, hρ, heρ⟩ := (hae c e).1 he
      exact (S.near_axis c ρ hρ x (heρ hx)).mono fun y hy =>
        hy.imp (fun ⟨t, ht, hyt⟩ => hcover ht y hyt) id
    near_white := fun k e he τ hτ heτ x hx => by
      obtain ⟨hef, -, ρ, hρ, heρ⟩ := (hae k.1 e).1 he
      obtain ⟨t, ht, hτt, hρt⟩ := exists_carrier_pair hK' hef (axis_mem_complex S hρ) heρ
        (S.white_subset k) hτ heτ
      exact eventually_near hK' hsub (hR hτ).1 (hR hτ).2.1 (S.white_subset k ht) hx
        (S.near_white k ρ hρ t ht hρt x (hτt hx))
    near_black := fun k e he τ hτ heτ x hx => by
      obtain ⟨hef, -, ρ, hρ, heρ⟩ := (hae k.1 e).1 he
      obtain ⟨t, ht, hτt, hρt⟩ := exists_carrier_pair hK' hef (axis_mem_complex S hρ) heρ
        (S.black_subset k) hτ heτ
      exact eventually_near hK' hsub (hR hτ).1 (hR hτ).2.1 (S.black_subset k ht) hx
        (S.near_black k ρ hρ t ht hρt x (hτt hx)) }
  exact ⟨S', fun t ht => (hR ht).1,
    { white_space := fun k => by
        rw [Set.image_id]; exact (hspace (S.white_subset k) (S.isDisc_white k)).2
      black_space := fun k => by
        rw [Set.image_id]; exact (hspace (S.black_subset k) (S.isDisc_black k)).2
      axis_space := fun c => by rw [Set.image_id]; exact haU c
      link_space := fun k => by rw [Set.image_id]; exact hlU k
      axis_zero := ha0
      axis_last := ham
      parity_apply := fun _ => rfl
      upper_eq := fun k => (Set.image_id _).symm
      lower_eq := fun k => (Set.image_id _).symm }⟩

variable (S) in
/-- Finitely many points of the link can be made vertices of the cells and of their edges of the
link, each face with all vertices on the link lying in the link. -/
theorem exists_refine_vertices (N : Finset E) (hN : (N : Set E) ⊆ S.linkSet) :
    ∃ S' : FrameCells F E, IsImage id S S' ∧
      (∀ t ∈ S'.triangles, ∀ a ⊆ t,
        (a : Set E) ⊆ S'.linkSet → convexHull ℝ (a : Set E) ⊆ S'.linkSet) ∧
      N ⊆ vertices S'.triangles ∧ ∀ x ∈ N, ∀ k,
        x ∈ ⋃ e ∈ chainEdges (S'.link k) (S'.linkLength k), convexHull ℝ (e : Set E) →
          ∃ j ≤ S'.linkLength k, S'.link k j = x := by
  set L : Set (Finset E) := {e | ∃ k, e ∈ chainEdges (S.link k) (S.linkLength k)} with hL
  have hLfin : L.Finite :=
    S.isEmbedded.finite_complex.subset fun _ ⟨_, he⟩ => link_mem_complex S he
  obtain ⟨K', hK', hsub, -, hfull⟩ := exists_subdivision S.isEmbedded.finite_complex ∅
    (S := L ∪ (fun x : E => ({x} : Finset E)) '' N) (hLfin.union (N.finite_toSet.image _))
  obtain ⟨S', hfaces, h⟩ := exists_refine S hK' hsub
  have hlink : S'.linkSet = ⋃ e ∈ L, convexHull ℝ ((e : Finset E) : Set E) := by
    rw [h.linkSet_eq, Set.image_id]
    ext x
    simp only [hL, linkSet, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨k, e, he, hx⟩ => ⟨e, ⟨k, he⟩, hx⟩, fun ⟨e, ⟨k, he⟩, hx⟩ => ⟨k, e, he, hx⟩⟩
  have hspace : K'.space = S'.space := by
    rw [hsub.space_eq, h.space_eq, Set.image_id]
    exact S.isEmbedded.complex_space
  -- a point of `N` is a vertex of the subdivision
  have hsingle : ∀ x ∈ N, ({x} : Finset E) ∈ K'.faces := fun x hx => by
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.1 (hN hx)
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxk
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace (K := K') (x := x) (hsub.space_eq ▸
      Geometry.SimplicialComplex.convexHull_subset_space (link_mem_complex S he) hxe)
    have hle := hfull {{x}} (by simpa using .inr hx) s hs (.inr ⟨x, hxs, by simp⟩)
    have hsx : s = {x} := (K'.nonempty_of_mem_faces hs).subset_singleton_iff.1 fun v hv => by
      simpa using hle (subset_convexHull ℝ _ hv)
    exact hsx ▸ hs
  -- and of each face through it
  have hmem : ∀ x ∈ N, ∀ s ∈ K'.faces, x ∈ convexHull ℝ (s : Set E) → x ∈ s := fun x hx s hs hxs =>
    singleton_subset_iff.1 (face_subset_of_mem (hsingle x hx) hs
      (by rw [openFace_singleton]; rfl) hxs)
  refine ⟨S', h, fun t ht a hat ha => ?_, fun x hx => ?_, fun x hx k hxk => ?_⟩
  · rcases a.eq_empty_or_nonempty with rfl | hne
    · simp
    rw [hlink] at ha ⊢
    exact hfull L Set.subset_union_left a (K'.down_closed (hfaces t ht) hat hne) (.inl ha)
  · obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 (hspace.subset
      (openFace_subset_space (hsingle x hx) (by rw [openFace_singleton]; rfl)))
    exact mem_vertices.2 ⟨t, ht, hmem x hx t (hfaces t ht) hxt⟩
  · obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.1 hxk
    obtain ⟨t, ht⟩ := card_pos.1 ((S'.card_black_link k e he).symm ▸ Nat.one_pos)
    obtain ⟨htk, het⟩ := mem_filter.1 ht
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    have hxi := hmem x hx _ (K'.down_closed (hfaces t (S'.black_subset k htk)) het (by simp)) hxe
    rw [mem_range] at hi
    rcases mem_insert.1 hxi with rfl | hxi
    · exact ⟨i, hi.le, rfl⟩
    · exact ⟨i + 1, hi, (mem_singleton.1 hxi).symm⟩

variable (S) in
/-- Some finer cells have each face with all vertices on the link inside the link. -/
theorem exists_refine_full :
    ∃ S' : FrameCells F E, IsImage id S S' ∧ ∀ t ∈ S'.triangles, ∀ a ⊆ t,
      (a : Set E) ⊆ S'.linkSet → convexHull ℝ (a : Set E) ⊆ S'.linkSet :=
  let ⟨S', h, hfull, _⟩ := exists_refine_vertices S ∅ (by simp)
  ⟨S', h, hfull⟩

end Refine

end FrameCells

end Canon.Flyping
