import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The Euler characteristic of a connected set of triangles

With coefficients mod 2 the coboundary from triangles to interior edges lands in the cycles
relative to the boundary. Counting dimensions bounds the Euler characteristic by two, by one in
the presence of a boundary, and shows that in the extreme cases every relative cycle of edges
separates.
-/

namespace Canon.TriangleSurface

open Finset

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)}

/-- The edges which are not boundary edges. -/
def interior (T : Finset (Finset α)) : Finset (Finset α) :=
  edges T \ boundary T

/-- The vertices which lie on no boundary edge. -/
def interiorVertices (T : Finset (Finset α)) : Finset α :=
  vertices T \ vertices (boundary T)

/-- The mod 2 coboundary of a function on triangles. -/
def coboundary (T : Finset (Finset α)) (R : Finset α → ZMod 2) (e : Finset α) : ZMod 2 :=
  ∑ t ∈ T.filter (e ⊆ ·), R t

/-- The mod 2 sum of a function over the edges of `Z` at a vertex. -/
def edgeSum (Z : Finset (Finset α)) (z : Finset α → ZMod 2) (v : α) : ZMod 2 :=
  ∑ e ∈ Z.filter (v ∈ ·), z e

/-- Membership in the edges. -/
theorem mem_edges {e : Finset α} : e ∈ edges T ↔ e.card = 2 ∧ ∃ t ∈ T, e ⊆ t := by
  simp only [edges, mem_biUnion, mem_powersetCard]
  grind

/-- Membership in the vertices. -/
theorem mem_vertices {v : α} : v ∈ vertices T ↔ ∃ t ∈ T, v ∈ t := by
  simp [vertices]

/-- The boundary consists of edges. -/
theorem boundary_subset_edges : boundary T ⊆ edges T := Finset.filter_subset _ _

/-- Vertices of edges are vertices. -/
theorem vertices_edges_subset : vertices (edges T) ⊆ vertices T := fun v hv => by
  obtain ⟨e, he, hv⟩ := mem_vertices.1 hv
  obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
  exact mem_vertices.2 ⟨t, ht, het hv⟩

/-- Vertices of boundary edges are vertices. -/
theorem vertices_boundary_subset : vertices (boundary T) ⊆ vertices T :=
  (biUnion_subset_biUnion_of_subset_left _ boundary_subset_edges).trans vertices_edges_subset

/-- An edge lies in at least one triangle. -/
theorem one_le_degree {e : Finset α} (he : e ∈ edges T) : 1 ≤ degree T e := by
  obtain ⟨t, ht, het⟩ := (mem_edges.1 he).2
  exact card_pos.2 ⟨t, by simp [ht, het]⟩

/-- An interior edge lies in exactly two triangles when no edge lies in more. -/
theorem degree_eq_two (hd : ∀ e ∈ edges T, degree T e ≤ 2) {e : Finset α}
    (he : e ∈ interior T) : degree T e = 2 := by
  simp only [interior, boundary, mem_sdiff, mem_filter, not_and] at he
  have := hd e he.1
  have := one_le_degree he.1
  have := he.2 he.1
  omega

/-- A pair with a given member inside a triangle: there are two. -/
theorem card_pairs_at {t : Finset α} (ht : t.card = 3) {v : α} (hv : v ∈ t) :
    ((t.powersetCard 2).filter (v ∈ ·)).card = 2 := by
  have h : (t.powersetCard 2).filter (v ∈ ·) = (t.erase v).image fun w => ({v, w} : Finset α) := by
    ext e
    simp only [mem_filter, mem_powersetCard, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨het, hc⟩, hve⟩
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
      rcases mem_insert.1 hve with rfl | hve
      · exact ⟨b, ⟨hab.symm, het (by simp)⟩, rfl⟩
      · rw [mem_singleton] at hve
        subst hve
        exact ⟨a, ⟨hab, het (by simp)⟩, Finset.pair_comm _ _⟩
    · rintro ⟨w, ⟨hwv, hwt⟩, rfl⟩
      exact ⟨⟨by simp [insert_subset_iff, hv, hwt], card_pair hwv.symm⟩, by simp⟩
  rw [h, card_image_of_injOn, card_erase_of_mem hv, ht]
  intro a ha b hb hab
  simp only [coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
  have : a ∈ ({v, b} : Finset α) := by simp only [← hab, mem_insert, mem_singleton, or_true]
  simpa [ha.2] using this

/-- At every vertex the coboundary of triangles sums to zero over all edges. -/
theorem edgeSum_coboundary (h3 : ∀ t ∈ T, t.card = 3) (R : Finset α → ZMod 2) (v : α) :
    edgeSum (edges T) (coboundary T R) v = 0 := by
  simp only [edgeSum, coboundary]
  rw [sum_comm' (t' := T.filter (v ∈ ·))
    (s' := fun t => ((t.powersetCard 2).filter (v ∈ ·)))]
  · refine sum_eq_zero fun t ht => ?_
    rw [mem_filter] at ht
    rw [sum_const, card_pairs_at (h3 t ht.1) ht.2, two_nsmul, CharTwo.add_self_eq_zero]
  · intro e t
    simp only [mem_filter, mem_powersetCard, mem_edges]
    grind

/-- A vertex of a boundary edge lies on at least two of them. -/
theorem two_le_card_boundary_at (h3 : ∀ t ∈ T, t.card = 3) (hd : ∀ e ∈ edges T, degree T e ≤ 2)
    {v : α} (hv : v ∈ vertices (boundary T)) : 2 ≤ ((boundary T).filter (v ∈ ·)).card := by
  have h := edgeSum_coboundary h3 (fun _ => 1) v
  have key : ∀ e ∈ (edges T).filter (v ∈ ·),
      coboundary T (fun _ => 1) e = if e ∈ boundary T then 1 else 0 := by
    intro e he
    simp only [coboundary, sum_const, nsmul_one]
    change ((degree T e : ℕ) : ZMod 2) = _
    split_ifs with hb
    · simp [(mem_filter.1 hb).2]
    · rw [degree_eq_two hd (mem_sdiff.2 ⟨(mem_filter.1 he).1, hb⟩)]; rfl
  rw [edgeSum, sum_congr rfl key, sum_boole,
    show (((edges T).filter (v ∈ ·)).filter (· ∈ boundary T)) = (boundary T).filter (v ∈ ·) by
      ext e
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨boundary_subset_edges h.1, h.2⟩, h.1⟩⟩] at h
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  have hpos : 0 < ((boundary T).filter (v ∈ ·)).card := card_pos.2 ⟨e, by simp [he, hve]⟩
  have := (ZMod.natCast_eq_zero_iff_even).1 h
  obtain ⟨k, hk⟩ := this
  omega

/-- There are no more boundary vertices than boundary edges; with equality each of them lies on
exactly two. -/
theorem card_vertices_boundary_le (h3 : ∀ t ∈ T, t.card = 3)
    (hd : ∀ e ∈ edges T, degree T e ≤ 2) :
    (vertices (boundary T)).card ≤ (boundary T).card ∧
      ((vertices (boundary T)).card = (boundary T).card →
        ∀ v ∈ vertices (boundary T), ((boundary T).filter (v ∈ ·)).card = 2) := by
  have hsum : ∑ v ∈ vertices (boundary T), ((boundary T).filter (v ∈ ·)).card =
      2 * (boundary T).card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    rw [sum_boole, ← (mem_edges.1 (boundary_subset_edges he)).1]
    have : (vertices (boundary T)).filter (· ∈ e) = e := by
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hw => mem_vertices.2 ⟨e, he, hw⟩
    simp [this]
  have h2 : ∀ v ∈ vertices (boundary T), 2 ≤ ((boundary T).filter (v ∈ ·)).card :=
    fun v hv => two_le_card_boundary_at h3 hd hv
  have hle := sum_le_sum h2
  rw [sum_const, smul_eq_mul, hsum] at hle
  refine ⟨by omega, fun heq => ?_⟩
  have : ∑ v ∈ vertices (boundary T), 2 =
      ∑ v ∈ vertices (boundary T), ((boundary T).filter (v ∈ ·)).card := by
    rw [sum_const, smul_eq_mul, hsum, heq, mul_comm]
  exact fun v hv => ((sum_eq_sum_iff_of_le h2).1 this v hv).symm

/-- In a connected set of triangles the vertices are joined through edges. -/
theorem vertex_induction (hT : IsConnected T) {P : α → Prop}
    (hstep : ∀ e ∈ edges T, ∀ a ∈ e, ∀ b ∈ e, P a → P b) {v : α} (hv : v ∈ vertices T)
    (hPv : P v) {w : α} (hw : w ∈ vertices T) : P w := by
  have tri : ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, P a → P b := by
    intro t ht a ha b hb hPa
    rcases eq_or_ne a b with rfl | hne
    · exact hPa
    · refine hstep {a, b} (mem_edges.2 ⟨card_pair hne, t, ht, ?_⟩) a (by simp) b (by simp) hPa
      simp [insert_subset_iff, ha, hb]
  obtain ⟨s, hs, hvs⟩ := mem_vertices.1 hv
  obtain ⟨t, ht, hwt⟩ := mem_vertices.1 hw
  suffices h : ∀ u, Relation.ReflTransGen (Adj T fun _ => True) s u → ∀ x ∈ u, P x from
    h t (hT.2 s hs t ht) w hwt
  intro u hu
  induction hu with
  | refl => exact fun x hx => tri s hs v hvs x hx hPv
  | @tail u u' _ huu ih =>
    obtain ⟨-, hu', e, he, -, heu, heu'⟩ := huu
    obtain ⟨a, ha⟩ : e.Nonempty := card_pos.1 (by rw [(mem_edges.1 he).1]; norm_num)
    exact fun x hx => tri u' hu' a (heu' ha) x hx (ih a (heu ha))

/-- An edge with an interior vertex is interior. -/
theorem mem_interior_of_mem {e : Finset α} (he : e ∈ edges T) {v : α} (hv : v ∈ e)
    (hi : v ∉ vertices (boundary T)) : e ∈ interior T :=
  mem_sdiff.2 ⟨he, fun hb => hi (mem_vertices.2 ⟨e, hb, hv⟩)⟩

/-- The sum at each vertex of the indicator of one edge. -/
theorem edgeSum_single {Z : Finset (Finset α)} {e : Finset α} (he : e ∈ Z) (v : α) :
    edgeSum Z (fun e' => if e' = e then 1 else 0) v = if v ∈ e then 1 else 0 := by
  simp only [edgeSum, sum_ite_eq', mem_filter, he, true_and]

/-- Interior edges join any vertex to a given one: some interior chain has the two as its only
interior ends, and meets any set of boundary vertices closed under boundary edges as they do. -/
theorem exists_chain (hT : IsConnected T) {A : Finset α}
    (hAc : ∀ e ∈ boundary T, ∀ a ∈ e, ∀ b ∈ e, a ∈ A → b ∈ A)
    {b v : α} (hb : b ∈ vertices T) (hv : v ∈ vertices T) :
    ∃ z : Finset α → ZMod 2,
      (∀ u ∈ interiorVertices T,
        edgeSum (interior T) z u = (if u = b then 1 else 0) + if u = v then 1 else 0) ∧
      ∑ u ∈ A, edgeSum (interior T) z u =
        (if b ∈ A then 1 else 0) + if v ∈ A then 1 else 0 := by
  refine vertex_induction hT (P := fun v => ∃ z : Finset α → ZMod 2,
    (∀ u ∈ interiorVertices T,
      edgeSum (interior T) z u = (if u = b then 1 else 0) + if u = v then 1 else 0) ∧
    ∑ u ∈ A, edgeSum (interior T) z u =
      (if b ∈ A then 1 else 0) + if v ∈ A then 1 else 0) ?_ hb
    ⟨0, fun u _ => by simp [edgeSum, CharTwo.add_self_eq_zero],
      by simp [edgeSum, CharTwo.add_self_eq_zero]⟩ hv
  rintro e he a ha c hc ⟨z, hz, hzA⟩
  rcases eq_or_ne a c with rfl | hac
  · exact ⟨z, hz, hzA⟩
  by_cases heb : e ∈ boundary T
  · refine ⟨z, fun u hu => ?_, ?_⟩
    · have hni : ∀ x ∈ e, u ≠ x := fun x hx h =>
        (mem_sdiff.1 hu).2 (mem_vertices.2 ⟨e, heb, h ▸ hx⟩)
      rw [hz u hu, if_neg (hni a ha), if_neg (hni c hc)]
    · have : a ∈ A ↔ c ∈ A := ⟨hAc e heb a ha c hc, hAc e heb c hc a ha⟩
      simp only [hzA, this]
  · have hei : e ∈ interior T := mem_sdiff.2 ⟨he, heb⟩
    have hpair : e = {a, c} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, ha, hc])
      (by rw [(mem_edges.1 he).1, card_pair hac])).symm
    have hind : ∀ u, (if u ∈ e then (1 : ZMod 2) else 0) =
        (if u = a then 1 else 0) + if u = c then 1 else 0 := by
      intro u
      rcases eq_or_ne u a with rfl | hua
      · simp [hpair, hac]
      · simp [hpair, hua]
    have hadd : ∀ u, edgeSum (interior T) (z + fun e' => if e' = e then 1 else 0) u =
        edgeSum (interior T) z u + ((if u = a then 1 else 0) + if u = c then 1 else 0) := fun u =>
      by
        rw [← hind, ← edgeSum_single hei u]
        simp [edgeSum, sum_add_distrib]
    refine ⟨z + fun e' => if e' = e then 1 else 0, fun u hu => ?_, ?_⟩
    · rw [hadd, hz u hu]
      grind
    · simp only [hadd, sum_add_distrib, hzA, sum_ite_eq']
      grind

/-- A function on triangles without coboundary on interior edges is constant. -/
theorem eq_of_coboundary_eq_zero (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T)
    {R : Finset α → ZMod 2} (hR : ∀ e ∈ interior T, coboundary T R e = 0) {s t : Finset α}
    (hs : s ∈ T) (ht : t ∈ T) : R s = R t := by
  have h := hT.2 s hs t ht
  clear ht
  induction h with
  | refl => rfl
  | @tail u u' _ huu ih =>
    obtain ⟨hu, hu', e, he, -, heu, heu'⟩ := huu
    refine ih.trans ?_
    rcases eq_or_ne u u' with rfl | hne
    · rfl
    have hsub : ({u, u'} : Finset (Finset α)) ⊆ T.filter (e ⊆ ·) := by
      simp [insert_subset_iff, hu, hu', heu, heu']
    have heq := eq_of_subset_of_card_le hsub ((hd e he).trans (card_pair hne).ge)
    have hint : e ∈ interior T := mem_sdiff.2 ⟨he, fun hb => by
      have := card_le_card hsub
      rw [card_pair hne] at this
      have h1 : degree T e = 1 := (mem_filter.1 hb).2
      rw [degree] at h1
      omega⟩
    have := hR e hint
    rw [coboundary, ← heq, sum_pair hne] at this
    exact CharTwo.add_eq_zero.1 this

/-- The coboundary to interior edges, as a linear map. -/
noncomputable def coboundaryMap (T : Finset (Finset α)) :
    (T → ZMod 2) →ₗ[ZMod 2] (interior T → ZMod 2) where
  toFun R e := ∑ t : T, if e.1 ⊆ t.1 then R t else 0
  map_add' R S := by ext e; simp [← sum_add_distrib, ite_add_ite]
  map_smul' c R := by ext e; simp [mul_sum]

/-- The sums at interior vertices, as a linear map. -/
noncomputable def edgeSumMap (T : Finset (Finset α)) :
    (interior T → ZMod 2) →ₗ[ZMod 2] (interiorVertices T → ZMod 2) where
  toFun z v := ∑ e : interior T, if v.1 ∈ e.1 then z e else 0
  map_add' R S := by ext v; simp [← sum_add_distrib, ite_add_ite]
  map_smul' c R := by ext v; simp [mul_sum]

/-- The linear coboundary of a restricted function is its coboundary. -/
theorem coboundaryMap_apply (R : Finset α → ZMod 2) (e : interior T) :
    coboundaryMap T (fun t => R t.1) e = coboundary T R e.1 := by
  simp only [coboundaryMap, LinearMap.coe_mk, AddHom.coe_mk, coboundary, sum_filter]
  exact (sum_subtype T (fun _ => Iff.rfl) (fun t => if e.1 ⊆ t then R t else 0)).symm

/-- The linear sum at a vertex of a restricted function is its sum. -/
theorem edgeSumMap_apply (z : Finset α → ZMod 2) (v : interiorVertices T) :
    edgeSumMap T (fun e => z e.1) v = edgeSum (interior T) z v.1 := by
  simp only [edgeSumMap, LinearMap.coe_mk, AddHom.coe_mk, edgeSum, sum_filter]
  exact (sum_subtype (interior T) (fun _ => Iff.rfl) (fun e => if v.1 ∈ e then z e else 0)).symm

/-- Coboundaries have even sums at interior vertices. -/
theorem range_le_ker (h3 : ∀ t ∈ T, t.card = 3) :
    LinearMap.range (coboundaryMap T) ≤ LinearMap.ker (edgeSumMap T) := by
  classical
  rintro _ ⟨R, rfl⟩
  rw [LinearMap.mem_ker]
  ext v
  let R' : Finset α → ZMod 2 := fun t => if h : t ∈ T then R ⟨t, h⟩ else 0
  have hR : R = fun t : T => R' t.1 := by funext t; simp [R', t.2]
  rw [hR, show coboundaryMap T (fun t : T => R' t.1) = fun e => coboundary T R' e.1 from
    funext (coboundaryMap_apply R'), edgeSumMap_apply, Pi.zero_apply]
  have hz := edgeSum_coboundary h3 R' v.1
  rw [edgeSum] at hz ⊢
  rw [← hz]
  refine sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [mem_filter]
  exact ⟨fun h => ⟨(mem_sdiff.1 h.1).1, h.2⟩,
    fun h => ⟨mem_interior_of_mem h.1 h.2 (mem_sdiff.1 v.2).2, h.2⟩⟩

/-- The kernel of the coboundary of a connected set has dimension one. -/
theorem finrank_ker_coboundaryMap (hd : ∀ e ∈ edges T, degree T e ≤ 2) (hT : IsConnected T) :
    Module.finrank (ZMod 2) (LinearMap.ker (coboundaryMap T)) = 1 := by
  classical
  obtain ⟨s, hs⟩ := hT.1
  have hone : (fun _ : T => (1 : ZMod 2)) ∈ LinearMap.ker (coboundaryMap T) := by
    rw [LinearMap.mem_ker]
    ext e
    rw [coboundaryMap_apply (fun _ => (1 : ZMod 2))]
    simp only [coboundary, sum_const, nsmul_one]
    change ((degree T e.1 : ℕ) : ZMod 2) = 0
    rw [degree_eq_two hd e.2]; rfl
  refine finrank_eq_one (⟨_, hone⟩ : LinearMap.ker (coboundaryMap T)) ?_ fun R => ?_
  · intro h
    exact one_ne_zero (congrFun (congrArg Subtype.val h) ⟨s, hs⟩)
  · let R' : Finset α → ZMod 2 := fun t => if h : t ∈ T then R.1 ⟨t, h⟩ else 0
    refine ⟨R' s, Subtype.ext (funext fun t => ?_)⟩
    have h0 : ∀ e ∈ interior T, coboundary T R' e = 0 := fun e he => by
      rw [← coboundaryMap_apply R' ⟨e, he⟩]
      have : (fun t : T => R' t.1) = R.1 := by funext t; simp [R', t.2]
      rw [this, LinearMap.mem_ker.1 R.2]; rfl
    have := eq_of_coboundary_eq_zero hd hT h0 hs t.2
    simp [this, R', t.2]

/-- Over the interior vertices the sums are onto when there is a boundary, and have image of
codimension at most one in any case. -/
theorem le_finrank_range_edgeSumMap (h3 : ∀ t ∈ T, t.card = 3) (hT : IsConnected T) :
    (interiorVertices T).card ≤ Module.finrank (ZMod 2) (LinearMap.range (edgeSumMap T)) +
      if (boundary T).Nonempty then 0 else 1 := by
  classical
  have hcard : Module.finrank (ZMod 2) (interiorVertices T → ZMod 2) =
      (interiorVertices T).card := by simp
  have chain : ∀ (b : α), b ∈ vertices T → ∀ v : interiorVertices T,
      ∃ z : interior T → ZMod 2, edgeSumMap T z =
        (fun u => if u.1 = b then 1 else 0) + Pi.single v 1 := by
    intro b hb v
    obtain ⟨z, hz, -⟩ := exists_chain hT (A := ∅) (by simp) hb
      (mem_sdiff.1 v.2).1
    refine ⟨fun e => z e.1, funext fun u => ?_⟩
    rw [edgeSumMap_apply, hz u.1 u.2]
    simp only [Pi.add_apply, Pi.single_apply, Subtype.ext_iff]
  split_ifs with hb
  · obtain ⟨e, he⟩ := hb
    obtain ⟨b, hbe⟩ : e.Nonempty :=
      card_pos.1 (by rw [(mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
    have hbB : b ∈ vertices (boundary T) := mem_vertices.2 ⟨e, he, hbe⟩
    have htop : LinearMap.range (edgeSumMap T) = ⊤ := by
      rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) (interiorVertices T)).span_eq, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      obtain ⟨z, hz⟩ := chain b (vertices_boundary_subset hbB) v
      refine ⟨z, ?_⟩
      rw [hz, Pi.basisFun_apply, add_eq_right]
      funext u
      exact if_neg fun h => (mem_sdiff.1 u.2).2 (by rw [h]; exact hbB)
    rw [htop, finrank_top, hcard]; omega
  · obtain ⟨s, hs⟩ := hT.1
    obtain ⟨b, hbs⟩ : s.Nonempty := card_pos.1 (by rw [h3 s hs]; norm_num)
    have hb' : b ∈ interiorVertices T := by
      rw [not_nonempty_iff_eq_empty] at hb
      simp [interiorVertices, vertices, hb]
      exact ⟨s, hs, hbs⟩
    have hle : (⊤ : Submodule (ZMod 2) (interiorVertices T → ZMod 2)) ≤
        LinearMap.range (edgeSumMap T) ⊔ Submodule.span (ZMod 2) {Pi.single ⟨b, hb'⟩ 1} := by
      rw [← (Pi.basisFun (ZMod 2) (interiorVertices T)).span_eq, Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      obtain ⟨z, hz⟩ := chain b (mem_sdiff.1 hb').1 v
      have hsingle : (fun u : interiorVertices T => if u.1 = b then (1 : ZMod 2) else 0) =
          Pi.single ⟨b, hb'⟩ 1 := by funext u; simp [Pi.single_apply, Subtype.ext_iff]
      rw [Pi.basisFun_apply, SetLike.mem_coe,
        show (Pi.single v 1 : interiorVertices T → ZMod 2) =
          edgeSumMap T z + Pi.single ⟨b, hb'⟩ 1 by
          rw [hz, hsingle, add_right_comm, ZModModule.add_self, zero_add]]
      exact Submodule.add_mem_sup ⟨z, rfl⟩ (Submodule.mem_span_singleton_self _)
    have h := (Submodule.finrank_mono hle).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rw [finrank_top, hcard] at h
    have h1 : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) {(Pi.single ⟨b, hb'⟩ 1 : interiorVertices T → ZMod 2)}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    omega

/-- The Euler characteristic splits into an interior and a boundary part. -/
theorem eulerChar_eq_interior_add :
    eulerChar T = ((interiorVertices T).card : ℤ) - (interior T).card + T.card +
      ((vertices (boundary T)).card - (boundary T).card) := by
  have h1 := card_sdiff_add_card_eq_card (vertices_boundary_subset (T := T))
  have h2 := card_sdiff_add_card_eq_card (boundary_subset_edges (T := T))
  rw [eulerChar, interior, interiorVertices]
  omega

/-- A connected set of triangles, no edge in more than two, has Euler characteristic at most two,
and at most one if it has a boundary. -/
theorem eulerChar_le (h3 : ∀ t ∈ T, t.card = 3) (hd : ∀ e ∈ edges T, degree T e ≤ 2)
    (hT : IsConnected T) :
    eulerChar T ≤ if (boundary T).Nonempty then 1 else 2 := by
  have h1 := le_finrank_range_edgeSumMap h3 hT
  have h2 := (edgeSumMap T).finrank_range_add_finrank_ker
  have h3' := (coboundaryMap T).finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono (range_le_ker (T := T) h3)
  have h5 := (card_vertices_boundary_le h3 hd).1
  rw [finrank_ker_coboundaryMap hd hT] at h3'
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2 h3'
  rw [eulerChar_eq_interior_add]
  split_ifs with hb <;> simp only [hb, if_true, if_false] at h1 <;> omega

/-- If the Euler characteristic is the largest possible, every chain of interior edges which is
even at interior vertices is a coboundary, and each boundary vertex lies on two boundary edges. -/
theorem exists_coboundary_eq (h3 : ∀ t ∈ T, t.card = 3) (hd : ∀ e ∈ edges T, degree T e ≤ 2)
    (hT : IsConnected T) (hχ : eulerChar T = if (boundary T).Nonempty then 1 else 2) :
    (∀ z : Finset α → ZMod 2, (∀ v ∈ interiorVertices T, edgeSum (interior T) z v = 0) →
      ∃ R : Finset α → ZMod 2, ∀ e ∈ interior T, coboundary T R e = z e) ∧
    ∀ v ∈ vertices (boundary T), ((boundary T).filter (v ∈ ·)).card = 2 := by
  classical
  have h1 := le_finrank_range_edgeSumMap h3 hT
  have h2 := (edgeSumMap T).finrank_range_add_finrank_ker
  have h3' := (coboundaryMap T).finrank_range_add_finrank_ker
  have h4 := Submodule.finrank_mono (range_le_ker (T := T) h3)
  have h5 := card_vertices_boundary_le (T := T) h3 hd
  have h5' := h5.1
  rw [finrank_ker_coboundaryMap hd hT] at h3'
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2 h3'
  rw [eulerChar_eq_interior_add] at hχ
  have hle : Module.finrank (ZMod 2) (LinearMap.ker (edgeSumMap T)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (coboundaryMap T)) := by
    split_ifs at h1 hχ <;> omega
  have heq : (vertices (boundary T)).card = (boundary T).card := by
    split_ifs at h1 hχ <;> omega
  refine ⟨fun z hz => ?_, h5.2 heq⟩
  have hker : (fun e : interior T => z e.1) ∈ LinearMap.ker (edgeSumMap T) := by
    rw [LinearMap.mem_ker]
    exact funext fun v => (edgeSumMap_apply z v).trans (hz v.1 v.2)
  rw [← Submodule.eq_of_le_of_finrank_le (range_le_ker h3) hle] at hker
  obtain ⟨R, hR⟩ := hker
  refine ⟨fun t => if h : t ∈ T then R ⟨t, h⟩ else 0, fun e he => ?_⟩
  rw [← coboundaryMap_apply _ ⟨e, he⟩]
  refine Eq.trans (congrFun (congrArg _ ?_) _) (congrFun hR ⟨e, he⟩)
  funext t
  simp [t.2]

/-- In a disc any two boundary vertices are joined along the boundary: a set of them closed under
boundary edges is empty or is all of them. -/
theorem IsDisc.eq_vertices_boundary (hT : IsDisc T) {A : Finset α}
    (hA : A ⊆ vertices (boundary T))
    (hAc : ∀ e ∈ boundary T, ∀ a ∈ e, ∀ b ∈ e, a ∈ A → b ∈ A) (hne : A.Nonempty) :
    A = vertices (boundary T) := by
  by_contra hneq
  obtain ⟨b, hb, hbA⟩ := exists_of_ssubset ((Finset.ssubset_iff_subset_ne.2 ⟨hA, hneq⟩))
  obtain ⟨v, hv⟩ := hne
  obtain ⟨z, hz, hzA⟩ := exists_chain hT.connected hAc
    (vertices_boundary_subset hb) (vertices_boundary_subset (hA hv))
  rw [if_neg hbA, if_pos hv, zero_add] at hzA
  have hbd : (boundary T).Nonempty := hT.boundary_nonempty
  obtain ⟨R, hR⟩ := (exists_coboundary_eq hT.card_eq hT.degree_le hT.connected
    (by rw [if_pos hbd]; exact hT.eulerChar_eq)).1 z fun u hu => by
      rw [hz u hu, if_neg fun (h : u = b) => (mem_sdiff.1 hu).2 (by rw [h]; exact hb),
        if_neg fun (h : u = v) => (mem_sdiff.1 hu).2 (by rw [h]; exact hA hv), add_zero]
  have hsplit : ∀ u, edgeSum (interior T) z u = edgeSum (boundary T) (coboundary T R) u := by
    intro u
    have h := edgeSum_coboundary hT.card_eq R u
    rw [edgeSum, show edges T = interior T ∪ boundary T from
      (sdiff_union_of_subset boundary_subset_edges).symm, filter_union,
      sum_union (disjoint_filter_filter (t := boundary T) (by exact sdiff_disjoint)),
      CharTwo.add_eq_zero] at h
    rw [edgeSum, edgeSum, ← h]
    exact sum_congr rfl fun e he => (hR e (mem_filter.1 he).1).symm
  rw [sum_congr rfl fun u _ => hsplit u] at hzA
  unfold edgeSum at hzA
  simp only [sum_filter] at hzA
  rw [sum_comm] at hzA
  refine zero_ne_one (Eq.trans ?_ hzA)
  refine (sum_eq_zero fun e he => ?_).symm
  rw [sum_ite, sum_const_zero, add_zero, sum_const]
  by_cases hmeet : ∃ a ∈ e, a ∈ A
  · obtain ⟨a, hae, haA⟩ := hmeet
    have : A.filter (· ∈ e) = e := by
      ext w
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hw => hAc e he a hae w hw haA
    rw [this, (mem_edges.1 (boundary_subset_edges he)).1, two_nsmul, CharTwo.add_self_eq_zero]
  · have : A.filter (· ∈ e) = ∅ := filter_eq_empty_iff.2 fun w hw hwe => hmeet ⟨w, hwe, hw⟩
    rw [this, card_empty, zero_nsmul]

end Canon.TriangleSurface
