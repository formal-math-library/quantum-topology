/-
Faces of a locally finite convex polyhedron in the unit ball of Euclidean 3-space.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Wedge
import Mathlib.Analysis.Convex.Segment

/-!
# Locally finite convex polyhedra in the ball

A set `A` of covectors of norm above one, finitely many above each bound larger than one, cuts the
body `{p | ∀ a ∈ A, ⟪a, p⟫ ≤ 1}` out of the open unit ball. When no plane `⟪a, p⟫ = 1` passes
through a point of the sphere in the closed body, each face is compact in the open ball.  The
points of the boundary are vertices, edge points or facet points according to the span of their
active covectors; an edge is a segment between two vertices and a facet is a plane convex set
bounded by edges.

## Main definitions

* `LowDimensionalTopology.Polyhedron.IsPolyhedron`, `body`, `boundary`, `directions`, `active`, `face`

## Main results

* `LowDimensionalTopology.Polyhedron.IsPolyhedron.exists_edge_endpoints`
* `LowDimensionalTopology.Polyhedron.IsPolyhedron.exists_exit`
* `LowDimensionalTopology.Polyhedron.IsPolyhedron.existsUnique_smul_mem_boundary`
-/

open Set Metric Topology
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {A : Set E3}

/-- Covectors of planes that meet the ball, finitely many meeting each smaller ball, none through
a point of the sphere in the closed body they cut out. -/
structure IsPolyhedron (A : Set E3) : Prop where
  one_lt_norm : ∀ a ∈ A, 1 < ‖a‖
  finite_norm : ∀ r : ℝ, 1 < r → {a ∈ A | r ≤ ‖a‖}.Finite
  inner_lt_one : ∀ u : E3, ‖u‖ = 1 → (∀ a ∈ A, ⟪a, u⟫ ≤ 1) → ∀ a ∈ A, ⟪a, u⟫ < 1

/-- The body cut out of the open ball. -/
def body (A : Set E3) : Set E3 := {p | ‖p‖ < 1 ∧ ∀ a ∈ A, ⟪a, p⟫ ≤ 1}

/-- The covectors tight at a point. -/
def active (A : Set E3) (p : E3) : Set E3 := {a ∈ A | ⟪a, p⟫ = 1}

/-- The boundary of the body. -/
def boundary (A : Set E3) : Set E3 := {p ∈ body A | (active A p).Nonempty}

/-- The vectors whose ray leaves the body inside the ball. -/
def directions (A : Set E3) : Set E3 := {u | ∃ a ∈ A, ‖u‖ < ⟪a, u⟫}

/-- The smallest face through a point. -/
def face (A : Set E3) (p : E3) : Set E3 := {q ∈ body A | active A p ⊆ active A q}

/-- A vertex: the tight covectors span the space. -/
def IsVertex (A : Set E3) (p : E3) : Prop :=
  p ∈ boundary A ∧ ∀ y, (∀ a ∈ active A p, ⟪a, y⟫ = 0) → y = 0

/-- A point inside a facet: a single covector is tight. -/
def IsFacetPoint (A : Set E3) (p : E3) : Prop := p ∈ body A ∧ ∃ a, active A p = {a}

/-- A point inside an edge. -/
def IsEdgePoint (A : Set E3) (p : E3) : Prop :=
  p ∈ boundary A ∧ ¬IsVertex A p ∧ ¬IsFacetPoint A p

/-- The body is convex. -/
theorem convex_body (A : Set E3) : Convex ℝ (body A) := by
  intro p hp q hq α β hα hβ hαβ
  refine ⟨?_, fun a ha => ?_⟩
  · have := convex_ball (0 : E3) 1 (by simpa using hp.1) (by simpa using hq.1) hα hβ hαβ
    simpa using this
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left (hp.2 a ha) hα, mul_le_mul_of_nonneg_left (hq.2 a ha) hβ]

/-- A covector tight at a point strictly between two points of the body is tight at both. -/
theorem active_combo_subset {p q : E3} (hp : p ∈ body A) (hq : q ∈ body A) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α + β = 1) : active A (α • p + β • q) ⊆ active A p ∩ active A q := by
  rintro a ⟨ha, he⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at he
  have h1 := mul_le_mul_of_nonneg_left (hp.2 a ha) hα.le
  have h2 := mul_le_mul_of_nonneg_left (hq.2 a ha) hβ.le
  refine ⟨⟨ha, le_antisymm (hp.2 a ha) ?_⟩, ⟨ha, le_antisymm (hq.2 a ha) ?_⟩⟩
  · exact le_of_mul_le_mul_left (by linarith) hα
  · exact le_of_mul_le_mul_left (by linarith) hβ

/-- Covectors tight at two points are tight at their combinations. -/
theorem subset_active_combo {p q : E3} (α β : ℝ) (hαβ : α + β = 1) :
    active A p ∩ active A q ⊆ active A (α • p + β • q) := by
  rintro a ⟨⟨ha, h1⟩, -, h2⟩
  refine ⟨ha, ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
  linarith

/-- Boundary points are directions. -/
theorem boundary_subset_directions : boundary A ⊆ directions A := by
  rintro p ⟨⟨hp, -⟩, a, ha, he⟩
  exact ⟨a, ha, by rw [he]; exact hp⟩

/-- The directions form an open set. -/
theorem isOpen_directions (A : Set E3) : IsOpen (directions A) := by
  have h : directions A = ⋃ a ∈ A, {u : E3 | ‖u‖ < ⟪a, u⟫} := by
    ext u; simp [directions]
  rw [h]
  exact isOpen_biUnion fun a _ => isOpen_lt continuous_norm (continuous_const.inner continuous_id)

/-- Zero is no direction. -/
theorem zero_notMem_directions : (0 : E3) ∉ directions A := by
  rintro ⟨a, -, ha⟩
  simp at ha

namespace IsPolyhedron

variable (h : IsPolyhedron A)
include h

/-- Near a point of the ball only the covectors that are at least one there reach one. -/
theorem eventually_subset (p : E3) (hp : ‖p‖ < 1) :
    ∀ᶠ q in 𝓝 p, ‖q‖ < 1 ∧ ∀ a ∈ A, 1 ≤ ⟪a, q⟫ → 1 ≤ ⟪a, p⟫ := by
  set r := (1 + ‖p‖) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have h2 : ∀ᶠ q in 𝓝 p, ∀ a ∈ (h.finite_norm r⁻¹ (one_lt_inv₀ hr0 |>.2 hr1)).toFinset,
      1 ≤ ⟪a, q⟫ → 1 ≤ ⟪a, p⟫ := by
    refine (Filter.eventually_all_finset _).2 fun a _ => ?_
    by_cases ha : 1 ≤ ⟪a, p⟫
    · exact Filter.Eventually.of_forall fun q _ => ha
    · filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually_lt
        continuousAt_const (not_le.1 ha)] with q hq h' using absurd hq (not_lt.2 h')
  filter_upwards [h2, continuous_norm.continuousAt.eventually_lt continuousAt_const
    (show ‖p‖ < r by rw [hr]; linarith)] with q hq hqr
  refine ⟨hqr.trans hr1, fun a ha haq => hq a ?_ haq⟩
  simp only [Finite.mem_toFinset, mem_ofPred_eq]
  refine ⟨ha, ?_⟩
  rw [inv_le_iff_one_le_mul₀ hr0]
  nlinarith [real_inner_le_norm a q, norm_nonneg a]

/-- Only finitely many covectors are tight at a point of the ball. -/
theorem finite_active {p : E3} (hp : ‖p‖ < 1) : (active A p).Finite := by
  rcases eq_or_ne p 0 with rfl | hp0
  · convert finite_empty
    ext a
    simp [active]
  refine (h.finite_norm ‖p‖⁻¹ (one_lt_inv₀ (norm_pos_iff.2 hp0) |>.2 hp)).subset ?_
  rintro a ⟨ha, he⟩
  refine ⟨ha, ?_⟩
  rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hp0)]
  nlinarith [real_inner_le_norm a p]

/-- Near a point of the body the body is cut out by the covectors tight at it. -/
theorem eventually_mem_body {p : E3} (hp : p ∈ body A) :
    ∀ᶠ q in 𝓝 p, ((∀ a ∈ active A p, ⟪a, q⟫ ≤ 1) → q ∈ body A) ∧ active A q ⊆ active A p := by
  filter_upwards [h.eventually_subset p hp.1] with q hq
  refine ⟨fun hle => ⟨hq.1, fun a ha => ?_⟩, fun a ⟨ha, he⟩ => ?_⟩
  · by_contra hlt
    have h1 := le_antisymm (hp.2 a ha) (hq.2 a ha (not_le.1 hlt).le)
    exact hlt (hle a ⟨ha, h1⟩)
  · exact ⟨ha, le_antisymm (hp.2 a ha) (hq.2 a ha he.ge)⟩

/-- A move along a direction of the tangent cone stays in the body and keeps tight exactly the
covectors orthogonal to it. -/
theorem exists_move {p : E3} (hp : p ∈ body A) {y : E3} (hy : ∀ a ∈ active A p, ⟪a, y⟫ ≤ 0) :
    ∃ δ > (0 : ℝ), ∀ ε ∈ Ioo 0 δ, p + ε • y ∈ body A ∧
      active A (p + ε • y) = {a ∈ active A p | ⟪a, y⟫ = 0} := by
  have hlim : Filter.Tendsto (fun ε : ℝ => p + ε • y) (𝓝 0) (𝓝 p) :=
    Continuous.tendsto' (by fun_prop) 0 p (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually (h.eventually_mem_body hp))
  refine ⟨δ, hδ, fun ε ⟨hε0, hεδ⟩ => ?_⟩
  obtain ⟨h1, h2⟩ := hball (show dist ε 0 < δ by rwa [dist_zero_right, Real.norm_of_nonneg hε0.le])
  have hval : ∀ a ∈ active A p, ⟪a, p + ε • y⟫ = 1 + ε * ⟪a, y⟫ := fun a ha => by
    rw [inner_add_right, real_inner_smul_right, ha.2]
  refine ⟨h1 fun a ha => ?_, Set.ext fun a => ⟨fun ha => ⟨h2 ha, ?_⟩, fun ⟨ha, he⟩ => ⟨ha.1, ?_⟩⟩⟩
  · rw [hval a ha]; nlinarith [hy a ha]
  · have := hval a (h2 ha)
    rw [ha.2] at this
    nlinarith
  · rw [hval a ha, he, mul_zero, add_zero]

/-- The face through a boundary point is compact. -/
theorem isCompact_face {p : E3} (hp : p ∈ boundary A) : IsCompact (face A p) := by
  have he : face A p = {q : E3 | q ∈ closedBall 0 1 ∧ (∀ a ∈ A, ⟪a, q⟫ ≤ 1) ∧
      ∀ a ∈ active A p, ⟪a, q⟫ = 1} := by
    ext q
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by simpa using h1.le, h2, fun a ha => (h3 ha).2⟩
    · rintro ⟨h1, h2, h3⟩
      have hq : ‖q‖ < 1 := by
        refine lt_of_le_of_ne (by simpa using h1) fun hq => ?_
        obtain ⟨a, ha⟩ := hp.2
        exact (h.inner_lt_one q hq h2 a ha.1).ne (h3 a ha)
      exact ⟨⟨hq, h2⟩, fun a ha => ⟨ha.1, h3 a ha⟩⟩
  rw [he]
  refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset ?_ fun q hq => hq.1
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact isClosed_closedBall.inter
    ((isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const).inter
    (isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq (continuous_const.inner continuous_id) continuous_const))

/-- The parameters of the face on a line through a boundary point form a bounded closed set. -/
theorem isCompact_face_preimage {p : E3} (hp : p ∈ boundary A) (q : E3) {y : E3} (hy : y ≠ 0) :
    IsCompact {t : ℝ | q + t • y ∈ face A p} := by
  refine (isCompact_Icc (a := -((1 + ‖q‖) / ‖y‖)) (b := (1 + ‖q‖) / ‖y‖)).of_isClosed_subset
    ((h.isCompact_face hp).isClosed.preimage (by fun_prop)) fun t ht => abs_le.1 ?_
  rw [le_div_iff₀ (norm_pos_iff.2 hy), ← Real.norm_eq_abs, ← norm_smul]
  have h1 : ‖q + t • y‖ < 1 := ht.1.1
  have h2 := norm_sub_le (q + t • y) q
  rw [add_sub_cancel_left] at h2
  linarith

/-- Vertices are isolated. -/
theorem eventually_eq_of_isVertex {p : E3} (hp : p ∈ body A) :
    ∀ᶠ q in 𝓝 p, IsVertex A q → q = p := by
  filter_upwards [h.eventually_mem_body hp] with q hq hv
  exact sub_eq_zero.1 (hv.2 (q - p) fun a ha => by
    rw [inner_sub_right, ha.2, (hq.2 ha).2, sub_self])

/-- A compact piece of the body has finitely many vertices. -/
theorem finite_vertices {K : Set E3} (hK : IsCompact K) (hKA : K ⊆ body A) :
    {q ∈ K | IsVertex A q}.Finite := by
  choose U hU hUv using fun p : K => (h.eventually_eq_of_isVertex (hKA p.2)).exists_mem
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun p hp => U ⟨p, hp⟩) fun p hp => hU ⟨p, hp⟩
  refine (s.finite_toSet.image Subtype.val).subset fun q ⟨hq, hv⟩ => ?_
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs hq)
  exact ⟨p, hp, (hUv p q hqp hv).symm⟩

/-- Some facet passes through every boundary point. -/
theorem exists_isFacetPoint {p : E3} (hp : p ∈ boundary A) :
    ∃ a ∈ active A p, ∃ q, q ∈ body A ∧ active A q = {a} := by
  classical
  set s := (h.finite_active hp.1.1).toFinset with hs
  have hsne : s.Nonempty := by simpa [hs] using hp.2
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : E3, ∀ z ∈ (s ×ˢ s).filter (fun z : E3 × E3 => z.1 ≠ z.2),
      ⟪y₀, z.1 - z.2⟫ ≠ 0 := by
    refine ((Filter.eventually_all_finset _).2 fun z hz => ae_inner_ne_zero ?_).exists
      (f := MeasureTheory.ae MeasureTheory.volume)
    exact sub_ne_zero.2 (Finset.mem_filter.1 hz).2
  obtain ⟨a, has, hmax⟩ := s.exists_max_image (fun b => ⟪b, y₀⟫) hsne
  have ha : a ∈ active A p := (h.finite_active hp.1.1).mem_toFinset.1 has
  set y := y₀ - ⟪a, y₀⟫ • p with hy
  have hval : ∀ b ∈ active A p, ⟪b, y⟫ = ⟪b, y₀⟫ - ⟪a, y₀⟫ := fun b hb => by
    rw [hy, inner_sub_right, real_inner_smul_right, hb.2, mul_one]
  obtain ⟨δ, hδ, hmove⟩ := h.exists_move hp.1 (y := y) fun b hb => by
    rw [hval b hb, sub_nonpos]
    exact hmax b ((h.finite_active hp.1.1).mem_toFinset.2 hb)
  obtain ⟨hq, hqa⟩ := hmove (δ / 2) ⟨by linarith, by linarith⟩
  refine ⟨a, ha, _, hq, hqa.trans ?_⟩
  ext b
  constructor
  · rintro ⟨hb, hb0⟩
    by_contra hne
    refine hy₀ (b, a) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨(h.finite_active hp.1.1).mem_toFinset.2 hb, has⟩, hne⟩) ?_
    rw [inner_sub_right, real_inner_comm b, real_inner_comm a]
    linarith [hval b hb]
  · rintro rfl
    exact ⟨ha, by rw [hval b ha, sub_self]⟩

omit h in
/-- A boundary point that is neither vertex nor facet point has two tight covectors, and the
orthogonal space of its tight covectors is a line. -/
theorem exists_edge_direction {p : E3} (hp : IsEdgePoint A p) :
    ∃ n : E3, n ≠ 0 ∧ (∀ a ∈ active A p, ⟪a, n⟫ = 0) ∧
      ∀ y, (∀ a ∈ active A p, ⟪a, y⟫ = 0) → ∃ r : ℝ, y = r • n := by
  obtain ⟨n, hn, hn0⟩ : ∃ n, (∀ a ∈ active A p, ⟪a, n⟫ = 0) ∧ n ≠ 0 := by
    have := hp.2.1
    simp only [IsVertex, hp.1, true_and, not_forall, exists_prop] at this
    exact this
  refine ⟨n, hn0, hn, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := hp.1.2
  obtain ⟨b, hb, hab⟩ : ∃ b ∈ active A p, b ≠ a := by
    by_contra hne
    push Not at hne
    exact hp.2.2 ⟨hp.1.1, a, Set.eq_singleton_iff_unique_mem.2 ⟨ha, hne⟩⟩
  have hind : LinearIndependent ℝ ![a, b] := by
    refine LinearIndependent.pair_iff.2 fun r s hrs => ?_
    have h1 := congrArg (fun z => ⟪z, p⟫) hrs
    simp only [inner_add_left, real_inner_smul_left, ha.2, hb.2, inner_zero_left] at h1
    have hs : s • (b - a) = 0 := by
      rw [show r = -s by linarith, neg_smul, ← sub_eq_neg_add] at hrs
      rw [smul_sub]; exact hrs
    have hs0 : s = 0 := (smul_eq_zero.1 hs).resolve_right (sub_ne_zero.2 hab)
    exact ⟨by linarith, hs0⟩
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range ![a, b]))ᗮ = 1 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range ![a, b]))
    rw [finrank_span_eq_card hind, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
    omega
  have hmem : ∀ z, (∀ c ∈ active A p, ⟪c, z⟫ = 0) →
      z ∈ (Submodule.span ℝ (Set.range ![a, b]))ᗮ := fun z hz => by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨i, rfl⟩ := hu; fin_cases i <;> simp [hz a ha, hz b hb]
    | zero => simp
    | add u w _ _ h1 h2 => rw [inner_add_left, h1, h2, add_zero]
    | smul r u _ h1 => rw [real_inner_smul_left, h1, mul_zero]
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hfin
    (x := ⟨n, hmem n hn⟩) (by simpa [Subtype.ext_iff] using hn0) ⟨y, hmem y hy⟩
  exact ⟨r, by simpa using (congrArg Subtype.val hr).symm⟩

/-- **An edge is a segment between two vertices.** -/
theorem exists_edge_endpoints {p : E3} (hp : IsEdgePoint A p) :
    ∃ v w : E3, IsVertex A v ∧ IsVertex A w ∧ v ≠ w ∧ face A p = segment ℝ v w ∧
      ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 → active A (α • v + β • w) = active A p := by
  obtain ⟨n, hn0, hn, hline⟩ := exists_edge_direction hp
  set J := {t : ℝ | p + t • n ∈ face A p}
  have hJc : IsCompact J := h.isCompact_face_preimage hp.1 p hn0
  have h0 : (0 : ℝ) ∈ J := by simp [J, face, hp.1.1]
  obtain ⟨t₁, ht₁, hmin⟩ := hJc.exists_isMinOn ⟨0, h0⟩ continuousOn_id
  obtain ⟨t₂, ht₂, hmax⟩ := hJc.exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  have hmove : ∀ t ∈ J, ∀ σ : ℝ, (∀ a ∈ active A (p + t • n), ⟪a, σ • n⟫ ≤ 0) →
      ∃ ε > 0, t + ε * σ ∈ J := by
    intro t ht σ hσ
    obtain ⟨δ, hδ, hm⟩ := h.exists_move ht.1 hσ
    obtain ⟨h1, h2⟩ := hm (δ / 2) ⟨by linarith, by linarith⟩
    refine ⟨δ / 2, by linarith, ?_⟩
    show p + (t + δ / 2 * σ) • n ∈ face A p
    rw [add_smul, mul_smul, ← add_assoc]
    exact ⟨h1, fun a ha => h2.symm ▸ ⟨ht.2 ha, by rw [real_inner_smul_right, hn a ha, mul_zero]⟩⟩
  have hvert : ∀ t ∈ J, ¬IsVertex A (p + t • n) → ∀ σ : ℝ, ∃ ε > 0, t + ε * σ ∈ J := by
    intro t ht hnv σ
    refine hmove t ht σ fun a ha => ?_
    simp only [IsVertex, not_and, not_forall, exists_prop] at hnv
    obtain ⟨y, hy, hy0⟩ := hnv ⟨ht.1, hp.1.2.mono ht.2⟩
    obtain ⟨r, hr⟩ := hline y fun b hb => hy b (ht.2 hb)
    have := hy a ha
    rw [hr, real_inner_smul_right] at this
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (by rw [hr, h', zero_smul]) hy0
    · rw [real_inner_smul_right, h', mul_zero]
  have hv₁ : IsVertex A (p + t₁ • n) := by
    by_contra hnv
    obtain ⟨ε, hε, hmem⟩ := hvert t₁ ht₁ hnv (-1)
    have : t₁ ≤ t₁ + ε * -1 := hmin hmem
    linarith
  have hv₂ : IsVertex A (p + t₂ • n) := by
    by_contra hnv
    obtain ⟨ε, hε, hmem⟩ := hvert t₂ ht₂ hnv 1
    have : t₂ + ε * 1 ≤ t₂ := hmax hmem
    linarith
  have hlt₁ : t₁ < 0 := by
    obtain ⟨ε, hε, hmem⟩ := hvert 0 h0 (by simpa using hp.2.1) (-1)
    have : t₁ ≤ 0 + ε * -1 := hmin hmem
    linarith
  have hlt₂ : 0 < t₂ := by
    obtain ⟨ε, hε, hmem⟩ := hvert 0 h0 (by simpa using hp.2.1) 1
    have : 0 + ε * 1 ≤ t₂ := hmax hmem
    linarith
  have hcomb : ∀ α β : ℝ, α + β = 1 →
      α • (p + t₁ • n) + β • (p + t₂ • n) = p + (α * t₁ + β * t₂) • n := fun α β hab => by
    linear_combination (norm := module) hab • p
  refine ⟨_, _, hv₁, hv₂, fun e => ?_, Set.ext fun q => ⟨fun hq => ?_, ?_⟩,
    fun α β hα hβ hab => subset_antisymm (fun a ha => ?_) ?_⟩
  · rw [add_right_inj] at e
    exact (smul_left_injective ℝ hn0).ne (hlt₁.trans hlt₂).ne e
  · obtain ⟨r, hr⟩ := hline (q - p) fun a ha => by
      rw [inner_sub_right, (hq.2 ha).2, ha.2, sub_self]
    have hrJ : r ∈ J := by show p + r • n ∈ face A p; rw [← hr]; simpa using hq
    have hb : (0 : ℝ) < t₂ - t₁ := by linarith
    refine ⟨(t₂ - r) / (t₂ - t₁), (r - t₁) / (t₂ - t₁), ?_, ?_, by field_simp; ring, ?_⟩
    · exact div_nonneg (sub_nonneg.2 (hmax hrJ)) hb.le
    · exact div_nonneg (sub_nonneg.2 (hmin hrJ)) hb.le
    · rw [hcomb _ _ (by field_simp; ring), show (t₂ - r) / (t₂ - t₁) * t₁ +
        (r - t₁) / (t₂ - t₁) * t₂ = r by field_simp; ring, ← hr, add_sub_cancel]
  · rintro ⟨α, β, hα, hβ, hab, rfl⟩
    exact ⟨convex_body A ht₁.1 ht₂.1 hα hβ hab,
      fun a ha => subset_active_combo α β hab ⟨ht₁.2 ha, ht₂.2 ha⟩⟩
  · obtain ⟨h1, h2⟩ := active_combo_subset ht₁.1 ht₂.1 hα hβ hab ha
    have hb : (0 : ℝ) < t₂ - t₁ := by linarith
    have he : p = (t₂ / (t₂ - t₁)) • (p + t₁ • n) + (-t₁ / (t₂ - t₁)) • (p + t₂ • n) := by
      rw [hcomb _ _ (by field_simp; ring)]
      rw [show t₂ / (t₂ - t₁) * t₁ + -t₁ / (t₂ - t₁) * t₂ = 0 by field_simp; ring]
      simp
    rw [he]
    exact subset_active_combo _ _ (by field_simp; ring) ⟨h1, h2⟩
  · exact fun a ha => subset_active_combo α β hab ⟨ht₁.2 ha, ht₂.2 ha⟩

/-- At a point of a facet that is not inside it begins an edge of the facet. -/
theorem exists_isEdgePoint_of_mem_facet {c q : E3} {a : E3} (hc : c ∈ body A)
    (hca : active A c = {a}) (hq : q ∈ body A) (haq : a ∈ active A q) (hne : active A q ≠ {a}) :
    ∃ e, IsEdgePoint A e ∧ a ∈ active A e ∧ q ∈ face A e := by
  by_cases hv : IsVertex A q
  swap
  · exact ⟨q, ⟨⟨hq, a, haq⟩, hv, fun ⟨_, b, hb⟩ => hne (by
      rw [hb] at haq ⊢; rw [mem_singleton_iff.1 haq])⟩, haq, hq, subset_rfl⟩
  classical
  set w := c - q with hw
  have haw : ⟪a, w⟫ = 0 := by
    rw [hw, inner_sub_right, haq.2, (hca.symm ▸ mem_singleton a : a ∈ active A c).2, sub_self]
  have hbw : ∀ b ∈ active A q, b ≠ a → ⟪b, w⟫ < 0 := fun b hb hba => by
    rw [hw, inner_sub_right, hb.2, sub_neg]
    refine lt_of_le_of_ne (hc.2 b hb.1) fun he => hba ?_
    exact mem_singleton_iff.1 (hca ▸ ⟨hb.1, he⟩)
  obtain ⟨b₀, hb₀, hb₀a⟩ : ∃ b ∈ active A q, b ≠ a := by
    by_contra hcon
    push Not at hcon
    exact hne (Set.eq_singleton_iff_unique_mem.2 ⟨haq, hcon⟩)
  -- a second direction in the plane of the facet
  obtain ⟨z, hz, hza, hzw⟩ : ∃ z, z ≠ 0 ∧ ⟪a, z⟫ = 0 ∧ ⟪w, z⟫ = 0 := by
    obtain ⟨z, hz, hz0⟩ : ∃ z : E3, z ∈ (Submodule.span ℝ ({a, w} : Set E3))ᗮ ∧ z ≠ 0 := by
      refine Submodule.exists_mem_ne_zero_of_ne_bot fun hb => ?_
      have h1 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({a, w} : Set E3))
      have h2 : Module.finrank ℝ (Submodule.span ℝ ({a, w} : Set E3)) ≤ 2 := by
        have := finrank_span_finset_le_card (R := ℝ) ({a, w} : Finset E3)
        simp only [Finset.coe_pair] at this
        exact this.trans Finset.card_le_two
      rw [hb, finrank_bot, finrank_euclideanSpace_fin] at h1
      omega
    exact ⟨z, hz0, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hz,
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hz⟩
  obtain ⟨z', hz', hza', hzw', b, hb, hbz⟩ : ∃ z', z' ≠ 0 ∧ ⟪a, z'⟫ = 0 ∧ ⟪w, z'⟫ = 0 ∧
      ∃ b ∈ active A q, 0 < ⟪b, z'⟫ := by
    obtain ⟨b, hb, hbz⟩ : ∃ b ∈ active A q, ⟪b, z⟫ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hz (hv.2 z hcon)
    rcases hbz.lt_or_gt with h' | h'
    · exact ⟨-z, neg_ne_zero.2 hz, by simp [hza], by simp [hzw], b, hb, by
        rw [inner_neg_right]; linarith⟩
    · exact ⟨z, hz, hza, hzw, b, hb, h'⟩
  set s := ((h.finite_active hq.1).toFinset).filter fun b => 0 < ⟪b, z'⟫ with hs
  obtain ⟨b₁, hb₁, hmin⟩ := s.exists_min_image (fun b => -⟪b, w⟫ / ⟪b, z'⟫)
      ⟨b, by simp [hs, hb, hbz]⟩
  obtain ⟨hb₁q, hb₁z⟩ : b₁ ∈ active A q ∧ 0 < ⟪b₁, z'⟫ := by simpa [hs] using hb₁
  have hb₁a : b₁ ≠ a := fun e => by rw [e, hza'] at hb₁z; exact lt_irrefl _ hb₁z
  set T := -⟪b₁, w⟫ / ⟪b₁, z'⟫ with hT
  have hT0 : 0 < T := div_pos (neg_pos.2 (hbw b₁ hb₁q hb₁a)) hb₁z
  set y := w + T • z' with hy
  have hyval : ∀ b, ⟪b, y⟫ = ⟪b, w⟫ + T * ⟪b, z'⟫ := fun b => by
    rw [hy, inner_add_right, real_inner_smul_right]
  have hy0 : y ≠ 0 := fun e => hz' (by
    have := congrArg (fun u => ⟪z', u⟫) e
    simp only [hy, inner_add_right, real_inner_smul_right, real_inner_comm w, hzw',
      inner_zero_right, zero_add, mul_eq_zero, hT0.ne', false_or, inner_self_eq_zero] at this
    exact this)
  obtain ⟨δ, hδ, hm⟩ := h.exists_move hq (y := y) fun b hb => by
    rw [hyval]
    rcases le_or_gt ⟪b, z'⟫ 0 with h' | h'
    · rcases eq_or_ne b a with rfl | hba
      · rw [haw, hza']; simp
      · nlinarith [hbw b hb hba]
    · have := hmin b (by simp [hs, hb, h'])
      rw [le_div_iff₀ h'] at this
      linarith
  obtain ⟨he, hea⟩ := hm (δ / 2) ⟨by linarith, by linarith⟩
  set e := q + (δ / 2) • y
  have hae : a ∈ active A e := hea.symm ▸ ⟨haq, by rw [hyval, haw, hza']; simp⟩
  have hbe : b₁ ∈ active A e := hea.symm ▸ ⟨hb₁q, by
    rw [hyval, hT, div_mul_cancel₀ _ hb₁z.ne', add_neg_cancel]⟩
  refine ⟨e, ⟨⟨he, a, hae⟩, fun hve => hy0 (hve.2 y fun b hb => ?_), fun ⟨_, b, hb⟩ => ?_⟩, hae,
    hq, fun b hb => ?_⟩
  · exact (hea ▸ hb : b ∈ {b ∈ active A q | ⟪b, y⟫ = 0}).2
  · rw [hb, mem_singleton_iff] at hae hbe
    exact hb₁a (hbe.trans hae.symm)
  · exact (hea ▸ hb : b ∈ {b ∈ active A q | ⟪b, y⟫ = 0}).1

/-- **A ray from inside a facet leaves it at exactly one point.** -/
theorem exists_exit {c a y : E3} (hc : c ∈ body A) (hca : active A c = {a}) (hy : ⟪a, y⟫ = 0)
    (hy0 : y ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ c + t • y ∈ body A ∧ a ∈ active A (c + t • y) ∧
      active A (c + t • y) ≠ {a} ∧
      ∀ s : ℝ, 0 ≤ s → c + s • y ∈ body A → s ≤ t ∧ (s < t → active A (c + s • y) = {a}) := by
  have hac : a ∈ active A c := hca.symm ▸ mem_singleton a
  have hline : ∀ s : ℝ, c + s • y ∈ body A → a ∈ active A (c + s • y) := fun s _ =>
    ⟨hac.1, by rw [inner_add_right, real_inner_smul_right, hac.2, hy, mul_zero, add_zero]⟩
  have hface : ∀ s : ℝ, c + s • y ∈ face A c ↔ c + s • y ∈ body A := fun s =>
    ⟨fun hs => hs.1, fun hs => ⟨hs, hca ▸ singleton_subset_iff.2 (hline s hs)⟩⟩
  set J := {t : ℝ | c + t • y ∈ face A c}
  obtain ⟨t, htJ, hmax⟩ := (h.isCompact_face_preimage ⟨hc, a, hac⟩ c hy0).exists_isMaxOn
    ⟨0, by simp [face, hc]⟩ continuousOn_id
  have ht : c + t • y ∈ body A := (hface t).1 htJ
  have hgrow : ∀ s : ℝ, c + s • y ∈ body A → active A (c + s • y) = {a} → s < t :=
      fun s hs hsa => by
    obtain ⟨δ, hδ, hm⟩ := h.exists_move hs (y := y) fun b hb => by
      rw [hsa, mem_singleton_iff] at hb; rw [hb, hy]
    have hm' := (hm (δ / 2) ⟨by linarith, by linarith⟩).1
    rw [add_assoc, ← add_smul] at hm'
    have : s + δ / 2 ≤ t := hmax ((hface _).2 hm')
    linarith
  have ht0 : 0 < t := hgrow 0 (by simpa using hc) (by simpa using hca)
  refine ⟨t, ht0, ht, hline t ht, fun e => lt_irrefl t (hgrow t ht e), fun s hs hsb => ?_⟩
  refine ⟨hmax ((hface s).2 hsb), fun hst => subset_antisymm ?_
      (singleton_subset_iff.2 (hline s hsb))⟩
  rcases hs.eq_or_lt with rfl | hs0
  · simp [hca]
  have he : c + s • y = (1 - s / t) • c + (s / t) • (c + t • y) := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      div_mul_cancel₀ _ ht0.ne']
  rw [he]
  exact ((active_combo_subset hc ht (sub_pos.2 ((div_lt_one ht0).2 hst)) (div_pos hs0 ht0)
    (sub_add_cancel _ _)).trans inter_subset_left).trans hca.subset

/-- **Radial projection.** Each direction meets the boundary once. -/
theorem existsUnique_smul_mem_boundary {u : E3} (hu : u ∈ directions A) :
    ∃! r : ℝ, 0 < r ∧ r • u ∈ boundary A := by
  obtain ⟨a₀, ha₀, hlt⟩ := hu
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun e => by simp [e] at hlt
  have hc : 1 < ⟪a₀, u⟫ / ‖u‖ := (one_lt_div hu0).2 hlt
  obtain ⟨a, ha, hmax⟩ := (h.finite_norm _ hc).toFinset.exists_max_image (fun a => ⟪a, u⟫)
    ⟨a₀, by
      simp only [Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨ha₀, (div_le_iff₀ hu0).2 (real_inner_le_norm _ _)⟩⟩
  simp only [Finite.mem_toFinset, mem_ofPred_eq] at ha hmax
  have hmax' : ∀ b ∈ A, ⟪b, u⟫ ≤ ⟪a, u⟫ := fun b hb => by
    have h1 := hmax a₀ ⟨ha₀, (div_le_iff₀ hu0).2 (real_inner_le_norm _ _)⟩
    by_contra hlt'
    exact hlt' (hmax b ⟨hb, (div_le_iff₀ hu0).2 (by linarith [real_inner_le_norm b u])⟩)
  have hau : 0 < ⟪a, u⟫ := by linarith [hmax' a₀ ha₀]
  refine ⟨⟪a, u⟫⁻¹, ⟨inv_pos.2 hau, ⟨?_, fun b hb => ?_⟩, a, ha.1, ?_⟩,
      fun r ⟨hr, hrb, b, hb, hrb'⟩ => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hau).le, inv_mul_lt_iff₀ hau, mul_one]
    linarith [hmax' a₀ ha₀]
  · rw [real_inner_smul_right, inv_mul_le_iff₀ hau, mul_one]
    exact hmax' b hb
  · rw [real_inner_smul_right, inv_mul_cancel₀ hau.ne']
  · have h1 := hrb.2 a ha.1
    rw [real_inner_smul_right] at h1 hrb'
    refine eq_inv_of_mul_eq_one_left (le_antisymm h1 ?_)
    have := mul_le_mul_of_nonneg_left (hmax' b hb) hr.le
    linarith

/-- Near a direction, the covectors largest at a vector are largest at the direction. -/
theorem eventually_isMax {u : E3} (hu : u ∈ directions A) :
    ∀ᶠ u' in 𝓝 u, ∀ a ∈ A, (∀ b ∈ A, ⟪b, u'⟫ ≤ ⟪a, u'⟫) → ∀ b ∈ A, ⟪b, u⟫ ≤ ⟪a, u⟫ := by
  obtain ⟨a₀, ha₀, hlt⟩ := hu
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 fun e => by simp [e] at hlt
  obtain ⟨r, hr1, hr⟩ := exists_between ((one_lt_div hu0).2 hlt)
  rw [lt_div_iff₀ hu0] at hr
  set S := (h.finite_norm r hr1).toFinset
  have hbig : ∀ b ∈ A, r * ‖u‖ ≤ ⟪b, u⟫ → b ∈ S := fun b hb hge => by
    simp only [S, Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨hb, le_of_mul_le_mul_right (hge.trans (real_inner_le_norm b u)) hu0⟩
  have h1 : ∀ᶠ u' in 𝓝 u, r * ‖u'‖ < ⟪a₀, u'⟫ :=
    (continuous_const.mul continuous_norm).continuousAt.eventually_lt
      (continuous_const.inner continuous_id).continuousAt hr
  have h2 : ∀ᶠ u' in 𝓝 u, ∀ a ∈ S, ∀ b ∈ S, ⟪a, u⟫ < ⟪b, u⟫ → ⟪a, u'⟫ < ⟪b, u'⟫ := by
    refine (Filter.eventually_all_finset _).2 fun a _ => (Filter.eventually_all_finset _).2
      fun b _ => ?_
    by_cases hab : ⟪a, u⟫ < ⟪b, u⟫
    · filter_upwards [(continuous_const.inner continuous_id).continuousAt.eventually_lt
        (continuous_const.inner continuous_id).continuousAt hab] with u' hu' _ using hu'
    · exact Filter.Eventually.of_forall fun _ h' => absurd h' hab
  filter_upwards [h1, h2] with u' h1 h2 a ha hmax b hb
  by_contra hlt'
  push Not at hlt'
  have haS : a ∈ S := by
    simp only [S, Finite.mem_toFinset, mem_ofPred_eq]
    refine ⟨ha, le_of_lt ?_⟩
    by_contra hle
    nlinarith [real_inner_le_norm a u', hmax a₀ ha₀, norm_nonneg u', not_lt.1 hle]
  rcases le_or_gt (r * ‖u‖) ⟪b, u⟫ with hb' | hb'
  · exact absurd (h2 a haS b (hbig b hb hb') hlt') (not_lt.2 (hmax b hb))
  · exact absurd (h2 a haS a₀ (hbig a₀ ha₀ hr.le) (by linarith)) (not_lt.2 (hmax a₀ ha₀))

end IsPolyhedron

end LowDimensionalTopology.Polyhedron
