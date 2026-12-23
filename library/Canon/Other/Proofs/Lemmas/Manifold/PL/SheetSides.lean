import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Surgery.Move
import Canon.Other.Proofs.Lemmas.Manifold.PL.TransversalDisc
import Mathlib.Data.Sign.Basic

/-!
# The sides of a transversal disc along its double curves

A transversal singular disc is re-glued into a folded disc without crossings. At each double
vertex every triangle of the new disc lies on a side of one of the two old sheets, and these sides
bound one of the four quadrants into which the sheets cut a neighbourhood: the corner of the
vertex. The corner of the partner vertex is the opposite one, and corners agree along double edges.
-/

open Finset Canon.TriangleSurface

namespace Canon

namespace TriangleSurface

variable {α γ : Type*} [DecidableEq α] [DecidableEq γ] {T : Finset (Finset α)} {g : α → γ}
  {σ : α → α}

/-- When a property of triangles fails along the boundary at a vertex and is the same on both
sides of all edges there but one, it is the same on both sides of that edge too. -/
theorem IsSurface.iff_across_of_forall (hT : IsSurface T) {v : α} {e₀ : Finset α}
    {P : Finset α → Prop} (he₀ : v ∈ e₀)
    (h : ∀ f ∈ edges T, v ∈ f → f ≠ e₀ → ∀ s ∈ T, ∀ t ∈ T, f ⊆ s → f ⊆ t → (P s ↔ P t))
    (hb : ∀ f ∈ boundary T, v ∈ f → ∀ s ∈ T, f ⊆ s → ¬ P s)
    {s t : Finset α} (hs : s ∈ T) (ht : t ∈ T) (hes : e₀ ⊆ s) (het : e₀ ⊆ t)
    (he₂ : e₀.card = 2) : P s ↔ P t := by
  classical
  rcases eq_or_ne s t with rfl | hne
  · rfl
  let R : Finset α → ZMod 2 := fun u ↦ if P u then 1 else 0
  have hsum := edgeSum_coboundary hT.card_eq R v
  have hzero : ∀ f ∈ (edges T).filter (v ∈ ·), f ≠ e₀ → coboundary T R f = 0 := by
    intro f hf hfe
    rw [mem_filter] at hf
    by_cases hfb : f ∈ boundary T
    · exact Finset.sum_eq_zero fun u hu ↦
        if_neg (hb f hfb hf.2 u (mem_filter.1 hu).1 (mem_filter.1 hu).2)
    obtain ⟨a, b, hab, hfab⟩ := card_eq_two.1
      (degree_eq_two hT.degree_le (mem_sdiff.2 ⟨hf.1, hfb⟩))
    have ha : a ∈ T.filter (f ⊆ ·) := hfab ▸ mem_insert_self a _
    have hb' : b ∈ T.filter (f ⊆ ·) := hfab ▸ mem_insert_of_mem (mem_singleton_self b)
    have := h f hf.1 hf.2 hfe a (mem_filter.1 ha).1 b (mem_filter.1 hb').1 (mem_filter.1 ha).2
      (mem_filter.1 hb').2
    simp only [coboundary, hfab, sum_pair hab, R, this]
    split_ifs <;> decide
  rw [edgeSum, Finset.sum_eq_single e₀ hzero fun h' ↦
    absurd (mem_filter.2 ⟨mem_edges.2 ⟨he₂, s, hs, hes⟩, he₀⟩) h', coboundary,
    show T.filter (e₀ ⊆ ·) = {s, t} from ?_, sum_pair hne] at hsum
  · by_cases hPs : P s <;> by_cases hPt : P t <;> simp [R, hPs, hPt] at hsum ⊢
  · ext u
    simp only [mem_filter, mem_insert, Finset.mem_singleton]
    refine ⟨fun hu ↦ eq_or_eq_of_subset hT.degree_le hs ht hu.1 hes het hu.2 hne he₂, ?_⟩
    rintro (rfl | rfl)
    exacts [⟨hs, hes⟩, ⟨ht, het⟩]

/-- A property which is the same on both sides of every edge at a vertex is constant there. -/
theorem IsSurface.iff_at_of_forall (hT : IsSurface T) {v : α} {P : Finset α → Prop}
    (h : ∀ f ∈ edges T, v ∈ f → ∀ s ∈ T, ∀ t ∈ T, f ⊆ s → f ⊆ t → (P s ↔ P t))
    {s t : Finset α} (hs : s ∈ T) (hvs : v ∈ s) (ht : t ∈ T) (hvt : v ∈ t) : P s ↔ P t := by
  have := hT.star_connected v s hs hvs t ht hvt
  clear hvt ht
  induction this with
  | refl => rfl
  | tail _ hab ih =>
    obtain ⟨ha, hb, f, hf, hvf, hfa, hfb⟩ := hab
    exact ih.trans (h f hf hvf _ ha _ hb hfa hfb)

variable (hF : IsFolded T g σ)
include hF

/-- The image of an edge of a folded disc has two points. -/
theorem IsFolded.card_image_edge {e : Finset α} (he : e ∈ edges T) : (e.image g).card = 2 := by
  obtain ⟨h2, t, ht, het⟩ := mem_edges.1 he
  rw [card_image_of_injOn ((hF.injOn_triangle t ht).mono het), h2]

/-- Over two points in the image of a triangle lies an edge of it, containing each of its vertices
over them. -/
theorem IsFolded.exists_edge_of_image {s : Finset α} (hs : s ∈ T) {ε : Finset γ}
    (hε : ε.card = 2) (hsub : ε ⊆ s.image g) :
    ∃ e ∈ edges T, e ⊆ s ∧ e.image g = ε ∧ ∀ x ∈ s, g x ∈ ε → x ∈ e := by
  refine ⟨s.filter (g · ∈ ε), ?_, filter_subset _ _, ?_, fun x hx hg ↦ mem_filter.2 ⟨hx, hg⟩⟩
  · have him : (s.filter (g · ∈ ε)).image g = ε := by
      ext y
      simp only [mem_image, mem_filter]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.2, fun hy ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsub hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    refine mem_edges.2 ⟨?_, s, hs, filter_subset _ _⟩
    rw [← card_image_of_injOn ((hF.injOn_triangle s hs).mono (filter_subset _ _)), him, hε]
  · ext y
    simp only [mem_image, mem_filter]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.2, fun hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hsub hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩

/-- Edges with one image are equal or partners. -/
theorem IsFolded.eq_or_partner {e f : Finset α} (he : e ∈ edges T) (hf : f ∈ edges T)
    (h : e.image g = f.image g) : f = e ∨ e ∈ partners σ T ∧ f = e.image σ := by
  rcases hF.edge_eq e he f hf h with h' | h'
  · exact .inl h'
  · rcases eq_or_ne f e with h'' | h''
    · exact .inl h''
    · exact .inr ⟨mem_filter.2 ⟨he, h' ▸ hf, h' ▸ h''⟩, h'⟩

/-- The partner of a double vertex is double. -/
theorem IsFolded.sigma_mem {v : α} (hv : v ∈ vertices (partners σ T)) :
    σ v ∈ vertices (partners σ T) := by
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  exact mem_vertices.2 ⟨_, hF.image_mem_partners he, mem_image_of_mem σ hve⟩

omit [DecidableEq γ] hF in
/-- Double vertices are vertices. -/
theorem mem_vertices_of_double {v : α} (hv : v ∈ vertices (partners σ T)) : v ∈ vertices T := by
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  exact edge_subset_vertices (mem_filter.1 he).1 hve

/-- A vertex lies over a double point exactly when it is double. -/
theorem IsFolded.mem_double_image_iff {x : α} (hx : x ∈ vertices T) :
    g x ∈ (vertices (partners σ T)).image g ↔ x ∈ vertices (partners σ T) := by
  refine ⟨fun h ↦ ?_, mem_image_of_mem g⟩
  obtain ⟨v, hv, hvx⟩ := mem_image.1 h
  rcases hF.vertex_eq v (mem_vertices_of_double hv) x hx hvx with rfl | rfl
  exacts [hv, hF.sigma_mem hv]

/-- No triangle contains both preimages of a double point. -/
theorem IsFolded.sigma_notMem {v : α} (hv : v ∈ vertices (partners σ T)) {t : Finset α}
    (ht : t ∈ T) (hvt : v ∈ t) : σ v ∉ t := fun h ↦
  hF.ne_self v hv (hF.injOn_triangle t ht h hvt (hF.map_eq v))

/-- A triangle through a point below a vertex contains that vertex or its partner. -/
theorem IsFolded.mem_or_mem {v : α} (hv : v ∈ vertices T) {t : Finset α} (ht : t ∈ T)
    (h : g v ∈ t.image g) : v ∈ t ∨ σ v ∈ t := by
  obtain ⟨x, hx, hxv⟩ := mem_image.1 h
  rcases hF.vertex_eq v hv x (subset_vertices ht hx) hxv.symm with rfl | rfl
  exacts [.inl hx, .inr hx]

/-- A double edge lies in each triangle that contains one of its ends and covers its image. -/
theorem IsFolded.partner_subset {f t : Finset α} {v : α} (hf : f ∈ partners σ T) (hvf : v ∈ f)
    (ht : t ∈ T) (hvt : v ∈ t) (hsub : f.image g ⊆ t.image g) : f ⊆ t := by
  obtain ⟨e, he, het, hef, hmem⟩ :=
    hF.exists_edge_of_image ht (hF.card_image_edge (mem_filter.1 hf).1) hsub
  rcases hF.edge_eq f (mem_filter.1 hf).1 e he hef.symm with rfl | rfl
  · exact het
  · obtain ⟨x, hx, hxv⟩ := mem_image.1 (hmem v hvt (mem_image_of_mem g hvf))
    obtain ⟨h2, t', ht', hft'⟩ := mem_edges.1 (mem_filter.1 hf).1
    have := hF.involutive.injective (hxv.trans (hF.involutive v).symm)
    exact absurd (hft' (this ▸ hx))
      (hF.sigma_notMem (mem_vertices.2 ⟨f, hf, hvf⟩) ht' (hft' hvf))

end TriangleSurface

/-- A folded disc made of the triangles below a given one, with rim below its rim, along whose
double curves the sheets do not cross as in that one. -/
structure IsUncrossing {α γ : Type*} [DecidableEq α] [DecidableEq γ] (g : α → γ) (σ : α → α)
    (T₀ T : Finset (Finset α)) : Prop extends IsFolded T g σ where
  vertices_subset : vertices T ⊆ vertices T₀
  image_subset : T.image (Finset.image g) ⊆ T₀.image (Finset.image g)
  boundary_image : ∀ e ∈ boundary T, ∃ f ∈ boundary T₀, f.image g = e.image g
  not_crosses : ∀ e ∈ partners σ T, ∀ s ∈ T, ∀ t ∈ T, e ⊆ s → e ⊆ t → s ≠ t →
    ¬ Crosses g T₀ (e.image g) (s.image g) (t.image g)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*} [DecidableEq α]
  [DecidableEq E]

/-- The signs of the two sheet functions of `v` at the single points of the triangle `A` below. -/
def HasSide (K : Geometry.SimplicialComplex ℝ E) (T₀ : Finset (Finset α)) (g : α → E) (σ : α → α)
    (φ : α → Finset E → E →ᴬ[ℝ] ℝ) (v : α) (A : Finset E) (d : SignType × SignType) : Prop :=
  ∀ κ ∈ K.faces, g v ∈ convexHull ℝ (κ : Set E) → ∀ a ∈ A,
    a ∉ (vertices (partners σ T₀)).image g → a ∈ convexHull ℝ (κ : Set E) →
      (SignType.sign (φ v κ a), SignType.sign (φ (σ v) κ a)) = d

/-- The quadrant `c` of the two sheets at `v` on whose sides the triangles of `T` at `v` lie. -/
def IsCorner (K : Geometry.SimplicialComplex ℝ E) (T₀ T : Finset (Finset α)) (g : α → E)
    (σ : α → α) (φ : α → Finset E → E →ᴬ[ℝ] ℝ) (v : α) (c : SignType × SignType) : Prop :=
  c.1 ≠ 0 ∧ c.2 ≠ 0 ∧ ∀ s ∈ T, v ∈ s →
    HasSide K T₀ g σ φ v (s.image g) (c.1, 0) ∨ HasSide K T₀ g σ φ v (s.image g) (0, c.2)

variable {K : Geometry.SimplicialComplex ℝ E} {R : Set E} {T₀ T : Finset (Finset α)} {g : α → E}
  {σ : α → α} {φ : α → Finset E → E →ᴬ[ℝ] ℝ}

namespace IsTransversalDisc

variable (h₀ : IsTransversalDisc K R T₀ g σ φ)
include h₀

/-- Off the double points a triangle has value zero for its own sheet and not for the other. -/
theorem value_off {t : Finset α} (ht : t ∈ T₀) {v : α} (hvt : v ∈ t)
    (hv : v ∈ vertices (partners σ T₀)) {κ : Finset E} (hκ : κ ∈ K.faces)
    (hvκ : g v ∈ convexHull ℝ (κ : Set E)) {x : α} (hx : x ∈ t)
    (hxD : x ∉ vertices (partners σ T₀)) (hxκ : g x ∈ convexHull ℝ (κ : Set E)) :
    φ v κ (g x) = 0 ∧ φ (σ v) κ (g x) ≠ 0 := by
  obtain ⟨h1, h2⟩ := h₀.value_eq_zero t ht v hvt hv x hx κ hκ hvκ hxκ
  exact ⟨h1, fun h ↦ hxD (h2.1 h)⟩

/-- Each triangle at a double point has an off vertex and lies in a face. -/
theorem exists_witness {t : Finset α} (ht : t ∈ T₀) {v : α}
    (hv : v ∈ vertices (partners σ T₀)) (hvA : g v ∈ t.image g) :
    ∃ κ ∈ K.faces, (∀ a ∈ t.image g, a ∈ convexHull ℝ (κ : Set E)) ∧
      ∃ a ∈ t.image g, a ∉ (vertices (partners σ T₀)).image g := by
  obtain ⟨κ, hκ, hsub⟩ := h₀.exists_face t ht
  obtain ⟨x, hx, hxD⟩ : ∃ x ∈ t, x ∉ vertices (partners σ T₀) := by
    rcases h₀.mem_or_mem (mem_vertices_of_double hv) ht hvA with h | h
    exacts [h₀.exists_off t ht v h hv, h₀.exists_off t ht _ h (h₀.sigma_mem hv)]
  refine ⟨κ, hκ, fun a ha ↦ ?_, g x, mem_image_of_mem g hx,
    fun h ↦ hxD ((h₀.mem_double_image_iff (subset_vertices ht hx)).1 h)⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
  exact hsub y hy

/-- Swapping the preimages of a double point swaps the signs. -/
theorem hasSide_swap {v : α} {A : Finset E} {d : SignType × SignType}
    (h : HasSide K T₀ g σ φ (σ v) A d) : HasSide K T₀ g σ φ v A d.swap := by
  intro κ hκ hvκ a ha haD haκ
  have := h κ hκ ((h₀.map_eq v).symm ▸ hvκ) a ha haD haκ
  rw [h₀.involutive v] at this
  rw [← this]
  rfl

/-- A triangle at a double vertex lies on a side of the other sheet. -/
theorem exists_hasSide_of_mem {t : Finset α} (ht : t ∈ T₀) {v : α} (hvt : v ∈ t)
    (hv : v ∈ vertices (partners σ T₀)) :
    ∃ q ≠ 0, HasSide K T₀ g σ φ v (t.image g) (0, q) := by
  obtain ⟨τ, hτ, hsub⟩ := h₀.exists_face t ht
  obtain ⟨x, hx, hxD⟩ := h₀.exists_off t ht v hvt hv
  refine ⟨SignType.sign (φ (σ v) τ (g x)),
    sign_ne_zero.2 (h₀.value_off ht hvt hv hτ (hsub v hvt) hx hxD (hsub x hx)).2,
    fun κ hκ hvκ a ha haD haκ ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
  have hyD : y ∉ vertices (partners σ T₀) := fun h ↦ haD (mem_image_of_mem g h)
  rw [(h₀.value_off ht hvt hv hκ hvκ hy hyD haκ).1, sign_zero,
    h₀.value_congr (σ v) (h₀.sigma_mem hv) κ hκ τ hτ y (subset_vertices ht hy)
      ((h₀.map_eq v).symm ▸ hvκ) haκ ((h₀.map_eq v).symm ▸ hsub v hvt) (hsub y hy)]
  have hpos := h₀.same_side t ht v hvt hv x hx y hy hxD hyD τ hτ (hsub v hvt) (hsub x hx)
    (hsub y hy)
  rcases lt_trichotomy (φ (σ v) τ (g x)) 0 with h | h | h
  · rw [sign_neg h, sign_neg (by nlinarith)]
  · simp [h] at hpos
  · rw [sign_pos h, sign_pos (by nlinarith)]

/-- Every triangle over a double point lies on a side of one of the sheets. -/
theorem exists_hasSide {t : Finset α} (ht : t ∈ T₀) {v : α}
    (hv : v ∈ vertices (partners σ T₀)) (hvA : g v ∈ t.image g) :
    ∃ q ≠ 0, v ∈ t ∧ HasSide K T₀ g σ φ v (t.image g) (0, q) ∨
      σ v ∈ t ∧ HasSide K T₀ g σ φ v (t.image g) (q, 0) := by
  rcases h₀.mem_or_mem (mem_vertices_of_double hv) ht hvA with h | h
  · obtain ⟨q, hq, hs⟩ := h₀.exists_hasSide_of_mem ht h hv
    exact ⟨q, hq, .inl ⟨h, hs⟩⟩
  · obtain ⟨q, hq, hs⟩ := h₀.exists_hasSide_of_mem ht h (h₀.sigma_mem hv)
    exact ⟨q, hq, .inr ⟨h, h₀.hasSide_swap hs⟩⟩

/-- A triangle lies on one side only. -/
theorem hasSide_unique {A : Finset E} (hA : A ∈ T₀.image (Finset.image g)) {v : α}
    (hv : v ∈ vertices (partners σ T₀)) (hvA : g v ∈ A) {d d' : SignType × SignType}
    (h : HasSide K T₀ g σ φ v A d) (h' : HasSide K T₀ g σ φ v A d') : d = d' := by
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hA
  obtain ⟨κ, hκ, hsub, a, ha, haD⟩ := h₀.exists_witness ht hv hvA
  exact (h κ hκ (hsub _ hvA) a ha haD (hsub a ha)).symm.trans
    (h' κ hκ (hsub _ hvA) a ha haD (hsub a ha))

/-- A triangle beside the sheet of `σ v` contains `v`. -/
theorem mem_of_hasSide {t : Finset α} (ht : t ∈ T₀) {v : α} (hv : v ∈ vertices (partners σ T₀))
    (hvA : g v ∈ t.image g) {q : SignType}
    (h : HasSide K T₀ g σ φ v (t.image g) (0, q)) : v ∈ t := by
  obtain ⟨p, hp, ⟨hm, -⟩ | ⟨-, hs⟩⟩ := h₀.exists_hasSide ht hv hvA
  · exact hm
  · exact absurd (congrArg Prod.fst
      (h₀.hasSide_unique (mem_image_of_mem _ ht) hv hvA hs h)) hp

/-- The two triangles at a double edge lie on opposite sides of the other sheet. -/
theorem hasSide_opposite {f t t' : Finset α} (hf : f ∈ partners σ T₀) {v : α} (hvf : v ∈ f)
    (ht : t ∈ T₀) (ht' : t' ∈ T₀) (hne : t ≠ t') (hft : f ⊆ t) (hft' : f ⊆ t') {q q' : SignType}
    (h : HasSide K T₀ g σ φ v (t.image g) (0, q))
    (h' : HasSide K T₀ g σ φ v (t'.image g) (0, q')) : q' = -q := by
  have hv : v ∈ vertices (partners σ T₀) := mem_vertices.2 ⟨f, hf, hvf⟩
  obtain ⟨τ, hτ, hsub⟩ := h₀.exists_face t ht
  obtain ⟨τ', hτ', hsub'⟩ := h₀.exists_face t' ht'
  obtain ⟨x, hx, hxD⟩ := h₀.exists_off t ht v (hft hvf) hv
  obtain ⟨y, hy, hyD⟩ := h₀.exists_off t' ht' v (hft' hvf) hv
  have hmul := h₀.opposite_side f hf v hvf t ht t' ht' hne hft hft' x hx y hy hxD hyD τ hτ τ' hτ'
    (hsub v (hft hvf)) (hsub x hx) (hsub' v (hft' hvf)) (hsub' y hy)
  have e₁ := congrArg Prod.snd (h τ hτ (hsub v (hft hvf)) (g x) (mem_image_of_mem g hx)
    (fun hh ↦ hxD ((h₀.mem_double_image_iff (subset_vertices ht hx)).1 hh)) (hsub x hx))
  have e₂ := congrArg Prod.snd (h' τ' hτ' (hsub' v (hft' hvf)) (g y) (mem_image_of_mem g hy)
    (fun hh ↦ hyD ((h₀.mem_double_image_iff (subset_vertices ht' hy)).1 hh)) (hsub' y hy))
  dsimp only at e₁ e₂
  rw [← e₁, ← e₂]
  rcases lt_trichotomy (φ (σ v) τ (g x)) 0 with h | h | h
  · rw [sign_neg h, sign_pos (by nlinarith)]; rfl
  · simp [h] at hmul
  · rw [sign_pos h, sign_neg (by nlinarith)]

/-- Along a double edge the sheet functions are the same at both ends. -/
theorem sheet_eq {v x : α} (hf : ({v, x} : Finset α) ∈ partners σ T₀) {κ : Finset E}
    (hκ : κ ∈ K.faces) (hvκ : g v ∈ convexHull ℝ (κ : Set E))
    (hxκ : g x ∈ convexHull ℝ (κ : Set E)) : φ x κ = φ v κ ∧ φ (σ x) κ = φ (σ v) κ := by
  obtain ⟨-, t, ht, hsub⟩ := mem_edges.1 (mem_filter.1 hf).1
  exact h₀.sheet_congr t ht v (hsub (mem_insert_self v _)) x
    (hsub (mem_insert_of_mem (mem_singleton_self x)))
    (mem_vertices.2 ⟨_, hf, mem_insert_self v _⟩)
    (mem_vertices.2 ⟨_, hf, mem_insert_of_mem (mem_singleton_self x)⟩) κ hκ hvκ hxκ

/-- Two double points in a triangle span a double edge. -/
theorem pair_mem_partners {t : Finset α} (ht : t ∈ T₀) {v x : α}
    (hv : v ∈ vertices (partners σ T₀)) (hx : x ∈ vertices (partners σ T₀)) (hne : g v ≠ g x)
    (hvA : g v ∈ t.image g) (hxA : g x ∈ t.image g) :
    ({v, x} : Finset α) ∈ partners σ T₀ ∨ ({v, σ x} : Finset α) ∈ partners σ T₀ := by
  have key : ∀ {a b : α}, a ∈ t → b ∈ t → g a ≠ g b → a ∈ vertices (partners σ T₀) →
      b ∈ vertices (partners σ T₀) → ({a, b} : Finset α) ∈ partners σ T₀ ∧
        ({σ a, σ b} : Finset α) ∈ partners σ T₀ := fun {a b} ha hb hab hDa hDb ↦ by
    have := h₀.mem_partners_of_double t ht a ha b hb (fun e ↦ hab (e ▸ rfl)) hDa hDb
    exact ⟨this, by simpa [image_insert] using h₀.image_mem_partners this⟩
  have hv' := h₀.sigma_mem hv
  have hx' := h₀.sigma_mem hx
  rcases h₀.mem_or_mem (mem_vertices_of_double hv) ht hvA with hvt | hvt <;>
    rcases h₀.mem_or_mem (mem_vertices_of_double hx) ht hxA with hxt | hxt
  · exact .inl (key hvt hxt hne hv hx).1
  · exact .inr (key hvt hxt (by rwa [h₀.map_eq]) hv hx').1
  · have := (key hvt hxt (by rwa [h₀.map_eq]) hv' hx).2
    rw [h₀.involutive v] at this
    exact .inr this
  · have := (key hvt hxt (by rwa [h₀.map_eq, h₀.map_eq]) hv' hx').2
    rw [h₀.involutive v, h₀.involutive x] at this
    exact .inl this

end IsTransversalDisc

namespace IsUncrossing

variable (h : IsUncrossing g σ T₀ T) (h₀ : IsTransversalDisc K R T₀ g σ φ)
include h h₀

/-- Double vertices of the re-glued disc are double in the old one. -/
theorem mem_double {v : α} (hv : v ∈ vertices (partners σ T)) : v ∈ vertices (partners σ T₀) :=
  h₀.mem_partners v (h.vertices_subset (mem_vertices_of_double hv))
    (h.vertices_subset (mem_vertices_of_double (h.sigma_mem hv))) (h.ne_self v hv)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] h₀ in
/-- A triangle of the re-glued disc lies over one of the old disc. -/
theorem exists_below {s : Finset α} (hs : s ∈ T) : ∃ t ∈ T₀, t.image g = s.image g :=
  mem_image.1 (h.image_subset (mem_image_of_mem _ hs))

/-- Over a double edge of the re-glued disc lies one of the old disc through each of its ends. -/
theorem exists_partner_below {e : Finset α} (he : e ∈ partners σ T) {v : α} (hve : v ∈ e) :
    ∃ f ∈ partners σ T₀, v ∈ f ∧ f.image g = e.image g := by
  obtain ⟨h2, s, hs, hes⟩ := mem_edges.1 (mem_filter.1 he).1
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  obtain ⟨t, ht, hts⟩ := h.exists_below hs
  have hne : g a ≠ g b := fun hg ↦
    hab (h.injOn_triangle s hs (hes (by simp)) (hes (by simp)) hg)
  have ha := h.mem_double h₀ (mem_vertices.2 ⟨_, he, by simp⟩ : a ∈ vertices (partners σ T))
  have hb := h.mem_double h₀ (mem_vertices.2 ⟨_, he, by simp⟩ : b ∈ vertices (partners σ T))
  have hmem : ∀ x ∈ ({a, b} : Finset α), g x ∈ t.image g := fun x hx ↦
    hts.symm ▸ mem_image_of_mem g (hes hx)
  simp only [mem_insert, Finset.mem_singleton] at hve
  rcases hve with rfl | rfl
  · rcases h₀.pair_mem_partners ht ha hb hne (hmem _ (by simp)) (hmem _ (by simp)) with hf | hf
    · exact ⟨_, hf, by simp, rfl⟩
    · exact ⟨_, hf, by simp, by simp [image_insert, h.map_eq]⟩
  · rcases h₀.pair_mem_partners ht hb ha hne.symm (hmem _ (by simp)) (hmem _ (by simp)) with hf | hf
    · exact ⟨_, hf, by simp, by simp [image_insert, Finset.pair_comm]⟩
    · exact ⟨_, hf, by simp, by simp [image_insert, h.map_eq, Finset.pair_comm]⟩

/-- An edge of the re-glued disc below the old rim is on its rim. -/
theorem mem_boundary_of_image {e f : Finset α} (he : e ∈ edges T) (hf : f ∈ boundary T₀)
    (hef : e.image g = f.image g) : e ∈ boundary T := by
  by_contra hb
  obtain ⟨s, s', hne, hss⟩ := card_eq_two.1 (degree_eq_two h.degree_le (mem_sdiff.2 ⟨he, hb⟩))
  have hmem : ∀ u ∈ T.filter (e ⊆ ·), ∃ t ∈ T₀, t.image g = u.image g ∧ f ⊆ t := by
    intro u hu
    obtain ⟨huT, heu⟩ := mem_filter.1 hu
    obtain ⟨t, ht, htu⟩ := h.exists_below huT
    obtain ⟨f', hf', hf't, hf'i, -⟩ := h₀.exists_edge_of_image ht
      (h₀.card_image_edge (boundary_subset_edges hf))
      (by rw [htu, ← hef]; exact image_subset_image heu)
    rcases h₀.eq_or_partner (boundary_subset_edges hf) hf' hf'i.symm with rfl | ⟨hp, -⟩
    · exact ⟨t, ht, htu, hf't⟩
    · exact absurd hf (h₀.partners_interior f hp)
  obtain ⟨t, ht, hts, hft⟩ := hmem s (hss ▸ mem_insert_self s _)
  obtain ⟨t', ht', hts', hft'⟩ := hmem s' (hss ▸ mem_insert_of_mem (mem_singleton_self s'))
  have hsT : ∀ u ∈ ({s, s'} : Finset (Finset α)), u ∈ T := fun u hu ↦
    (mem_filter.1 (hss.symm ▸ hu)).1
  refine hne (h.injOn_image (hsT s (by simp)) (hsT s' (by simp)) ?_)
  obtain ⟨a, ha⟩ := card_eq_one.1 (mem_filter.1 hf).2
  have e₁ : t ∈ ({a} : Finset (Finset α)) := ha ▸ mem_filter.2 ⟨ht, hft⟩
  have e₂ : t' ∈ ({a} : Finset (Finset α)) := ha ▸ mem_filter.2 ⟨ht', hft'⟩
  rw [← hts, ← hts', Finset.mem_singleton.1 e₁, Finset.mem_singleton.1 e₂]

/-- A vertex of the re-glued disc below the old rim is on its rim. -/
theorem mem_vertices_boundary {v w : α} (hv : v ∈ vertices T) (hw : w ∈ vertices (boundary T₀))
    (hvw : g v = g w) : v ∈ vertices (boundary T) := by
  classical
  by_contra hvb
  obtain ⟨s₀, hs₀, hvs₀⟩ := mem_vertices.1 hv
  obtain ⟨t₀, ht₀, hts₀⟩ := h.exists_below hs₀
  obtain ⟨x, hx, hxv⟩ := mem_image.1 (hts₀.symm ▸ mem_image_of_mem g hvs₀ : g v ∈ t₀.image g)
  have hxb : x ∈ vertices (boundary T₀) := by
    have hwT := vertices_boundary_subset hw
    rcases h₀.vertex_eq w hwT x (subset_vertices ht₀ hx) (hvw ▸ hxv.symm) with rfl | rfl
    · exact hw
    rcases eq_or_ne (σ w) w with e | e
    · rwa [e]
    exact (h₀.mem_boundary_iff (h₀.mem_partners w hwT (subset_vertices ht₀ hx) e)).2 hw
  let P : Finset α → Prop := fun t ↦ ∃ s ∈ T, v ∈ s ∧ s.image g = t.image g
  have hlift : ∀ {f t : Finset α}, f ∈ edges T₀ → x ∈ f → f ⊆ t → ∀ {s}, s ∈ T → v ∈ s →
      s.image g = t.image g → ∃ e ∈ edges T, e ⊆ s ∧ v ∈ e ∧ e.image g = f.image g := by
    intro f t hf hxf hft s hs hvs hst
    obtain ⟨e, he, hes, hef, hmem⟩ := h.exists_edge_of_image hs (h₀.card_image_edge hf)
      (hst ▸ image_subset_image hft)
    exact ⟨e, he, hes, hmem v hvs (hxv ▸ mem_image_of_mem g hxf), hef⟩
  have hb : ∀ f ∈ boundary T₀, x ∈ f → ∀ t ∈ T₀, f ⊆ t → ¬ P t := by
    rintro f hf hxf t ht hft ⟨s, hs, hvs, hst⟩
    obtain ⟨e, he, -, hve, hef⟩ := hlift (boundary_subset_edges hf) hxf hft hs hvs hst
    exact hvb (mem_vertices.2 ⟨e, h.mem_boundary_of_image h₀ he hf hef, hve⟩)
  have hinv : ∀ f ∈ edges T₀, x ∈ f → f ∉ partners σ T₀ → ∀ a ∈ T₀, ∀ b ∈ T₀, f ⊆ a → f ⊆ b →
      P a → P b := by
    rintro f hf hxf hfp a ha b hb' hfa hfb ⟨s, hs, hvs, hsa⟩
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨s, hs, hvs, hsa⟩
    obtain ⟨e, he, hes, hve, hef⟩ := hlift hf hxf hfa hs hvs hsa
    have heb : e ∉ boundary T := fun hh ↦ hvb (mem_vertices.2 ⟨e, hh, hve⟩)
    obtain ⟨s', hs', hne⟩ := exists_mem_ne (s := T.filter (e ⊆ ·))
      (by rw [← degree, degree_eq_two h.degree_le (mem_sdiff.2 ⟨he, heb⟩)]; norm_num) s
    obtain ⟨hs'T, hes'⟩ := mem_filter.1 hs'
    obtain ⟨t, ht, hts⟩ := h.exists_below hs'T
    obtain ⟨f', hf', hf't, hf'i, -⟩ := h₀.exists_edge_of_image ht (h₀.card_image_edge hf)
      (by rw [hts, ← hef]; exact image_subset_image hes')
    rcases h₀.eq_or_partner hf hf' hf'i.symm with rfl | ⟨hp, -⟩
    swap; · exact absurd hp hfp
    rcases eq_or_eq_of_subset h₀.degree_le ha hb' ht hfa hfb hf't hab
      (mem_edges.1 hf).1 with rfl | rfl
    · exact absurd (h.injOn_image hs'T hs (hts.symm.trans hsa.symm)) hne
    · exact ⟨s', hs'T, hes' hve, hts.symm⟩
  have hall : ∀ f ∈ edges T₀, x ∈ f → ∀ a ∈ T₀, ∀ b ∈ T₀, f ⊆ a → f ⊆ b → (P a ↔ P b) := by
    intro f hf hxf a ha b hb' hfa hfb
    by_cases hfp : f ∈ partners σ T₀
    · refine h₀.toIsSurface.iff_across_of_forall hxf (fun f' hf' hxf' hne a' ha' b' hb'' h₁ h₂ ↦
        ?_) hb ha hb' hfa hfb (mem_edges.1 hf).1
      have hnp : f' ∉ partners σ T₀ := fun hp ↦ by
        have hc := h₀.card_at x (mem_vertices.2 ⟨f, hfp, hxf⟩)
        rw [if_pos hxb] at hc
        exact hne (card_le_one.1 hc.le f' (mem_filter.2 ⟨hp, hxf'⟩) f (mem_filter.2 ⟨hfp, hxf⟩))
      exact ⟨hinv f' hf' hxf' hnp a' ha' b' hb'' h₁ h₂, hinv f' hf' hxf' hnp b' hb'' a' ha' h₂ h₁⟩
    · exact ⟨hinv f hf hxf hfp a ha b hb' hfa hfb, hinv f hf hxf hfp b hb' a ha hfb hfa⟩
  obtain ⟨f, hf, hxf⟩ := mem_vertices.1 hxb
  obtain ⟨-, a, ha, hfa⟩ := mem_edges.1 (boundary_subset_edges hf)
  exact hb f hf hxf a ha hfa ((h₀.toIsSurface.iff_at_of_forall hall ht₀ hx ha (hfa hxf)).1
    ⟨s₀, hs₀, hvs₀, hts₀.symm⟩)

/-- Below each old double edge at a double vertex of the re-glued disc lies one of its own. -/
theorem exists_partner_above {v : α} (hv : v ∈ vertices (partners σ T)) {f : Finset α}
    (hf : f ∈ partners σ T₀) (hvf : v ∈ f) :
    ∃ e ∈ partners σ T, v ∈ e ∧ e.image g = f.image g := by
  classical
  set P := (partners σ T).filter (v ∈ ·) with hP
  set P₀ := (partners σ T₀).filter (v ∈ ·) with hP₀
  have hinj : Set.InjOn (Finset.image g) (P : Set (Finset α)) := by
    intro e he e' he' hee
    rw [mem_coe, hP, mem_filter] at he he'
    rcases h.edge_eq e (mem_filter.1 he.1).1 e' (mem_filter.1 he'.1).1 hee with h' | h'
    · exact h'.symm
    · obtain ⟨-, s, hs, hes⟩ := mem_edges.1 (mem_filter.1 he.1).1
      obtain ⟨y, hy, hyv⟩ := mem_image.1 (h' ▸ he'.2)
      have hyσ : y = σ v := h.involutive.injective (hyv.trans (h.involutive v).symm)
      exact absurd (hes (hyσ ▸ hy)) (h.sigma_notMem hv hs (hes he.2))
  have hsub : P.image (Finset.image g) ⊆ P₀.image (Finset.image g) := by
    intro ε hε
    obtain ⟨e, he, rfl⟩ := mem_image.1 hε
    obtain ⟨f, hf, hvf, hfe⟩ := h.exists_partner_below h₀ (mem_filter.1 he).1 (mem_filter.1 he).2
    exact mem_image.2 ⟨f, mem_filter.2 ⟨hf, hvf⟩, hfe⟩
  have hbd : v ∈ vertices (boundary T) ↔ v ∈ vertices (boundary T₀) := by
    refine ⟨fun hb ↦ ?_, fun hb ↦ h.mem_vertices_boundary h₀ (mem_vertices_of_double hv) hb rfl⟩
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hb
    obtain ⟨f, hf, hfe⟩ := h.boundary_image e he
    obtain ⟨w, hw, hwv⟩ := mem_image.1 (hfe.symm ▸ mem_image_of_mem g hve : g v ∈ f.image g)
    have hwb : w ∈ vertices (boundary T₀) := mem_vertices.2 ⟨f, hf, hw⟩
    rcases h₀.vertex_eq v (h.vertices_subset (mem_vertices_of_double hv)) w
      (vertices_boundary_subset hwb) hwv.symm with rfl | rfl
    exacts [hwb, (h₀.mem_boundary_iff (h.mem_double h₀ hv)).1 hwb]
  have hcard : P₀.card = P.card := by
    rw [hP, hP₀, h.card_at v hv, h₀.card_at v (h.mem_double h₀ hv)]
    simp only [hbd]
  have heq := eq_of_subset_of_card_le hsub
    (card_image_le.trans (by rw [hcard, card_image_of_injOn hinj]))
  obtain ⟨e, he, hef⟩ := mem_image.1
    (heq ▸ mem_image_of_mem _ (mem_filter.2 ⟨hf, hvf⟩) : f.image g ∈ P.image (Finset.image g))
  exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2, hef⟩

/-- An edge of the re-glued disc from a double vertex to an old double vertex is double. -/
theorem mem_partners_of_double {s : Finset α} (hs : s ∈ T) {v y : α} (hvs : v ∈ s) (hys : y ∈ s)
    (hne : v ≠ y) (hv : v ∈ vertices (partners σ T)) (hy : y ∈ vertices (partners σ T₀)) :
    ({v, y} : Finset α) ∈ partners σ T := by
  obtain ⟨t, ht, hts⟩ := h.exists_below hs
  have hg : g v ≠ g y := fun hg ↦ hne (h.injOn_triangle s hs hvs hys hg)
  obtain ⟨f, hf, hvf, hfi⟩ : ∃ f ∈ partners σ T₀, v ∈ f ∧ f.image g = {g v, g y} := by
    rcases h₀.pair_mem_partners ht (h.mem_double h₀ hv) hy hg
      (hts.symm ▸ mem_image_of_mem g hvs) (hts.symm ▸ mem_image_of_mem g hys) with hf | hf
    · exact ⟨_, hf, by simp, by simp [image_insert]⟩
    · exact ⟨_, hf, by simp, by simp [image_insert, h.map_eq]⟩
  obtain ⟨e, he, hve, hef⟩ := h.exists_partner_above h₀ hv hf hvf
  have hvy : ({v, y} : Finset α) ∈ edges T :=
    mem_edges.2 ⟨card_pair hne, s, hs, by simp [insert_subset_iff, hvs, hys]⟩
  rcases h.edge_eq e (mem_filter.1 he).1 _ hvy (by rw [hef, hfi]; simp [image_insert]) with e' | e'
  · rwa [e']
  · rw [e']
    exact h.image_mem_partners he

/-- The two triangles at a double edge lie beside different old sheets. -/
theorem exists_sides {e : Finset α} (he : e ∈ partners σ T) {v : α} (hve : v ∈ e) :
    ∃ s₁ ∈ T, ∃ s₂ ∈ T, e ⊆ s₁ ∧ e ⊆ s₂ ∧ s₁ ≠ s₂ ∧ ∃ p q : SignType, p ≠ 0 ∧ q ≠ 0 ∧
      HasSide K T₀ g σ φ v (s₁.image g) (0, q) ∧ HasSide K T₀ g σ φ v (s₂.image g) (p, 0) := by
  obtain ⟨a, b, hab, hab'⟩ := card_eq_two.1
    (degree_eq_two h.degree_le (mem_sdiff.2 ⟨(mem_filter.1 he).1, h.partners_interior e he⟩))
  have ha := mem_filter.1 (hab' ▸ mem_insert_self a _ : a ∈ T.filter (e ⊆ ·))
  have hb := mem_filter.1
    (hab' ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ T.filter (e ⊆ ·))
  have hv := h.mem_double h₀ (mem_vertices.2 ⟨e, he, hve⟩ : v ∈ vertices (partners σ T))
  obtain ⟨t, ht, hta⟩ := h.exists_below ha.1
  obtain ⟨t', ht', htb⟩ := h.exists_below hb.1
  obtain ⟨f, hf, hvf, hfe⟩ := h.exists_partner_below h₀ he hve
  have htt : t ≠ t' := fun ee ↦ hab (h.injOn_image ha.1 hb.1 (hta.symm.trans (ee ▸ htb)))
  have hcross : ∀ {f' : Finset α} {x : α}, f' ∈ partners σ T₀ → x ∈ f' →
      f'.image g = e.image g → x ∈ t → x ∈ t' → False := by
    intro f' x hf' hxf' hf'e hxt hxt'
    refine h.not_crosses e he a ha.1 b hb.1 ha.2 hb.2 hab
      ⟨f', (mem_filter.1 hf').1, t, ht, t', ht', htt, ?_, ?_, hf'e, hta, htb⟩
    · exact h₀.partner_subset hf' hxf' ht hxt (by rw [hf'e, hta]; exact image_subset_image ha.2)
    · exact h₀.partner_subset hf' hxf' ht' hxt' (by rw [hf'e, htb]; exact image_subset_image hb.2)
  have hfσ : (f.image σ).image g = e.image g := by
    rw [image_image, show g ∘ σ = g from funext h₀.map_eq, hfe]
  obtain ⟨q, hq, hside⟩ := h₀.exists_hasSide ht hv (hta.symm ▸ mem_image_of_mem g (ha.2 hve))
  obtain ⟨q', hq', hside'⟩ := h₀.exists_hasSide ht' hv (htb.symm ▸ mem_image_of_mem g (hb.2 hve))
  rw [hta] at hside
  rw [htb] at hside'
  rcases hside with ⟨hm, hs⟩ | ⟨hm, hs⟩ <;> rcases hside' with ⟨hm', hs'⟩ | ⟨hm', hs'⟩
  · exact (hcross hf hvf hfe hm hm').elim
  · exact ⟨a, ha.1, b, hb.1, ha.2, hb.2, hab, q', q, hq', hq, hs, hs'⟩
  · exact ⟨b, hb.1, a, ha.1, hb.2, ha.2, hab.symm, q, q', hq, hq', hs', hs⟩
  · exact (hcross (h₀.image_mem_partners hf) (mem_image_of_mem σ hvf) hfσ hm hm').elim

/-- A double vertex has a corner. -/
theorem exists_isCorner {v : α} (hv : v ∈ vertices (partners σ T)) :
    ∃ c, IsCorner K T₀ T g σ φ v c := by
  classical
  have hv₀ := h.mem_double h₀ hv
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  obtain ⟨s₁, hs₁, s₂, hs₂, he₁, he₂, hne, p, q, hp, hq, h₁, h₂⟩ := h.exists_sides h₀ he hve
  let P : Finset α → Prop := fun s ↦
    HasSide K T₀ g σ φ v (s.image g) (p, 0) ∨ HasSide K T₀ g σ φ v (s.image g) (0, q)
  have he2 := (mem_edges.1 (mem_filter.1 he).1).1
  have hate : ∀ s ∈ T, e ⊆ s → P s := fun s hs hes ↦ by
    rcases eq_or_eq_of_subset h.degree_le hs₁ hs₂ hs he₁ he₂ hes hne he2 with rfl | rfl
    exacts [.inr h₁, .inl h₂]
  have hside : ∀ f ∈ edges T, v ∈ f → f ∉ partners σ T → ∀ a ∈ T, ∀ b ∈ T, f ⊆ a → f ⊆ b →
      P a → P b := by
    intro f hf hvf hfp a ha b hb hfa hfb hPa
    obtain ⟨y, hy⟩ : ∃ y ∈ f, y ≠ v := exists_mem_ne (by rw [(mem_edges.1 hf).1]; norm_num) v
    have hyD : g y ∉ (vertices (partners σ T₀)).image g := fun hh ↦ hfp <| by
      have := h.mem_partners_of_double h₀ ha (hfa hvf) (hfa hy.1) hy.2.symm hv
        ((h₀.mem_double_image_iff (h.vertices_subset (edge_subset_vertices hf hy.1))).1 hh)
      have hfe : ({v, y} : Finset α) = f := eq_of_subset_of_card_le
        (by simp [insert_subset_iff, hvf, hy.1]) (by rw [(mem_edges.1 hf).1, card_pair hy.2.symm])
      rwa [hfe] at this
    have key : ∀ d, HasSide K T₀ g σ φ v (a.image g) d → HasSide K T₀ g σ φ v (b.image g) d := by
      intro d hd
      obtain ⟨t, ht, htb⟩ := h.exists_below hb
      obtain ⟨r, hr⟩ : ∃ r, HasSide K T₀ g σ φ v (b.image g) r := by
        obtain ⟨r, -, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := h₀.exists_hasSide ht hv₀
          (htb.symm ▸ mem_image_of_mem g (hfb hvf)) <;> exact ⟨_, htb ▸ hr⟩
      obtain ⟨κ, hκ, hκt⟩ := h₀.exists_face t ht
      have hin : ∀ z ∈ b, g z ∈ convexHull ℝ (κ : Set E) := fun z hz ↦ by
        obtain ⟨z', hz', hzz⟩ := mem_image.1 (htb.symm ▸ mem_image_of_mem g hz : g z ∈ t.image g)
        exact hzz ▸ hκt z' hz'
      have e₁ := hd κ hκ (hin v (hfb hvf)) (g y) (mem_image_of_mem g (hfa hy.1)) hyD
        (hin y (hfb hy.1))
      have e₂ := hr κ hκ (hin v (hfb hvf)) (g y) (mem_image_of_mem g (hfb hy.1)) hyD
        (hin y (hfb hy.1))
      rwa [← e₁, e₂]
    exact hPa.imp (key _) (key _)
  have hall : ∀ f ∈ edges T, v ∈ f → ∀ a ∈ T, ∀ b ∈ T, f ⊆ a → f ⊆ b → (P a ↔ P b) := by
    intro f hf hvf a ha b hb hfa hfb
    by_cases hfe : f = e
    · subst hfe
      exact iff_of_true (hate a ha hfa) (hate b hb hfb)
    by_cases hfp : f ∈ partners σ T
    · have hc := h.card_at v hv
      have hsub : ({e, f} : Finset (Finset α)) ⊆ (partners σ T).filter (v ∈ ·) := by
        simp [insert_subset_iff, he, hfp, hve, hvf]
      by_cases hvb : v ∈ vertices (boundary T)
      · rw [if_pos hvb] at hc
        have := card_le_card hsub
        rw [card_pair (Ne.symm hfe), hc] at this
        omega
      rw [if_neg hvb] at hc
      have heq := eq_of_subset_of_card_le hsub (by rw [hc, card_pair (Ne.symm hfe)])
      refine h.toIsSurface.iff_across_of_forall hvf (fun f' hf' hvf' hne' a' ha' b' hb' x₁ x₂ ↦ ?_)
        (fun f' hf' hvf' ↦ absurd (mem_vertices.2 ⟨f', hf', hvf'⟩) hvb) ha hb hfa hfb
        (mem_edges.1 hf).1
      by_cases hf'p : f' ∈ partners σ T
      · have : f' ∈ ({e, f} : Finset (Finset α)) := heq.symm ▸ mem_filter.2 ⟨hf'p, hvf'⟩
        simp only [mem_insert, Finset.mem_singleton, hne', or_false] at this
        subst this
        exact iff_of_true (hate a' ha' x₁) (hate b' hb' x₂)
      · exact ⟨hside f' hf' hvf' hf'p a' ha' b' hb' x₁ x₂,
          hside f' hf' hvf' hf'p b' hb' a' ha' x₂ x₁⟩
    · exact ⟨hside f hf hvf hfp a ha b hb hfa hfb, hside f hf hvf hfp b hb a ha hfb hfa⟩
  exact ⟨(p, q), hp, hq, fun s hs hvs ↦
    (h.toIsSurface.iff_at_of_forall hall hs hvs hs₁ (he₁ hve)).2 (hate s₁ hs₁ he₁)⟩

/-- The sides at a double edge determine the corner. -/
theorem corner_eq {v : α} {c : SignType × SignType} (hc : IsCorner K T₀ T g σ φ v c) {s : Finset α}
    (hs : s ∈ T) (hvs : v ∈ s) (hv : v ∈ vertices (partners σ T)) {d : SignType}
    (hd : d ≠ 0) :
    (HasSide K T₀ g σ φ v (s.image g) (d, 0) → c.1 = d) ∧
      (HasSide K T₀ g σ φ v (s.image g) (0, d) → c.2 = d) := by
  have hu : ∀ {r r'}, HasSide K T₀ g σ φ v (s.image g) r →
      HasSide K T₀ g σ φ v (s.image g) r' → r = r' :=
    h₀.hasSide_unique (h.image_subset (mem_image_of_mem _ hs)) (h.mem_double h₀ hv)
      (mem_image_of_mem g hvs)
  refine ⟨fun hd' ↦ ?_, fun hd' ↦ ?_⟩ <;> rcases hc.2.2 s hs hvs with h' | h'
  · exact congrArg Prod.fst (hu h' hd')
  · exact absurd (congrArg Prod.fst (hu hd' h')) hd
  · exact absurd (congrArg Prod.snd (hu hd' h')) hd
  · exact congrArg Prod.snd (hu h' hd')

/-- The corner of the partner vertex is the opposite quadrant. -/
theorem corner_sigma {v : α} (hv : v ∈ vertices (partners σ T)) {c c' : SignType × SignType}
    (hc : IsCorner K T₀ T g σ φ v c) (hc' : IsCorner K T₀ T g σ φ (σ v) c') :
    c' = (-c.2, -c.1) := by
  obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
  have hv₀ := h.mem_double h₀ hv
  obtain ⟨s₁, hs₁, s₂, hs₂, he₁, he₂, hne, p, q, hp, hq, h₁, h₂⟩ := h.exists_sides h₀ he hve
  obtain ⟨s₃, hs₃, s₄, hs₄, he₃, he₄, hne', p', q', hp', hq', h₃, h₄⟩ :=
    h.exists_sides h₀ (h.image_mem_partners he) (mem_image_of_mem σ hve)
  have hσ : σ v ∈ vertices (partners σ T) := h.sigma_mem hv
  have hσ₀ := h.mem_double h₀ hσ
  have hv₃ := he₃ (mem_image_of_mem σ hve)
  have hv₄ := he₄ (mem_image_of_mem σ hve)
  have hnot : ∀ s ∈ T, v ∈ s → σ v ∉ s := fun s hs hvs ↦ h.sigma_notMem hv hs hvs
  have heσ : (e.image σ).image g = e.image g := by
    rw [image_image, show g ∘ σ = g from funext h.map_eq]
  have hopp : ∀ {w : α} {d d' : SignType}, w ∈ vertices (partners σ T₀) → g w = g v → ∀ s ∈ T,
      ∀ s' ∈ T, e.image g ⊆ s.image g → e.image g ⊆ s'.image g → s ≠ s' →
      HasSide K T₀ g σ φ w (s.image g) (0, d) → HasSide K T₀ g σ φ w (s'.image g) (0, d') →
      d' = -d := by
    intro w d d' hw hwv s hs s' hs' hes hes' hss hside hside'
    obtain ⟨t, ht, hts⟩ := h.exists_below hs
    obtain ⟨t', ht', hts'⟩ := h.exists_below hs'
    have hgv : g w ∈ e.image g := hwv ▸ mem_image_of_mem g hve
    rw [← hts] at hside
    rw [← hts'] at hside'
    have hwt := h₀.mem_of_hasSide ht hw (hts.symm ▸ hes hgv) hside
    have hwt' := h₀.mem_of_hasSide ht' hw (hts'.symm ▸ hes' hgv) hside'
    obtain ⟨f, hf, hvf, hfe⟩ := h.exists_partner_below h₀ he hve
    obtain ⟨f', hf', hwf', hf'e⟩ : ∃ f' ∈ partners σ T₀, w ∈ f' ∧ f'.image g = e.image g := by
      rcases h₀.vertex_eq v (mem_vertices_of_double hv₀) w (mem_vertices_of_double hw)
        hwv.symm with rfl | rfl
      · exact ⟨f, hf, hvf, hfe⟩
      · exact ⟨_, h₀.image_mem_partners hf, mem_image_of_mem σ hvf,
          by rw [image_image, show g ∘ σ = g from funext h.map_eq, hfe]⟩
    refine h₀.hasSide_opposite hf' hwf' ht ht'
      (fun ee ↦ hss (h.injOn_image hs hs' (by rw [← hts, ee, hts'])))
      (h₀.partner_subset hf' hwf' ht hwt (by rw [hf'e, hts]; exact hes))
      (h₀.partner_subset hf' hwf' ht' hwt' (by rw [hf'e, hts']; exact hes')) hside hside'
  have h₂' : HasSide K T₀ g σ φ (σ v) (s₂.image g) (0, p) :=
    h₀.hasSide_swap (v := σ v) (d := (p, 0)) ((h.involutive v).symm ▸ h₂)
  have h₄' : HasSide K T₀ g σ φ v (s₄.image g) (0, p') := h₀.hasSide_swap h₄
  have e₁ : p' = -q := hopp hv₀ rfl s₁ hs₁ s₄ hs₄ (image_subset_image he₁)
    (heσ ▸ image_subset_image he₄)
    (fun ee ↦ hnot s₁ hs₁ (he₁ hve) (ee ▸ hv₄)) h₁ h₄'
  have e₂ : q' = -p := hopp hσ₀ (h.map_eq v) s₂ hs₂ s₃ hs₃ (image_subset_image he₂)
    (heσ ▸ image_subset_image he₃)
    (fun ee ↦ hnot s₂ hs₂ (he₂ hve) (ee ▸ hv₃)) h₂' h₃
  have c₁ := ((h.corner_eq h₀ hc' hs₄ hv₄ hσ hp').1 h₄)
  have c₂ := ((h.corner_eq h₀ hc' hs₃ hv₃ hσ hq').2 h₃)
  have d₁ := ((h.corner_eq h₀ hc hs₂ (he₂ hve) hv hp).1 h₂)
  have d₂ := ((h.corner_eq h₀ hc hs₁ (he₁ hve) hv hq).2 h₁)
  exact Prod.ext (by rw [c₁, e₁, d₂]) (by rw [c₂, e₂, d₁])

/-- A corner read off at the other end of a double edge is the corner, up to the order of the
sheets. -/
theorem corner_eq_of_pair {v x : α} (he : ({v, x} : Finset α) ∈ partners σ T)
    {c c' : SignType × SignType} (hc : IsCorner K T₀ T g σ φ v c)
    (hc' : IsCorner K T₀ T g σ φ x c') :
    (({v, x} : Finset α) ∈ partners σ T₀ ∧ c' = c) ∨
      (({v, σ x} : Finset α) ∈ partners σ T₀ ∧ c' = c.swap) := by
  obtain ⟨s₁, hs₁, s₂, hs₂, he₁, he₂, -, p, q, hp, hq, h₁, h₂⟩ :=
    h.exists_sides h₀ he (mem_insert_self v _)
  have hv : v ∈ vertices (partners σ T) := mem_vertices.2 ⟨_, he, mem_insert_self v _⟩
  have hx : x ∈ vertices (partners σ T) :=
    mem_vertices.2 ⟨_, he, mem_insert_of_mem (mem_singleton_self x)⟩
  have hv₀ := h.mem_double h₀ hv
  have hx₀ := h.mem_double h₀ hx
  have d₁ := (h.corner_eq h₀ hc hs₂ (he₂ (mem_insert_self v _)) hv hp).1 h₂
  have d₂ := (h.corner_eq h₀ hc hs₁ (he₁ (mem_insert_self v _)) hv hq).2 h₁
  have htransfer : ∀ {z : α}, ({v, z} : Finset α) ∈ partners σ T₀ → g z = g x →
      ∀ {s}, s ∈ T → ({v, x} : Finset α) ⊆ s → ∀ {d}, HasSide K T₀ g σ φ v (s.image g) d →
        HasSide K T₀ g σ φ z (s.image g) d := by
    intro z hz hzx s hs hsub d hd
    obtain ⟨t, ht, hts⟩ := h.exists_below hs
    have hz₀ : z ∈ vertices (partners σ T₀) :=
      mem_vertices.2 ⟨_, hz, mem_insert_of_mem (mem_singleton_self z)⟩
    have hzA : g z ∈ t.image g := by
      rw [hts, hzx]; exact mem_image_of_mem g (hsub (mem_insert_of_mem (mem_singleton_self x)))
    obtain ⟨r, hr⟩ : ∃ r, HasSide K T₀ g σ φ z (t.image g) r := by
      obtain ⟨r, -, ⟨-, hr⟩ | ⟨-, hr⟩⟩ := h₀.exists_hasSide ht hz₀ hzA <;> exact ⟨_, hr⟩
    obtain ⟨κ, hκ, hκA, a, ha, haD⟩ := h₀.exists_witness ht hz₀ hzA
    have hvA : g v ∈ t.image g := hts.symm ▸ mem_image_of_mem g (hsub (mem_insert_self v _))
    have e₁ := hr κ hκ (hκA _ hzA) a ha haD (hκA a ha)
    have e₂ := hd κ hκ (hκA _ hvA) a (hts ▸ ha) haD (hκA a ha)
    obtain ⟨k₁, k₂⟩ := h₀.sheet_eq hz hκ (hκA _ hvA) (hκA _ hzA)
    rw [k₁, k₂, e₂] at e₁
    rw [← hts]
    exact e₁ ▸ hr
  obtain ⟨-, s, hs, hsub⟩ := mem_edges.1 (mem_filter.1 he).1
  obtain ⟨t, ht, hts⟩ := h.exists_below hs
  have hxm : ∀ {s : Finset α}, ({v, x} : Finset α) ⊆ s → x ∈ s := fun hh ↦
    hh (mem_insert_of_mem (mem_singleton_self x))
  rcases h₀.pair_mem_partners ht hv₀ hx₀
    (fun hg ↦ (card_pair_eq_two_iff.1 (mem_edges.1 (mem_filter.1 he).1).1)
      (h.injOn_triangle s hs (hsub (mem_insert_self v _)) (hxm hsub) hg))
    (hts.symm ▸ mem_image_of_mem g (hsub (mem_insert_self v _)))
    (hts.symm ▸ mem_image_of_mem g (hxm hsub)) with hf | hf
  · refine .inl ⟨hf, Prod.ext ?_ ?_⟩
    · rw [d₁]; exact (h.corner_eq h₀ hc' hs₂ (hxm he₂) hx hp).1 (htransfer hf rfl hs₂ he₂ h₂)
    · rw [d₂]; exact (h.corner_eq h₀ hc' hs₁ (hxm he₁) hx hq).2 (htransfer hf rfl hs₁ he₁ h₁)
  · refine .inr ⟨hf, Prod.ext ?_ ?_⟩
    · exact ((h.corner_eq h₀ hc' hs₁ (hxm he₁) hx hq).1
        (h₀.hasSide_swap (htransfer hf (h.map_eq x) hs₁ he₁ h₁))).trans d₂.symm
    · exact ((h.corner_eq h₀ hc' hs₂ (hxm he₂) hx hp).2
        (h₀.hasSide_swap (htransfer hf (h.map_eq x) hs₂ he₂ h₂))).trans d₁.symm

end IsUncrossing

end Canon
