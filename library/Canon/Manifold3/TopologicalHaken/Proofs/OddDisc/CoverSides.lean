/-
The sides of a circle on the boundary and the double covers.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.CircleClass
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CycleSide

/-!
# The sides of a boundary circle in double covers

When every cocycle mod two of a three-manifold complex is a coboundary on the edges of a side of a
circle in the boundary, the side is acyclic: a cycle of the side bounds in the complex, and the
chain there crosses every edge of the side evenly.  In a double cover a lifted circle which bounds
in the lifted boundary gives a chain of the boundary below with the circle as its rim, on whose
side the cocycle of the cover is a coboundary, one sheet being chosen over each triangle.

## Main results

* `NormalSurfaces.Haken.isAcyclic_side`: a side of a boundary circle is acyclic.
* `NormalSurfaces.Haken.exists_lifted_chain`: the chain below and the coboundary on its sides.
-/

open Finset
open Canon Canon.TriangleSurface

namespace NormalSurfaces.Haken

variable {α : Type*} [DecidableEq α] {Q S D Z : Finset (Finset α)}

/-- Colours of the tetrahedra at each vertex with one difference across a triangle make a cocycle
of the edges. -/
theorem exists_cocycle_of_duals (hQ : IsThreeManifoldComplex Q) {C : Finset α → ZMod 2}
    {Δ : α → Finset α → ZMod 2} (hΔ : ∀ v, ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∀ u, u.card = 3 → v ∈ u →
      u ⊆ q → u ⊆ q' → Δ v q + Δ v q' = C u) :
    ∃ c : α → α → ZMod 2, ∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, c x y = Δ x q + Δ y q := by
  classical
  refine ⟨fun x y => if h : ∃ q ∈ Q, x ∈ q ∧ y ∈ q then Δ x h.choose + Δ y h.choose else 0,
    fun q hq x hx y hy => ?_⟩
  have h : ∃ r ∈ Q, x ∈ r ∧ y ∈ r := ⟨q, hq, hx, hy⟩
  simp only [dif_pos h]
  obtain ⟨hr, hxr, hyr⟩ := h.choose_spec
  rcases eq_or_ne x y with rfl | -
  · rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
  generalize h.choose = r at hr hxr hyr
  have hpath := hQ.star_connected {x, y} (insert_nonempty x {y}) card_le_two r hr
    (by simp [insert_subset_iff, hxr, hyr]) q hq (by simp [insert_subset_iff, hx, hy])
  clear hq hx hy h
  induction hpath with
  | refl => rfl
  | @tail s s' _ hss ih =>
    obtain ⟨hs, hs', u, hu, hsub, hus, hus'⟩ := hss
    rw [ih]
    rcases eq_or_ne s s' with rfl | hne
    · rfl
    simp only [insert_subset_iff, singleton_subset_iff] at hsub
    have hx := hΔ x s hs s' hs' hne u hu hsub.1 hus hus'
    have hy := hΔ y s hs s' hs' hne u hu hsub.2 hus hus'
    generalize Δ x s = i₁, Δ x s' = i₂, Δ y s = i₃, Δ y s' = i₄ at hx hy ⊢
    rw [← hy] at hx
    clear hy
    revert hx
    revert i₁ i₂ i₃ i₄
    decide

/-- The tetrahedra over the triangles at an edge, each counted with the triangles, have an even
total. -/
theorem sum_triangles_sum_tets (hQ : IsThreeManifoldComplex Q) {e : Finset α} (he : e.card = 2)
    (P : Finset α → ZMod 2) :
    ∑ u ∈ (Q.biUnion fun q => q.powersetCard 3).filter (e ⊆ ·),
      ∑ q ∈ Q.filter (u ⊆ ·), P q = 0 := by
  rw [sum_comm' (t' := Q.filter (e ⊆ ·)) (s' := fun q => (q.powersetCard 3).filter (e ⊆ ·))]
  · refine sum_eq_zero fun q hq => ?_
    obtain ⟨hq, heq⟩ := mem_filter.1 hq
    rw [sum_const, card_triangles_at (hQ.card_eq q hq) he heq, two_nsmul, CharTwo.add_self_eq_zero]
  · intro u q
    simp only [mem_filter, mem_biUnion, mem_powersetCard]
    exact ⟨fun ⟨⟨⟨_, _, _, hu⟩, heu⟩, hq, huq⟩ => ⟨⟨⟨huq, hu⟩, heu⟩, hq, heu.trans huq⟩,
      fun ⟨⟨⟨huq, hu⟩, heu⟩, hq, _⟩ => ⟨⟨⟨q, hq, huq, hu⟩, heu⟩, hq, huq⟩⟩

/-- A cycle of a side bounds in the whole complex, when every cocycle of the complex is a
coboundary on the edges of the side. -/
private theorem exists_bounding_chain (hD : D ⊆ boundaryTriangles Q)
    (hco : ∀ c : α → α → ZMod 2,
      (∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, ∀ w ∈ q, c x y + c y w = c x w) →
        ∃ φ : α → ZMod 2, ∀ a b, a ≠ b → {a, b} ∈ edges D → c a b = φ a + φ b)
    {z : Finset α → ZMod 2} (hz : ∀ v, edgeSum (edges D) z v = 0) :
    ∃ C, ∀ e ∈ edges (Q.biUnion fun q => q.powersetCard 3),
      coboundary (Q.biUnion fun q => q.powersetCard 3) C e = if e ∈ edges D then z e else 0 := by
  by_contra hno
  obtain ⟨f, hf, hone⟩ := exists_cocycle_sum_eq_one hno
  let c : α → α → ZMod 2 := fun x y => if x = y then 0 else f {x, y}
  obtain ⟨φ, hφ⟩ := hco c fun q hq x hx y hy w hw => by
    rcases eq_or_ne x y with rfl | hxy
    · simp [c]
    rcases eq_or_ne y w with rfl | hyw
    · simp [c]
    rcases eq_or_ne x w with rfl | hxw
    · simp [c, hxy, hyw, Finset.pair_comm y x, CharTwo.add_self_eq_zero]
    have h := hf {x, y, w} (mem_biUnion.2 ⟨q, hq, mem_powersetCard.2
      ⟨by simp [insert_subset_iff, hx, hy, hw],
        card_eq_three.2 ⟨x, y, w, hxy, hxw, hyw, rfl⟩⟩⟩)
    rw [sum_powersetCard_triangle hxy hyw hxw] at h
    simp only [c, if_neg hxy, if_neg hyw, if_neg hxw]
    exact CharTwo.add_eq_zero.1 h
  refine zero_ne_one (α := ZMod 2) (Eq.trans ?_ hone)
  rw [← sum_subset (edges_mono (hD.trans (filter_subset _ _)) : edges D ⊆ _)
    fun e _ he => by simp [he]]
  rw [sum_congr rfl (g := fun e => ∑ v ∈ e, z e * φ v) fun e he => by
    obtain ⟨hc, -⟩ := mem_edges.1 he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
    have := hφ a b hab he
    simp only [c, if_neg hab] at this
    rw [this, sum_pair hab, ← mul_add]
    simp [he]]
  exact (sum_edges_mul_eq_zero hz φ).symm

/-- A cycle of a side is a coboundary there when it is one off the rim. -/
private theorem exists_coboundary_of_interior (hD3 : ∀ t ∈ D, t.card = 3)
    (hDd : ∀ e ∈ edges D, degree D e ≤ 2) (hZ : IsCircuit (boundary D))
    {z : Finset α → ZMod 2} (hz : ∀ v, edgeSum (edges D) z v = 0) {R : Finset α → ZMod 2}
    (hint : ∀ e ∈ edges D, e ∉ boundary D → coboundary D R e = z e) :
    ∃ R, ∀ e ∈ edges D, coboundary D R e = z e := by
  -- the difference lives on the circle, where it is constant
  let g : Finset α → ZMod 2 := fun e => z e + coboundary D R e
  have hgcyc : ∀ v, edgeSum (boundary D) g v = 0 := by
    intro v
    rw [edgeSum, sum_subset (filter_subset_filter _ boundary_subset_edges) fun e he he' => by
      obtain ⟨heD, hve⟩ := mem_filter.1 he
      simp only [g, hint e heD fun h => he' (mem_filter.2 ⟨h, hve⟩), CharTwo.add_self_eq_zero]]
    simp only [g, sum_add_distrib]
    rw [show ∑ e ∈ (edges D).filter (v ∈ ·), z e = 0 from hz v,
      show ∑ e ∈ (edges D).filter (v ∈ ·), coboundary D R e = 0 from edgeSum_coboundary hD3 R v,
      add_zero]
  have hconst : ∀ e ∈ boundary D, g e = 1 → ∀ e' ∈ boundary D, g e' = 1 := by
    intro e he h1
    have h := hZ.eq_of_closed ((boundary D).filter fun e => g e = 1) (filter_subset _ _)
      ⟨e, mem_filter.2 ⟨he, h1⟩⟩ fun p hp q hq hpq => by
        obtain ⟨hp, hp1⟩ := mem_filter.1 hp
        refine mem_filter.2 ⟨hq, ?_⟩
        rcases eq_or_ne p q with rfl | hne
        · exact hp1
        obtain ⟨v, hv⟩ := hpq
        obtain ⟨hvp, hvq⟩ := mem_inter.1 hv
        have hset : ({p, q} : Finset (Finset α)) = (boundary D).filter (v ∈ ·) :=
          eq_of_subset_of_card_le (by simp [insert_subset_iff, hp, hq, hvp, hvq])
            ((hZ.card_at_le v).trans (card_pair hne).ge)
        have hv := hgcyc v
        rw [edgeSum, ← hset, sum_pair hne, hp1] at hv
        exact ((by decide : ∀ r : ZMod 2, 1 + r = 0 → r = 1) _ hv)
    exact fun e' he' => (mem_filter.1
      (show e' ∈ (boundary D).filter fun e => g e = 1 by rw [h]; exact he')).2
  by_cases hone : ∃ e ∈ boundary D, g e = 1
  · obtain ⟨e₁, he₁, h1⟩ := hone
    refine ⟨fun u => R u + 1, fun e he => ?_⟩
    rw [coboundary, sum_add_distrib, sum_const, nsmul_one, ← coboundary]
    by_cases heb : e ∈ boundary D
    · have hge := hconst e₁ he₁ h1 e heb
      rw [← degree, (TriangleSurface.mem_boundary.1 heb).2, Nat.cast_one]
      exact (by decide : ∀ a b : ZMod 2, a + b = 1 → b + 1 = a) _ _ hge
    · rw [hint e he heb, ← degree, degree_eq_two hDd (mem_sdiff.2 ⟨he, heb⟩),
        show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero]
  · push Not at hone
    refine ⟨R, fun e he => ?_⟩
    by_cases heb : e ∈ boundary D
    · exact (by decide : ∀ a b : ZMod 2, a + b ≠ 1 → b = a) _ _ (hone e heb)
    · exact hint e he heb

/-- A side of a boundary circle is acyclic when all cocycles of the complex are coboundaries on its
edges. -/
theorem isAcyclic_side (hQ : IsThreeManifoldComplex Q) (hlink : HasVertexLinks Q)
    (hD : D ⊆ boundaryTriangles Q) (hZ : IsCircuit (boundary D))
    (hco : ∀ c : α → α → ZMod 2,
      (∀ q ∈ Q, ∀ x ∈ q, ∀ y ∈ q, ∀ w ∈ q, c x y + c y w = c x w) →
        ∃ φ : α → ZMod 2, ∀ a b, a ≠ b → {a, b} ∈ edges D → c a b = φ a + φ b) :
    IsAcyclic D := by
  classical
  intro z hz
  set T := Q.biUnion fun q => q.powersetCard 3 with hT
  obtain ⟨hsurf, hclosed⟩ := isSurface_boundaryTriangles hQ hlink
  have hST : boundaryTriangles Q ⊆ T := filter_subset _ _
  have hD3 : ∀ t ∈ D, t.card = 3 := fun t ht => hsurf.card_eq t (hD ht)
  have hDd : ∀ e ∈ edges D, degree D e ≤ 2 := fun e he =>
    (card_le_card (filter_subset_filter _ hD)).trans (hsurf.degree_le e (edges_mono hD he))
  have hDT : edges D ⊆ edges T := edges_mono (hD.trans hST)
  -- the cycle bounds in the whole
  obtain ⟨C, hC⟩ := exists_bounding_chain hD hco hz
  have hCint : ∀ e : Finset α, e.card = 2 → e ∈ simplices Q → ¬ IsBoundaryFace Q e →
      coboundary T C e = 0 := by
    intro e he hes hnb
    obtain ⟨-, q, hq, heq⟩ := mem_simplices.1 hes
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < ((q.powersetCard 3).filter (e ⊆ ·)).card by
      rw [card_triangles_at (hQ.card_eq q hq) he heq]; norm_num)
    rw [hC e (mem_edges.2 ⟨he, u, mem_biUnion.2 ⟨q, hq, (mem_filter.1 hu).1⟩,
      (mem_filter.1 hu).2⟩)]
    refine if_neg fun heD => hnb ?_
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 heD
    exact ⟨t, hD3 t ht, het, (mem_boundaryTriangles.1 (hD ht)).2⟩
  choose Δ hΔ using exists_dual_coboundary_at hlink C hCint
  obtain ⟨c, hc⟩ := exists_cocycle_of_duals hQ hΔ
  obtain ⟨φ, hφ⟩ := hco c fun q hq x hx y hy w hw => by
    rw [hc q hq x hx y hy, hc q hq y hy w hw, hc q hq x hx w hw]
    generalize Δ x q = r₁, Δ y q = r₂, Δ w q = r₃
    revert r₁ r₂ r₃
    decide
  -- the colour of the triangles of the side
  let R : Finset α → ZMod 2 := fun u =>
    if h : u.Nonempty then C u + (∑ q ∈ Q.filter (u ⊆ ·), Δ h.choose q) + φ h.choose else 0
  have hR : ∀ u ∈ D, ∀ x ∈ u, R u = C u + (∑ q ∈ Q.filter (u ⊆ ·), Δ x q) + φ x := by
    intro u hu x hx
    have hne : u.Nonempty := ⟨x, hx⟩
    simp only [R, dif_pos hne]
    obtain ⟨q, hq⟩ := card_eq_one.1 (show (Q.filter (u ⊆ ·)).card = 1 from
      (mem_boundaryTriangles.1 (hD hu)).2)
    obtain ⟨hqQ, huq⟩ := mem_filter.1 (hq ▸ mem_singleton_self q : q ∈ Q.filter (u ⊆ ·))
    rw [hq, sum_singleton, sum_singleton]
    rcases eq_or_ne hne.choose x with h | h
    · rw [h]
    have hcd := hφ _ _ h (TriangleSurface.mem_edges.2 ⟨card_pair h, u, hu,
      by simp [insert_subset_iff, hne.choose_spec, hx]⟩)
    rw [hc q hqQ _ (huq hne.choose_spec) x (huq hx)] at hcd
    have key : ∀ d d' p p' k : ZMod 2, d + d' = p + p' → k + d + p = k + d' + p' := by decide
    exact key _ _ _ _ _ hcd
  have hint : ∀ e ∈ edges D, e ∉ boundary D → coboundary D R e = z e := by
    intro e he heb
    obtain ⟨hc2, t₀, ht₀, het₀⟩ := mem_edges.1 he
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < e.card by omega)
    have h2 : (D.filter (e ⊆ ·)).card = 2 := degree_eq_two hDd (mem_sdiff.2 ⟨he, heb⟩)
    have heq : D.filter (e ⊆ ·) = (boundaryTriangles Q).filter (e ⊆ ·) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hD)
        (le_trans (hsurf.degree_le e (edges_mono hD he)) h2.ge)
    have key : coboundary D R e =
        coboundary T (fun u => C u + ∑ q ∈ Q.filter (u ⊆ ·), Δ x q) e := by
      rw [coboundary, coboundary,
        sum_congr (s₁ := D.filter (e ⊆ ·)) rfl fun u hu => hR u (mem_filter.1 hu).1 x
        ((mem_filter.1 hu).2 hx), sum_add_distrib, sum_const, h2, two_nsmul,
        CharTwo.add_self_eq_zero, add_zero]
      refine sum_subset (filter_subset_filter _ (hD.trans hST)) fun u hu hu' => ?_
      obtain ⟨huT, heu⟩ := mem_filter.1 hu
      obtain ⟨q, hq, hu3⟩ := mem_biUnion.1 huT
      obtain ⟨huq, hu3⟩ := mem_powersetCard.1 hu3
      have hpos : 0 < degree Q u := card_pos.2 ⟨q, mem_filter.2 ⟨hq, huq⟩⟩
      have hd2 : degree Q u = 2 := by
        have := hQ.degree_le u hu3
        have : degree Q u ≠ 1 := fun h => hu' (heq.symm ▸
          mem_filter.2 ⟨mem_boundaryTriangles.2 ⟨hu3, h⟩, heu⟩)
        omega
      obtain ⟨s, s', hne, hpair⟩ := card_eq_two.1 hd2
      have hs : s ∈ Q.filter (u ⊆ ·) := hpair ▸ mem_insert_self s {s'}
      have hs' : s' ∈ Q.filter (u ⊆ ·) := hpair ▸ mem_insert_of_mem (mem_singleton_self s')
      rw [mem_filter] at hs hs'
      rw [hpair, sum_pair hne, hΔ x s hs.1 s' hs'.1 hne u hu3 (heu hx) hs.2 hs'.2,
        CharTwo.add_self_eq_zero]
    rw [key, coboundary, sum_add_distrib, hT, sum_triangles_sum_tets hQ hc2, add_zero, ← hT,
      ← coboundary]
    exact (hC e (hDT he)).trans (if_pos he)
  exact exists_coboundary_of_interior hD3 hDd hZ hz hint

section Lift

variable {β : Type*} [DecidableEq β]

/-- The simplex over `t` whose point over `v` lies in the sheet `i`. -/
def liftSimplex (L : α → ZMod 2 → β) (c : α → α → ZMod 2) (t : Finset α) (v : α) (i : ZMod 2) :
    Finset β :=
  t.image fun u => L u (i + c v u)

/-- The triangles over a set of triangles. -/
def liftTriangles (L : α → ZMod 2 → β) (c : α → α → ZMod 2) (S : Finset (Finset α)) :
    Finset (Finset β) :=
  S.biUnion fun t => (t ×ˢ (univ : Finset (ZMod 2))).image fun p => liftSimplex L c t p.1 p.2

omit [DecidableEq α] in
/-- A lifted simplex read from another of its vertices. -/
theorem liftSimplex_move {L : α → ZMod 2 → β} {c : α → α → ZMod 2}
    (hc : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ w ∈ t, c x y + c y w = c x w) {t : Finset α} {v w : α}
    (ht : t ∈ S) (hv : v ∈ t) (hw : w ∈ t) (i : ZMod 2) :
    liftSimplex L c t v i = liftSimplex L c t w (i + c v w) :=
  image_congr fun u hu => by rw [add_assoc, hc t ht v hv w hw u hu]

/-- A lifted edge is that of a lifted circle when its edge is on the circle and its sheet is
right. -/
private theorem mem_image_lift_iff {L : α → ZMod 2 → β}
    (hL : ∀ u ∈ vertices S, ∀ v i j, L u i = L v j → u = v ∧ i = j) {c : α → α → ZMod 2}
    (hc : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ w ∈ t, c x y + c y w = c x w) (hZ : Z ⊆ edges S)
    {φ₀ : α → ZMod 2} (hφ₀ : ∀ a b, {a, b} ∈ Z → c a b = φ₀ a + φ₀ b) {a b : α}
    (hab : a ≠ b) (he : {a, b} ∈ edges S) (i : ZMod 2) :
    liftSimplex L c {a, b} a i ∈ Z.image (fun e => e.image fun u => L u (φ₀ u)) ↔
      {a, b} ∈ Z ∧ i = φ₀ a := by
  have hV : ∀ {t v}, t ∈ S → v ∈ t → v ∈ vertices S := fun ht hv => mem_vertices.2 ⟨_, ht, hv⟩
  obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
  have ha : a ∈ t := het (by simp)
  have hca : c a a = 0 := by
    have := hc t ht a ha a ha a ha
    generalize c a a = r at this
    revert r; decide
  constructor
  · intro h
    obtain ⟨e, heZ, heq⟩ := mem_image.1 h
    obtain ⟨-, t', ht', het'⟩ := mem_edges.1 (hZ heZ)
    have hsub : ∀ u ∈ e, u ∈ ({a, b} : Finset α) ∧ φ₀ u = i + c a u := fun u hu => by
      obtain ⟨w, hw, hwu⟩ := mem_image.1 (heq ▸ mem_image_of_mem _ hu :
        L u (φ₀ u) ∈ liftSimplex L c {a, b} a i)
      obtain ⟨rfl, hi⟩ := hL u (hV ht' (het' hu)) w _ _ hwu.symm
      exact ⟨hw, hi⟩
    obtain rfl : e = {a, b} := eq_of_subset_of_card_le (fun u hu => (hsub u hu).1)
      (by rw [(mem_edges.1 (hZ heZ)).1, card_pair hab])
    have := (hsub a (by simp)).2
    rw [hca, add_zero] at this
    exact ⟨heZ, this.symm⟩
  · rintro ⟨heZ, rfl⟩
    refine mem_image.2 ⟨_, heZ, image_congr fun u hu => ?_⟩
    simp only [mem_coe, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [hca, add_zero]
    · rw [hφ₀ a u heZ, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- The chain over the triangles at an edge is that of the lifted circle. -/
private theorem sum_lift_eq {L : α → ZMod 2 → β}
    (hL : ∀ u ∈ vertices S, ∀ v i j, L u i = L v j → u = v ∧ i = j) {c : α → α → ZMod 2}
    (hc : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ w ∈ t, c x y + c y w = c x w) (hZ : Z ⊆ edges S)
    {φ₀ : α → ZMod 2} (hφ₀ : ∀ a b, {a, b} ∈ Z → c a b = φ₀ a + φ₀ b)
    {R' : Finset β → ZMod 2} (hR' : ∀ f ∈ edges (liftTriangles L c S),
      coboundary (liftTriangles L c S) R' f =
        if f ∈ Z.image (fun e => e.image fun u => L u (φ₀ u)) then 1 else 0)
    {a b : α} (hab : a ≠ b) (he : {a, b} ∈ edges S) (i : ZMod 2) :
    ∑ t ∈ S.filter (({a, b} : Finset α) ⊆ ·), R' (liftSimplex L c t a i) =
      if {a, b} ∈ Z ∧ i = φ₀ a then 1 else 0 := by
  classical
  set S' := liftTriangles L c S
  have hmem : ∀ {t v}, t ∈ S → v ∈ t → ∀ i, liftSimplex L c t v i ∈ S' := fun {t v} ht hv i =>
    mem_biUnion.2 ⟨t, ht, mem_image.2 ⟨(v, i), mem_product.2 ⟨hv, mem_univ _⟩, rfl⟩⟩
  have hV : ∀ {t v}, t ∈ S → v ∈ t → v ∈ vertices S := fun ht hv => mem_vertices.2 ⟨_, ht, hv⟩
  have hmove : ∀ {t v w}, t ∈ S → v ∈ t → w ∈ t → ∀ i,
      liftSimplex L c t v i = liftSimplex L c t w (i + c v w) :=
    fun ht hv hw i => liftSimplex_move hc ht hv hw i
  have hinj : ∀ {t t' v i i'}, t ∈ S → t' ∈ S → v ∈ t → v ∈ t' →
      liftSimplex L c t v i = liftSimplex L c t' v i' → t = t' ∧ i = i' := by
    intro t t' v i i' ht ht' hv hv' he
    have hsub : ∀ {s s' : Finset α} {j j'}, s ∈ S →
        liftSimplex L c s v j = liftSimplex L c s' v j' → ∀ u ∈ s, u ∈ s' ∧ j = j' :=
      fun {s s' j j'} hs he u hu => by
      obtain ⟨w, hw, hwu⟩ := mem_image.1 (he ▸ mem_image_of_mem _ hu :
        L u (j + c v u) ∈ liftSimplex L c s' v j')
      obtain ⟨rfl, hij⟩ := hL u (hV hs hu) w _ _ hwu.symm
      exact ⟨hw, add_right_cancel hij⟩
    exact ⟨Subset.antisymm (fun u hu => (hsub ht he u hu).1)
      fun u hu => (hsub ht' he.symm u hu).1, (hsub ht he v hv).2⟩
  have hedge : ∀ {t v a b}, t ∈ S → v ∈ t → a ∈ t → b ∈ t → ∀ i j,
      (liftSimplex L c {a, b} a i ⊆ liftSimplex L c t v j ↔ j + c v a = i) := by
    intro t v a b ht hv ha hb i j
    rw [hmove ht hv ha j]
    constructor
    · intro h
      have hmem' : L a (i + c a a) ∈ liftSimplex L c t a (j + c v a) :=
        h (mem_image.2 ⟨a, mem_insert_self a _, rfl⟩)
      obtain ⟨u, -, hu'⟩ := mem_image.1 hmem'
      obtain ⟨rfl, hi⟩ := hL a (hV ht ha) u _ _ hu'.symm
      exact (add_right_cancel hi).symm
    · rintro rfl
      exact image_subset_image (by simp [insert_subset_iff, ha, hb])
  -- the triangles at a lifted edge are lifts of those at the edge
  have hfilter : ∀ {a b}, {a, b} ∈ edges S → ∀ i,
      S'.filter (liftSimplex L c {a, b} a i ⊆ ·) =
        (S.filter (({a, b} : Finset α) ⊆ ·)).image fun t => liftSimplex L c t a i := by
    intro a b hab i
    ext f
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hf, hsub⟩
      obtain ⟨t, ht, p, hp, rfl⟩ : ∃ t ∈ S, ∃ p ∈ t ×ˢ (univ : Finset (ZMod 2)),
          liftSimplex L c t p.1 p.2 = f := by
        simpa [S', liftTriangles] using hf
      have hpv := (mem_product.1 hp).1
      have hsub' : ({a, b} : Finset α) ⊆ t := fun u hu => by
        obtain ⟨w, hw, hwu⟩ := mem_image.1 (hsub (mem_image_of_mem _ hu))
        obtain ⟨-, t', ht', het'⟩ := mem_edges.1 hab
        obtain ⟨rfl, -⟩ := hL u (hV ht' (het' hu)) w _ _ hwu.symm
        exact hw
      have ha : a ∈ t := hsub' (by simp)
      refine ⟨t, ⟨ht, hsub'⟩, ?_⟩
      rw [← (hedge ht hpv ha (hsub' (by simp)) i p.2).1 hsub, ← hmove ht hpv ha]
    · rintro ⟨t, ⟨ht, hsub⟩, rfl⟩
      exact ⟨hmem ht (hsub (by simp)) i, image_subset_image hsub⟩
  have hlifted : liftSimplex L c {a, b} a i ∈ edges S' := by
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
    have ha : a ∈ t := het (by simp)
    refine mem_edges.2 ⟨?_, _, hmem ht ha i, image_subset_image het⟩
    simp only [liftSimplex, image_insert, image_singleton]
    exact card_pair fun h => hab (hL a (hV ht ha) b _ _ h).1
  have h := hR' _ hlifted
  rw [coboundary, hfilter he i,
    sum_image (s := S.filter (({a, b} : Finset α) ⊆ ·)) fun t ht t' ht' he =>
      (hinj (mem_filter.1 ht).1 (mem_filter.1 ht').1
        ((mem_filter.1 ht).2 (mem_insert_self a _)) ((mem_filter.1 ht').2 (mem_insert_self a _))
        he).1] at h
  simpa only [mem_image_lift_iff hL hc hZ hφ₀ hab he i] using h

/-- One sheet over each triangle of a side where the chain below is one makes the cocycle a
coboundary there. -/
private theorem exists_potential_of_sheets {L : α → ZMod 2 → β}
    (hL : ∀ u ∈ vertices S, ∀ v i j, L u i = L v j → u = v ∧ i = j) {c : α → α → ZMod 2}
    (hc : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ w ∈ t, c x y + c y w = c x w) (hZ : Z ⊆ edges S)
    {φ₀ : α → ZMod 2} (hφ₀ : ∀ a b, {a, b} ∈ Z → c a b = φ₀ a + φ₀ b)
    {R' : Finset β → ZMod 2} (hR' : ∀ f ∈ edges (liftTriangles L c S),
      coboundary (liftTriangles L c S) R' f =
        if f ∈ Z.image (fun e => e.image fun u => L u (φ₀ u)) then 1 else 0)
    {R : Finset α → ZMod 2}
    (hR : ∀ t ∈ S, ∀ v ∈ t, R t = ∑ i, R' (liftSimplex L c t v i))
    (hDS : D ⊆ S) (hD : IsSurface D) (hDc : IsConnected D) (hDb : boundary D = Z)
    (hdeg : ∀ e ∈ edges D, e ∉ Z → degree S e = 2) (hs : ∃ s ∈ D, R s = 1) :
    ∃ φ : α → ZMod 2, ∀ a b, a ≠ b → {a, b} ∈ edges D → c a b = φ a + φ b := by
  classical
  obtain ⟨s₀, hs₀, hs₀1⟩ := hs
  -- one sheet over each triangle of the side
  have hoff : ∀ {e}, e ∈ edges D → e ∉ Z → D.filter (e ⊆ ·) = S.filter (e ⊆ ·) := fun {e} he hn =>
    eq_of_subset_of_card_le (filter_subset_filter _ hDS) (by
      rw [show (S.filter (e ⊆ ·)).card = 2 from hdeg e he hn, show (D.filter (e ⊆ ·)).card = 2 from
        degree_eq_two hD.degree_le (mem_sdiff.2 ⟨he, fun h => hn (hDb ▸ h)⟩)])
  have hone : ∀ t ∈ D, R t = 1 := fun t ht => by
    refine (eq_of_coboundary_eq_zero hD.degree_le hDc (fun e he => ?_) ht hs₀).trans hs₀1
    obtain ⟨heD, heb⟩ := mem_sdiff.1 he
    rw [hDb] at heb
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 heD).1
    have heS := edges_mono hDS heD
    rw [coboundary, hoff heD heb,
      sum_congr (s₁ := S.filter (({a, b} : Finset α) ⊆ ·)) rfl fun t ht =>
        hR t (mem_filter.1 ht).1 a ((mem_filter.1 ht).2 (mem_insert_self a _)), sum_comm,
      sum_congr rfl fun i _ => sum_lift_eq hL hc hZ hφ₀ hR' hab heS i]
    simp [heb]
  let sheet : Finset α → α → ZMod 2 := fun t v => R' (liftSimplex L c t v 1)
  have hsheet : ∀ t ∈ D, ∀ v ∈ t, ∀ w ∈ t, sheet t w = sheet t v + c v w := by
    intro t ht v hv w hw
    have hsum := hR t (hDS ht) v hv
    rw [hone t ht, show (univ : Finset (ZMod 2)) = {0, 1} from rfl,
      sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
    have hm := liftSimplex_move (L := L) hc (hDS ht) hv hw (1 + c v w)
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero] at hm
    simp only [sheet, ← hm]
    generalize c v w = k at *
    rcases (by decide : ∀ k : ZMod 2, k = 0 ∨ k = 1) k with rfl | rfl
    · rw [add_zero, add_zero]
    · rw [show (1 : ZMod 2) + 1 = 0 from rfl]
      generalize R' (liftSimplex L c t v 0) = r₀, R' (liftSimplex L c t v 1) = r₁ at hsum ⊢
      revert hsum
      revert r₀ r₁
      decide
  have hadj : ∀ v s t, Adj D (v ∈ ·) s t → sheet s v = sheet t v := by
    rintro v s t ⟨hs, ht, e, he, hve, hes, het⟩
    rcases eq_or_ne s t with rfl | hne
    · rfl
    have heb : e ∉ Z := fun h =>
      (mem_sdiff.1 (mem_interior_of_ne hs ht hes het hne (mem_edges.1 he).1)).2 (hDb.symm ▸ h)
    obtain ⟨w, -, rfl⟩ : ∃ w, w ∈ e ∧ e = {v, w} := by
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
      rcases mem_insert.1 hve with rfl | h
      · exact ⟨q, by simp, rfl⟩
      · obtain rfl := mem_singleton.1 h
        exact ⟨p, by simp, pair_comm p v⟩
    have hpair : D.filter (({v, w} : Finset α) ⊆ ·) = {s, t} :=
      (eq_of_subset_of_card_le
        (insert_subset (mem_filter.2 ⟨hs, hes⟩) (singleton_subset_iff.2 (mem_filter.2 ⟨ht, het⟩)))
        ((hD.degree_le _ he).trans (card_pair hne).ge)).symm
    have hvw : v ≠ w := fun h => by simp [h] at he; simpa using (mem_edges.1 he).1
    have h0 := sum_lift_eq hL hc hZ hφ₀ hR' hvw (edges_mono hDS he) 1
    rw [← hoff he heb, hpair, sum_pair hne, if_neg fun h => heb h.1] at h0
    exact CharTwo.add_eq_zero.1 h0
  have hpath : ∀ v s t, Relation.ReflTransGen (Adj D (v ∈ ·)) s t → sheet s v = sheet t v := by
    intro v s t hst
    induction hst with
    | refl => rfl
    | tail _ hstep ih => exact ih.trans (hadj v _ _ hstep)
  refine ⟨fun v => if h : ∃ t ∈ D, v ∈ t then sheet h.choose v else 0, fun a b hab he => ?_⟩
  obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
  have hval : ∀ v ∈ t, (if h : ∃ t ∈ D, v ∈ t then sheet h.choose v else 0) = sheet t v := by
    intro v hv
    have h : ∃ t ∈ D, v ∈ t := ⟨t, ht, hv⟩
    rw [dif_pos h]
    exact hpath v _ _ (hD.star_connected v _ h.choose_spec.1 h.choose_spec.2 t ht hv)
  beta_reduce
  rw [hval a (het (by simp)), hval b (het (by simp)),
    hsheet t ht a (het (by simp)) b (het (by simp)), ← add_assoc, CharTwo.add_self_eq_zero,
    zero_add]

/-- A lifted circle which bounds in the lifted surface gives a chain below with the circle as its
rim, and the cocycle is a coboundary on every side of the circle where this chain is one. -/
theorem exists_lifted_chain {L : α → ZMod 2 → β}
    (hL : ∀ u ∈ vertices S, ∀ v i j, L u i = L v j → u = v ∧ i = j) {c : α → α → ZMod 2}
    (hc : ∀ t ∈ S, ∀ x ∈ t, ∀ y ∈ t, ∀ w ∈ t, c x y + c y w = c x w) (hZ : Z ⊆ edges S)
    {φ₀ : α → ZMod 2} (hφ₀ : ∀ a b, {a, b} ∈ Z → c a b = φ₀ a + φ₀ b)
    {R' : Finset β → ZMod 2} (hR' : ∀ f ∈ edges (liftTriangles L c S),
      coboundary (liftTriangles L c S) R' f =
        if f ∈ Z.image (fun e => e.image fun u => L u (φ₀ u)) then 1 else 0) :
    ∃ R : Finset α → ZMod 2, (∀ e ∈ edges S, coboundary S R e = if e ∈ Z then 1 else 0) ∧
      ∀ D ⊆ S, IsSurface D → IsConnected D → boundary D = Z →
        (∀ e ∈ edges D, e ∉ Z → degree S e = 2) → (∃ s ∈ D, R s = 1) →
          ∃ φ : α → ZMod 2, ∀ a b, a ≠ b → {a, b} ∈ edges D → c a b = φ a + φ b := by
  classical
  -- the chain below
  let R : Finset α → ZMod 2 := fun t =>
    if h : t.Nonempty then ∑ i, R' (liftSimplex L c t h.choose i) else 0
  have hR : ∀ t ∈ S, ∀ v ∈ t, R t = ∑ i, R' (liftSimplex L c t v i) := by
    intro t ht v hv
    have hne : t.Nonempty := ⟨v, hv⟩
    simp only [R, dif_pos hne]
    exact Fintype.sum_equiv (Equiv.addRight (c hne.choose v)) _ _ fun i =>
      congrArg R' (liftSimplex_move hc ht hne.choose_spec hv i)
  refine ⟨R, fun e he => ?_, fun D hDS hD hDc hDb hdeg hone =>
    exists_potential_of_sheets hL hc hZ hφ₀ hR' hR hDS hD hDc hDb hdeg hone⟩
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (mem_edges.1 he).1
    rw [coboundary,
      sum_congr (s₁ := S.filter (({a, b} : Finset α) ⊆ ·)) rfl fun t ht =>
        hR t (mem_filter.1 ht).1 a ((mem_filter.1 ht).2 (mem_insert_self a _)), sum_comm,
      sum_congr rfl fun i _ => sum_lift_eq hL hc hZ hφ₀ hR' hab he i]
    by_cases h : ({a, b} : Finset α) ∈ Z <;> simp [h]

end Lift

end NormalSurfaces.Haken
