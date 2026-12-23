import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Basic
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Frame
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Basic

/-!
# A frame drawn by cells in space

The cells of a frame are triangles in space that make a disc for each white and for each black
face, chains of edges for the vertical arcs at the crossings and for the edges of the link, a
two-valued function which changes across the triangles, and at each crossing the four sectors
into which the triangles cut a neighbourhood of its arc. The mirror frame is drawn by the same
cells with the colours exchanged and the chains reversed.

## Main definitions

* `Canon.Flyping.chainEdges`: the edges of a chain of points.
* `Canon.Flyping.FrameCells`
* `Canon.Flyping.FrameCells.mirror`
-/

noncomputable section

namespace Canon.Flyping

open Finset TriangleSurface PLDisc Filter Topology

/-- The edges of the chain `p 0, …, p n`. -/
def chainEdges {α : Type*} [DecidableEq α] (p : ℕ → α) (n : ℕ) : Finset (Finset α) :=
  (range n).image fun i => {p i, p (i + 1)}

/-- A chain has the edges of the reversed one. -/
theorem chainEdges_rev {α : Type*} [DecidableEq α] (p : ℕ → α) (n : ℕ) :
    chainEdges (fun i => p (n - i)) n = chainEdges p n := by
  ext e
  simp only [chainEdges, mem_image, mem_range]
  constructor <;> rintro ⟨i, hi, rfl⟩
  · exact ⟨n - (i + 1), by omega, by rw [show n - (i + 1) + 1 = n - i by omega, pair_comm]⟩
  · exact ⟨n - (i + 1), by omega, by
      rw [show n - (n - (i + 1)) = i + 1 by omega, show n - (n - (i + 1) + 1) = i by omega,
        pair_comm]⟩

/-- Flipping carries the classes of white corners to the black classes of the mirrored frame. -/
theorem Frame.eqvGen_flip {C : Type*} {F : Frame C} {a b : C × Bool}
    (h : Relation.EqvGen (fun a b => F.whiteNext a = b) a b) :
    Relation.EqvGen (fun a b => F.mirror.under a = b) (Frame.flip a) (Frame.flip b) := by
  induction h with
  | rel a b h => exact .rel _ _ (by subst h; simp [Frame.mirror, Frame.whiteNext])
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

/-- The cells of a frame in space: the triangles of the faces, the chains along the vertical
arcs and along the edges of the link, the parity of the triangles and, at each white corner, the
sectors above and below that join it to its two black neighbours. -/
structure FrameCells (F : Frame C) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] where
  /-- All triangles. -/
  triangles : Finset (Finset E)
  /-- The triangles of the white face of a corner. -/
  white : C × Bool → Finset (Finset E)
  /-- The triangles of the black face of a corner. -/
  black : C × Bool → Finset (Finset E)
  /-- The vertical arc of a crossing, from over to under. -/
  axis : C → ℕ → E
  /-- The number of edges of a vertical arc. -/
  axisLength : C → ℕ
  /-- The edge of the link, from its over end. -/
  link : C × Bool → ℕ → E
  /-- The number of edges along an edge of the link. -/
  linkLength : C × Bool → ℕ
  /-- The parity, zero above. -/
  parity : E → ZMod 2
  /-- The sector above that joins the white and the black face of a corner. -/
  upper : C × Bool → Set E
  /-- The sector below that joins the white face of a corner and the black face of the other. -/
  lower : C × Bool → Set E
  mem_triangles : ∀ t, t ∈ triangles ↔ (∃ k, t ∈ white k) ∨ ∃ k, t ∈ black k
  isEmbedded : IsEmbedded triangles id
  isDisc_white : ∀ k, IsDisc (white k)
  isDisc_black : ∀ k, IsDisc (black k)
  white_next : ∀ k, white (F.whiteNext k) = white k
  black_next : ∀ k, black (F.under k) = black k
  white_apart : ∀ k l, ∀ t ∈ white k, t ∈ white l →
    Relation.EqvGen (fun a b => F.whiteNext a = b) k l
  black_apart : ∀ k l, ∀ t ∈ black k, t ∈ black l →
    Relation.EqvGen (fun a b => F.under a = b) k l
  disjoint_white_black : ∀ k l, Disjoint (white k) (black l)
  white_meet : ∀ k l, ∀ v ∈ vertices (white k), v ∈ vertices (white l) →
    Relation.EqvGen (fun a b => F.whiteNext a = b) k l ∨
      ∃ c, (∃ i ≤ axisLength c, v = axis c i) ∧
        (∃ b, Relation.EqvGen (fun a b => F.whiteNext a = b) k (c, b)) ∧
        ∃ b, Relation.EqvGen (fun a b => F.whiteNext a = b) l (c, b)
  black_meet : ∀ k l, ∀ v ∈ vertices (black k), v ∈ vertices (black l) →
    Relation.EqvGen (fun a b => F.under a = b) k l ∨
      ∃ c, (∃ i ≤ axisLength c, v = axis c i) ∧
        (∃ b, Relation.EqvGen (fun a b => F.under a = b) k (c, b)) ∧
        ∃ b, Relation.EqvGen (fun a b => F.under a = b) l (c, b)
  axisLength_pos : ∀ c, 0 < axisLength c
  linkLength_pos : ∀ k, 0 < linkLength k
  axis_injOn : ∀ c, Set.InjOn (axis c) (Set.Iic (axisLength c))
  link_injOn : ∀ k, Set.InjOn (link k) (Set.Iic (linkLength k))
  link_zero : ∀ k, link k 0 = axis k.1 0
  link_last : ∀ k, link k (linkLength k) = axis (F.under k).1 (axisLength (F.under k).1)
  eq_of_mem_axis : ∀ c c', ∀ e ∈ chainEdges (axis c) (axisLength c),
    e ∈ chainEdges (axis c') (axisLength c') → c = c'
  eq_of_mem_link : ∀ k k', ∀ e ∈ chainEdges (link k) (linkLength k),
    e ∈ chainEdges (link k') (linkLength k') → k = k'
  card_white_axis : ∀ k, ∀ e ∈ chainEdges (axis k.1) (axisLength k.1),
    ((white k).filter (e ⊆ ·)).card = 1
  card_black_axis : ∀ k, ∀ e ∈ chainEdges (axis k.1) (axisLength k.1),
    ((black k).filter (e ⊆ ·)).card = 1
  exists_of_mem_axis : ∀ c, ∀ e ∈ chainEdges (axis c) (axisLength c), ∀ t ∈ triangles,
    e ⊆ t → ∃ b, t ∈ white (c, b) ∨ t ∈ black (c, b)
  card_white_link : ∀ k, ∀ e ∈ chainEdges (link k) (linkLength k),
    ((white (F.under k)).filter (e ⊆ ·)).card = 1
  card_black_link : ∀ k, ∀ e ∈ chainEdges (link k) (linkLength k),
    ((black k).filter (e ⊆ ·)).card = 1
  mem_of_mem_link : ∀ k, ∀ e ∈ chainEdges (link k) (linkLength k), ∀ t ∈ triangles,
    e ⊆ t → t ∈ white (F.under k) ∨ t ∈ black k
  card_inner : ∀ e ∈ edges triangles, (∀ c, e ∉ chainEdges (axis c) (axisLength c)) →
    (∀ k, e ∉ chainEdges (link k) (linkLength k)) → (triangles.filter (e ⊆ ·)).card = 2
  same_face : ∀ e ∈ edges triangles, (∀ c, e ∉ chainEdges (axis c) (axisLength c)) →
    (∀ k, e ∉ chainEdges (link k) (linkLength k)) → ∀ s ∈ triangles, ∀ t ∈ triangles,
      e ⊆ s → e ⊆ t → ∀ k, (s ∈ white k → t ∈ white k) ∧ (s ∈ black k → t ∈ black k)
  parity_eq : ∀ B : Set E, IsPreconnected B →
    (∀ t ∈ triangles, Disjoint B (convexHull ℝ (t : Set E))) →
    ∀ x ∈ B, ∀ y ∈ B, parity x = parity y
  parity_flip : ∀ t ∈ triangles, ∀ m ∈ openFace t,
    (∀ t' ∈ triangles, t' ≠ t → m ∉ convexHull ℝ (t' : Set E)) →
    ∀ d ∉ vectorSpan ℝ (t : Set E),
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), parity (m + ε • d) + parity (m - ε • d) = 1
  isOpen_upper : ∀ k, IsOpen (upper k)
  isOpen_lower : ∀ k, IsOpen (lower k)
  parity_upper : ∀ k, ∀ x ∈ upper k, parity x = 0
  parity_lower : ∀ k, ∀ x ∈ lower k, parity x = 1
  disjoint_upper : ∀ k, Disjoint (upper k) (upper (Frame.flip k))
  disjoint_lower : ∀ k, Disjoint (lower k) (lower (Frame.flip k))
  near_axis : ∀ c, ∀ e ∈ chainEdges (axis c) (axisLength c), ∀ x ∈ openFace e, ∀ᶠ y in 𝓝 x,
    (∃ t ∈ triangles, y ∈ convexHull ℝ (t : Set E)) ∨
      ∃ b, y ∈ upper (c, b) ∨ y ∈ lower (c, b)
  near_white : ∀ k, ∀ e ∈ chainEdges (axis k.1) (axisLength k.1), ∀ t ∈ white k, e ⊆ t →
    ∀ x ∈ openFace t, ∀ᶠ y in 𝓝 x,
      y ∈ convexHull ℝ (t : Set E) ∨ y ∈ upper k ∨ y ∈ lower k
  near_black : ∀ k, ∀ e ∈ chainEdges (axis k.1) (axisLength k.1), ∀ t ∈ black k, e ⊆ t →
    ∀ x ∈ openFace t, ∀ᶠ y in 𝓝 x,
      y ∈ convexHull ℝ (t : Set E) ∨ y ∈ upper k ∨ y ∈ lower (Frame.flip k)

namespace FrameCells

variable (S : FrameCells F E)

/-- The set covered by the triangles. -/
def space : Set E := ⋃ t ∈ S.triangles, convexHull ℝ (t : Set E)

/-- The set covered by the edges of the link. -/
def linkSet : Set E :=
  ⋃ k, ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E)

/-- The cells of the mirrored frame: the same triangles with the colours exchanged, the chains
reversed and the parity switched. -/
def mirror : FrameCells F.mirror E where
  triangles := S.triangles
  white := S.black
  black k := S.white (Frame.flip k)
  axis c i := S.axis c (S.axisLength c - i)
  axisLength := S.axisLength
  link k i := S.link (F.mirror.under k) (S.linkLength (F.mirror.under k) - i)
  linkLength k := S.linkLength (F.mirror.under k)
  parity x := S.parity x + 1
  upper k := S.lower (Frame.flip k)
  lower := S.upper
  mem_triangles t := by
    rw [S.mem_triangles, or_comm]
    exact or_congr Iff.rfl
      ⟨fun ⟨k, h⟩ => ⟨Frame.flip k, by simpa using h⟩, fun ⟨k, h⟩ => ⟨Frame.flip k, h⟩⟩
  isEmbedded := S.isEmbedded
  isDisc_white := S.isDisc_black
  isDisc_black k := S.isDisc_white _
  white_next k := by rw [Frame.mirror_whiteNext]; exact S.black_next k
  black_next k := S.white_next (Frame.flip k)
  white_apart k l t hk hl := by rw [Frame.mirror_whiteNext]; exact S.black_apart k l t hk hl
  black_apart k l t hk hl := by
    simpa using Frame.eqvGen_flip (S.white_apart _ _ t hk hl)
  disjoint_white_black k l := (S.disjoint_white_black _ k).symm
  white_meet k l v hk hl := by
    rw [Frame.mirror_whiteNext]
    refine (S.black_meet k l v hk hl).imp id ?_
    rintro ⟨c, ⟨i, hi, rfl⟩, hc⟩
    exact ⟨c, ⟨S.axisLength c - i, Nat.sub_le _ _, by rw [Nat.sub_sub_self hi]⟩, hc⟩
  black_meet k l v hk hl := by
    refine (S.white_meet _ _ v hk hl).imp (fun h => by simpa using Frame.eqvGen_flip h) ?_
    rintro ⟨c, ⟨i, hi, rfl⟩, ⟨b, hb⟩, ⟨b', hb'⟩⟩
    exact ⟨c, ⟨S.axisLength c - i, Nat.sub_le _ _, by rw [Nat.sub_sub_self hi]⟩,
      ⟨!b, by simpa using Frame.eqvGen_flip hb⟩, ⟨!b', by simpa using Frame.eqvGen_flip hb'⟩⟩
  axisLength_pos := S.axisLength_pos
  linkLength_pos k := S.linkLength_pos _
  axis_injOn c i hi j hj h := by
    have := S.axis_injOn c (Set.mem_Iic.2 (Nat.sub_le _ i)) (Set.mem_Iic.2 (Nat.sub_le _ j)) h
    simp only [Set.mem_Iic] at hi hj
    omega
  link_injOn k i hi j hj h := by
    have := S.link_injOn _ (Set.mem_Iic.2 (Nat.sub_le _ i)) (Set.mem_Iic.2 (Nat.sub_le _ j)) h
    simp only [Set.mem_Iic] at hi hj
    omega
  link_zero k := by simp [Frame.mirror, S.link_last]
  link_last k := by simp [S.link_zero]
  eq_of_mem_axis c c' e he he' := by
    rw [chainEdges_rev] at he he'
    exact S.eq_of_mem_axis c c' e he he'
  eq_of_mem_link k k' e he he' := by
    rw [chainEdges_rev] at he he'
    exact F.mirror.under.injective (S.eq_of_mem_link _ _ e he he')
  card_white_axis k e he := by rw [chainEdges_rev] at he; exact S.card_black_axis k e he
  card_black_axis k e he := by
    rw [chainEdges_rev] at he
    exact S.card_white_axis (Frame.flip k) e (by simpa using he)
  exists_of_mem_axis c e he t ht het := by
    rw [chainEdges_rev] at he
    obtain ⟨b, h | h⟩ := S.exists_of_mem_axis c e he t ht het
    exacts [⟨!b, .inr (by simpa using h)⟩, ⟨b, .inl h⟩]
  card_white_link k e he := by rw [chainEdges_rev] at he; exact S.card_black_link _ e he
  card_black_link k e he := by
    rw [chainEdges_rev] at he
    simpa [Frame.mirror] using S.card_white_link _ e he
  mem_of_mem_link k e he t ht het := by
    rw [chainEdges_rev] at he
    simpa [Frame.mirror, or_comm] using S.mem_of_mem_link _ e he t ht het
  card_inner e he ha hl := S.card_inner e he (fun c => by simpa [chainEdges_rev] using ha c)
    fun k => by simpa [chainEdges_rev] using hl (F.mirror.under.symm k)
  same_face e he ha hl s hs t ht hes het k :=
    have h := S.same_face e he (fun c => by simpa [chainEdges_rev] using ha c)
      (fun k => by simpa [chainEdges_rev] using hl (F.mirror.under.symm k)) s hs t ht hes het
    ⟨(h k).2, (h (Frame.flip k)).1⟩
  parity_eq B hB hd x hx y hy := by rw [S.parity_eq B hB hd x hx y hy]
  parity_flip t ht m hm huniq d hd := (S.parity_flip t ht m hm huniq d hd).mono fun ε h => by
    rw [add_add_add_comm, h]
    decide
  isOpen_upper k := S.isOpen_lower _
  isOpen_lower := S.isOpen_upper
  parity_upper k x hx := by rw [S.parity_lower _ x hx]; decide
  parity_lower k x hx := by rw [S.parity_upper _ x hx]; decide
  disjoint_upper k := S.disjoint_lower _
  disjoint_lower := S.disjoint_upper
  near_axis c e he x hx := by
    rw [chainEdges_rev] at he
    refine (S.near_axis c e he x hx).mono fun y hy => hy.imp id ?_
    rintro ⟨b, h | h⟩
    exacts [⟨b, .inr h⟩, ⟨!b, .inl (by simpa using h)⟩]
  near_white k e he t ht het x hx := by
    rw [chainEdges_rev] at he
    exact (S.near_black k e he t ht het x hx).mono fun y hy =>
      hy.imp id Or.symm
  near_black k e he t ht het x hx := by
    rw [chainEdges_rev] at he
    exact (S.near_white (Frame.flip k) e (by simpa using he) t ht het x hx).mono fun y hy =>
      hy.imp id fun h => h.symm

end FrameCells

end Canon.Flyping
