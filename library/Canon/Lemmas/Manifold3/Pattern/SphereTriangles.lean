/-
Triangulations from finite surface patterns.
-/
import Canon.Lemmas.Geometry.CirclePattern.ClosedSurface
import Canon.Lemmas.Manifold3.Pattern.SurfacePattern
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The triangulation of a finite surface pattern

In a finite surface pattern opposite faces determine their ideal vertex. So once every induced
square is halved along one of its diagonals, the triangles of the pattern and the halves form a
closed surface, connected if the pattern is, and twice triangulated squares do not change the Euler
characteristic: a pattern of Euler characteristic two gives `F + 4 = 2 V`.

## Main definitions and results

* `Manifold3.Pattern.Halving`: a choice of a diagonal in each square.
* `Manifold3.Pattern.Halving.triangles`: the triangles and halves.
* `Manifold3.Pattern.Halving.isClosedSurface`, `Manifold3.Pattern.Halving.card_triangles`.
-/

noncomputable section

open Finset

namespace Manifold3.Pattern

variable {F : Type} {D : SimpleGraph F}

/-- Starting a square at the next face. -/
theorem IsSquare.rotate {a b c d : F} (h : IsSquare D a b c d) : IsSquare D b c d a :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.1, h.2.2.2.2.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.2.2,
    fun e => h.2.2.2.2.2.2.1 e.symm⟩

/-- Running round a square the other way. -/
theorem IsSquare.reflect {a b c d : F} (h : IsSquare D a b c d) : IsSquare D a d c b :=
  ⟨h.2.2.2.1.symm, h.2.2.1.symm, h.2.1.symm, h.1.symm, h.2.2.2.2.1, h.2.2.2.2.2.1.symm,
    h.2.2.2.2.2.2.1, fun e => h.2.2.2.2.2.2.2 e.symm⟩

variable [DecidableEq F]

/-- The set of the four faces of an induced square. -/
def IsSquareSet (D : SimpleGraph F) (s : Finset F) : Prop :=
  ∃ a b c d, IsSquare D a b c d ∧ s = {a, b, c, d}

/-- A square is a square set. -/
theorem IsSquare.isSquareSet {a b c d : F} (h : IsSquare D a b c d) :
    IsSquareSet D {a, b, c, d} :=
  ⟨a, b, c, d, h, rfl⟩

/-- Faces of a square that are not adjacent are equal or opposite. -/
theorem IsSquare.eq_or_opposite {a b c d u v : F} (h : IsSquare D a b c d)
    (hu : u ∈ ({a, b, c, d} : Finset F)) (hv : v ∈ ({a, b, c, d} : Finset F))
    (huv : ¬D.Adj u v) :
    u = v ∨ (u = a ∧ v = c) ∨ (u = c ∧ v = a) ∨ (u = b ∧ v = d) ∨ (u = d ∧ v = b) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl rfl
    | exact absurd h1 huv | exact absurd h1.symm huv
    | exact absurd h2 huv | exact absurd h2.symm huv
    | exact absurd h3 huv | exact absurd h3.symm huv
    | exact absurd h4 huv | exact absurd h4.symm huv
    | simp

/-- Faces of a square that are adjacent are its sides. -/
theorem IsSquare.adj_cases {a b c d u v : F} (h : IsSquare D a b c d)
    (hu : u ∈ ({a, b, c, d} : Finset F)) (hv : v ∈ ({a, b, c, d} : Finset F)) (huv : D.Adj u v) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
      (u = c ∧ v = d) ∨ (u = d ∧ v = c) ∨ (u = d ∧ v = a) ∨ (u = a ∧ v = d) := by
  obtain ⟨-, -, -, -, -, -, h7, h8⟩ := h
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd huv D.irrefl
    | exact absurd huv h7 | exact absurd huv.symm h7
    | exact absurd huv h8 | exact absurd huv.symm h8
    | simp

/-- A square set seen from one of its sides. -/
theorem IsSquareSet.exists_at {s : Finset F} (h : IsSquareSet D s) {u v : F} (huv : D.Adj u v)
    (hu : u ∈ s) (hv : v ∈ s) : ∃ c d, IsSquare D u v c d ∧ s = {u, v, c, d} := by
  obtain ⟨a, b, c, d, hs, rfl⟩ := h
  rcases hs.adj_cases hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨c, d, hs, rfl⟩
  · exact ⟨d, c, hs.reflect.rotate.rotate.rotate, by grind⟩
  · exact ⟨d, a, hs.rotate, by grind⟩
  · exact ⟨a, d, hs.reflect.rotate.rotate, by grind⟩
  · exact ⟨a, b, hs.rotate.rotate, by grind⟩
  · exact ⟨b, a, hs.reflect.rotate, by grind⟩
  · exact ⟨b, c, hs.rotate.rotate.rotate, by grind⟩
  · exact ⟨c, b, hs.reflect, by grind⟩

variable {G : Type} [Group G] [MulAction G F] (hS : IsSurfacePattern G D)
include hS

/-- Two square sets with a pair of opposite faces in common are equal. -/
theorem IsSurfacePattern.eq_of_opposite {s t : Finset F} (hs : IsSquareSet D s)
    (ht : IsSquareSet D t) {u v : F} (hne : u ≠ v) (hn : ¬D.Adj u v) (hus : u ∈ s) (hvs : v ∈ s)
    (hut : u ∈ t) (hvt : v ∈ t) : s = t := by
  have norm : ∀ {s : Finset F}, IsSquareSet D s → u ∈ s → v ∈ s →
      ∃ x y, IsSquare D u x v y ∧ s = {u, x, v, y} := by
    rintro _ ⟨a, b, c, d, h, rfl⟩ hu hv
    rcases h.eq_or_opposite hu hv hn with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd e hne
    · exact ⟨b, d, h, rfl⟩
    · exact ⟨d, b, h.rotate.rotate, by grind⟩
    · exact ⟨c, a, h.rotate, by grind⟩
    · exact ⟨a, c, h.rotate.rotate.rotate, by grind⟩
  obtain ⟨x, y, h, rfl⟩ := norm hs hus hvs
  obtain ⟨x', y', h', rfl⟩ := norm ht hut hvt
  rcases hS.eq_or_eq_of_adj _ _ _ _ h x' h'.1 h'.2.1.symm with rfl | rfl <;>
    rcases hS.eq_or_eq_of_adj _ _ _ _ h y' h'.2.2.2.1.symm h'.2.2.1 with rfl | rfl <;>
      first | exact absurd rfl h'.2.2.2.2.2.1 | rfl | grind

omit hS

/-- A choice of one diagonal in each induced square: each comes as a cycle starting there. -/
structure Halving (D : SimpleGraph F) where
  /-- The cycle round a square. -/
  cycle : {s // IsSquareSet D s} → F × F × F × F
  isSquare : ∀ s, IsSquare D (cycle s).1 (cycle s).2.1 (cycle s).2.2.1 (cycle s).2.2.2
  set_eq : ∀ s, s.1 = {(cycle s).1, (cycle s).2.1, (cycle s).2.2.1, (cycle s).2.2.2}

namespace Halving

variable (H : Halving D)

/-- The first half of a square. -/
def left (s : {s // IsSquareSet D s}) : Finset F :=
  {(H.cycle s).1, (H.cycle s).2.1, (H.cycle s).2.2.1}

/-- The second half of a square. -/
def right (s : {s // IsSquareSet D s}) : Finset F :=
  {(H.cycle s).1, (H.cycle s).2.2.1, (H.cycle s).2.2.2}

/-- The chosen diagonal of a square. -/
def diag (s : {s // IsSquareSet D s}) : Sym2 F := s((H.cycle s).1, (H.cycle s).2.2.1)

/-- A half lies in its square. -/
theorem subset_of_isHalf {s : {s // IsSquareSet D s}} {t : Finset F}
    (ht : t = H.left s ∨ t = H.right s) : t ⊆ s.1 := by
  rw [H.set_eq s]
  rcases ht with rfl | rfl <;> simp [left, right, insert_subset_iff]

/-- The ends of the diagonal are in both halves. -/
theorem diag_mem {s : {s // IsSquareSet D s}} {t : Finset F}
    (ht : t = H.left s ∨ t = H.right s) : (H.cycle s).1 ∈ t ∧ (H.cycle s).2.2.1 ∈ t := by
  rcases ht with rfl | rfl <;> simp [left, right]

/-- The two halves differ. -/
theorem left_ne_right (s : {s // IsSquareSet D s}) : H.left s ≠ H.right s := fun e => by
  obtain ⟨h1, h2, -, -, -, h6, -⟩ := H.isSquare s
  have hb : (H.cycle s).2.1 ∈ H.right s := e ▸ by simp [left]
  simp [right, h1.ne.symm, h2.ne, h6] at hb

/-- A half has three faces. -/
theorem card_of_isHalf {s : {s // IsSquareSet D s}} {t : Finset F}
    (ht : t = H.left s ∨ t = H.right s) : t.card = 3 := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := H.isSquare s
  rcases ht with rfl | rfl <;>
    exact card_eq_three.2 ⟨_, _, _, by first | exact h1.ne | exact h5,
      by first | exact h5 | exact h4.ne.symm, by first | exact h2.ne | exact h3.ne, rfl⟩

/-- A pair of faces of a half that are not adjacent is the diagonal. -/
theorem eq_diag {s : {s // IsSquareSet D s}} {t : Finset F} (ht : t = H.left s ∨ t = H.right s)
    {u v : F} (hu : u ∈ t) (hv : v ∈ t) (hne : u ≠ v) (hn : ¬D.Adj u v) :
    s(u, v) = H.diag s := by
  obtain ⟨h1, h2, h3, h4, -⟩ := H.isSquare s
  rcases ht with rfl | rfl <;> simp only [left, right, mem_insert, mem_singleton] at hu hv <;>
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | exact absurd h1 hn | exact absurd h1.symm hn
    | exact absurd h2 hn | exact absurd h2.symm hn
    | exact absurd h3 hn | exact absurd h3.symm hn
    | exact absurd h4 hn | exact absurd h4.symm hn
    | rfl
    | exact Sym2.eq_swap

/-- A side of a square lies in exactly one half. -/
theorem exists_half {s : {s // IsSquareSet D s}} {u v : F} (huv : D.Adj u v) (hu : u ∈ s.1)
    (hv : v ∈ s.1) : ∃ t, (t = H.left s ∨ t = H.right s) ∧ u ∈ t ∧ v ∈ t ∧
      ∀ t', t' = H.left s ∨ t' = H.right s → u ∈ t' → v ∈ t' → t' = t := by
  have hs := H.isSquare s
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := hs
  rw [H.set_eq s] at hu hv
  have ne1 := h1.ne
  have ne2 := h2.ne
  have ne3 := h3.ne
  have ne4 := h4.ne
  rcases (H.isSquare s).adj_cases hu hv huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    first
    | (refine ⟨H.left s, Or.inl rfl, by simp [left], by simp [left], fun t' ht' h h' => ?_⟩
       rcases ht' with rfl | rfl
       · rfl
       · simp [right, ne1.symm, ne2, h6] at h h')
    | (refine ⟨H.right s, Or.inr rfl, by simp [right], by simp [right], fun t' ht' h h' => ?_⟩
       rcases ht' with rfl | rfl
       · simp [left, ne4, ne3.symm, h6.symm] at h h'
       · rfl)

variable [Fintype F]

open Classical in
/-- The triangles and the halves of the squares. -/
def triangles : Finset (Finset F) :=
  univ.filter fun t => D.IsNClique 3 t ∨ ∃ s, t = H.left s ∨ t = H.right s

/-- Membership among the triangles. -/
theorem mem_triangles {t : Finset F} :
    t ∈ H.triangles ↔ D.IsNClique 3 t ∨ ∃ s, t = H.left s ∨ t = H.right s := by
  classical
  simp [triangles]

/-- A triangle of the pattern is one of the triangles. -/
theorem mem_triangles_of_adj {a b c : F} (h1 : D.Adj a b) (h2 : D.Adj b c) (h3 : D.Adj c a) :
    {a, b, c} ∈ H.triangles :=
  H.mem_triangles.2 (Or.inl (SimpleGraph.is3Clique_triple_iff.2 ⟨h1, h3.symm, h2⟩))

include hS in
/-- Each adjacent pair lies in two triangles. -/
theorem card_of_adj {u v : F} (huv : D.Adj u v) :
    ({t ∈ H.triangles | u ∈ t ∧ v ∈ t} : Finset (Finset F)).card = 2 := by
  classical
  have h2 := hS.two_cells u v huv
  rw [Set.encard_eq_coe_toFinset_card, Set.encard_eq_coe_toFinset_card] at h2
  norm_cast at h2
  rw [← h2, ← card_disjSum]
  have hsq : ∀ e : F × F, IsSquare D u v e.1 e.2 → ∃ t, ∃ s : {s // IsSquareSet D s},
      s.1 = {u, v, e.1, e.2} ∧ (t = H.left s ∨ t = H.right s) ∧ u ∈ t ∧ v ∈ t := fun e he => by
    obtain ⟨t, ht, hu, hv, -⟩ := H.exists_half (s := ⟨_, he.isSquareSet⟩) he.1
      (show u ∈ ({u, v, e.1, e.2} : Finset F) by simp)
      (show v ∈ ({u, v, e.1, e.2} : Finset F) by simp)
    exact ⟨t, _, rfl, ht, hu, hv⟩
  let f : F ⊕ (F × F) → Finset F :=
    Sum.elim (fun w => {u, v, w}) fun e =>
      if he : IsSquare D u v e.1 e.2 then (hsq e he).choose else ∅
  have hhalf : ∀ e : F × F, IsSquare D u v e.1 e.2 → ∃ s : {s // IsSquareSet D s},
      s.1 = {u, v, e.1, e.2} ∧ (f (.inr e) = H.left s ∨ f (.inr e) = H.right s) ∧
        u ∈ f (.inr e) ∧ v ∈ f (.inr e) := fun e he => by
    simp only [f, Sum.elim_inr, dif_pos he]
    exact (hsq e he).choose_spec
  have hclique : ∀ w, D.Adj u w → D.Adj v w → D.IsNClique 3 (f (.inl w)) := fun w h1 h3 =>
    SimpleGraph.is3Clique_triple_iff.2 ⟨huv, h1, h3⟩
  have hnot : ∀ {s : {s // IsSquareSet D s}} {t : Finset F}, t = H.left s ∨ t = H.right s →
      ¬D.IsNClique 3 t := fun {s t} ht hc => by
    obtain ⟨ha, hc'⟩ := H.diag_mem ht
    exact (H.isSquare s).2.2.2.2.2.2.1 (hc.1 ha hc' (H.isSquare s).2.2.2.2.1)
  refine (card_bij (fun x _ => f x) (fun x hx => ?_) (fun x hx y hy hxy => ?_) fun t ht => ?_).symm
  · rcases x with w | e <;> simp only [inl_mem_disjSum, inr_mem_disjSum, Set.mem_toFinset,
      Set.mem_ofPred_eq] at hx <;> rw [mem_filter, H.mem_triangles]
    · exact ⟨Or.inl (hclique w hx.1 hx.2), by simp [f], by simp [f]⟩
    · obtain ⟨s, -, h1, h3, h4⟩ := hhalf e hx
      exact ⟨Or.inr ⟨s, h1⟩, h3, h4⟩
  · rcases x with w | e <;> rcases y with w' | e' <;> simp only [inl_mem_disjSum, inr_mem_disjSum,
      Set.mem_toFinset, Set.mem_ofPred_eq] at hx hy
    · have : w ∈ f (.inl w') := hxy ▸ by simp [f]
      simp only [f, Sum.elim_inl, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact absurd hx.1 D.irrefl
      · exact absurd hx.2 D.irrefl
      · rfl
    · obtain ⟨s, -, h1, -⟩ := hhalf e' hy
      exact absurd (hxy ▸ hclique w hx.1 hx.2) (hnot h1)
    · obtain ⟨s, -, h1, -⟩ := hhalf e hx
      exact absurd (hxy.symm ▸ hclique w' hy.1 hy.2) (hnot h1)
    · obtain ⟨s, hs, h1, -⟩ := hhalf e hx
      obtain ⟨s', hs', h1', -⟩ := hhalf e' hy
      rw [← hxy] at h1'
      obtain ⟨ha, hc⟩ := H.diag_mem h1
      have hss : s.1 = s'.1 := hS.eq_of_opposite s.2 s'.2 (H.isSquare s).2.2.2.2.1
        (H.isSquare s).2.2.2.2.2.2.1 (H.subset_of_isHalf h1 ha) (H.subset_of_isHalf h1 hc)
        (H.subset_of_isHalf h1' ha) (H.subset_of_isHalf h1' hc)
      rw [hs, hs'] at hss
      obtain ⟨c, d⟩ := e
      obtain ⟨c', d'⟩ := e'
      obtain ⟨-, q2, q3, q4, q5, q6, q7, q8⟩ := hx
      obtain ⟨-, r2, r3, r4, r5, r6, r7, r8⟩ := hy
      have hc1 : c' ∈ ({u, v, c, d} : Finset F) := hss ▸ by simp
      have hd1 : d' ∈ ({u, v, c, d} : Finset F) := hss ▸ by simp
      simp only [mem_insert, mem_singleton] at hc1 hd1
      obtain rfl : c' = c := by
        rcases hc1 with rfl | rfl | rfl | rfl
        · exact absurd rfl r5
        · exact absurd r2 D.irrefl
        · rfl
        · exact absurd q4.symm r7
      obtain rfl : d' = d := by
        rcases hd1 with rfl | rfl | rfl | rfl
        · exact absurd r4 D.irrefl
        · exact absurd rfl r6
        · exact absurd q2 r8
        · rfl
      rfl
  · rw [mem_filter, H.mem_triangles] at ht
    obtain ⟨ht | ⟨s, ht⟩, hu, hv⟩ := ht
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      simp only [mem_insert, mem_singleton] at hu hv
      obtain ⟨w, hw1, hw2, hw3⟩ : ∃ w, D.Adj u w ∧ D.Adj v w ∧
          ({u, v, w} : Finset F) = {a, b, c} := by
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first
          | exact absurd huv D.irrefl
          | exact ⟨a, hab.symm, hac.symm, by grind⟩
          | exact ⟨a, hac.symm, hab.symm, by grind⟩
          | exact ⟨b, hab, hbc.symm, by grind⟩
          | exact ⟨b, hbc.symm, hab, by grind⟩
          | exact ⟨c, hac, hbc, by grind⟩
          | exact ⟨c, hbc, hac, by grind⟩
      exact ⟨.inl w, by simpa using ⟨hw1, hw2⟩, hw3⟩
    · obtain ⟨c, d, hsq', hs⟩ := s.2.exists_at huv (H.subset_of_isHalf ht hu)
        (H.subset_of_isHalf ht hv)
      obtain ⟨s', hs', h1, h3, h4⟩ := hhalf (c, d) hsq'
      obtain rfl : s' = s := Subtype.ext (hs'.trans hs.symm)
      refine ⟨.inr (c, d), by simpa using hsq', ?_⟩
      obtain ⟨t₀, -, -, -, huni⟩ := H.exists_half huv (H.subset_of_isHalf ht hu)
        (H.subset_of_isHalf ht hv)
      rw [huni t ht hu hv, huni _ h1 h3 h4]

include hS in
/-- An adjacent pair lies in some triangle. -/
theorem exists_triangle {u v : F} (huv : D.Adj u v) : ∃ t ∈ H.triangles, u ∈ t ∧ v ∈ t := by
  obtain ⟨t, ht⟩ : ({t ∈ H.triangles | u ∈ t ∧ v ∈ t}).Nonempty :=
    card_pos.1 (by rw [H.card_of_adj hS huv]; norm_num)
  exact ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩

include hS in
/-- **The triangles form a closed surface.** -/
theorem isClosedSurface [Nontrivial F] (hconn : D.Connected) :
    CirclePattern.IsClosedSurface H.triangles where
  card_eq_three t ht := by
    rcases H.mem_triangles.1 ht with h | ⟨s, h⟩
    exacts [h.card_eq, H.card_of_isHalf h]
  two t ht u hu v hv hne := by
    classical
    by_cases huv : D.Adj u v
    · exact H.card_of_adj hS huv
    rcases H.mem_triangles.1 ht with h | ⟨s, h⟩
    · exact absurd (h.1 hu hv hne) huv
    rw [show {x ∈ H.triangles | u ∈ x ∧ v ∈ x} = {H.left s, H.right s} from ?_,
      card_pair (H.left_ne_right s)]
    have hd := H.eq_diag h hu hv hne huv
    ext x
    simp only [mem_filter, mem_insert, mem_singleton, H.mem_triangles]
    constructor
    · rintro ⟨hx | ⟨s', hx⟩, hux, hvx⟩
      · exact absurd (hx.1 hux hvx hne) huv
      · have : s' = s := Subtype.ext (hS.eq_of_opposite s'.2 s.2 hne huv
          (H.subset_of_isHalf hx hux) (H.subset_of_isHalf hx hvx) (H.subset_of_isHalf h hu)
          (H.subset_of_isHalf h hv))
        exact this ▸ hx
    · intro hx
      obtain ⟨ha, hc⟩ := H.diag_mem hx
      refine ⟨Or.inr ⟨s, hx⟩, ?_⟩
      rcases Sym2.eq_iff.1 hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨ha, hc⟩, ⟨hc, ha⟩]
  exists_mem v := by
    obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    obtain ⟨t, ht, hv, -⟩ := H.exists_triangle hS hw
    exact ⟨t, ht, hv⟩
  link v s hs t ht hvs hvt := by
    let R : Finset F → Finset F → Prop := fun x y => x ∈ H.triangles ∧ y ∈ H.triangles ∧ v ∈ x ∧
      v ∈ y ∧ ∃ w, w ≠ v ∧ w ∈ x ∧ w ∈ y
    show Relation.ReflTransGen R s t
    -- a neighbour of `v` in every triangle at `v`
    have nbr : ∀ x ∈ H.triangles, v ∈ x → ∃ a ∈ x, D.Adj v a := fun x hx hvx => by
      rcases H.mem_triangles.1 hx with h | ⟨r, h⟩
      · obtain ⟨a, ha, hav⟩ := exists_mem_ne (by rw [h.card_eq]; norm_num) v
        exact ⟨a, ha, h.1 hvx ha hav.symm⟩
      · obtain ⟨h1, h2, h3, h4, -⟩ := H.isSquare r
        rcases h with rfl | rfl <;> simp only [left, right, mem_insert, mem_singleton] at hvx <;>
          rcases hvx with rfl | rfl | rfl <;>
          first
          | exact ⟨_, by simp [left], h1⟩ | exact ⟨_, by simp [left], h1.symm⟩
          | exact ⟨_, by simp [left], h2.symm⟩
          | exact ⟨_, by simp [right], h4.symm⟩ | exact ⟨_, by simp [right], h3⟩
          | exact ⟨_, by simp [right], h4⟩
    have direct : ∀ x ∈ H.triangles, ∀ y ∈ H.triangles, v ∈ x → v ∈ y → ∀ a, D.Adj v a →
        a ∈ x → a ∈ y → Relation.ReflTransGen R x y := fun x hx y hy hvx hvy a ha hax hay =>
      .single ⟨hx, hy, hvx, hvy, a, ha.ne.symm, hax, hay⟩
    obtain ⟨a, has, hva⟩ := nbr s hs hvs
    obtain ⟨b, hbt, hvb⟩ := nbr t ht hvt
    suffices ∀ b, Relation.ReflTransGen (fun a b => D.Adj v a ∧ D.Adj v b ∧
        (D.Adj a b ∨ ∃ c, IsSquare D a v b c)) a b →
        ∀ y ∈ H.triangles, v ∈ y → b ∈ y → D.Adj v b → Relation.ReflTransGen R s y from
      this b (hS.link_connected v a b hva hvb) t ht hvt hbt hvb
    intro b hab
    induction hab with
    | refl => exact fun y hy hvy hay _ => direct s hs y hy hvs hvy a hva has hay
    | @tail x b _ hxb ih =>
      obtain ⟨hvx, -, hadj | ⟨c, hsq⟩⟩ := hxb <;> intro y hy hvy hby hvb'
      · exact (ih _ (H.mem_triangles_of_adj hvx hadj hvb'.symm) (by simp) (by simp) hvx).trans
          (direct _ (H.mem_triangles_of_adj hvx hadj hvb'.symm) y hy (by simp) hvy b hvb'
            (by simp) hby)
      let r : {s // IsSquareSet D s} := ⟨_, hsq.isSquareSet⟩
      have hmem : ∀ z ∈ ({x, v, b} : Finset F), z ∈ r.1 := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        show z ∈ ({x, v, b, c} : Finset F)
        rcases hz with rfl | rfl | rfl <;> simp
      obtain ⟨p, hp, hxp, hvp, -⟩ := H.exists_half hsq.1 (hmem x (by simp)) (hmem v (by simp))
      obtain ⟨q, hq, hvq, hbq, -⟩ := H.exists_half hsq.2.1 (hmem v (by simp)) (hmem b (by simp))
      have hpT : p ∈ H.triangles := H.mem_triangles.2 (Or.inr ⟨r, hp⟩)
      have hqT : q ∈ H.triangles := H.mem_triangles.2 (Or.inr ⟨r, hq⟩)
      refine ((ih p hpT hvp hxp hvx).trans ?_).trans (direct q hqT y hy hvq hvy b hvb' hbq hby)
      refine .single ⟨hpT, hqT, hvp, hvq, ?_⟩
      obtain ⟨hp1, hp2⟩ := H.diag_mem hp
      obtain ⟨hq1, hq2⟩ := H.diag_mem hq
      by_cases e : (H.cycle r).1 = v
      · exact ⟨_, fun e' => (H.isSquare r).2.2.2.2.1 (e.trans e'.symm), hp2, hq2⟩
      · exact ⟨_, e, hp1, hq1⟩
  connected u v := by
    obtain ⟨w⟩ := hconn.preconnected u v
    induction w with
    | nil => exact .refl
    | cons h _ ih =>
      obtain ⟨t, ht, hu, hv⟩ := H.exists_triangle hS h
      exact ih.head ⟨t, ht, hu, hv⟩

end Halving

end Manifold3.Pattern
