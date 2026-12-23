/-
The components of a vector of normal disc numbers.
-/
import Canon.Lemmas.ThreeDIndex.NormalVector
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The components of the surface of a normal vector

The parallel discs of each type are numbered from the vertex that they cut off, quadrilaterals
from their side with the vertex `0`.  The arcs at a corner of a side are then ordered from that
corner, first those of triangles and then those of quadrilaterals, and the gluing of two sides
matches arcs with the same number.  The discs of one class under these matchings form a component;
its disc numbers are again matched, and the numbers and Euler characteristics of the components
add up.  A component without quadrilaterals has one triangle at each corner of one vertex class.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
  (tri : T.Tet → Fin 4 → ℕ) (quad : T.Tet → Fin 3 → ℕ)

/-- A numbered disc of a tetrahedron: a triangle at a vertex or a quadrilateral of a type. -/
abbrev NumberedDisc (T : GluedTetrahedra M) : Type :=
  T.Tet × (Fin 4 ⊕ Fin 3) × ℕ

/-- The disc with the `p`-th arc at the corner `u` of the side opposite to `b`. -/
def arcDisc (t : T.Tet) (b u : Fin 4) (p : ℕ) : T.NumberedDisc :=
  if p < tri t u then (t, .inl u, p)
  else (t, .inr (pairIndex u b),
    if u = 0 ∨ b = 0 then p - tri t u else quad t (pairIndex u b) - 1 - (p - tri t u))

/-- Two discs that share an arc. -/
def DiscStep (d d' : T.NumberedDisc) : Prop :=
  ∃ f u p, u ≠ (T.side (f, false)).2 ∧
    p < tri (T.side (f, false)).1 u +
      quad (T.side (f, false)).1 (pairIndex u (T.side (f, false)).2) ∧
    d = arcDisc tri quad (T.side (f, false)).1 (T.side (f, false)).2 u p ∧
    d' = arcDisc tri quad (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f u) p

/-- The components: the classes of numbered discs under sharing of arcs. -/
abbrev DiscClass : Type :=
  Quot (DiscStep tri quad)

/-- The component of a numbered disc. -/
abbrev discClass (d : T.NumberedDisc) : DiscClass tri quad :=
  Quot.mk _ d

/-- The triangles at each vertex in the component `κ`. -/
def componentTri (κ : DiscClass tri quad) (t : T.Tet) (a : Fin 4) : ℕ :=
  open Classical in #{p ∈ range (tri t a) | discClass tri quad (t, .inl a, p) = κ}

/-- The quadrilaterals of each type in the component `κ`. -/
def componentQuad (κ : DiscClass tri quad) (t : T.Tet) (j : Fin 3) : ℕ :=
  open Classical in #{p ∈ range (quad t j) | discClass tri quad (t, .inr j, p) = κ}

/-- The components that have a disc. -/
def components : Finset (DiscClass tri quad) :=
  open Classical in
  (univ : Finset T.Tet).biUnion fun t =>
    (univ : Finset (Fin 4)).biUnion (fun a => (range (tri t a)).image fun p =>
        discClass tri quad (t, .inl a, p)) ∪
      (univ : Finset (Fin 3)).biUnion fun j => (range (quad t j)).image fun p =>
        discClass tri quad (t, .inr j, p)

/-- A predicate kept by every step is constant on the generated classes. -/
theorem eqvGen_iff_of_step {α : Type*} {r : α → α → Prop} {P : α → Prop}
    (h : ∀ a b, r a b → (P a ↔ P b)) {a b : α} (hab : Relation.EqvGen r a b) : P a ↔ P b := by
  induction hab with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Twice the Euler characteristic of the cell structure with edge weights `y`. -/
def eulerTwice (tri : T.Tet → Fin 4 → ℤ) (quad : T.Tet → Fin 3 → ℤ) (y : T.Edge → ℤ) : ℤ :=
  2 * ∑ e, y e - ∑ t, ((∑ a, tri t a) + 2 * ∑ j, quad t j)

/-- The triangles of all components at a corner are all triangles there. -/
theorem sum_componentTri (t : T.Tet) (a : Fin 4) :
    ∑ κ ∈ components tri quad, componentTri tri quad κ t a = tri t a := by
  classical
  simp only [componentTri]
  refine ((card_eq_sum_card_fiberwise fun p hp => ?_).symm).trans (card_range _)
  simp only [components, mem_coe, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
  exact ⟨t, .inl ⟨a, p, hp, rfl⟩⟩

/-- The quadrilaterals of all components of a type are all quadrilaterals of that type. -/
theorem sum_componentQuad (t : T.Tet) (j : Fin 3) :
    ∑ κ ∈ components tri quad, componentQuad tri quad κ t j = quad t j := by
  classical
  simp only [componentQuad]
  refine ((card_eq_sum_card_fiberwise fun p hp => ?_).symm).trans (card_range _)
  simp only [components, mem_coe, mem_biUnion, mem_union, mem_image, mem_univ, true_and]
  exact ⟨t, .inr ⟨j, p, hp, rfl⟩⟩

/-- The arcs of the component at a corner of a side. -/
theorem card_arcDisc_eq (κ : DiscClass tri quad) (t : T.Tet) (b u : Fin 4)
    [DecidablePred fun p => discClass tri quad (arcDisc tri quad t b u p) = κ] :
    #{p ∈ range (tri t u + quad t (pairIndex u b)) |
      discClass tri quad (arcDisc tri quad t b u p) = κ} =
    componentTri tri quad κ t u + componentQuad tri quad κ t (pairIndex u b) := by
  classical
  simp only [componentTri, componentQuad, card_filter]
  rw [sum_range_add]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    simp only [arcDisc, mem_range.1 hp, if_true]
  · by_cases h : u = 0 ∨ b = 0
    · simp only [arcDisc, h, if_true, Nat.not_lt.2 (Nat.le_add_right _ _), if_false,
        Nat.add_sub_cancel_left]
    · simp only [arcDisc, h, if_false, Nat.not_lt.2 (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      exact sum_range_reflect
        (fun p => if discClass tri quad (t, .inr (pairIndex u b), p) = κ then 1 else 0) _

/-- The disc numbers of a component of a matched vector are matched. -/
theorem isMatched_component (h : IsMatched (fun t a => (tri t a : ℤ)) fun t j => (quad t j : ℤ))
    (κ : DiscClass tri quad) :
    IsMatched (fun t a => (componentTri tri quad κ t a : ℤ))
      fun t j => (componentQuad tri quad κ t j : ℤ) := by
  classical
  intro f u hu
  simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj, ← card_arcDisc_eq]
  have hA := h f u hu
  simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at hA
  rw [← hA]
  refine congrArg card (filter_congr fun p hp => ?_)
  rw [show discClass tri quad (arcDisc tri quad _ _ u p) =
      discClass tri quad (arcDisc tri quad _ _ (T.perm f u) p) from
    Quot.sound ⟨f, u, p, hu, mem_range.1 hp, rfl, rfl⟩]

/-- Every edge of the triangulation is an edge of a tetrahedron. -/
theorem edge_induction {P : T.Edge → Prop} (h : ∀ t s, P (T.edge t s)) (e : T.Edge) : P e :=
  Quot.ind (fun p => h p.1 p.2) e

/-- The Euler characteristics of the components add up. -/
theorem sum_eulerTwice_component {y : T.Edge → ℤ} (z : DiscClass tri quad → T.Edge → ℤ)
    (hy : ∀ t s, y (T.edge t s) =
      discsAtEdge (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) t s)
    (hz : ∀ κ t s, z κ (T.edge t s) = discsAtEdge (fun t a => (componentTri tri quad κ t a : ℤ))
      (fun t j => (componentQuad tri quad κ t j : ℤ)) t s) :
    ∑ κ ∈ components tri quad, eulerTwice (fun t a => (componentTri tri quad κ t a : ℤ))
        (fun t j => (componentQuad tri quad κ t j : ℤ)) (z κ) =
      eulerTwice (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) y := by
  have htri (t : T.Tet) (a : Fin 4) :
      ∑ κ ∈ components tri quad, (componentTri tri quad κ t a : ℤ) = tri t a := by
    exact_mod_cast sum_componentTri tri quad t a
  have hquad (t : T.Tet) (j : Fin 3) :
      ∑ κ ∈ components tri quad, (componentQuad tri quad κ t j : ℤ) = quad t j := by
    exact_mod_cast sum_componentQuad tri quad t j
  have hzy (e : T.Edge) : ∑ κ ∈ components tri quad, z κ e = y e := by
    induction e using edge_induction with
    | h t s =>
      simp only [hy, hz, discsAtEdge, sum_add_distrib, sum_sub_distrib]
      rw [sum_comm, sum_congr rfl fun a _ => htri t a, sum_comm,
        sum_congr rfl fun j _ => hquad t j, hquad]
  simp only [eulerTwice, sum_sub_distrib, ← mul_sum]
  rw [sum_comm, sum_congr rfl fun e _ => hzy e]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_congr rfl fun a _ => htri t a, sum_comm,
    sum_congr rfl fun j _ => hquad t j]

/-- A component without quadrilaterals has exactly one triangle at each corner of one vertex
class and none elsewhere. -/
theorem exists_componentTri_eq_indicator
    (h : IsMatched (fun t a => (tri t a : ℤ)) fun t j => (quad t j : ℤ))
    {κ : DiscClass tri quad} (hκ : κ ∈ components tri quad)
    (hq : ∀ t j, componentQuad tri quad κ t j = 0) :
    ∃ c : Quot T.VertexStep, ∀ t a,
      (Quot.mk _ (t, a) = c → componentTri tri quad κ t a = 1) ∧
        (Quot.mk _ (t, a) ≠ c → componentTri tri quad κ t a = 0) := by
  classical
  have hnoquad (t : T.Tet) (j : Fin 3) (p : ℕ) (hp : p < quad t j) :
      discClass tri quad (t, .inr j, p) ≠ κ := by
    simpa using card_eq_zero.1 (hq t j) |> filter_eq_empty_iff.1 |> fun h => h (mem_range.2 hp)
  obtain ⟨t₀, a₀, p₀, hp₀, rfl⟩ : ∃ t a p, p < tri t a ∧ discClass tri quad (t, .inl a, p) = κ := by
    simp only [components, mem_biUnion, mem_univ, true_and, mem_union, mem_image, mem_range] at hκ
    obtain ⟨t, ⟨a, p, hp, h⟩ | ⟨j, p, hp, h⟩⟩ := hκ
    · exact ⟨t, a, p, hp, h⟩
    · exact absurd h (hnoquad t j p hp)
  set κ := discClass tri quad (t₀, .inl a₀, p₀)
  -- a disc of the component on one side of an arc is a triangle with the same number
  have key (t : T.Tet) (b u : Fin 4) (p : ℕ) (hp : p < tri t u + quad t (pairIndex u b))
      (hd : discClass tri quad (arcDisc tri quad t b u p) = κ) : p < tri t u := by
    by_contra hge
    rw [arcDisc, if_neg hge] at hd
    refine hnoquad _ _ _ ?_ hd
    split_ifs <;> omega
  let member (x : T.Tet × Fin 4) : Prop :=
    p₀ < tri x.1 x.2 ∧ discClass tri quad (x.1, .inl x.2, p₀) = κ
  have hcl (x y : T.Tet × Fin 4) (hxy : T.VertexStep x y) : member x ↔ member y := by
    obtain ⟨f, hx, hu, rfl⟩ := hxy
    obtain ⟨t, u⟩ := x
    obtain rfl : t = (T.side (f, false)).1 := hx
    have hA := h f u hu
    simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at hA
    constructor <;> rintro ⟨hp, hd⟩
    · have e : discClass tri quad
          (arcDisc tri quad (T.side (f, true)).1 (T.side (f, true)).2 (T.perm f u) p₀) = κ := by
        refine ((Quot.sound ⟨f, u, p₀, hu, hp.trans_le (Nat.le_add_right _ _), rfl, rfl⟩).symm.trans
          ?_).trans hd
        rw [arcDisc, if_pos hp]
      have hp' := key _ _ _ p₀ (hA ▸ hp.trans_le (Nat.le_add_right _ _)) e
      rw [arcDisc, if_pos hp'] at e
      exact ⟨hp', e⟩
    · have hlt : p₀ < tri (T.side (f, false)).1 u + quad _ (pairIndex u (T.side (f, false)).2) :=
        hA.symm ▸ hp.trans_le (Nat.le_add_right _ _)
      have e : discClass tri quad
          (arcDisc tri quad (T.side (f, false)).1 (T.side (f, false)).2 u p₀) = κ := by
        refine ((Quot.sound ⟨f, u, p₀, hu, hlt, rfl, rfl⟩).trans ?_).trans hd
        rw [arcDisc, if_pos hp]
      have hp' := key _ _ _ p₀ hlt e
      rw [arcDisc, if_pos hp'] at e
      exact ⟨hp', e⟩
  let c : Quot T.VertexStep := Quot.mk _ (t₀, a₀)
  have hmem (x : T.Tet × Fin 4) (hx : Quot.mk T.VertexStep x = c) : member x := by
    have := Quot.eqvGen_exact hx
    exact (eqvGen_iff_of_step hcl this).2 ⟨hp₀, rfl⟩
  -- every disc of the component is a triangle of this class with number `p₀`
  let good (d : T.NumberedDisc) : Prop :=
    ∃ x : T.Tet × Fin 4, Quot.mk T.VertexStep x = c ∧ d = (x.1, .inl x.2, p₀)
  have hgood (d : T.NumberedDisc) (hd : discClass tri quad d = κ) : good d := by
    have step (d d' : T.NumberedDisc) (hs : DiscStep tri quad d d') : good d ↔ good d' := by
      obtain ⟨f, u, p, hu, hp, rfl, rfl⟩ := hs
      have hA := h f u hu
      simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at hA
      have hv : Quot.mk T.VertexStep ((T.side (f, false)).1, u) =
          Quot.mk T.VertexStep ((T.side (f, true)).1, T.perm f u) :=
        Quot.sound ⟨f, rfl, hu, rfl⟩
      have hs : discClass tri quad (arcDisc tri quad _ _ u p) =
          discClass tri quad (arcDisc tri quad _ _ (T.perm f u) p) :=
        Quot.sound ⟨f, u, p, hu, hp, rfl, rfl⟩
      constructor <;> rintro ⟨x, hx, he⟩
      · have hcls := (congrArg (discClass tri quad) he).trans (hmem x hx).2
        have h1 := key _ _ _ p hp hcls
        have h2 := key _ _ _ p (hA ▸ hp) (hs ▸ hcls)
        rw [arcDisc, if_pos h1, Prod.mk.injEq, Prod.mk.injEq] at he
        obtain ⟨ht, hl, rfl⟩ := he
        obtain rfl : x = ((T.side (f, false)).1, u) :=
          Prod.ext ht.symm (Sum.inl.inj hl).symm
        exact ⟨_, hv ▸ hx, by rw [arcDisc, if_pos h2]⟩
      · have hcls := (congrArg (discClass tri quad) he).trans (hmem x hx).2
        have h1 := key _ _ _ p (hA ▸ hp) hcls
        have h2 := key _ _ _ p hp (hs.trans hcls)
        rw [arcDisc, if_pos h1, Prod.mk.injEq, Prod.mk.injEq] at he
        obtain ⟨ht, hl, rfl⟩ := he
        obtain rfl : x = ((T.side (f, true)).1, T.perm f u) :=
          Prod.ext ht.symm (Sum.inl.inj hl).symm
        exact ⟨_, hv.trans hx, by rw [arcDisc, if_pos h2]⟩
    have := Quot.eqvGen_exact hd
    exact (eqvGen_iff_of_step step this).2 ⟨(t₀, a₀), rfl, rfl⟩
  refine ⟨c, fun t a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · rw [componentTri, card_eq_one]
    refine ⟨p₀, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_range.2 (hmem _ ha).1,
      (hmem _ ha).2⟩, fun p hp => ?_⟩⟩
    obtain ⟨x, -, he⟩ := hgood _ (mem_filter.1 hp).2
    exact (Prod.mk.inj (Prod.mk.inj he).2).2
  · rw [componentTri, card_eq_zero, filter_eq_empty_iff]
    intro p _ hd
    obtain ⟨x, hx, he⟩ := hgood _ hd
    obtain ⟨ht, hl, -⟩ : t = x.1 ∧ (Sum.inl a : Fin 4 ⊕ Fin 3) = .inl x.2 ∧ p = p₀ := by
      simpa [Prod.ext_iff] using he
    exact ha (by rw [show (t, a) = x from Prod.ext ht (Sum.inl.inj hl)]; exact hx)

/-- If every vertex link has Euler characteristic zero, an admissible matched vector with a
quadrilateral and nonnegative Euler characteristic has a component with the same properties. -/
theorem exists_component_with_quad
    (h : IsMatched (fun t a => (tri t a : ℤ)) fun t j => (quad t j : ℤ))
    {y : T.Edge → ℤ} (hy : ∀ t s, y (T.edge t s) =
      discsAtEdge (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) t s)
    (hne : ∃ t j, 0 < quad t j)
    (hχ : 0 ≤ eulerTwice (fun t a => (tri t a : ℤ)) (fun t j => (quad t j : ℤ)) y)
    (hlink : ∀ (c : Quot T.VertexStep) (v : T.Tet → Fin 4 → ℤ) (z : T.Edge → ℤ),
      (∀ t a, (Quot.mk _ (t, a) = c → v t a = 1) ∧ (Quot.mk _ (t, a) ≠ c → v t a = 0)) →
      (∀ t s, z (T.edge t s) = discsAtEdge v 0 t s) → eulerTwice v 0 z = 0) :
    ∃ κ ∈ components tri quad, ∃ z : T.Edge → ℤ,
      IsMatched (fun t a => (componentTri tri quad κ t a : ℤ))
        (fun t j => (componentQuad tri quad κ t j : ℤ)) ∧
      (∀ t s, z (T.edge t s) = discsAtEdge (fun t a => (componentTri tri quad κ t a : ℤ))
        (fun t j => (componentQuad tri quad κ t j : ℤ)) t s) ∧
      (∃ t j, 0 < componentQuad tri quad κ t j) ∧
      0 ≤ eulerTwice (fun t a => (componentTri tri quad κ t a : ℤ))
        (fun t j => (componentQuad tri quad κ t j : ℤ)) z := by
  classical
  choose z hz using fun κ => (isMatched_component tri quad h κ).exists_weight
  by_contra hcon
  push Not at hcon
  have hsum := sum_eulerTwice_component tri quad z hy hz
  let e (κ : DiscClass tri quad) : ℤ := eulerTwice (fun t a => (componentTri tri quad κ t a : ℤ))
    (fun t j => (componentQuad tri quad κ t j : ℤ)) (z κ)
  have hneg (κ) (hκ : κ ∈ components tri quad) (hq : ∃ t j, 0 < componentQuad tri quad κ t j) :
      e κ < 0 := hcon κ hκ (z κ) (isMatched_component tri quad h κ) (hz κ) hq
  have hle (κ) (hκ : κ ∈ components tri quad) : e κ ≤ 0 := by
    by_cases hq : ∃ t j, 0 < componentQuad tri quad κ t j
    · exact (hneg κ hκ hq).le
    · push Not at hq
      have h0 (t : T.Tet) (j : Fin 3) : componentQuad tri quad κ t j = 0 :=
        Nat.le_zero.1 (hq t j)
      obtain ⟨c, hc⟩ := exists_componentTri_eq_indicator tri quad h hκ h0
      have hzero : (fun t j => (componentQuad tri quad κ t j : ℤ)) = 0 := by
        funext t j
        simp [h0]
      have := hlink c (fun t a => (componentTri tri quad κ t a : ℤ)) (z κ)
        (fun t a => ⟨fun ha => by simp [(hc t a).1 ha], fun ha => by simp [(hc t a).2 ha]⟩)
        (fun t s => by rw [hz, hzero])
      simp only [e, hzero, this, le_refl]
  obtain ⟨t, j, hj⟩ := hne
  obtain ⟨κ, hκ, hκj⟩ : ∃ κ ∈ components tri quad, 0 < componentQuad tri quad κ t j := by
    by_contra! hh
    rw [← sum_componentQuad tri quad t j, sum_eq_zero fun κ hκ => Nat.le_zero.1 (hh κ hκ)] at hj
    exact lt_irrefl 0 hj
  have : ∑ κ ∈ components tri quad, e κ < ∑ κ ∈ components tri quad, (0 : ℤ) :=
    sum_lt_sum hle ⟨κ, hκ, hneg κ hκ ⟨t, j, hκj⟩⟩
  rw [sum_const_zero] at this
  linarith

end TuraevViro.GluedTetrahedra

end
