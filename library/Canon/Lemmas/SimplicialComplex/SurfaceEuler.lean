/-
The Euler number of a connected closed combinatorial surface is at most two.
-/
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# The Euler number of a closed combinatorial surface

A complex of dimension at most two in which the link of every vertex is a circle is a closed
combinatorial surface: the vertex links of a singular 3-manifold are of this kind. If such a
complex is connected, its Euler number, vertices minus edges plus triangles, is at most `2`.

The proof counts dimensions of chains with coefficients in the field with two elements: the
boundaries of the edges span a space of codimension at most one in the chains of vertices,
because the complex is connected; a chain of triangles without boundary is constant, because any
two triangles are joined by a sequence of triangles with common edges; and the boundary of a
boundary vanishes.

For a singular 3-manifold whose vertex links are connected this gives the criterion of the
source: its Euler number is not negative, and it is zero exactly when every vertex link has
Euler number `2`, as a 2-sphere has.

## Main results

* `PreAbstractSimplicialComplex.incidence`: the boundary map modulo two between two finite sets
  of faces.
* `PreAbstractSimplicialComplex.finsum_faces_le_two_of_isCircle_link`: the Euler number of a
  connected complex of dimension at most two, all of whose vertex links are circles, is at
  most `2`.
* `PreAbstractSimplicialComplex.IsSingularManifold.euler_nonneg_and_eq_zero_iff`: the Euler
  number of a singular manifold with connected vertex links is not negative, and vanishes
  exactly when all vertex links have Euler number `2`.
-/

open Module Finset

namespace PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The boundary map modulo two from the chains on a finite set `A` of faces to the chains on a
finite set `B` of faces: the coefficient of a face `b` in the boundary of a chain is the sum of
the coefficients of the faces of `A` that contain `b`. -/
def incidence (A B : Finset (Finset V)) : (↥A → ZMod 2) →ₗ[ZMod 2] (↥B → ZMod 2) where
  toFun c b := ∑ a ∈ univ.filter (fun a : ↥A => b.1 ⊆ a.1), c a
  map_add' c d := by
    funext b
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r c := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

/-- The value of the boundary map modulo two on a face. -/
theorem incidence_apply (A B : Finset (Finset V)) (c : ↥A → ZMod 2) (b : ↥B) :
    incidence A B c b = ∑ a ∈ univ.filter (fun a : ↥A => b.1 ⊆ a.1), c a :=
  rfl

/-- The boundary of the boundary of a chain of triangles vanishes modulo two: a vertex of a
triangle lies on exactly two of its edges. -/
theorem incidence_comp_incidence {T E P : Finset (Finset V)} (hT : ∀ t ∈ T, t.card = 3)
    (hE : ∀ e ∈ E, e.card = 2) (hP : ∀ p ∈ P, p.card = 1)
    (hdown : ∀ t ∈ T, ∀ e, e ⊆ t → e.card = 2 → e ∈ E) (c : ↥T → ZMod 2) :
    incidence E P (incidence T E c) = 0 := by
  funext p
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (hP p.1 p.2)
  simp only [incidence_apply, Pi.zero_apply]
  rw [sum_filter]
  simp_rw [sum_filter]
  have hswap : ∀ e : ↥E, (if p.1 ⊆ e.1 then ∑ t : ↥T, if e.1 ⊆ t.1 then c t else 0 else 0) =
      ∑ t : ↥T, if p.1 ⊆ e.1 ∧ e.1 ⊆ t.1 then c t else 0 := by
    intro e
    by_cases h : p.1 ⊆ e.1
    · simp [h]
    · simp [h]
  rw [sum_congr rfl fun e _ => hswap e, sum_comm]
  refine sum_eq_zero fun t _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : Even (univ.filter fun e : ↥E => p.1 ⊆ e.1 ∧ e.1 ⊆ t.1).card := by
    by_cases hvt : v ∈ t.1
    · have h2 : (univ.filter fun e : ↥E => p.1 ⊆ e.1 ∧ e.1 ⊆ t.1).card = (t.1.erase v).card := by
        symm
        refine card_bij (fun w hw => (⟨t.1.erase w, hdown t.1 t.2 _ (erase_subset _ _) (by
          rw [card_erase_of_mem (mem_of_mem_erase hw), hT t.1 t.2])⟩ : ↥E)) ?_ ?_ ?_
        · intro w hw
          rw [mem_filter]
          refine ⟨mem_univ _, ?_, erase_subset _ _⟩
          rw [hv, singleton_subset_iff]
          exact mem_erase.2 ⟨(ne_of_mem_erase hw).symm, hvt⟩
        · intro w hw w' hw' hww'
          exact erase_injOn t.1 (mem_of_mem_erase hw) (mem_of_mem_erase hw')
            (congrArg Subtype.val hww')
        · intro e he
          rw [mem_filter] at he
          obtain ⟨-, hpe, het⟩ := he
          have hve : v ∈ e.1 := by
            rw [hv, singleton_subset_iff] at hpe
            exact hpe
          have hsd : (t.1 \ e.1).card = 1 := by
            rw [card_sdiff_of_subset het, hT t.1 t.2, hE e.1 e.2]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hsd
          have hwt : w ∈ t.1 ∧ w ∉ e.1 := by
            have : w ∈ t.1 \ e.1 := by rw [hw]; exact mem_singleton_self w
            exact mem_sdiff.1 this
          refine ⟨w, mem_erase.2 ⟨fun h => hwt.2 (h ▸ hve), hwt.1⟩, ?_⟩
          apply Subtype.ext
          change t.1.erase w = e.1
          rw [← sdiff_singleton_eq_erase, ← hw, Finset.sdiff_sdiff_eq_self het]
      rw [h2, card_erase_of_mem hvt, hT t.1 t.2]
      decide
    · have h0 : (univ.filter fun e : ↥E => p.1 ⊆ e.1 ∧ e.1 ⊆ t.1) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro e - ⟨hpe, het⟩
        rw [hv, singleton_subset_iff] at hpe
        exact hvt (het hpe)
      rw [h0]
      simp
  rw [(ZMod.natCast_eq_zero_iff_even).2 hcard, zero_mul]

/-- The chain of vertices concentrated on the vertex `v`, with coefficients modulo two. -/
def vertexChain (P : Finset (Finset V)) (v : V) : ↥P → ZMod 2 :=
  fun p => if p.1 = {v} then 1 else 0

/-- The boundary modulo two of an edge is the sum of its two end points. -/
theorem incidence_single_pair {E P : Finset (Finset V)} (hP : ∀ p ∈ P, p.card = 1) {a b : V}
    (hab : a ≠ b) (he : ({a, b} : Finset V) ∈ E) :
    incidence E P (Pi.single ⟨{a, b}, he⟩ 1) = vertexChain P a + vertexChain P b := by
  funext p
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (hP p.1 p.2)
  rw [incidence_apply, sum_pi_single']
  simp only [mem_filter, mem_univ, true_and, Pi.add_apply, vertexChain, hv,
    singleton_subset_iff, mem_insert, mem_singleton, singleton_inj]
  by_cases h1 : v = a
  · subst h1
    simp [hab]
  · by_cases h2 : v = b
    · subst h2
      simp [h1]
    · simp [h1, h2]

/-- If two vertices are joined by a chain of edges, the sum of the two vertices is a boundary
modulo two. -/
theorem vertexChain_add_mem_range {L : PreAbstractSimplicialComplex V}
    {E P : Finset (Finset V)} (hP : ∀ p ∈ P, p.card = 1)
    (hE : ∀ e, e ∈ L.faces → e.card = 2 → e ∈ E) {a b : V}
    (h : Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b) :
    vertexChain P a + vertexChain P b ∈ LinearMap.range (incidence E P) := by
  have hself : ∀ x : V, vertexChain P x + vertexChain P x = 0 := fun x => by
    funext p
    exact CharTwo.add_self_eq_zero _
  induction h with
  | refl =>
    rw [hself]
    exact Submodule.zero_mem _
  | @tail x y _ hxy ih =>
    by_cases hne : x = y
    · subst hne
      exact ih
    · have he : ({x, y} : Finset V) ∈ E := hE _ hxy (card_pair hne)
      have h2 : vertexChain P x + vertexChain P y ∈ LinearMap.range (incidence E P) :=
        ⟨_, incidence_single_pair hP hne he⟩
      have h3 : vertexChain P a + vertexChain P y =
          (vertexChain P a + vertexChain P x) + (vertexChain P x + vertexChain P y) := by
        calc vertexChain P a + vertexChain P y
            = vertexChain P a + vertexChain P y + (vertexChain P x + vertexChain P x) := by
              rw [hself, add_zero]
          _ = _ := by abel
      rw [h3]
      exact Submodule.add_mem _ ih h2

/-- In a connected complex the boundaries of the edges span a subspace of codimension at most
one in the chains of vertices modulo two. -/
theorem card_le_finrank_range_incidence_add_one {L : PreAbstractSimplicialComplex V}
    {E P : Finset (Finset V)} (hP : ∀ p ∈ P, p.card = 1) (hPL : ∀ p ∈ P, p ∈ L.faces)
    (hE : ∀ e, e ∈ L.faces → e.card = 2 → e ∈ E)
    (hconn : ∀ a b, ({a} : Finset V) ∈ L.faces → ({b} : Finset V) ∈ L.faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b) :
    P.card ≤ finrank (ZMod 2) (LinearMap.range (incidence E P)) + 1 := by
  rcases P.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · simp [h0]
  obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.1 (hP p₀ hp₀)
  have htop : LinearMap.range (incidence E P) ⊔
      Submodule.span (ZMod 2) {vertexChain P v₀} = ⊤ := by
    rw [eq_top_iff]
    intro f _
    rw [pi_eq_sum_univ f]
    refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (hP p.1 p.2)
    have hfun : (fun j : ↥P => if p = j then (1 : ZMod 2) else 0) = vertexChain P v := by
      funext j
      simp only [vertexChain]
      by_cases hj : p = j
      · subst hj
        simp [hv]
      · have hjv : j.1 ≠ {v} := fun h => hj (Subtype.ext (hv.trans h.symm))
        simp [hj, hjv]
    rw [hfun]
    have hmem := vertexChain_add_mem_range (P := P) (E := E) hP hE
      (hconn v₀ v (by rw [← hv₀]; exact hPL _ hp₀) (by rw [← hv]; exact hPL _ p.2))
    have hself : vertexChain P v₀ + vertexChain P v₀ = 0 := by
      funext q
      exact CharTwo.add_self_eq_zero _
    have hsplit : vertexChain P v = (vertexChain P v₀ + vertexChain P v) + vertexChain P v₀ := by
      calc vertexChain P v = vertexChain P v + (vertexChain P v₀ + vertexChain P v₀) := by
            rw [hself, add_zero]
        _ = _ := by abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmem)
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (K := ZMod 2) (V := ↥P → ZMod 2)
    (LinearMap.range (incidence E P)) (Submodule.span (ZMod 2) {vertexChain P v₀})
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 : finrank (ZMod 2) (Submodule.span (ZMod 2) {vertexChain P v₀}) ≤ 1 := by
    have h3 := finrank_span_le_card (R := ZMod 2) ({vertexChain P v₀} : Set (↥P → ZMod 2))
    simpa using h3
  omega

section Circle

variable {L : PreAbstractSimplicialComplex V} {a : V} {n : ℕ} {cc : ZMod n → V}

/-- A corner of the link of a vertex is not the vertex itself. -/
theorem ne_of_link_singleton_eq
    (hfaces : (L.link {a}).faces = {t | ∃ i : ZMod n, t = {cc i} ∨ t = {cc i, cc (i + 1)}})
    (i : ZMod n) : cc i ≠ a := by
  have h : ({cc i} : Finset V) ∈ (L.link {a}).faces := by
    rw [hfaces]
    exact ⟨i, Or.inl rfl⟩
  have hd : Disjoint ({cc i} : Finset V) {a} := h.2.1
  rwa [disjoint_singleton] at hd

/-- If the link of the vertex `a` is the circle with corners `cc i`, then every two consecutive
corners span a triangle with `a`. -/
theorem triangle_mem_of_link (hn : 3 ≤ n) (hinj : Function.Injective cc)
    (hfaces : (L.link {a}).faces = {t | ∃ i : ZMod n, t = {cc i} ∨ t = {cc i, cc (i + 1)}})
    (i : ZMod n) :
    ({a, cc i, cc (i + 1)} : Finset V) ∈ L.faces ∧ ({a, cc i, cc (i + 1)} : Finset V).card = 3 := by
  have h : ({cc i, cc (i + 1)} : Finset V) ∈ (L.link {a}).faces := by
    rw [hfaces]
    exact ⟨i, Or.inr rfl⟩
  have hd : Disjoint ({cc i, cc (i + 1)} : Finset V) {a} := h.2.1
  have hm : ({cc i, cc (i + 1)} : Finset V) ∪ {a} ∈ L.faces := h.2.2
  have heq : ({cc i, cc (i + 1)} : Finset V) ∪ {a} = {a, cc i, cc (i + 1)} := by
    ext x
    simp only [mem_union, mem_insert, mem_singleton]
    tauto
  rw [heq] at hm
  refine ⟨hm, ?_⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have h1 : cc i ≠ cc (i + 1) := fun h => by
    have h2 : i = i + 1 := hinj h
    simp at h2
  rw [disjoint_singleton_right] at hd
  rw [card_insert_of_notMem hd, card_pair h1]

/-- If the link of the vertex `a` is the circle with corners `cc i`, then every triangle through
`a` is spanned by `a` and two consecutive corners. -/
theorem exists_eq_triangle_of_link
    (hfaces : (L.link {a}).faces = {t | ∃ i : ZMod n, t = {cc i} ∨ t = {cc i, cc (i + 1)}})
    {t : Finset V} (ht : t ∈ L.faces) (h3 : t.card = 3) (hat : a ∈ t) :
    ∃ i : ZMod n, t = {a, cc i, cc (i + 1)} := by
  have hu : t.erase a ∈ (L.link {a}).faces := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← card_pos, card_erase_of_mem hat, h3]
      norm_num
    · rw [disjoint_singleton_right]
      exact notMem_erase a t
    · rw [union_comm, ← insert_eq, insert_erase hat]
      exact ht
  rw [hfaces] at hu
  obtain ⟨i, hi | hi⟩ := hu
  · have h1 := congrArg card hi
    rw [card_erase_of_mem hat, h3, card_singleton] at h1
    omega
  · exact ⟨i, by rw [← insert_erase hat, hi]⟩

/-- If the link of the vertex `a` is the circle with corners `cc i`, then the other end of every
edge at `a` is a corner. -/
theorem exists_eq_of_pair_mem
    (hfaces : (L.link {a}).faces = {t | ∃ i : ZMod n, t = {cc i} ∨ t = {cc i, cc (i + 1)}})
    {y : V} (hy : ({a, y} : Finset V) ∈ L.faces) (hya : y ≠ a) : ∃ i : ZMod n, y = cc i := by
  have hu : ({y} : Finset V) ∈ (L.link {a}).faces := by
    refine ⟨singleton_nonempty y, ?_, ?_⟩
    · rw [disjoint_singleton]
      exact hya
    · rw [union_comm, ← insert_eq]
      exact hy
  rw [hfaces] at hu
  obtain ⟨i, hi | hi⟩ := hu
  · exact ⟨i, singleton_inj.1 hi⟩
  · have h1 : cc i ∈ ({y} : Finset V) := by
      rw [hi]
      exact mem_insert_self _ _
    exact ⟨i, (mem_singleton.1 h1).symm⟩

end Circle

/-- In a connected complex all of whose vertex links are circles, a chain of triangles whose
boundary vanishes modulo two has the same coefficient on all triangles: two triangles with a
common edge have the same coefficient, the triangles round a vertex are joined by common edges,
and so are the triangles at the two ends of an edge. -/
theorem eq_of_incidence_eq_zero {L : PreAbstractSimplicialComplex V} {T E : Finset (Finset V)}
    (hT : ∀ t, t ∈ T ↔ t ∈ L.faces ∧ t.card = 3) (hE : ∀ e, e ∈ E ↔ e ∈ L.faces ∧ e.card = 2)
    (hlink : ∀ v, ({v} : Finset V) ∈ L.faces → (L.link {v}).IsCircle)
    (hconn : ∀ a b, ({a} : Finset V) ∈ L.faces → ({b} : Finset V) ∈ L.faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b)
    {c : ↥T → ZMod 2} (hc : incidence T E c = 0) (t t' : ↥T) : c t = c t' := by
  -- the chain as a function on all finite sets
  set c' : Finset V → ZMod 2 := fun s => if h : s ∈ T then c ⟨s, h⟩ else 0 with hc'def
  have hcc' : ∀ s : ↥T, c s = c' s.1 := fun s => by
    simp only [hc'def, s.2, dif_pos]
  have hker : ∀ e ∈ E, ∑ s ∈ T.filter (fun s => e ⊆ s), c' s = 0 := by
    intro e he
    have h1 := congrFun hc ⟨e, he⟩
    rw [incidence_apply, Pi.zero_apply, sum_filter] at h1
    have h2 : ∑ s ∈ T, (if e ⊆ s then c' s else 0) = ∑ s : ↥T, if e ⊆ s.1 then c s else 0 := by
      rw [← sum_coe_sort T (fun s => if e ⊆ s then c' s else 0)]
      exact sum_congr rfl fun s _ => by rw [hcc']
    rw [sum_filter, h2]
    exact h1
  have hdown : ∀ {s u : Finset V}, s ∈ L.faces → u ⊆ s → u.Nonempty → u ∈ L.faces :=
    fun hs hu hne => (L.isRelLowerSet_faces hs).2 hu hne
  -- round a vertex the coefficient is constant
  have hvert : ∀ a, ({a} : Finset V) ∈ L.faces → ∀ s s', s ∈ T → s' ∈ T → a ∈ s → a ∈ s' →
      c' s = c' s' := by
    intro a ha s s' hs hs' has has'
    obtain ⟨n, cc, hn, hinj, hfaces⟩ := hlink a ha
    have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨by omega⟩
    have hstep : ∀ i : ZMod n,
        c' {a, cc i, cc (i + 1)} = c' {a, cc (i - 1), cc (i - 1 + 1)} := by
      intro i
      have h1 := triangle_mem_of_link hn hinj hfaces i
      have h2 := triangle_mem_of_link hn hinj hfaces (i - 1)
      have he : ({a, cc i} : Finset V) ∈ E := by
        rw [hE]
        refine ⟨hdown h1.1 ?_ (insert_nonempty _ _),
          card_pair (ne_of_link_singleton_eq hfaces i).symm⟩
        intro x
        simp only [mem_insert, mem_singleton]
        tauto
      have hfilter : T.filter (fun s => ({a, cc i} : Finset V) ⊆ s) =
          {{a, cc i, cc (i + 1)}, {a, cc (i - 1), cc (i - 1 + 1)}} := by
        ext u
        simp only [mem_filter, mem_insert, mem_singleton, hT]
        constructor
        · rintro ⟨⟨huL, hu3⟩, hsub⟩
          have hau : a ∈ u := hsub (mem_insert_self _ _)
          have hcu : cc i ∈ u := hsub (mem_insert_of_mem (mem_singleton_self _))
          obtain ⟨j, rfl⟩ := exists_eq_triangle_of_link hfaces huL hu3 hau
          simp only [mem_insert, mem_singleton] at hcu
          rcases hcu with h | h | h
          · exact absurd h (ne_of_link_singleton_eq hfaces i)
          · left
            rw [hinj h]
          · right
            have hj : j = i - 1 := by
              rw [hinj h]
              ring
            rw [hj]
        · rintro (rfl | rfl)
          · refine ⟨h1, ?_⟩
            intro x
            simp only [mem_insert, mem_singleton]
            tauto
          · refine ⟨h2, ?_⟩
            intro x
            simp only [mem_insert, mem_singleton, sub_add_cancel]
            tauto
      have hne : ({a, cc i, cc (i + 1)} : Finset V) ≠ {a, cc (i - 1), cc (i - 1 + 1)} := by
        intro h
        have hmem : cc (i + 1) ∈ ({a, cc (i - 1), cc (i - 1 + 1)} : Finset V) := by
          rw [← h]
          simp
        simp only [mem_insert, mem_singleton, sub_add_cancel] at hmem
        rcases hmem with h | h | h
        · exact ne_of_link_singleton_eq hfaces _ h
        · have h2 : i + 1 = i - 1 := hinj h
          have h3 : ((2 : ℕ) : ZMod n) = 0 := by
            have h4 : (2 : ZMod n) = 0 := by
              have h5 : (i + 1) - (i - 1) = (2 : ZMod n) := by ring
              rw [← h5, h2, sub_self]
            exact_mod_cast h4
          have h5 := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 h3)
          omega
        · have h2 : i + 1 = i := hinj h
          simp at h2
      have h3 := hker _ he
      rw [hfilter, sum_pair hne] at h3
      exact CharTwo.add_eq_zero.1 h3
    have hconst : ∀ i : ZMod n, c' {a, cc i, cc (i + 1)} = c' {a, cc 0, cc (0 + 1)} := by
      have hnat : ∀ m : ℕ,
          c' {a, cc (m : ZMod n), cc ((m : ZMod n) + 1)} = c' {a, cc 0, cc (0 + 1)} := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [hstep]
          have hm : ((m + 1 : ℕ) : ZMod n) - 1 = (m : ZMod n) := by
            push_cast
            ring
          rw [hm]
          exact ih
      intro i
      have h1 := hnat i.val
      rwa [ZMod.natCast_zmod_val] at h1
    obtain ⟨i, rfl⟩ := exists_eq_triangle_of_link hfaces ((hT s).1 hs).1 ((hT s).1 hs).2 has
    obtain ⟨j, rfl⟩ := exists_eq_triangle_of_link hfaces ((hT s').1 hs').1 ((hT s').1 hs').2 has'
    rw [hconst i, hconst j]
  -- the two ends of an edge lie on a common triangle
  have hedge : ∀ x y, ({x, y} : Finset V) ∈ L.faces → x ≠ y → ∃ s ∈ T, x ∈ s ∧ y ∈ s := by
    intro x y hxy hne
    have hx : ({x} : Finset V) ∈ L.faces := hdown hxy (by simp) (singleton_nonempty x)
    obtain ⟨n, cc, hn, hinj, hfaces⟩ := hlink x hx
    obtain ⟨i, rfl⟩ := exists_eq_of_pair_mem hfaces hxy hne.symm
    have h1 := triangle_mem_of_link hn hinj hfaces i
    exact ⟨_, (hT _).2 h1, by simp, by simp⟩
  -- along a chain of edges
  have hpath : ∀ a b, Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b →
      ({a} : Finset V) ∈ L.faces → ∀ s s', s ∈ T → s' ∈ T → a ∈ s → b ∈ s' → c' s = c' s' := by
    intro a b hab ha
    induction hab with
    | refl => exact fun s s' hs hs' has has' => hvert a ha s s' hs hs' has has'
    | @tail x y _ hxy ih =>
      intro s s' hs hs' has hys'
      by_cases hne : x = y
      · subst hne
        exact ih s s' hs hs' has hys'
      · obtain ⟨s₀, hs₀, hx₀, hy₀⟩ := hedge x y hxy hne
        have hy : ({y} : Finset V) ∈ L.faces := hdown hxy (by simp) (singleton_nonempty y)
        exact (ih s s₀ hs hs₀ has hx₀).trans (hvert y hy s₀ s' hs₀ hs' hy₀ hys')
  obtain ⟨a, ha⟩ : t.1.Nonempty := (L.isRelLowerSet_faces ((hT t.1).1 t.2).1).1
  obtain ⟨b, hb⟩ : t'.1.Nonempty := (L.isRelLowerSet_faces ((hT t'.1).1 t'.2).1).1
  have haL : ({a} : Finset V) ∈ L.faces :=
    hdown ((hT t.1).1 t.2).1 (singleton_subset_iff.2 ha) (singleton_nonempty a)
  have hbL : ({b} : Finset V) ∈ L.faces :=
    hdown ((hT t'.1).1 t'.2).1 (singleton_subset_iff.2 hb) (singleton_nonempty b)
  rw [hcc', hcc']
  exact hpath a b (hconn a b haL hbL) haL t.1 t'.1 t.2 t'.2 ha hb

/-- The Euler number of a connected closed combinatorial surface is at most two: if a finite
complex has faces of at most three vertices, the link of each of its vertices is a circle, and
any two of its vertices are joined by a chain of edges, then the number of its vertices minus
the number of its edges plus the number of its triangles is at most `2`. -/
theorem finsum_faces_le_two_of_isCircle_link (L : PreAbstractSimplicialComplex V)
    (hfin : L.faces.Finite) (hcard : ∀ s ∈ L.faces, s.card ≤ 3)
    (hlink : ∀ v, ({v} : Finset V) ∈ L.faces → (L.link {v}).IsCircle)
    (hconn : ∀ a b, ({a} : Finset V) ∈ L.faces → ({b} : Finset V) ∈ L.faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ L.faces) a b) :
    ∑ᶠ s ∈ L.faces, (-1 : ℤ) ^ (s.card + 1) ≤ 2 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  set F := hfin.toFinset with hFdef
  set P := F.filter (fun s => s.card = 1) with hPdef
  set E := F.filter (fun s => s.card = 2) with hEdef
  set T := F.filter (fun s => s.card = 3) with hTdef
  have hmemF : ∀ s, s ∈ F ↔ s ∈ L.faces := fun s => hfin.mem_toFinset
  have hP : ∀ p, p ∈ P ↔ p ∈ L.faces ∧ p.card = 1 := fun p => by rw [hPdef, mem_filter, hmemF]
  have hE : ∀ e, e ∈ E ↔ e ∈ L.faces ∧ e.card = 2 := fun e => by rw [hEdef, mem_filter, hmemF]
  have hT : ∀ t, t ∈ T ↔ t ∈ L.faces ∧ t.card = 3 := fun t => by rw [hTdef, mem_filter, hmemF]
  -- the Euler number counts vertices, edges and triangles
  have hsum : ∑ s ∈ F, (-1 : ℤ) ^ (s.card + 1) = (P.card : ℤ) - E.card + T.card := by
    have h1 : ∀ s ∈ F, (-1 : ℤ) ^ (s.card + 1) = (if s.card = 1 then 1 else 0) -
        (if s.card = 2 then 1 else 0) + (if s.card = 3 then 1 else 0) := by
      intro s hs
      have hs' := (hmemF s).1 hs
      have h3 := hcard s hs'
      have h0 : 0 < s.card := card_pos.2 (L.isRelLowerSet_faces hs').1
      obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
      all_goals simp [h]
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, sum_boole, sum_boole, sum_boole]
  rw [hsum]
  -- rank and nullity of the two boundary maps
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (incidence T E)
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (incidence E P)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn1 hrn2
  have hle : finrank (ZMod 2) (LinearMap.range (incidence T E)) ≤
      finrank (ZMod 2) (LinearMap.ker (incidence E P)) := by
    apply Submodule.finrank_mono
    rintro _ ⟨c, rfl⟩
    exact incidence_comp_incidence (fun t ht => ((hT t).1 ht).2) (fun e he => ((hE e).1 he).2)
      (fun p hp => ((hP p).1 hp).2) (fun t ht e het he2 => (hE e).2
        ⟨(L.isRelLowerSet_faces ((hT t).1 ht).1).2 het (card_pos.1 (by omega)), he2⟩) c
  have hker : finrank (ZMod 2) (LinearMap.ker (incidence T E)) ≤ 1 := by
    have hsub : LinearMap.ker (incidence T E) ≤
        Submodule.span (ZMod 2) {fun _ : ↥T => (1 : ZMod 2)} := by
      intro c hc
      rw [LinearMap.mem_ker] at hc
      rcases T.eq_empty_or_nonempty with h0 | ⟨t₀, ht₀⟩
      · have hc0 : c = 0 := by
          funext t
          exact absurd t.2 (Finset.eq_empty_iff_forall_notMem.1 h0 t.1)
        rw [hc0]
        exact Submodule.zero_mem _
      · have hc1 : c = c ⟨t₀, ht₀⟩ • (fun _ : ↥T => (1 : ZMod 2)) := by
          funext t
          simp only [Pi.smul_apply, smul_eq_mul, mul_one]
          exact eq_of_incidence_eq_zero hT hE hlink hconn hc t ⟨t₀, ht₀⟩
        rw [hc1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    refine (Submodule.finrank_mono hsub).trans ?_
    have h3 := finrank_span_le_card (R := ZMod 2)
      ({fun _ : ↥T => (1 : ZMod 2)} : Set (↥T → ZMod 2))
    simpa using h3
  have hcod := card_le_finrank_range_incidence_add_one (L := L) (E := E) (P := P)
    (fun p hp => ((hP p).1 hp).2) (fun p hp => ((hP p).1 hp).1)
    (fun e he he2 => (hE e).2 ⟨he, he2⟩) hconn
  omega

/-- In a singular manifold the link of a vertex, if it is connected, has Euler number at most
two: it is a closed combinatorial surface. -/
theorem IsSingularManifold.finsum_faces_link_le_two {K : PreAbstractSimplicialComplex V}
    (h : K.IsSingularManifold) (v : V)
    (hconn : ∀ a b, ({a} : Finset V) ∈ (K.link {v}).faces → ({b} : Finset V) ∈ (K.link {v}).faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b) :
    ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) ≤ 2 := by
  refine finsum_faces_le_two_of_isCircle_link (K.link {v}) ?_ ?_ ?_ hconn
  · exact h.1.subset fun t ht => mem_faces_of_mem_faces_link ht
  · intro t ht
    have h1 := h.2.1 _ ht.2.2
    rw [card_union_of_disjoint ht.2.1, card_singleton] at h1
    omega
  · intro w hw
    exact (h.link_vertex hw).1 (card_singleton w)

/-- The Euler number of a singular manifold whose vertex links are connected is not negative,
and it is zero if and only if the link of every vertex has Euler number two, as a 2-sphere
has. -/
theorem IsSingularManifold.euler_nonneg_and_eq_zero_iff {K : PreAbstractSimplicialComplex V}
    (h : K.IsSingularManifold)
    (hconn : ∀ v ∈ K.vertices, ∀ a b, ({a} : Finset V) ∈ (K.link {v}).faces →
      ({b} : Finset V) ∈ (K.link {v}).faces →
      Relation.ReflTransGen (fun x y => ({x, y} : Finset V) ∈ (K.link {v}).faces) a b) :
    0 ≤ ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1) ∧
      (∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1) = 0 ↔
        ∀ v ∈ K.vertices, ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) = 2) := by
  have hfinV : K.vertices.Finite := by
    refine Set.Finite.of_finite_image (f := fun v : V => ({v} : Finset V)) (h.1.subset ?_)
      (Finset.singleton_injective.injOn)
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  have key := h.two_mul_euler_add_sum_link
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinV, Set.ncard_eq_toFinset_card K.vertices hfinV]
    at key
  have hle : ∀ v ∈ hfinV.toFinset,
      0 ≤ 2 - ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1) :=
    fun v hv => sub_nonneg.2 (h.finsum_faces_link_le_two v (hconn v (hfinV.mem_toFinset.1 hv)))
  have hsum : ∑ v ∈ hfinV.toFinset, (2 - ∑ᶠ t ∈ (K.link {v}).faces, (-1 : ℤ) ^ (t.card + 1)) =
      2 * ∑ᶠ s ∈ K.faces, (-1 : ℤ) ^ (s.card + 1) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith
  have hnn := sum_nonneg hle
  rw [hsum] at hnn
  refine ⟨by omega, fun h0 => ?_, h.euler_eq_zero⟩
  rw [h0, mul_zero, sum_eq_zero_iff_of_nonneg hle] at hsum
  intro v hv
  have h2 := hsum v (hfinV.mem_toFinset.2 hv)
  omega

end PreAbstractSimplicialComplex
