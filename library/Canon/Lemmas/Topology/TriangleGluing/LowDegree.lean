/-
Vertices of degree one and two in gluings of triangles.
-/
import Canon.Lemmas.Topology.TriangleGluing.Reduce

/-!
# Vertices of degree one and two

A flip at the side opposite a vertex of degree one or two raises its degree.  So two marks are
related when such a vertex is away from their edges and some side opposite it is free.
-/

open Equiv

namespace ClosedTriangleGluing

variable {α : Type} {L : ClosedTriangleGluing α}

/-- The side is on the edge of neither mark. -/
def IsFree (L : ClosedTriangleGluing α) (m m' : Mark α) (f : α × Fin 3) : Prop :=
  ¬L.OnEdge m.1 f ∧ ¬L.OnEdge m'.1 f

/-- The side opposite a loop-free vertex leads to another triangle. -/
theorem IsLoopFree.opposite_ne_self {v : L.Vertex} (hv : L.IsLoopFree v) {t : α} {b : Fin 3}
    (hb : L.vertexAt (t, b) = v) : (L.partner (t, b)).1 ≠ t := by
  intro he
  have hend : L.IsEnd v (t, b) := by
    rw [← isEnd_partner]
    exact ⟨b, fun h => L.partner_ne (t, b) (Prod.ext he h), by rw [he, hb]⟩
  obtain ⟨b', hb', hv'⟩ := hend
  exact hb' (hv t _ _ hb hv')

/-- A vertex of degree two is at exactly two corners. -/
theorem eq_or_eq_of_degree_eq_two {v : L.Vertex} (hd : L.degree v = 2) {c c' : α × Fin 3}
    (hc : L.vertexAt c = v) (hc' : L.vertexAt c' = v) (hne : c ≠ c') {d : α × Fin 3}
    (hdv : L.vertexAt d = v) : d = c ∨ d = c' := by
  obtain ⟨x, y, -, hxy⟩ := Nat.card_eq_two_iff.1 hd
  have h : ∀ p : {c // L.vertexAt c = v}, p = x ∨ p = y := fun p => by
    have := hxy.ge (Set.mem_univ p)
    simpa using this
  rcases h ⟨c, hc⟩ with h1 | h1 <;> rcases h ⟨c', hc'⟩ with h2 | h2 <;>
    rcases h ⟨d, hdv⟩ with h3 | h3
  all_goals
    first
      | exact absurd (congrArg Subtype.val (h1.trans h2.symm)) hne
      | exact Or.inl (congrArg Subtype.val (h3.trans h1.symm))
      | exact Or.inr (congrArg Subtype.val (h3.trans h2.symm))

/-- Two triangles that meet along all sides are the whole gluing. -/
theorem IsSphere.card_le_two [Finite α] (hL : L.IsSphere) {t u : α}
    (ht : ∀ a, (L.partner (t, a)).1 = t ∨ (L.partner (t, a)).1 = u)
    (hu : ∀ a, (L.partner (u, a)).1 = t ∨ (L.partner (u, a)).1 = u) : Nat.card α ≤ 2 := by
  have hall := hL.eq_univ_of_closed (S := {t, u}) (Set.mem_insert t {u}) fun f hf => by
    obtain ⟨x, a⟩ := f
    rcases hf with hf | hf <;> cases hf
    exacts [ht a, hu a]
  rw [← Set.ncard_univ, show (Set.univ : Set α) = {t, u} from (Set.eq_univ_of_forall hall).symm]
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- A vertex of degree two is not across the side opposite it, in a sphere of more than two
triangles. -/
theorem IsLoopFree.opposite_ne_of_degree_eq_two [Finite α] {v : L.Vertex} (hv : L.IsLoopFree v)
    (hL : L.IsSphere) (h4 : 4 ≤ Nat.card α) (hd : L.degree v = 2) {t : α} {b : Fin 3}
    (hb : L.vertexAt (t, b) = v) : L.vertexAt (L.partner (t, b)) ≠ v := by
  intro h
  have hne : (t, b) ≠ L.partner (t, b) := fun e => L.partner_ne _ e.symm
  have hto : ∀ a, (L.partner (t, a)).1 = (L.partner (t, b)).1 := by
    intro a
    by_cases hab : a = b
    · rw [hab]
    have hv' := (L.vertexAt_map (t := t) hab).trans hb
    rcases eq_or_eq_of_degree_eq_two hd hb h hne hv' with e | e
    · exact absurd (congrArg Prod.fst e) (hv.partner_ne_self hab hb (by omega))
    · exact (congrArg Prod.fst e :)
  have hinj : Function.Injective fun a => (L.partner (t, a)).2 := fun a a' e => by
    have := congrArg L.partner (Prod.ext ((hto a).trans (hto a').symm) e :
      L.partner (t, a) = L.partner (t, a'))
    rw [L.partner_partner, L.partner_partner] at this
    exact congrArg Prod.snd this
  have := hL.card_le_two (t := t) (u := (L.partner (t, b)).1) (fun a => Or.inr (hto a)) fun a => by
    obtain ⟨a', rfl⟩ := Finite.injective_iff_surjective.1 hinj a
    left
    rw [← hto a', Prod.mk.eta, L.partner_partner]
  omega

variable {R : ∀ ⦃α : Type⦄, ClosedTriangleGluing α → Mark α → Mark α → Prop} {n : ℕ}

/-- Marks off a vertex of degree two are related when a side opposite it is free. -/
theorem IsMarkRelation.of_degree_eq_two (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (h4 : 4 ≤ n) [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {v : L.Vertex}
    {m m' : Mark α} (hv : L.IsLoopFree v) (hd : L.degree v = 2) (hm : m.Valid) (hm' : m'.Valid)
    (he : ¬L.IsEnd v m.1) (he' : ¬L.IsEnd v m'.1) {t : α} {b : Fin 3}
    (hb : L.vertexAt (t, b) = v) (hfree : L.IsFree m m' (t, b)) : R L m m' := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin 3), σ 2 = b := ⟨swap 2 b, swap_apply_left _ _⟩
  obtain ⟨τ, _, e, π, hc, he0, hπ0, he1, hπ1⟩ := exists_canFlip (hv.opposite_ne_self hb)
  set w := (L.vertexEquiv e π).symm v with hwdef
  have hw : (L.relabel e π).IsLoopFree w := hv.relabel e π
  have h02 : (L.relabel e π).vertexAt (.inr 0, 2) = w := by
    rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt, he0, hπ0, hb]
  have n0 : ∀ k : Fin 3, k ≠ 2 → (L.relabel e π).vertexAt (.inr 0, k) ≠ w :=
    fun k hk h => hk (hw _ _ _ h h02)
  have n12 : (L.relabel e π).vertexAt (.inr 1, 2) ≠ w := by
    rw [ne_eq, Equiv.eq_symm_apply, vertexEquiv_vertexAt, he1, hπ1, Perm.mul_apply]
    have := L.map_self (t, σ 2)
    simp only at this
    rw [this]
    exact hv.opposite_ne_of_degree_eq_two hL (hn ▸ h4) hd hb
  have hout : ∀ s, ¬L.OnEdge s (t, σ 2) → IsOuter (newSide e π s) := by
    intro s hs hr ha
    obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
    have hshared : newSide e π (t, σ 2) = (.inr 0, 2) := by
      have : e.symm t = .inr 0 := e.symm_apply_eq.2 he0.symm
      simp [newSide, this, hπ0]
    apply hs
    rw [← onEdge_newSide e π, hshared, show newSide e π s = (.inr i, 2) from Prod.ext hi ha]
    fin_cases i
    exacts [Or.inl rfl, Or.inr hc.shared'.1.symm]
  have hdeg := hc.degree_flip w
  rw [occurs_eq_zero (n0 0 (by decide)), occurs_eq_zero (n0 1 (by decide)), occurs_eq_one h02,
    occurs_eq_zero n12, degree_relabel, Equiv.apply_symm_apply, hd] at hdeg
  have o1 := hout _ hfree.1
  have o2 := hout _ hfree.2
  refine hR.relabel L e π m m' hm hm' (hR.flip hc _ _ o1 o2 (hm.newMark e π) (hm'.newMark e π)
    (hR.of_three_le_degree IH _ (hc.isSphere_flip (hL.relabel e π)) ?_
      (hc.isLoopFree_flip hw fun _ => n12) hdeg (by omega) ((hm.newMark e π).moveMark o1)
      ((hm'.newMark e π).moveMark o2) ?_ ?_))
  · rw [Nat.card_congr e, hn]
  · exact fun h => he ((isEnd_newSide e π).1 ((hc.isEnd_flipTo o1).1 h))
  · exact fun h => he' ((isEnd_newSide e π).1 ((hc.isEnd_flipTo o2).1 h))

/-- Marks off a vertex of degree one are related when the side opposite it and a further side of
the triangle across it are free. -/
theorem IsMarkRelation.of_degree_eq_one (hR : IsMarkRelation R) (IH : SmallerRelated R n)
    (h4 : 4 ≤ n) [Finite α] (hL : L.IsSphere) (hn : Nat.card α = n) {v : L.Vertex}
    {m m' : Mark α} (hv : L.IsLoopFree v) (hd : L.degree v = 1) (hm : m.Valid) (hm' : m'.Valid)
    (he : ¬L.IsEnd v m.1) (he' : ¬L.IsEnd v m'.1) {t : α} {b g : Fin 3}
    (hb : L.vertexAt (t, b) = v) (hfree : L.IsFree m m' (t, b))
    (hg : g ≠ (L.partner (t, b)).2) (hfree' : L.IsFree m m' ((L.partner (t, b)).1, g)) :
    R L m m' := by
  obtain ⟨σ, rfl⟩ : ∃ σ : Perm (Fin 3), σ 2 = b := ⟨swap 2 b, swap_apply_left _ _⟩
  obtain ⟨τ, _, e, π, hc, he0, hπ0, he1, hπ1⟩ := exists_canFlip (hv.opposite_ne_self hb)
  set w := (L.vertexEquiv e π).symm v with hwdef
  have hw : (L.relabel e π).IsLoopFree w := hv.relabel e π
  have h02 : (L.relabel e π).vertexAt (.inr 0, 2) = w := by
    rw [Equiv.eq_symm_apply, vertexEquiv_vertexAt, he0, hπ0, hb]
  have n0 : ∀ k : Fin 3, k ≠ 2 → (L.relabel e π).vertexAt (.inr 0, k) ≠ w :=
    fun k hk h => hk (hw _ _ _ h h02)
  have n12 : (L.relabel e π).vertexAt (.inr 1, 2) ≠ w := by
    intro h
    have hcard : (L.relabel e π).degree w = 1 := by
      rw [degree_relabel, Equiv.apply_symm_apply, hd]
    rw [degree, Nat.card_eq_one_iff_unique] at hcard
    have := hcard.1.elim ⟨(.inr 0, 2), h02⟩ ⟨(.inr 1, 2), h⟩
    simp at this
  have hout : ∀ s, ¬L.OnEdge s (t, σ 2) → IsOuter (newSide e π s) := by
    intro s hs hr ha
    obtain ⟨i, hi⟩ := Sum.isRight_iff.1 hr
    have hshared : newSide e π (t, σ 2) = (.inr 0, 2) := by
      have : e.symm t = .inr 0 := e.symm_apply_eq.2 he0.symm
      simp [newSide, this, hπ0]
    apply hs
    rw [← onEdge_newSide e π, hshared, show newSide e π s = (.inr i, 2) from Prod.ext hi ha]
    fin_cases i
    exacts [Or.inl rfl, Or.inr hc.shared'.1.symm]
  have hdeg := hc.degree_flip w
  rw [occurs_eq_zero (n0 0 (by decide)), occurs_eq_zero (n0 1 (by decide)), occurs_eq_one h02,
    occurs_eq_zero n12, degree_relabel, Equiv.apply_symm_apply, hd] at hdeg
  have o1 := hout _ hfree.1
  have o2 := hout _ hfree.2
  have hsT : e.symm (L.partner (t, σ 2)).1 = .inr 1 := e.symm_apply_eq.2 he1.symm
  obtain ⟨k, hk⟩ : ∃ k, k = (π (.inr 1))⁻¹ g := ⟨_, rfl⟩
  have hk2 : k ≠ 2 := by
    intro h
    rw [hk, Perm.inv_eq_iff_eq, hπ1, Perm.mul_apply] at h
    have := L.map_self (t, σ 2)
    simp only at this
    rw [this] at h
    exact hg h
  have hgs : newSide e π ((L.partner (t, σ 2)).1, g) = (.inr 1, k) := by
    simp [newSide, hsT, hk]
  have hko : IsOuter ((.inr 1, k) : (τ ⊕ Fin 2) × Fin 3) := fun _ => hk2
  obtain ⟨x, hx, hxv⟩ : ∃ x : τ ⊕ Fin 2, (flipTo ((.inr 1, k) : (τ ⊕ Fin 2) × Fin 3)).1 = (x, 2) ∧
      hc.flip.vertexAt (x, 2) = hc.vertexEquiv w := by
    obtain ⟨d1, d2⟩ := hc.vertexAt_diagonal
    have hc0 : hc.flip.vertexAt (.inr 0, 2) = hc.vertexEquiv w := by
      rw [← h02, hc.vertexEquiv_vertexAt]; rfl
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have k01 : ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 := by decide
      exact k01 k hk2
    · exact ⟨.inr 0, rfl, hc0⟩
    · exact ⟨.inr 1, rfl, d2.trans hc0⟩
  refine hR.relabel L e π m m' hm hm' (hR.flip hc _ _ o1 o2 (hm.newMark e π) (hm'.newMark e π)
    (hR.of_degree_eq_two IH h4 (hc.isSphere_flip (hL.relabel e π)) ?_
      (hc.isLoopFree_flip hw fun _ => n12) (by omega) ((hm.newMark e π).moveMark o1)
      ((hm'.newMark e π).moveMark o2) ?_ ?_ hxv ⟨?_, ?_⟩))
  · rw [Nat.card_congr e, hn]
  · exact fun h => he ((isEnd_newSide e π).1 ((hc.isEnd_flipTo o1).1 h))
  · exact fun h => he' ((isEnd_newSide e π).1 ((hc.isEnd_flipTo o2).1 h))
  · rw [← hx, show (moveMark (newMark e π m)).1 = (flipTo (newSide e π m.1)).1 from rfl,
      hc.onEdge_flipTo o1 hko, ← hgs, onEdge_newSide]
    exact hfree'.1
  · rw [← hx, show (moveMark (newMark e π m')).1 = (flipTo (newSide e π m'.1)).1 from rfl,
      hc.onEdge_flipTo o2 hko, ← hgs, onEdge_newSide]
    exact hfree'.2

end ClosedTriangleGluing
