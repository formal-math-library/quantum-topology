/-
A component of a normal vector is connected in its own numbering.
-/
import Canon.Lemmas.ThreeDIndex.NormalComponents
import Mathlib.Data.Nat.Nth

/-!
# Connectedness of a component

The discs of a component keep their order when they are numbered among themselves, so arcs that
are glued in the whole surface are glued in the component: all discs of the vector of a component
lie in one class.
-/

noncomputable section

open Finset

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
  (tri : T.Tet → Fin 4 → ℕ) (quad : T.Tet → Fin 3 → ℕ)

/-- The number of a disc among the parallel discs of its component `κ`. -/
def componentNumber (κ : DiscClass tri quad) (d : T.NumberedDisc) : T.NumberedDisc :=
  open Classical in
  (d.1, d.2.1, #{p ∈ range d.2.2 | discClass tri quad (d.1, d.2.1, p) = κ})

/-- Counting backwards: the members above the `i`-th of `n` are those left by the members up to
it. -/
theorem card_filter_range_reflect {P : ℕ → Prop} [DecidablePred P] {n i : ℕ} (hi : i < n)
    (h : P (n - 1 - i)) :
    #{j ∈ range (n - 1 - i) | P j} + #{j ∈ range i | P (n - 1 - j)} + 1 =
      #{j ∈ range n | P j} := by
  simp only [card_filter]
  have hn : n = (n - 1 - i + 1) + i := by omega
  conv_rhs => rw [hn, sum_range_add, sum_range_succ, if_pos h]
  rw [← sum_range_reflect (fun j => if P (n - 1 - j) then 1 else 0) i]
  rw [sum_congr rfl fun j hj => show (if P (n - 1 - (i - 1 - j)) then 1 else 0) =
    if P (n - 1 - i + 1 + j) then (1 : ℕ) else 0 by
      rw [show n - 1 - (i - 1 - j) = n - 1 - i + 1 + j by have := mem_range.1 hj; omega]]
  omega

/-- The arcs of a component keep their order. -/
theorem componentNumber_arcDisc (κ : DiscClass tri quad) (t : T.Tet) (b u : Fin 4) {p : ℕ}
    [DecidablePred fun q => discClass tri quad (arcDisc tri quad t b u q) = κ]
    (hp : p < tri t u + quad t (pairIndex u b))
    (hκ : discClass tri quad (arcDisc tri quad t b u p) = κ) :
    componentNumber tri quad κ (arcDisc tri quad t b u p) =
      arcDisc (componentTri tri quad κ) (componentQuad tri quad κ) t b u
        #{q ∈ range p | discClass tri quad (arcDisc tri quad t b u q) = κ} := by
  classical
  by_cases h1 : p < tri t u
  · have he : #{q ∈ range p | discClass tri quad (arcDisc tri quad t b u q) = κ} =
        #{q ∈ range p | discClass tri quad (t, .inl u, q) = κ} :=
      congrArg card <| filter_congr fun q hq => by
        rw [arcDisc, if_pos ((mem_range.1 hq).trans h1)]
    rw [arcDisc, if_pos h1] at hκ ⊢
    rw [he, arcDisc, if_pos]
    · rfl
    · refine card_lt_card ((ssubset_iff_of_subset
        (filter_subset_filter _ (range_subset_range.2 h1.le))).2 ⟨p, ?_, ?_⟩)
      · exact mem_filter.2 ⟨mem_range.2 h1, hκ⟩
      · simp
  · obtain ⟨i, rfl⟩ : ∃ i, p = tri t u + i := ⟨p - tri t u, by omega⟩
    have hlt : ¬ tri t u + i < tri t u := h1
    have he : #{q ∈ range (tri t u + i) | discClass tri quad (arcDisc tri quad t b u q) = κ} =
        componentTri tri quad κ t u +
          #{q ∈ range i | discClass tri quad (arcDisc tri quad t b u (tri t u + q)) = κ} := by
      simp only [componentTri, card_filter]
      rw [sum_range_add]
      congr 1
      exact sum_congr rfl fun q hq => by simp only [arcDisc, mem_range.1 hq, if_true]
    rw [he]
    by_cases hb : u = 0 ∨ b = 0
    · simp only [arcDisc, hb, if_true, hlt, if_false, Nat.add_sub_cancel_left,
        Nat.not_lt.2 (Nat.le_add_right _ _), componentNumber]
    · simp only [arcDisc, hb, hlt, if_false, Nat.add_sub_cancel_left,
        Nat.not_lt.2 (Nat.le_add_right _ _), componentNumber] at hκ ⊢
      have := card_filter_range_reflect
        (P := fun q => discClass tri quad (t, .inr (pairIndex u b), q) = κ)
        (n := quad t (pairIndex u b)) (i := i) (by omega) hκ
      refine congrArg _ (congrArg _ ?_)
      simp only [componentQuad]
      omega

/-- All discs of the vector of a component lie in one class. -/
theorem discClass_component_eq
    (h : IsMatched (fun t a => (tri t a : ℤ)) fun t j => (quad t j : ℤ))
    (κ : DiscClass tri quad) {d d' : T.NumberedDisc}
    (hd : discClass tri quad d = κ) (hd' : discClass tri quad d' = κ) :
    discClass (componentTri tri quad κ) (componentQuad tri quad κ)
        (componentNumber tri quad κ d) =
      discClass (componentTri tri quad κ) (componentQuad tri quad κ)
        (componentNumber tri quad κ d') := by
  classical
  suffices ∀ a b, Relation.EqvGen (DiscStep tri quad) a b → discClass tri quad a = κ →
      discClass (componentTri tri quad κ) (componentQuad tri quad κ)
          (componentNumber tri quad κ a) =
        discClass (componentTri tri quad κ) (componentQuad tri quad κ)
          (componentNumber tri quad κ b) from
    this d d' (Quot.eqvGen_exact (hd.trans hd'.symm)) hd
  intro a b hab
  induction hab with
  | refl => intro _; rfl
  | symm x y hxy ih => intro h; exact (ih ((Quot.eqvGen_sound hxy).trans h)).symm
  | trans x y z hxy _ ih ih' =>
    intro h; exact (ih h).trans (ih' ((Quot.eqvGen_sound hxy).symm.trans h))
  | rel x y hxy =>
    intro hx
    have hy : discClass tri quad y = κ := (Quot.sound hxy).symm.trans hx
    obtain ⟨f, u, p, hu, hp, rfl, rfl⟩ := hxy
    have hsame : ∀ q, q < tri (T.side (f, false)).1 u +
        quad (T.side (f, false)).1 (pairIndex u (T.side (f, false)).2) →
        discClass tri quad (arcDisc tri quad (T.side (f, false)).1 (T.side (f, false)).2 u q) =
          discClass tri quad (arcDisc tri quad (T.side (f, true)).1 (T.side (f, true)).2
            (T.perm f u) q) :=
      fun q hq => Quot.sound ⟨f, u, q, hu, hq, rfl, rfl⟩
    rw [componentNumber_arcDisc tri quad κ _ _ _ hp hx]
    have hA := h f u hu
    simp only [arcsAtCorner, ← Nat.cast_add, Nat.cast_inj] at hA
    rw [componentNumber_arcDisc tri quad κ _ _ _ (hA ▸ hp) hy]
    refine Quot.sound ⟨f, u, _, hu, ?_, rfl, ?_⟩
    · rw [← card_arcDisc_eq]
      refine card_lt_card ((ssubset_iff_of_subset
        (filter_subset_filter _ (range_subset_range.2 hp.le))).2 ⟨p, ?_, ?_⟩)
      · exact mem_filter.2 ⟨mem_range.2 hp, hx⟩
      · simp
    · congr 1
      exact congrArg card <| filter_congr fun q hq => by
        rw [hsame q ((mem_range.1 hq).trans hp)]

/-- Every rank below the number of members is taken by a member. -/
theorem exists_card_filter_range_eq {P : ℕ → Prop} [DecidablePred P] {n q : ℕ}
    (hq : q < #{j ∈ range n | P j}) : ∃ p < n, P p ∧ #{j ∈ range p | P j} = q := by
  simp only [← Nat.count_eq_card_filter_range] at hq ⊢
  have hp : ∀ hf : (Set.ofPred P).Finite, q < hf.toFinset.card :=
    fun hf => hq.trans_le (Nat.count_le_card hf n)
  exact ⟨Nat.nth P q, Nat.nth_lt_of_lt_count hq, Nat.nth_mem q hp, Nat.count_nth hp⟩

/-- Every disc of the vector of a component is a disc of the component. -/
theorem exists_componentNumber_eq (κ : DiscClass tri quad) (t : T.Tet) (x : Fin 4 ⊕ Fin 3) {q : ℕ}
    (hq : q < Sum.elim (componentTri tri quad κ t) (componentQuad tri quad κ t) x) :
    ∃ p, discClass tri quad (t, x, p) = κ ∧ componentNumber tri quad κ (t, x, p) = (t, x, q) := by
  classical
  rcases x with a | j <;>
    simp only [Sum.elim_inl, Sum.elim_inr, componentTri, componentQuad] at hq <;>
    obtain ⟨p, -, hp, rfl⟩ := exists_card_filter_range_eq hq <;>
    exact ⟨p, hp, rfl⟩

/-- The vector of a component of a matched vector has one class of discs. -/
theorem discClass_component_unique
    (h : IsMatched (fun t a => (tri t a : ℤ)) fun t j => (quad t j : ℤ))
    (κ : DiscClass tri quad) {t t' : T.Tet} {x x' : Fin 4 ⊕ Fin 3} {q q' : ℕ}
    (hq : q < Sum.elim (componentTri tri quad κ t) (componentQuad tri quad κ t) x)
    (hq' : q' < Sum.elim (componentTri tri quad κ t') (componentQuad tri quad κ t') x') :
    discClass (componentTri tri quad κ) (componentQuad tri quad κ) (t, x, q) =
      discClass (componentTri tri quad κ) (componentQuad tri quad κ) (t', x', q') := by
  obtain ⟨p, hp, hpn⟩ := exists_componentNumber_eq tri quad κ t x hq
  obtain ⟨p', hp', hpn'⟩ := exists_componentNumber_eq tri quad κ t' x' hq'
  rw [← hpn, ← hpn']
  exact discClass_component_eq tri quad h κ hp hp'

end TuraevViro.GluedTetrahedra
