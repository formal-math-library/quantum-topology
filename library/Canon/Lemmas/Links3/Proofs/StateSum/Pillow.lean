/-
The bubbles on the faces of a complex of tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Gauge.Pillow
import Canon.Lemmas.Links3.Proofs.StateSum.LinkedComplex

/-!
# Bubble moves on complexes of tetrahedra

The places `SpineCalculus.TetComplex.Pillow` for a bubble in a complex of tetrahedra are the
official places for a bubble move in its linked gluing with a positive numbering of the vertices.
The complex after the bubble is the official result of the move, and every bubble move arises so,
when the edges of the complex are those that the gluings make, as in a triangulation.

## Main results

In the namespace `Published3.Links.Pillows`:

* `pillowEquiv`: the places of bubbles are the positive places for a bubble move.
* `isIso_result`: the complex after the bubble is the result of the move.
* `isBubbleMove_iff`: the bubble moves are those of the complex.
-/

open Equiv SpineCalculus SpineCalculus.TetComplex

noncomputable section

namespace Published3.Links.Pillows

open LinkedComplexes

variable {K : TetComplex}

/-- The places of the vertices `v₁, v₂, v₃, v` in the listing of a tetrahedron whose first and third
vertices are the ends of the edge in the link. -/
def turn : Perm (Fin 4) := swap 0 1 * swap 1 2

theorem sign_turn : Perm.sign turn = 1 := by decide

variable (K) in
/-- **The place of a bubble** is a place for a bubble move with a positive numbering. -/
def pillowEquiv :
    K.Pillow ≃ {P : LinkedGluing.BubblePlace (linked K) // Perm.sign P.names = 1} where
  toFun P := ⟨⟨P.base, P.σ * turn, by
    refine (edge_mem_link_iff K _ _ _ _).2 ?_
    rw [K.edge_symm]
    exact P.link_mem⟩, by rw [Perm.sign_mul, P.sign_σ, sign_turn, one_mul]⟩
  invFun P := ⟨P.1.tet, P.1.names * turn⁻¹, by
    rw [Perm.sign_mul, P.2, Perm.sign_inv, sign_turn, one_mul], by
    have h := (edge_mem_link_iff K _ _ _ _).1 P.1.mem_link
    rw [K.edge_symm] at h
    exact h⟩
  left_inv P := by simp
  right_inv P := by simp

/-- The pairs of faces after the bubble. -/
theorem mate_complex (P : K.Pillow) (x : (K.Tet ⊕ Fin 2) × Fin 4) :
    P.complex.mate x = (P.partner x).1 := by
  obtain ⟨hne, hc, -⟩ := P.partner_spec x
  refine ((P.complex.eq_or_eq_mate (x := x) (y := (P.partner x).1) ?_).resolve_left hne).symm
  rw [P.faceOf_eq, P.faceOf_eq, Prod.mk.eta, Prod.mk.eta, hc]

/-- The gluings after the bubble. -/
theorem gluing_complex (P : K.Pillow) (x : (K.Tet ⊕ Fin 2) × Fin 4) :
    P.complex.gluing x = (P.partner x).2 := by
  obtain ⟨-, -, -, h, hv⟩ := P.partner_spec x
  refine P.complex.gluing_unique (y := P.complex.mate x) (P.complex.gluing_apex x) ?_
    (fun b hb => (P.complex.vertex_gluing x b hb).1) fun b hb => ?_
  · rw [h, mate_complex]
  · rw [mate_complex]
    exact (hv b hb).1

/-- **The complex after a bubble** is the result of the bubble move at the same face. -/
theorem isIso_result (hK : IsGlued K) {P : K.Pillow} {Q : LinkedGluing.BubblePlace (linked K)}
    (ht : Q.tet = P.base) (h0 : Q.names 0 = P.σ 1) (h3 : Q.names 3 = P.σ 3) :
    open Classical in Q.result.IsIso (linked P.complex) := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, Q.names = P.σ * d := ⟨P.σ⁻¹ * Q.names, by simp⟩
  have hd0 : d 0 = 1 := P.σ.injective (by rw [← h0, hd]; rfl)
  have hd3 : d 3 = 3 := P.σ.injective (by rw [← h3, hd]; rfl)
  have hface : Q.face = (P.base, P.σ 3) := Prod.ext ht h3
  have h23 : swap (P.σ 0) (P.σ 2) (P.σ 3) = P.σ 3 := P.swap_three
  obtain ⟨e, he, he'⟩ : ∃ e : K.Tet ⊕ Fin 2 ≃ K.Tet ⊕ Fin 2, (∀ t, e (.inl t) = .inl t) ∧
      ∀ i, e (.inr i) = .inr (1 - i) :=
    ⟨Equiv.sumCongr (Equiv.refl _) (swap 0 1), fun _ => rfl, fun i => by fin_cases i <;> rfl⟩
  obtain ⟨π, hπ, hπ'⟩ : ∃ π : K.Tet ⊕ Fin 2 → Perm (Fin 4), (∀ t, π (.inl t) = 1) ∧
      ∀ i, π (.inr i) = P.order (1 - i) * d :=
    ⟨Sum.elim (fun _ => 1) fun i => P.order (1 - i) * d, fun _ => rfl, fun _ => rfl⟩
  have ho : P.order 0 = P.σ := rfl
  have ho' : P.order 1 = swap (P.σ 0) (P.σ 2) * P.σ := by
    simp [Pillow.order, mul_swap_eq_swap_mul]
  have hiso : ∀ f : (K.Tet ⊕ Fin 2) × Fin 4,
      (linked P.complex).1.partner (e f.1, π f.1 f.2) =
          (e (Q.result.1.partner f).1, π (Q.result.1.partner f).1 (Q.result.1.partner f).2) ∧
        (linked P.complex).1.vertexMap (e f.1, π f.1 f.2) =
          π (Q.result.1.partner f).1 * Q.result.1.vertexMap f * (π f.1)⁻¹ := by
    intro f
    have hp : ∀ x, (linked P.complex).1.partner x = (P.partner x).1 := mate_complex P
    have hm : ∀ x, (linked P.complex).1.vertexMap x = (P.partner x).2 := gluing_complex P
    rw [hp, hm]
    obtain ⟨t | i, a⟩ := f
    · have h1 : Q.result.1.partner (.inl t, a) = if (t, a) = (P.base, P.σ 3) then (.inr 0, 3)
          else if (t, a) = K.mate (P.base, P.σ 3) then (.inr 1, 3)
          else (.inl (K.mate (t, a)).1, (K.mate (t, a)).2) := by
        rw [← hface]
        rfl
      have h2 : Q.result.1.vertexMap (.inl t, a) = if (t, a) = (P.base, P.σ 3) then (P.σ * d)⁻¹
          else if (t, a) = K.mate (P.base, P.σ 3) then (P.σ * d)⁻¹ * K.gluing (t, a)
          else K.gluing (t, a) := by
        rw [← hface, ← hd]
        rfl
      have h3 : P.partner (.inl t, a) =
          if (t, a) = (P.base, P.σ 3) then ((.inr 1, P.σ 3), Equiv.swap (P.σ 0) (P.σ 2))
          else if (t, a) = K.mate (P.base, P.σ 3) then ((.inr 0, P.σ 3), K.gluing (t, a))
          else ((.inl (K.mate (t, a)).1, (K.mate (t, a)).2), K.gluing (t, a)) := rfl
      simp only [he, hπ, Perm.one_apply]
      rw [h1, h2, h3]
      split_ifs with h4 h5
      · simp [he', hπ', ho', hd3, h23, mul_assoc]
      · simp [he', hπ', ho, hd3, mul_assoc]
      · simp [he, hπ]
    · have h1 : Q.result.1.partner (.inr i, a) = if a ≠ 3 then (.inr (1 - i), a)
          else if i = 0 then (.inl P.base, P.σ 3)
          else (.inl (K.mate (P.base, P.σ 3)).1, (K.mate (P.base, P.σ 3)).2) := by
        rw [← hface, ← ht, ← h3]
        rfl
      have h2 : Q.result.1.vertexMap (.inr i, a) = if a ≠ 3 then 1 else if i = 0 then P.σ * d
          else K.gluing (P.base, P.σ 3) * (P.σ * d) := by
        rw [← hface, ← hd]
        rfl
      have h3 : ∀ j b, P.partner (.inr j, b) =
          if b = P.σ 3 then
            if j = 0 then ((.inl (K.mate (P.base, P.σ 3)).1, (K.mate (P.base, P.σ 3)).2),
              K.gluing (P.base, P.σ 3))
            else ((.inl P.base, P.σ 3), Equiv.swap (P.σ 0) (P.σ 2))
          else ((.inr (1 - j), Equiv.swap (P.σ 0) (P.σ 2) b), Equiv.swap (P.σ 0) (P.σ 2)) :=
        fun _ _ => rfl
      simp only [he', hπ']
      rw [h1, h2, h3]
      by_cases ha : a = 3
      · subst ha
        fin_cases i
        · simp [ho', hd3, h23, he, hπ, mul_assoc]
        · simp [ho, hd3, he, hπ, mul_assoc]
      · have hb : ∀ j, (P.order j * d) a ≠ P.σ 3 := fun j h =>
          ha (d.injective (((P.order j).injective (h.trans (P.order_three j).symm)).trans hd3.symm))
        simp only [hb, ha, if_neg, if_pos, ne_eq, not_false_eq_true, he', hπ']
        have hso : ∀ j, swap (P.σ 0) (P.σ 2) * P.order j = P.order (1 - j) := fun j =>
          Equiv.ext (P.swap_order j)
        refine ⟨Prod.ext rfl (P.swap_order _ _), ?_⟩
        rw [← hso (1 - i), mul_one, mul_assoc (swap _ _), mul_inv_cancel_right]
  refine ⟨e, π, hiso, fun t k l h => ?_⟩
  rw [edge_mem_link_iff]
  let N : K.Tet ⊕ Fin 2 → Fin 4 → Fin 4 → K.Edge ⊕ Fin 3 := fun t k l =>
    P.edge (e t) (π t k) (π t l)
  have hN : ∀ {t k l h t' k' l' h'}, Q.gluing.edge t k l h = Q.gluing.edge t' k' l' h' →
      N t k l = N t' k' l' := edge_eq_of_iso hiso
  have hl : ∀ t k l, N (.inl t) k l = .inl (K.edge t k l) := fun t k l => by
    simp [N, he, hπ, Pillow.edge]
  have hr : ∀ i k l, N (.inr i) k l = P.pairEdge (d k) (d l) := fun i k l => by
    simp [N, he', hπ', Pillow.edge]
  have h0 : ∀ i k l h, Q.gluing.edge (.inr i) k l h = Q.gluing.edge (.inr 0) k l h := by
    intro i k l h
    fin_cases i
    · rfl
    obtain ⟨c, hk, hl, hc⟩ := (by decide : ∀ k l : Fin 4, ∃ c, k ≠ c ∧ l ≠ c ∧ c ≠ 3) k l
    exact (edge_across Q.gluing (t := .inr 1) (ρ := 1) h hk hl (congrArg Prod.fst (if_pos hc))
      (if_pos hc)).symm
  have hold : ∀ k l, k ≠ 3 → l ≠ 3 → ∀ i h, Q.gluing.edge (.inr i) k l h =
      Q.gluing.edge (.inl P.base) (P.σ (d k)) (P.σ (d l))
        (P.σ.injective.ne (d.injective.ne h)) := by
    intro k l hk hl i h
    rw [h0]
    refine (edge_across Q.gluing (t := .inr 0) (ρ := P.σ * d) h hk hl ?_ ?_).symm
    · exact congrArg Sum.inl ht
    · exact hd
  have hd12 := (by decide : ∀ d : Perm (Fin 4), d 0 = 1 → d 3 = 3 →
    d 1 = 0 ∧ d 2 = 2 ∨ d 1 = 2 ∧ d 2 = 0) d hd0 hd3
  have hedge : K.edge Q.tet (Q.names 1) (Q.names 2) = K.edge P.base (P.σ 0) (P.σ 2) := by
    rw [ht, hd, Perm.mul_apply, Perm.mul_apply]
    rcases hd12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact K.edge_symm _ _ _
  have hnew : ∀ i l h, N (.inr i) 3 l = .inr 0 ∨ N (.inr i) 3 l = .inr 2 →
      Q.gluing.edge (.inr i) 3 l h ∈ Q.result.2 := by
    intro i l h hN
    rw [h0]
    simp only [hr, hd3, Pillow.pairEdge, if_pos, Sum.inr.injEq] at hN
    rcases (by decide : ∀ l : Fin 4, 3 ≠ l → l = 0 ∨ l = 1 ∨ l = 2) l h with rfl | rfl | rfl
    · exact absurd hN (by rw [hd0]; decide)
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  change ((∃ e ∈ K.link, e ≠ K.edge P.base (P.σ 0) (P.σ 2) ∧ N t k l = .inl e) ∨
    N t k l = .inr 0 ∨ N t k l = .inr 2) ↔ _
  constructor
  · rintro (⟨x, hx, hxe, hN'⟩ | hN')
    · obtain ⟨t', k', l', h', rfl, hE⟩ : ∃ t' k' l' h', K.edge t' k' l' = x ∧
          Q.gluing.edge (.inl t') k' l' h' = Q.gluing.edge t k l h := by
        rcases t with t | i
        · exact ⟨t, k, l, h, Sum.inl_injective ((hl _ _ _).symm.trans hN'), rfl⟩
        · rw [hr, Pillow.pairEdge] at hN'
          split_ifs at hN' with hk hl
          exact ⟨_, _, _, _, Sum.inl_injective hN', (hold k l (fun h => hk (by rw [h, hd3]))
            (fun h => hl (by rw [h, hd3])) i h).symm⟩
      exact .inl ⟨t', k', l', h', (edge_mem_link_iff K _ _ _ h').2 hx,
        fun h => hxe ((edge_eq_of_eq h).trans hedge), hE⟩
    · rcases t with t | i
      · simp [hl] at hN'
      by_cases hk : k = 3
      · subst hk
        exact hnew i l h hN'
      by_cases hl : l = 3
      · subst hl
        rw [show N (.inr i) k 3 = N (.inr i) 3 k from P.complex.edge_symm _ _ _] at hN'
        exact edge_comm Q.gluing (.inr i) 3 k (Ne.symm h) ▸ hnew i k (Ne.symm h) hN'
      · rw [hr, Pillow.pairEdge, if_neg fun h => hk (d.injective (h.trans hd3.symm)),
          if_neg fun h => hl (d.injective (h.trans hd3.symm))] at hN'
        simp at hN'
  · rintro (⟨t', k', l', h', hx, hxe, hx'⟩ | hx | hx)
    · refine .inl ⟨_, (edge_mem_link_iff K _ _ _ h').1 hx, fun h => hxe ?_,
        (hN hx').symm.trans (hl _ _ _)⟩
      exact hK.edge_eq _ _ _ _ _ _ _ _ (h.trans hedge.symm)
    · right
      rw [hN hx, hr, hd3]
      rcases hd12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, Pillow.pairEdge, Pillow.newIndex]
    · right
      rw [hN hx, hr, hd3]
      rcases hd12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h2, Pillow.pairEdge, Pillow.newIndex]

/-- Every face with an edge in the link is the place of a bubble. -/
theorem exists_pillow (Q : LinkedGluing.BubblePlace (linked K)) : ∃ P : K.Pillow,
    Q.tet = P.base ∧ Q.names 0 = P.σ 1 ∧ Q.names 3 = P.σ 3 := by
  have hl := (edge_mem_link_iff K _ _ _ _).1 Q.mem_link
  rcases Int.units_eq_one_or (Perm.sign Q.names) with h | h
  · exact ⟨(pillowEquiv K).symm ⟨Q, h⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨Q.tet, Q.names * swap 0 1, by simp [h], hl⟩, rfl, rfl, rfl⟩

/-- The larger complex of a bubble, where the move leads, as a gluing with a link. -/
def target {K' : TetComplex} (_ : K'.Bubble K) : LinkedGluing.Data K'.Tet :=
  linked K'

/-- **The bubble moves** on the linked gluing of a complex are those of its bubbles. -/
theorem isBubbleMove_iff (hK : IsGlued K) {σ : Type} (L : LinkedGluing.Data σ) :
    (linked K).IsBubbleMove L ↔ ∃ P : K.Pillow, (target P.bubble).IsIso L := by
  constructor
  · rintro ⟨Q, hQ⟩
    obtain ⟨P, h, h', h''⟩ := exists_pillow Q
    exact ⟨P, isIso_trans (isIso_symm (isIso_result hK h h' h'')) hQ⟩
  · rintro ⟨P, hP⟩
    exact ⟨(pillowEquiv K P).1, isIso_trans (isIso_result hK rfl rfl rfl) hP⟩

end Published3.Links.Pillows
