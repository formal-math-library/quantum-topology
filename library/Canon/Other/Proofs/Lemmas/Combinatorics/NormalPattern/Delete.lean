import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Rim
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Removing two neighbouring points of a pattern

When two points `a`, `b` are neighbours on their edge, deleting both and joining their other ends
in each triangle gives a pattern again. If some chain `g` on one tetrahedron has boundary `a + b`
and agrees at `a` and `b` in every triangle, the new pattern is acyclic as soon as the old one is:
this is the algebraic shape of pushing a surface across an edge.
-/

namespace Canon.TetraComplex

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- Two crossing numbers that vanish and share two neighbours, on either side of the same points,
add up to a third that vanishes. -/
theorem add_eq_zero_of_neighbours {A B C D X Y Z W : ZMod 2} (h₁ : A + X + C + Z = 0)
    (h₂ : B + Y + D + W = 0) (h₃ : A = B) (h₄ : C = D) :
    X + Y + Z + W = 0 ∧ Y + X + W + Z = 0 := by
  subst h₃ h₄
  revert A C X Y Z W
  decide

/-- The same with the neighbours in the second place. -/
theorem add_eq_zero_of_pair {A B C D X Y Z W : ZMod 2} (h₁ : A + C + X + Z = 0)
    (h₂ : B + D + Y + W = 0) (h₃ : A = B) (h₄ : C = D) :
    X + Z + Y + W = 0 ∧ Y + W + X + Z = 0 := by
  subst h₃ h₄
  revert A C X Y Z W
  decide

namespace Pattern

variable (P : K.Pattern)

/-- Two different points of one edge with no point between them. -/
structure IsAdjacent (a b : Finset V × ℤ) : Prop where
  mem_left : a ∈ P.pts
  mem_right : b ∈ P.pts
  fst_eq : a.1 = b.1
  ne : a ≠ b
  outside : ∀ z ∈ P.pts, z.1 = a.1 → z ≠ a → z ≠ b → (z.2 < a.2 ↔ z.2 < b.2)

/-- The other end once `a` and `b` are removed: an arc ending at one of them continues from the
other. -/
def deletePartner (a b : Finset V × ℤ) (F : Finset V) (x : Finset V × ℤ) : Finset V × ℤ :=
  if P.partner F x = a then P.partner F b else if P.partner F x = b then P.partner F a
  else P.partner F x

variable {P} {a b : Finset V × ℤ}

/-- Adjacency is symmetric. -/
theorem IsAdjacent.symm (h : P.IsAdjacent a b) : P.IsAdjacent b a :=
  ⟨h.mem_right, h.mem_left, h.fst_eq.symm, h.ne.symm,
    fun z hz he hb ha => (h.outside z hz (he.trans h.fst_eq.symm) ha hb).symm⟩

/-- Neighbours are on the same side of every other point of a rim. -/
theorem IsAdjacent.before_eq (h : P.IsAdjacent a b) {F : Finset V} {z : Finset V × ℤ}
    (ha : P.IsIncidence F a) (hz : P.IsIncidence F z) (hza : z ≠ a) (hzb : z ≠ b) :
    before F a z = before F b z := by
  obtain ⟨e, i⟩ := a
  obtain ⟨e', j⟩ := b
  obtain rfl : e = e' := h.fst_eq
  exact before_eq_of_adjacent (card_of_mem_triangles ha.1) ha.2.2 (P.card_fst ha.2.1) hz.2.2
    (P.card_fst hz.2.1) hza hzb fun he => h.outside z hz.2.1 he hza hzb

/-- The new other end of a remaining incidence is a remaining point of the same triangle. -/
theorem deletePartner_spec (h : P.IsAdjacent a b) {F : Finset V} {x : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hxa : x ≠ a) (hxb : x ≠ b) :
    P.IsIncidence F (P.deletePartner a b F x) ∧ P.deletePartner a b F x ≠ a ∧
      P.deletePartner a b F x ≠ b ∧ P.deletePartner a b F x ≠ x ∧
      P.deletePartner a b F (P.deletePartner a b F x) = x := by
  unfold deletePartner
  by_cases h₁ : P.partner F x = a
  · have ha : P.IsIncidence F a := h₁ ▸ hx.partner
    have hb : P.IsIncidence F b := ⟨ha.1, h.mem_right, h.fst_eq ▸ ha.2.2⟩
    have hax : P.partner F a = x := h₁ ▸ hx.partner_partner
    have n₁ : P.partner F b ≠ a := fun e => hxb (by rw [← hax, ← e, hb.partner_partner])
    have n₂ : P.partner F b ≠ x := fun e => h.ne (hb.partner_inj ha (e.trans hax.symm)).symm
    rw [if_pos h₁]
    refine ⟨hb.partner, n₁, hb.partner_ne, n₂, ?_⟩
    rw [hb.partner_partner, if_neg h.ne.symm, if_pos rfl, hax]
  · by_cases h₂ : P.partner F x = b
    · have hb : P.IsIncidence F b := h₂ ▸ hx.partner
      have ha : P.IsIncidence F a := ⟨hb.1, h.mem_left, h.fst_eq.symm ▸ hb.2.2⟩
      have hbx : P.partner F b = x := h₂ ▸ hx.partner_partner
      have n₁ : P.partner F a ≠ b := fun e => hxa (by rw [← hbx, ← e, ha.partner_partner])
      have n₂ : P.partner F a ≠ x := fun e => h.ne (hb.partner_inj ha (hbx.trans e.symm)).symm
      rw [if_neg h₁, if_pos h₂]
      exact ⟨ha.partner, ha.partner_ne, n₁, n₂, by rw [ha.partner_partner, if_pos rfl, hbx]⟩
    · rw [if_neg h₁, if_neg h₂]
      refine ⟨hx.partner, h₁, h₂, hx.partner_ne, ?_⟩
      rw [hx.partner_partner, if_neg hxa, if_neg hxb]

/-- A pattern with two neighbours on an edge removed. -/
def deletePair (h : P.IsAdjacent a b) : K.Pattern where
  pts := (P.pts.erase a).erase b
  partner := P.deletePartner a b
  mem_edges x hx := P.mem_edges x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
  partner_mem F hF x hx hxF := by
    simp only [Finset.mem_erase] at hx ⊢
    obtain ⟨h₁, h₂, h₃, -⟩ := deletePartner_spec h ⟨hF, hx.2.2, hxF⟩ hx.2.1 hx.1
    exact ⟨h₃, h₂, h₁.2.1⟩
  partner_subset F hF x hx hxF := by
    simp only [Finset.mem_erase] at hx
    exact (deletePartner_spec h ⟨hF, hx.2.2, hxF⟩ hx.2.1 hx.1).1.2.2
  partner_partner F hF x hx hxF := by
    simp only [Finset.mem_erase] at hx
    exact (deletePartner_spec h ⟨hF, hx.2.2, hxF⟩ hx.2.1 hx.1).2.2.2.2
  partner_ne F hF x hx hxF := by
    simp only [Finset.mem_erase] at hx
    exact (deletePartner_spec h ⟨hF, hx.2.2, hxF⟩ hx.2.1 hx.1).2.2.2.1
  noncrossing F hF x hx hxF z hz hzF hzx hzx' := by
    simp only [Finset.mem_erase] at hx hz
    obtain ⟨hxb, hxa, hxm⟩ := hx
    obtain ⟨hzb, hza, hzm⟩ := hz
    have hxi : P.IsIncidence F x := ⟨hF, hxm, hxF⟩
    have hzi : P.IsIncidence F z := ⟨hF, hzm, hzF⟩
    -- the crossing number of two new arcs is that of the old ones, and neighbours cancel
    have old : ∀ {p q : Finset V × ℤ}, P.IsIncidence F p → P.IsIncidence F q → q ≠ p →
        q ≠ P.partner F p → before F p q + before F (P.partner F p) q +
          before F p (P.partner F q) + before F (P.partner F p) (P.partner F q) = 0 :=
      fun hp hq h₁ h₂ => P.noncrossing F hF _ hp.2.1 hp.2.2 _ hq.2.1 hq.2.2 h₁ h₂
    obtain ⟨hyi, hya, hyb, -, hy'⟩ := deletePartner_spec h hxi hxa hxb
    obtain ⟨hwi, hwa, hwb, -, hw'⟩ := deletePartner_spec h hzi hza hzb
    generalize hy : P.deletePartner a b F x = y at hzx' hyi hya hyb hy' ⊢
    generalize hw : P.deletePartner a b F z = w at hwi hwa hwb hw' ⊢
    have hwx : w ≠ x := fun e => hzx' (by rw [← hy, ← e, hw'])
    have hwy : w ≠ y := fun e => hzx (by rw [← hw', e, hy'])
    have flip : ∀ u v : ZMod 2, u + v = 1 → u = v + 1 := by decide
    have sw : ∀ {p q : Finset V × ℤ}, P.IsIncidence F p → P.IsIncidence F q → p ≠ q →
        before F p q = before F q p + 1 := fun hp hq hne =>
      flip _ _ (before_add_before (card_of_mem_triangles hF) hp.2.2 (P.card_fst hp.2.1) hq.2.2
        (P.card_fst hq.2.1) hne)
    by_cases c₁ : P.partner F x = a ∨ P.partner F x = b
    · -- the first new arc runs through the removed neighbours
      obtain ⟨ha, hb⟩ : P.IsIncidence F a ∧ P.IsIncidence F b := by
        rcases c₁ with e | e
        · exact ⟨e ▸ hxi.partner, hF, h.mem_right, h.fst_eq ▸ (e ▸ hxi.partner).2.2⟩
        · exact ⟨⟨hF, h.mem_left, h.fst_eq.symm ▸ (e ▸ hxi.partner).2.2⟩, e ▸ hxi.partner⟩
      have hxy : (P.partner F a = x ∧ P.partner F b = y) ∨
          (P.partner F b = x ∧ P.partner F a = y) := by
        rcases c₁ with e | e
        · exact Or.inl ⟨e ▸ hxi.partner_partner, by rw [← hy, deletePartner, if_pos e]⟩
        · refine Or.inr ⟨e ▸ hxi.partner_partner, ?_⟩
          rw [← hy, deletePartner, if_neg (fun e' => h.ne (e'.symm.trans e)), if_pos e]
      have hzx₂ : z ≠ P.partner F a ∧ z ≠ P.partner F b := by
        rcases hxy with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', hzx, hzx']
      have hwx₂ : w ≠ P.partner F a ∧ w ≠ P.partner F b := by
        rcases hxy with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [e, e', hwx, hwy]
      have c₂ : P.partner F z ≠ a ∧ P.partner F z ≠ b :=
        ⟨fun e => hzx₂.1 (e ▸ hzi.partner_partner.symm),
          fun e => hzx₂.2 (e ▸ hzi.partner_partner.symm)⟩
      have hwz : P.partner F z = w := by rw [← hw, deletePartner, if_neg c₂.1, if_neg c₂.2]
      have e₁ := old ha hzi hza hzx₂.1
      have e₂ := old hb hzi hzb hzx₂.2
      rw [hwz] at e₁ e₂
      have e₃ := h.before_eq ha hzi hza hzb
      have e₄ := h.before_eq ha hwi hwa hwb
      rcases hxy with ⟨e, e'⟩ | ⟨e, e'⟩
      · rw [e] at e₁
        rw [e'] at e₂
        exact (add_eq_zero_of_neighbours e₁ e₂ e₃ e₄).1
      · rw [e] at e₂
        rw [e'] at e₁
        exact (add_eq_zero_of_neighbours e₁ e₂ e₃ e₄).2
    · rw [not_or] at c₁
      have hy₀ : P.partner F x = y := by rw [← hy, deletePartner, if_neg c₁.1, if_neg c₁.2]
      by_cases c₂ : P.partner F z = a ∨ P.partner F z = b
      · obtain ⟨ha, hb⟩ : P.IsIncidence F a ∧ P.IsIncidence F b := by
          rcases c₂ with e | e
          · exact ⟨e ▸ hzi.partner, hF, h.mem_right, h.fst_eq ▸ (e ▸ hzi.partner).2.2⟩
          · exact ⟨⟨hF, h.mem_left, h.fst_eq.symm ▸ (e ▸ hzi.partner).2.2⟩, e ▸ hzi.partner⟩
        have hzw : (P.partner F a = z ∧ P.partner F b = w) ∨
            (P.partner F b = z ∧ P.partner F a = w) := by
          rcases c₂ with e | e
          · exact Or.inl ⟨e ▸ hzi.partner_partner, by rw [← hw, deletePartner, if_pos e]⟩
          · refine Or.inr ⟨e ▸ hzi.partner_partner, ?_⟩
            rw [← hw, deletePartner, if_neg (fun e' => h.ne (e'.symm.trans e)), if_pos e]
        have e₁ := old hxi ha (fun e => hxa e.symm) (fun e => hya (by rw [← hy₀, ← e]))
        have e₂ := old hxi hb (fun e => hxb e.symm) (fun e => hyb (by rw [← hy₀, ← e]))
        rw [hy₀] at e₁ e₂
        have e₃ : before F x a = before F x b := by
          rw [sw hxi ha hxa, sw hxi hb hxb, h.before_eq ha hxi hxa hxb]
        have e₄ : before F y a = before F y b := by
          rw [sw hyi ha hya, sw hyi hb hyb, h.before_eq ha hyi hya hyb]
        rcases hzw with ⟨e, e'⟩ | ⟨e, e'⟩
        · rw [e] at e₁
          rw [e'] at e₂
          exact (add_eq_zero_of_pair e₁ e₂ e₃ e₄).1
        · rw [e] at e₂
          rw [e'] at e₁
          exact (add_eq_zero_of_pair e₁ e₂ e₃ e₄).2
      · rw [not_or] at c₂
        have hw₀ : P.partner F z = w := by rw [← hw, deletePartner, if_neg c₂.1, if_neg c₂.2]
        simpa [hy₀, hw₀] using old hxi hzi hzx (hy₀.symm ▸ hzx')

/-- Removing a pair lowers the weight by two. -/
theorem weight_deletePair (h : P.IsAdjacent a b) : (deletePair h).weight + 2 = P.weight := by
  have h₁ := Finset.card_erase_add_one h.mem_left
  have h₂ := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨h.ne.symm, h.mem_right⟩)
  simp only [weight, deletePair] at *
  omega

/-- Removing a pair changes the number of points on a set of edges by none or two. -/
theorem countOn_deletePair (h : P.IsAdjacent a b) (m : Finset (Finset V)) :
    (deletePair h).countOn m + (if a.1 ∈ m then 2 else 0) = P.countOn m := by
  simp only [countOn, deletePair, Finset.filter_erase]
  split_ifs with hm
  · have h₁ := Finset.card_erase_add_one (a := a) (s := {x ∈ P.pts | x.1 ∈ m})
      (by simp [h.mem_left, hm])
    have h₂ := Finset.card_erase_add_one (a := b) (s := {x ∈ P.pts | x.1 ∈ m}.erase a)
      (by simp [h.mem_right, h.ne.symm, ← h.fst_eq, hm])
    omega
  · rw [Finset.erase_eq_of_notMem (a := a) (by simp [hm]),
      Finset.erase_eq_of_notMem (a := b) (by simp [← h.fst_eq, hm])]
    rfl

variable (P) in
/-- Two neighbours can be removed without new homology: some chain on one tetrahedron has them as
its boundary and agrees at both in every triangle. -/
def IsRemovable (a b : Finset V × ℤ) : Prop :=
  ∃ s ∈ K.tetsAt a.1, ∃ g ∈ P.chains, (∀ F x, ¬ F ⊆ s → g F x = 0) ∧
    boundary (K := K) g = Pi.single a 1 + Pi.single b 1 ∧ ∀ F, g F a = g F b

/-- The pairing of a chain with a cycle in a tetrahedron: the cycle takes the same value at the
two ends of the chain. -/
theorem sum_mul_boundary_eq_zero {g z : Finset V → Finset V × ℤ → ZMod 2}
    (hg : g ∈ P.chains) (hz : z ∈ P.chains) :
    ∑ x ∈ P.pts, ∑ F ∈ K.trianglesAt x.1, g F x * z F x = 0 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun q _ => (⟨P.partner q.2 q.1, q.2⟩ :
    (_ : Finset V × ℤ) × Finset V)) ?_ ?_ ?_ ?_
  · rintro ⟨x, F⟩ hq
    rw [Finset.mem_sigma] at hq
    have hi := isIncidence_of_mem_trianglesAt hq.1 hq.2
    simp only [hg.2 F x hi, hz.2 F x hi]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨x, F⟩ hq -
    rw [Finset.mem_sigma] at hq
    simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_ne]
  · rintro ⟨x, F⟩ hq
    rw [Finset.mem_sigma] at hq ⊢
    have hi := (isIncidence_of_mem_trianglesAt hq.1 hq.2).partner
    exact ⟨hi.2.1, Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩⟩
  · rintro ⟨x, F⟩ hq
    rw [Finset.mem_sigma] at hq
    simp [(isIncidence_of_mem_trianglesAt hq.1 hq.2).partner_partner]

end Pattern

end Canon.TetraComplex
