/-
Normal arcs on the boundary of one tetrahedron.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Quotient

/-!
# Normal arcs on the boundary of a tetrahedron

Numbers `A a b` of arcs in the face `a` at its corner `b` describe nested normal arcs, the arc
numbered `i` being the `i`th counted from its corner.  Two arcs in different faces may share an
end.  When the classes of an equivalence containing this relation are curves of the ten kinds,
their numbers of each kind are coordinates with the given arcs
(`NormalSurfaces.exists_coordinates_of_kinds`): curves of two middle kinds would cross.  A curve
that meets every edge at most once is of one of the seven disc kinds
(`NormalSurfaces.exists_coordinates_of_crossing_le_one`).

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

/-- An arc: its face, the corner that it cuts off and its number from that corner. -/
@[ext]
structure CornerArc (A : Fin 4 → Fin 4 → ℕ) where
  /-- The face. -/
  face : Fin 4
  /-- The corner. -/
  corner : Fin 4
  /-- The number, counted from the corner. -/
  index : ℕ
  /-- There is such an arc. -/
  index_lt : index < A face corner

namespace CornerArc

variable {A : Fin 4 → Fin 4 → ℕ}

instance : Finite (CornerArc A) :=
  Finite.of_injective (β := Σ p : Fin 4 × Fin 4, Fin (A p.1 p.2))
    (fun α => ⟨(α.face, α.corner), ⟨α.index, α.index_lt⟩⟩) fun α β h => by
      have h₁ := congrArg (fun z => z.1.1) h
      have h₂ := congrArg (fun z => z.1.2) h
      have h₃ := congrArg (fun z => z.2.val) h
      exact CornerArc.ext h₁ h₂ h₃

/-- The arc has an end on the edge between two corners. -/
def EndsOn (α : CornerArc A) (p q : Fin 4) : Prop :=
  p ≠ q ∧ α.face ≠ p ∧ α.face ≠ q ∧ (α.corner = p ∨ α.corner = q)

/-- The number, counted from the first corner of an edge, of the end there. -/
def indexFrom (α : CornerArc A) (p q : Fin 4) : ℕ :=
  if α.corner = p then α.index else A α.face p + A α.face q - 1 - α.index

/-- Every position on an edge of a face is the end of an arc in that face. -/
theorem exists_indexFrom_eq (A : Fin 4 → Fin 4 → ℕ) {a p q : Fin 4} (hpq : p ≠ q) (hp : a ≠ p)
    (hq : a ≠ q) {i : ℕ} (hi : i < A a p + A a q) :
    ∃ α : CornerArc A, α.face = a ∧ α.EndsOn p q ∧ α.indexFrom p q = i := by
  by_cases h : i < A a p
  · exact ⟨⟨a, p, i, h⟩, rfl, ⟨hpq, hp, hq, Or.inl rfl⟩, if_pos rfl⟩
  · refine ⟨⟨a, q, A a p + A a q - 1 - i, by omega⟩, rfl, ⟨hpq, hp, hq, Or.inr rfl⟩, ?_⟩
    simp only [indexFrom, if_neg hpq.symm]
    omega

/-- An end is one of the positions on its edge. -/
theorem indexFrom_lt {α : CornerArc A} {p q : Fin 4} (h : α.EndsOn p q) :
    α.indexFrom p q < A α.face p + A α.face q := by
  have hlt := α.index_lt
  obtain ⟨-, -, -, hc | hc⟩ := h <;> rw [hc] at hlt <;> unfold indexFrom <;> split_ifs <;> omega

/-- The end at the first corner precedes those at the second. -/
theorem indexFrom_lt_iff {α : CornerArc A} {p q : Fin 4} (h : α.EndsOn p q) :
    α.indexFrom p q < A α.face p ↔ α.corner = p := by
  have hlt := α.index_lt
  obtain ⟨hpq, -, -, hc | hc⟩ := h
  · rw [hc] at hlt
    simp [indexFrom, hc, hlt]
  · rw [hc] at hlt
    simp only [indexFrom, hc, hpq.symm, if_false, iff_false, not_lt]
    omega

/-- Two arcs of a face do not end at one position. -/
theorem eq_of_indexFrom {α β : CornerArc A} {p q : Fin 4} (hα : α.EndsOn p q)
    (hβ : β.EndsOn p q) (hf : α.face = β.face) (he : α.indexFrom p q = β.indexFrom p q) :
    α = β := by
  have h₁ := indexFrom_lt_iff hα
  have h₂ := indexFrom_lt_iff hβ
  rw [he, hf] at h₁
  have hαl := α.index_lt
  have hβl := β.index_lt
  have hc : α.corner = β.corner := by
    rcases hα.2.2.2 with hc | hc <;> rcases hβ.2.2.2 with hd | hd
    · exact hc.trans hd.symm
    · exact absurd (h₂.1 (h₁.2 hc)) fun e => hβ.1 (e.symm.trans hd)
    · exact absurd (h₁.1 (h₂.2 hd)) fun e => hα.1 (e.symm.trans hc)
    · exact hc.trans hd.symm
  refine CornerArc.ext hf hc ?_
  unfold indexFrom at he
  rw [hc, hf] at hαl
  rw [hc, hf] at he
  rcases hβ.2.2.2 with hd | hd
  · simpa [hd] using he
  · rw [hd] at hαl hβl he
    simp only [hβ.1.symm, if_false] at he
    omega

end CornerArc

open CornerArc

variable {A : Fin 4 → Fin 4 → ℕ}

/-- Either face at an edge has the same number of ends there. -/
def IsArcBalanced (A : Fin 4 → Fin 4 → ℕ) : Prop :=
  (∀ a, A a a = 0) ∧ ∀ p q c d : Fin 4, p ≠ q → c ≠ p → c ≠ q → d ≠ p → d ≠ q →
    A c p + A c q = A d p + A d q

/-- The relation contains the pairs of arcs with a common end. -/
def JoinsEnds (r : Setoid (CornerArc A)) : Prop :=
  ∀ (α β : CornerArc A) (p q : Fin 4), α.EndsOn p q → β.EndsOn p q →
    α.indexFrom p q = β.indexFrom p q → r α β

/-- The classes are curves of the kinds `K`. -/
def HaveKinds (r : Setoid (CornerArc A)) (K : CornerArc A → Fin 10) : Prop :=
  (∀ α β, r α β → K α = K β) ∧
    (∀ α a b, arcNumber (K α) a b = 1 ↔ ∃ β, r α β ∧ β.face = a ∧ β.corner = b) ∧
    ∀ α β, r α β → α.face = β.face → α.corner = β.corner → α = β

section Kinds

variable {r : Setoid (CornerArc A)} {K : CornerArc A → Fin 10}

/-- Across an edge which a curve crosses once, its arc is continued by the arc it has there. -/
theorem HaveKinds.indexFrom_eq (hK : HaveKinds r K) (hA : IsArcBalanced A) (hr : JoinsEnds r)
    {α β : CornerArc A} {p q : Fin 4} (hαβ : r α β) (hα : α.EndsOn p q) (hβ : β.EndsOn p q)
    (hne : ∀ γ : CornerArc A, r α γ → γ.face = β.face → γ.EndsOn p q → γ.corner = β.corner) :
    α.indexFrom p q = β.indexFrom p q := by
  obtain ⟨γ, hγf, hγe, hγi⟩ := exists_indexFrom_eq A hα.1 hβ.2.1 hβ.2.2.1
    (i := α.indexFrom p q)
    ((hA.2 p q α.face β.face hα.1 hα.2.1 hα.2.2.1 hβ.2.1 hβ.2.2.1) ▸ indexFrom_lt hα)
  have hαγ : r α γ := hr α γ p q hα hγe hγi.symm
  have := hK.2.2 γ β (Setoid.trans' r (Setoid.symm' r hαγ) hαβ) hγf (hne γ hαγ hγf hγe)
  rw [← this, hγi]

/-- Of two curves with arcs at the same corner, the one which cuts off that corner also in the
other face at an edge is the nearer. -/
theorem HaveKinds.index_lt_index (hK : HaveKinds r K) (hA : IsArcBalanced A) (hr : JoinsEnds r)
    {L M : CornerArc A} (hcorner : L.corner = M.corner) (hface : L.face = M.face)
    {e s : Fin 4} (hs : s ≠ M.corner) (hsf : s ≠ M.face) (he : e ≠ M.corner) (hes : e ≠ s)
    (hL : arcNumber (K L) e M.corner = 1) (hM : arcNumber (K M) e s = 1)
    (hM' : arcNumber (K M) e M.corner = 0) : L.index < M.index := by
  set p := M.corner with hp
  have hfp : M.face ≠ p := fun h => by
    have := M.index_lt
    rw [← hp, h, hA.1] at this
    exact absurd this (Nat.not_lt_zero _)
  obtain ⟨M', hMM', hM'f, hM'c⟩ := (hK.2.1 M e s).1 hM
  obtain ⟨L', hLL', hL'f, hL'c⟩ := (hK.2.1 L e p).1 hL
  have hMe : M.EndsOn p s := ⟨hs.symm, hfp, hsf.symm, Or.inl rfl⟩
  have hM'e : M'.EndsOn p s := ⟨hs.symm, hM'f ▸ he, hM'f ▸ hes, Or.inr hM'c⟩
  have hL'e : L'.EndsOn p s := ⟨hs.symm, hL'f ▸ he, hL'f ▸ hes, Or.inl hL'c⟩
  have h₁ : M.indexFrom p s = M'.indexFrom p s := by
    refine hK.indexFrom_eq hA hr hMM' hMe hM'e fun γ hγ hγf hγe => ?_
    rcases hγe.2.2.2 with hc | hc
    · exfalso
      rw [(hK.2.1 M e p).2 ⟨γ, hγ, hγf.trans hM'f, hc⟩] at hM'
      exact absurd hM' one_ne_zero
    · exact hc.trans hM'c.symm
  have h₂ : A e p ≤ M'.indexFrom p s := by
    rw [← hM'f]
    exact not_lt.1 fun h => hs ((indexFrom_lt_iff hM'e).1 h ▸ hM'c).symm
  have h₃ : L'.indexFrom p s < A e p := hL'f ▸ (indexFrom_lt_iff hL'e).2 hL'c
  have h₄ : M.indexFrom p s = M.index := if_pos rfl
  obtain ⟨γ, hγf, hγe, hγi⟩ := exists_indexFrom_eq A hs.symm hfp hsf.symm
    (i := L'.indexFrom p s)
    ((hA.2 p s L'.face M.face hs.symm hL'e.2.1 hL'e.2.2.1 hfp hsf.symm) ▸ indexFrom_lt hL'e)
  have hMlt : M.indexFrom p s < A M.face p := (indexFrom_lt_iff hMe).2 rfl
  have hγc : γ.corner = p := (indexFrom_lt_iff hγe).1 (by rw [hγf, hγi]; omega)
  have hLγ : r L γ := Setoid.trans' r hLL' (hr L' γ p s hL'e hγe hγi.symm)
  have hLγ' : L = γ := hK.2.2 L γ hLγ (hface.trans hγf.symm) (hcorner.trans hγc.symm)
  have : L.index = L'.indexFrom p s := by
    rw [← hγi, hLγ']
    exact (if_pos hγc).symm
  omega

/-- A piece of the kind `k` has an arc at the corner `p` in the face `c`, continued across the edge
`p q` by one at `q` in the face `d`, and none at `p` there. -/
def GoesFrom (k : Fin 10) (p q c d : Fin 4) : Prop :=
  arcNumber k c p = 1 ∧ arcNumber k d p = 0 ∧ arcNumber k d q = 1

instance (k : Fin 10) (p q c d : Fin 4) : Decidable (GoesFrom k p q c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- At the corner `p` of the face `c` an arc of the kind `l` is nearer than one of the kind `k`. -/
def IsNearer (l k : Fin 10) (p c : Fin 4) : Prop :=
  ∃ e s, s ≠ p ∧ s ≠ c ∧ e ≠ p ∧ e ≠ s ∧ arcNumber l e p = 1 ∧ arcNumber k e s = 1 ∧
    arcNumber k e p = 0

instance (l k : Fin 10) (p c : Fin 4) : Decidable (IsNearer l k p c) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- Five corners that span an edge `p q` with two faces `c`, `d` at it. -/
def IsEdgeSeat (p q c d : Fin 4) : Prop :=
  p ≠ q ∧ c ≠ p ∧ c ≠ q ∧ d ≠ p ∧ d ≠ q

instance (p q c d : Fin 4) : Decidable (IsEdgeSeat p q c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Where two different middle kinds, not both octagons, contradict each other. -/
theorem exists_conflicting_edge : ∀ k l : Fin 10, 4 ≤ k.val → k.val < 7 → 4 ≤ l.val → k ≠ l →
    ∃ p q c d : Fin 4, IsEdgeSeat p q c d ∧ GoesFrom k p q c d ∧
      (GoesFrom l p q d c ∨
        GoesFrom l p q c d ∧ IsNearer l k p c ∧ IsNearer l k q d) := by
  decide +kernel

/-- **A square and a curve of another middle kind do not occur together.** -/
theorem HaveKinds.not_square_and_middle (hK : HaveKinds r K) (hA : IsArcBalanced A)
    (hr : JoinsEnds r) {α β : CornerArc A} (h4 : 4 ≤ (K α).val) (h7 : (K α).val < 7)
    (hβ : 4 ≤ (K β).val) (hne : K α ≠ K β) : False := by
  -- An arc at `(c, p)` of a curve that crosses `pq` once is continued at `(d, q)`.
  have cont : ∀ {γ : CornerArc A} {p q c d : Fin 4}, p ≠ q → c ≠ p → c ≠ q → d ≠ p → d ≠ q →
      arcNumber (K γ) c p = 1 → arcNumber (K γ) d q = 1 → arcNumber (K γ) d p = 0 →
      ∃ ε δ : CornerArc A, r γ ε ∧ r γ δ ∧ ε.face = c ∧ ε.corner = p ∧ δ.face = d ∧
        δ.corner = q ∧ ε.index + δ.index + 1 = A d p + A d q := by
    intro γ p q c d hpq hcp hcq hdp hdq h₁ h₂ h₃
    obtain ⟨ε, hε, hεf, hεc⟩ := (hK.2.1 γ c p).1 h₁
    obtain ⟨δ, hδ, hδf, hδc⟩ := (hK.2.1 γ d q).1 h₂
    have hεe : ε.EndsOn p q := ⟨hpq, hεf ▸ hcp, hεf ▸ hcq, Or.inl hεc⟩
    have hδe : δ.EndsOn p q := ⟨hpq, hδf ▸ hdp, hδf ▸ hdq, Or.inr hδc⟩
    refine ⟨ε, δ, hε, hδ, hεf, hεc, hδf, hδc, ?_⟩
    have he := hK.indexFrom_eq hA hr (Setoid.trans' r (Setoid.symm' r hε) hδ) hεe hδe
      fun η hη hηf hηe => by
        rcases hηe.2.2.2 with hc | hc
        · rw [(hK.2.1 γ d p).2 ⟨η, Setoid.trans' r hε hη, hηf.trans hδf, hc⟩] at h₃
          exact absurd h₃ one_ne_zero
        · exact hc.trans hδc.symm
    have hδlt : δ.index < A d q := by simpa [hδf, hδc] using δ.index_lt
    simp only [indexFrom, hεc, hδc, hpq.symm, if_true, if_false, hδf] at he
    omega
  obtain ⟨p, q, c, d, ⟨hpq, hcp, hcq, hdp, hdq⟩, ⟨k₁, k₂, k₃⟩,
    ⟨l₃, l₁, l₂⟩ | ⟨⟨l₁, l₂, l₃⟩, ⟨e, s, hs⟩, e', s', hs'⟩⟩ :=
    exists_conflicting_edge _ _ h4 h7 hβ hne
  · obtain ⟨ε, δ, -, -, hεf, hεc, hδf, hδc, hsum⟩ := cont hpq hcp hcq hdp hdq k₁ k₃ k₂
    obtain ⟨ε', δ', -, -, hεf', hεc', hδf', hδc', hsum'⟩ :=
      cont hpq hdp hdq hcp hcq l₃ l₂ l₁
    have h₁ : ε.index < A c p := by simpa [hεf, hεc] using ε.index_lt
    have h₂ : δ.index < A d q := by simpa [hδf, hδc] using δ.index_lt
    have h₃ : ε'.index < A d p := by simpa [hεf', hεc'] using ε'.index_lt
    have h₄ : δ'.index < A c q := by simpa [hδf', hδc'] using δ'.index_lt
    have := hA.2 p q c d hpq hcp hcq hdp hdq
    omega
  · obtain ⟨ε, δ, hε, hδ, hεf, hεc, hδf, hδc, hsum⟩ := cont hpq hcp hcq hdp hdq k₁ k₃ k₂
    obtain ⟨ε', δ', hε', hδ', hεf', hεc', hδf', hδc', hsum'⟩ :=
      cont hpq hcp hcq hdp hdq l₁ l₃ l₂
    have h₁ : ε'.index < ε.index := hK.index_lt_index hA hr (hεc'.trans hεc.symm)
      (hεf'.trans hεf.symm) (e := e) (s := s) (hεc ▸ hs.1) (hεf ▸ hs.2.1) (hεc ▸ hs.2.2.1)
      hs.2.2.2.1 (by rw [hεc, ← hK.1 _ _ hε']; exact hs.2.2.2.2.1)
      (by rw [← hK.1 _ _ hε]; exact hs.2.2.2.2.2.1)
      (by rw [hεc, ← hK.1 _ _ hε]; exact hs.2.2.2.2.2.2)
    have h₂ : δ'.index < δ.index := hK.index_lt_index hA hr (hδc'.trans hδc.symm)
      (hδf'.trans hδf.symm) (e := e') (s := s') (hδc ▸ hs'.1) (hδf ▸ hs'.2.1) (hδc ▸ hs'.2.2.1)
      hs'.2.2.2.1 (by rw [hδc, ← hK.1 _ _ hδ']; exact hs'.2.2.2.2.1)
      (by rw [← hK.1 _ _ hδ]; exact hs'.2.2.2.2.2.1)
      (by rw [hδc, ← hK.1 _ _ hδ]; exact hs'.2.2.2.2.2.2)
    omega

/-- **The kinds give coordinates.**  When at most one class is an octagon, the numbers of the
classes of each kind are compatible coordinates with the given arcs. -/
theorem exists_coordinates_of_kinds (hK : HaveKinds r K) (hA : IsArcBalanced A) (hr : JoinsEnds r)
    (ho : ∀ α β, 7 ≤ (K α).val → 7 ≤ (K β).val → r α β) :
    ∃ x : Fin 10 → ℕ, (∀ a b, ∑ k, arcNumber k a b * x k = A a b) ∧
      (∀ k, 7 ≤ k.val → x k ≤ 1) ∧
      (∀ k l, IsMiddleType k → IsMiddleType l → k ≠ l → x k = 0 ∨ x l = 0) ∧
      (∀ k, x k ≠ 0 ↔ ∃ α, K α = k) ∧ Nat.card (Quotient r) = ∑ k, x k := by
  classical
  have := Fintype.ofFinite (CornerArc A)
  let kind : Quotient r → Fin 10 := Quotient.lift K hK.1
  let x : Fin 10 → ℕ := fun k => (Finset.univ.filter fun c => kind c = k).card
  have hmem : ∀ k, x k ≠ 0 → ∃ α, K α = k := fun k h => by
    obtain ⟨c, hc⟩ := Finset.card_ne_zero.1 h
    obtain ⟨α, rfl⟩ := Quotient.exists_rep c
    exact ⟨α, (Finset.mem_filter.1 hc).2⟩
  refine ⟨x, fun a b => ?_, fun k hk => ?_, fun k l hk hl hkl => ?_, fun k => ⟨hmem k, ?_⟩, ?_⟩
  · have hsum : ∑ k, arcNumber k a b * x k = ∑ c : Quotient r, arcNumber (kind c) a b := by
      rw [← Finset.sum_fiberwise Finset.univ kind fun c => arcNumber (kind c) a b]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl (g := fun _ => arcNumber k a b) fun c hc => by
        rw [(Finset.mem_filter.1 hc).2], Finset.sum_const, smul_eq_mul, mul_comm]
    have hone : ∑ c : Quotient r, arcNumber (kind c) a b =
        (Finset.univ.filter fun c => arcNumber (kind c) a b = 1).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := arcNumber_le_one (kind c) a b
      split_ifs <;> omega
    rw [hsum, hone]
    refine Eq.symm ((Finset.card_fin (A a b)).symm.trans ?_)
    refine Finset.card_bij (fun i _ => Quotient.mk r ⟨a, b, i.val, i.2⟩) (fun i _ => ?_)
      (fun i _ j _ h => ?_) fun c hc => ?_
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact (hK.2.1 ⟨a, b, i.val, i.2⟩ a b).2 ⟨_, Setoid.refl' r _, rfl, rfl⟩
    · exact Fin.ext (congrArg CornerArc.index (hK.2.2 _ _ (Quotient.exact h) rfl rfl))
    · obtain ⟨α, rfl⟩ := Quotient.exists_rep c
      obtain ⟨β, hαβ, hf, hc'⟩ := (hK.2.1 α a b).1 (Finset.mem_filter.1 hc).2
      exact ⟨⟨β.index, by simpa [hf, hc'] using β.index_lt⟩, Finset.mem_univ _,
        (Quotient.sound (Setoid.symm' r (by
          convert hαβ using 1
          exact CornerArc.ext hf.symm hc'.symm rfl)))⟩
  · refine Finset.card_le_one.2 fun c hc d hd => ?_
    obtain ⟨α, rfl⟩ := Quotient.exists_rep c
    obtain ⟨β, rfl⟩ := Quotient.exists_rep d
    have hα : K α = k := (Finset.mem_filter.1 hc).2
    have hβ : K β = k := (Finset.mem_filter.1 hd).2
    exact Quotient.sound (ho α β (hα ▸ hk) (hβ ▸ hk))
  · by_contra h
    push Not at h
    obtain ⟨α, rfl⟩ := hmem k h.1
    obtain ⟨β, rfl⟩ := hmem l h.2
    rcases lt_or_ge (K α).val 7 with h7 | h7
    · exact hK.not_square_and_middle hA hr hk h7 hl hkl
    rcases lt_or_ge (K β).val 7 with h7' | h7'
    · exact hK.not_square_and_middle hA hr hl h7' hk hkl.symm
    exact hkl (hK.1 _ _ (ho α β h7 h7'))
  · rintro ⟨α, rfl⟩
    exact Finset.card_ne_zero.2
      ⟨Quotient.mk r α, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  · rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := kind) (t := Finset.univ) fun c _ => Finset.mem_univ _]

end Kinds

/-- In every face the crossed edges are none or two. -/
def HasEvenFaces (S : Fin 4 → Fin 4 → Bool) : Prop :=
  ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    S b c = true → (S b d = true ↔ ¬ S c d = true)

instance (S : Fin 4 → Fin 4 → Bool) : Decidable (HasEvenFaces S) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- The crossed edges at the corners are those of the arcs of the kind `k`. -/
def HasArcsOfKind (S : Fin 4 → Fin 4 → Bool) (k : Fin 10) : Prop :=
  ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ((S b c = true ∧ S b d = true) ↔ arcNumber k a b = 1)

instance (S : Fin 4 → Fin 4 → Bool) (k : Fin 10) : Decidable (HasArcsOfKind S k) :=
  inferInstanceAs (Decidable (∀ _, _))

/-- A choice of edges of the tetrahedron as a symmetric table. -/
def edgeTable (u₁ u₂ u₃ v₁ v₂ w : Bool) : Fin 4 → Fin 4 → Bool :=
  ![![false, u₁, u₂, u₃], ![u₁, false, v₁, v₂], ![u₂, v₁, false, w], ![u₃, v₂, w, false]]

/-- The crossed edges of a curve that meets each edge at most once separate the corners as a
triangle or a square does. -/
theorem exists_disc_kind : ∀ u₁ u₂ u₃ v₁ v₂ w : Bool,
    HasEvenFaces (edgeTable u₁ u₂ u₃ v₁ v₂ w) → (u₁ || u₂ || u₃ || v₁ || v₂ || w) = true →
    ∃ k : Fin 10, k.val < 7 ∧ HasArcsOfKind (edgeTable u₁ u₂ u₃ v₁ v₂ w) k := by
  decide +kernel

/-- The classes meet every edge at most once. -/
def CrossesAtMostOnce (r : Setoid (CornerArc A)) : Prop :=
  ∀ (α β : CornerArc A) (p q : Fin 4), r α β → α.EndsOn p q → β.EndsOn p q →
    α.indexFrom p q = β.indexFrom p q

/-- Two corners other than two given ones. -/
theorem exists_otherCorners : ∀ a b : Fin 4, a ≠ b →
    ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  decide

/-- A class meeting each edge at most once has the arcs of one disc kind. -/
theorem exists_kind_of_crossesAtMostOnce (hA : IsArcBalanced A) {r : Setoid (CornerArc A)}
    (hr : JoinsEnds r) (h1 : CrossesAtMostOnce r) (α : CornerArc A) :
    ∃ k : Fin 10, k.val < 7 ∧
      ∀ a b, arcNumber k a b = 1 ↔ ∃ β, r α β ∧ β.face = a ∧ β.corner = b := by
  classical
  let S : Fin 4 → Fin 4 → Bool := fun p q => decide (∃ β, r α β ∧ β.EndsOn p q)
  have hSS : ∀ {p q}, S p q = true → S q p = true := fun {p q} h => by
    obtain ⟨β, hβ, h₁, h₂, h₃, h₄⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨β, hβ, h₁.symm, h₃, h₂, h₄.symm⟩
  have hsymm : ∀ p q, S p q = S q p := fun p q => Bool.eq_iff_iff.2 ⟨hSS, hSS⟩
  have hdiag : ∀ p, S p p = false := fun p =>
    decide_eq_false fun ⟨β, _, h, _⟩ => h rfl
  -- The end of the curve on an edge is the end of one of its arcs in either face there.
  have arc : ∀ {a b c : Fin 4}, a ≠ b → a ≠ c → b ≠ c → S b c = true →
      ∃! β, r α β ∧ β.face = a ∧ β.EndsOn b c := by
    intro a b c hab hac hbc h
    obtain ⟨γ, hγ, hγe⟩ := of_decide_eq_true h
    obtain ⟨β, hβf, hβe, hβi⟩ := exists_indexFrom_eq A hbc hab hac
      (i := γ.indexFrom b c)
      ((hA.2 b c γ.face a hbc hγe.2.1 hγe.2.2.1 hab hac) ▸ indexFrom_lt hγe)
    refine ⟨β, ⟨Setoid.trans' r hγ (hr γ β b c hγe hβe hβi.symm), hβf, hβe⟩, ?_⟩
    rintro β' ⟨hβ', hβ'f, hβ'e⟩
    refine eq_of_indexFrom hβ'e hβe (hβ'f.trans hβf.symm) ?_
    rw [hβi]
    exact h1 β' γ b c (Setoid.trans' r (Setoid.symm' r hβ') hγ) hβ'e hγe
  have corner : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ((∃ β, r α β ∧ β.face = a ∧ β.corner = b) ↔ S b c = true ∧ S b d = true) := by
    intro a b c d hab hac had hbc hbd hcd
    refine ⟨fun ⟨β, hβ, hf, hc⟩ => ⟨decide_eq_true ⟨β, hβ, hbc, hf ▸ hab, hf ▸ hac, .inl hc⟩,
      decide_eq_true ⟨β, hβ, hbd, hf ▸ hab, hf ▸ had, .inl hc⟩⟩, fun ⟨hc, hd⟩ => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨β, ⟨hβ, hf, hβe⟩, -⟩ := arc hab hac hbc hc
    obtain ⟨γ, ⟨hγ, hf', hγe⟩, -⟩ := arc hab had hbd hd
    have hβc : β.corner = c := hβe.2.2.2.resolve_left (hne β hβ hf)
    have hγc : γ.corner = d := hγe.2.2.2.resolve_left (hne γ hγ hf')
    have hSc : S c d = true := decide_eq_true ⟨β, hβ, hcd, hf ▸ hac, hf ▸ had, .inl hβc⟩
    exact hcd (hβc.symm.trans ((congrArg CornerArc.corner ((arc hac had hcd hSc).unique
      ⟨hβ, hf, hcd, hf ▸ hac, hf ▸ had, .inl hβc⟩
      ⟨hγ, hf', hcd, hf' ▸ hac, hf' ▸ had, .inr hγc⟩)).trans hγc))
  have hform : S = edgeTable (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) := by
    funext p q
    fin_cases p <;> fin_cases q <;> first | exact hdiag _ | rfl | exact hsymm _ _
  have key := exists_disc_kind (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3)
  rw [← hform] at key
  obtain ⟨k, hk7, hk⟩ := key
    (fun a b c d hab hac had hbc hbd hcd h => by
      obtain ⟨β, ⟨hβ, hf, hβe⟩, hu⟩ := arc hab hac hbc h
      constructor
      · intro hd hd'
        obtain ⟨β₁, hr₁, hf₁, hc₁⟩ := (corner hab hac had hbc hbd hcd).2 ⟨h, hd⟩
        obtain ⟨β₂, hr₂, hf₂, hc₂⟩ :=
          (corner hac hab had hbc.symm hcd hbd).2 ⟨(hsymm c b).trans h, hd'⟩
        have e₁ := hu β₁ ⟨hr₁, hf₁, hbc, hf₁ ▸ hab, hf₁ ▸ hac, .inl hc₁⟩
        have e₂ := hu β₂ ⟨hr₂, hf₂, hbc, hf₂ ▸ hab, hf₂ ▸ hac, .inr hc₂⟩
        exact hbc (hc₁.symm.trans ((congrArg CornerArc.corner (e₁.trans e₂.symm)).trans hc₂))
      · intro hd'
        rcases hβe.2.2.2 with hc | hc
        · exact decide_eq_true ⟨β, hβ, hbd, hf ▸ hab, hf ▸ had, .inl hc⟩
        · exact absurd (decide_eq_true ⟨β, hβ, hcd, hf ▸ hac, hf ▸ had, .inl hc⟩) hd')
    (by
      have hab : α.face ≠ α.corner := fun h => by
        have := α.index_lt
        rw [← h, hA.1] at this
        exact absurd this (Nat.not_lt_zero _)
      obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := exists_otherCorners _ _ hab
      have hS : S α.corner c = true :=
        decide_eq_true ⟨α, Setoid.refl' r α, hbc, hab, hac, .inl rfl⟩
      by_contra h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
      obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
      have : ∀ p q : Fin 4, S p q = false := fun p q => by
        fin_cases p <;> fin_cases q <;>
          first
            | exact hdiag _
            | assumption
            | (rw [hsymm]; assumption)
      rw [this] at hS
      exact Bool.false_ne_true hS)
  refine ⟨k, hk7, fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab
    refine iff_of_false (by simp [arcNumber]) ?_
    rintro ⟨β, -, hf, hc⟩
    have := β.index_lt
    rw [hf, hc, hA.1] at this
    exact absurd this (Nat.not_lt_zero _)
  obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := exists_otherCorners a b hab
  exact ((corner hab hac had hbc hbd hcd).trans (hk a b c d hab hac had hbc hbd hcd)).symm

/-- **Curves that meet each edge at most once are triangles and squares of one type.**  Their
numbers of each type are compatible coordinates with the given arcs. -/
theorem exists_coordinates_of_crossing_le_one (hA : IsArcBalanced A)
    {r : Setoid (CornerArc A)} (hr : JoinsEnds r) (h1 : CrossesAtMostOnce r) :
    ∃ x : Fin 10 → ℕ, (∀ a b, ∑ k, arcNumber k a b * x k = A a b) ∧
      (∀ k, 7 ≤ k.val → x k = 0) ∧
      (∀ k l, IsMiddleType k → IsMiddleType l → k ≠ l → x k = 0 ∨ x l = 0) ∧
      Nat.card (Quotient r) = ∑ k, x k := by
  choose K hK7 hK using exists_kind_of_crossesAtMostOnce hA hr h1
  have hsame : ∀ k l : Fin 10, k.val < 7 → l.val < 7 →
      (∀ a b, arcNumber k a b = 1 ↔ arcNumber l a b = 1) → k = l := by decide +kernel
  have hkinds : HaveKinds r K := by
    refine ⟨fun α β h => hsame _ _ (hK7 α) (hK7 β) fun a b => ?_, hK, fun α β h hf hc => ?_⟩
    · rw [hK, hK]
      exact ⟨fun ⟨γ, hγ, h'⟩ => ⟨γ, Setoid.trans' r (Setoid.symm' r h) hγ, h'⟩,
        fun ⟨γ, hγ, h'⟩ => ⟨γ, Setoid.trans' r h hγ, h'⟩⟩
    · have hab : α.face ≠ α.corner := fun e => by
        have := α.index_lt
        rw [← e, hA.1] at this
        exact absurd this (Nat.not_lt_zero _)
      obtain ⟨c, d, hac, had, hbc, hbd, hcd⟩ := exists_otherCorners _ _ hab
      have he : α.EndsOn α.corner c := ⟨hbc, hab, hac, .inl rfl⟩
      have he' : β.EndsOn α.corner c := ⟨hbc, hf ▸ hab, hf ▸ hac, .inl hc.symm⟩
      exact eq_of_indexFrom he he' hf (h1 α β _ _ h he he')
  obtain ⟨x, hx, -, hxc, hxm, hcard⟩ := exists_coordinates_of_kinds hkinds hA hr
    fun α _ h => absurd (hK7 α) (not_lt.2 h)
  refine ⟨x, hx, fun k hk => ?_, hxc, hcard⟩
  by_contra h
  obtain ⟨α, rfl⟩ := (hxm k).1 h
  exact absurd (hK7 α) (not_lt.2 hk)

end NormalSurfaces
