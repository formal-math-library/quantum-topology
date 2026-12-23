import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Cocycle
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.ThreeTwo.Edges

/-!
# Rigid triangulations and 3-2 moves

A triangulation is rigid exactly if its height functions are constant on the tetrahedra.  On the
tetrahedra of a 3-2 move a height function comes from a function of the five points, so 3-2 moves
keep rigidity.

## Main results

* `OrderedTriangulation.isRigid_iff_forall_isHeight`
* `OrderedTriangulation.Shape.IsThreeTwoMove.isRigid_iff`
-/

open TuraevViro Finset

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X : OrderedTriangulation}

/-- A triangulation is rigid exactly if its integral height functions are constant on each
tetrahedron. -/
theorem isRigid_iff_forall_isHeight : X.IsRigid ↔
    ∀ h : X.Tet → Fin 4 → ℤ, X.IsHeight h → ∀ t i j, h t i = h t j := by
  refine ⟨fun hX h hh => hX.eq_of_isHeight_int hh, fun H g h0 hg => ?_⟩
  let h : X.Tet → Fin 4 → ℤ := fun t i =>
    if hi : 0 < i then g (X.edge t ⟨{0, i}, card_pair hi.ne⟩) else 0
  have key : ∀ t (a b : Fin 4) (hab : a < b),
      h t b - h t a = g (X.edge t ⟨{a, b}, card_pair hab.ne⟩) := fun t a b hab => by
    have hb : 0 < b := (Fin.zero_le a).trans_lt hab
    rcases (Fin.zero_le a).eq_or_lt with rfl | ha
    · simp only [h, dif_pos hb, lt_irrefl, dif_neg, not_false_eq_true, sub_zero]
    · simp only [h, dif_pos hb, dif_pos ha, ← hg t 0 a b ha hab, add_sub_cancel_left]
  have hh : X.IsHeight h := by
    have lt : ∀ s : X.Tet × Fin 4, ∀ j k : Fin 3, j < k →
        (h (X.partner s).1 ((X.partner s).2.succAbove k) -
          h (X.partner s).1 ((X.partner s).2.succAbove j) =
        h s.1 (s.2.succAbove k) - h s.1 (s.2.succAbove j)) ∧
        (X.partner s = s → h s.1 (s.2.succAbove k) = h s.1 (s.2.succAbove j)) := by
      intro s j k hjk
      have e1 := key s.1 _ _ (Fin.succAbove_lt_succAbove_iff (p := s.2).2 hjk)
      have e2 := key (X.partner s).1 _ _
        (Fin.succAbove_lt_succAbove_iff (p := (X.partner s).2).2 hjk)
      refine ⟨?_, fun hs => ?_⟩
      · by_cases hs : X.partner s = s
        · rw [hs]
        · rw [e1, e2]
          exact congrArg g (Quot.sound ⟨s.2, j, k, hs, rfl, rfl, rfl⟩).symm
      · rw [← sub_eq_zero, e1]
        exact h0 _ fun hint => hint s.1 s.2 _ hs (by simp [Fin.ne_succAbove s.2]) rfl
    intro s
    refine ⟨fun j k => ?_, fun hs j k => ?_⟩
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      · linarith [(lt s j k hjk).1]
      · rw [sub_self, sub_self]
      · exact (lt s k j hjk).1
    · rcases lt_trichotomy j k with hjk | rfl | hjk
      exacts [((lt s j k hjk).2 hs).symm, rfl, (lt s k j hjk).2 hs]
  funext e
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  obtain ⟨a, b, hab, hs⟩ : ∃ a b : Fin 4, a < b ∧ s.1 = {a, b} := by
    revert s
    decide
  have e := key t a b hab
  rw [H h hh t b a, sub_self] at e
  exact (congrArg (fun s => g (X.edge t s)) (Subtype.ext hs)).trans e.symm

end OrderedTriangulation

open OrderedTriangulation

variable {X Y : OrderedTriangulation} {B : X.BoundaryFace ≃ Y.BoundaryFace}

namespace ThreeTwoData

variable (D : ThreeTwoData X Y B)

/-- The differences of `h` and `k` on the tetrahedra of the move are those of the function `H` of
the five points, and they agree on the other tetrahedra. -/
def IsPotential (h : X.Tet → Fin 4 → ℤ) (k : Y.Tet → Fin 4 → ℤ) (H : Fin 5 → ℤ) : Prop :=
  (∀ r i j, h (D.u (.inl r)) i - h (D.u (.inl r)) j = H (r.1.succAbove i) - H (r.1.succAbove j)) ∧
    (∀ r i j, k (D.v (.inl r)) i - k (D.v (.inl r)) j =
      H (r.1.succAbove i) - H (r.1.succAbove j)) ∧
    ∀ o i j, h (D.u (.inr o)) i - h (D.u (.inr o)) j = k (D.v (.inr o)) i - k (D.v (.inr o)) j

variable {D} {h : X.Tet → Fin 4 → ℤ} {k : Y.Tet → Fin 4 → ℤ} {H : Fin 5 → ℤ}

theorem IsPotential.sub_eq (hH : D.IsPotential h k H) {s : X.Tet × Fin 4} {s' : Y.Tet × Fin 4}
    (hs : D.Corr s s') (i j : Fin 3) :
    h s.1 (s.2.succAbove i) - h s.1 (s.2.succAbove j) =
      k s'.1 (s'.2.succAbove i) - k s'.1 (s'.2.succAbove j) := by
  rcases (D.corr_iff _ _).1 hs with ⟨r, c, m, l, hm, hl, rfl, rfl⟩ | ⟨o, m, rfl, rfl⟩
  · rw [hH.1, hH.2.1, succAbove_succAbove_eq _ _ _ _ hm hl, succAbove_succAbove_eq _ _ _ _ hm hl]
  · exact hH.2.2 _ _ _

theorem IsPotential.isHeight_iff (hH : D.IsPotential h k H) : X.IsHeight h ↔ Y.IsHeight k := by
  have hne : ∀ {r r' : Fin 5} {m : Fin 4}, r.succAbove m = r' → r ≠ r' := fun hm e =>
    Fin.succAbove_ne _ _ (hm.trans e.symm)
  refine ⟨fun hh s' => ?_, fun hk s => ?_⟩
  · rcases D.corr_or_two s' with ⟨s, hs⟩ | ⟨c, c', m, l, hm, hl, rfl⟩
    · obtain ⟨h1, h2⟩ := D.corr_partner _ _ hs
      by_cases hp : X.partner s = s
      · refine ⟨fun i j => by rw [h1 hp], fun _ i j => ?_⟩
        rw [← sub_eq_zero, ← hH.sub_eq hs, (hh s).2 hp i j, sub_self]
      · refine ⟨fun i j => ?_, fun h' => ((h2 hp).1 h').elim⟩
        rw [← hH.sub_eq (h2 hp).2, ← hH.sub_eq hs, (hh s).1]
    · have hg := D.glue_two c c' m l hm hl
      refine ⟨fun i j => ?_, fun h' => ?_⟩
      · simp only [hg, hH.2.1, succAbove_succAbove_eq _ _ _ _ hm hl]
      · rw [hg] at h'
        have := congrArg Prod.fst h'
        simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at this
        exact (hne hm (congrArg Subtype.val this).symm).elim
  · rcases D.corr_or_three s with ⟨s', hs⟩ | ⟨r, r', m, l, hm, hl, rfl⟩
    · obtain ⟨h1, h2⟩ := D.corr_partner _ _ hs
      by_cases hp : X.partner s = s
      · refine ⟨fun i j => by rw [hp], fun _ i j => ?_⟩
        rw [← sub_eq_zero, hH.sub_eq hs, (hk s').2 (h1 hp) i j, sub_self]
      · refine ⟨fun i j => ?_, fun h' => (hp h').elim⟩
        rw [hH.sub_eq (h2 hp).2, hH.sub_eq hs, (hk s').1]
    · have hg := D.glue_three r r' m l hm hl
      refine ⟨fun i j => ?_, fun h' => ?_⟩
      · simp only [hg, hH.1, succAbove_succAbove_eq _ _ _ _ hm hl]
      · rw [hg] at h'
        have := congrArg Prod.fst h'
        simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq] at this
        exact (hne hm (congrArg Subtype.val this).symm).elim

end ThreeTwoData

/-- Functions on the vertices of tetrahedra on five points with equal differences on common sides
come from a function of the points. -/
theorem exists_eq_sub {P : Fin 5 → Prop} (f : {r // P r} → Fin 4 → ℤ) {z : Fin 5} (hz : ¬ P z)
    (hP : ∀ x, ∃ r, P r ∧ r ≠ x)
    (hf : ∀ (r r' : {r // P r}) (m l : Fin 4), r.1.succAbove m = r'.1 → r'.1.succAbove l = r.1 →
      ∀ i j : Fin 3, f r' (l.succAbove i) - f r' (l.succAbove j) =
        f r (m.succAbove i) - f r (m.succAbove j)) :
    ∃ H : Fin 5 → ℤ, ∀ r i j, f r i - f r j = H (r.1.succAbove i) - H (r.1.succAbove j) := by
  choose R hR hne using hP
  have key : ∀ (r r' : {r // P r}) (x : Fin 5), r.1 ≠ x → r'.1 ≠ x →
      f r (sidePos r x) - f r (sidePos r z) = f r' (sidePos r' x) - f r' (sidePos r' z) := by
    intro r r' x hx hx'
    rcases eq_or_ne r r' with rfl | hrr
    · rfl
    have h1 : r.1 ≠ r'.1 := fun e => hrr (Subtype.ext e)
    have h2 : r.1 ≠ z := fun e => hz (e ▸ r.2)
    have h3 : r'.1 ≠ z := fun e => hz (e ▸ r'.2)
    have pts : ∀ r r' x : Fin 5, r ≠ r' → r ≠ x → r' ≠ x → ∃ i : Fin 3,
        sidePos r x = (sidePos r r').succAbove i ∧ sidePos r' x = (sidePos r' r).succAbove i := by
      decide
    obtain ⟨i, hi, hi'⟩ := pts r r' x h1 hx hx'
    obtain ⟨j, hj, hj'⟩ := pts r r' z h1 h2 h3
    rw [hi, hi', hj, hj']
    exact (hf r r' _ _ (succAbove_sidePos h1) (succAbove_sidePos h1.symm) i j).symm
  refine ⟨fun x => f ⟨R x, hR x⟩ (sidePos (R x) x) - f ⟨R x, hR x⟩ (sidePos (R x) z),
    fun r i j => ?_⟩
  have e : ∀ i, f r i - f r (sidePos r z) = f ⟨R (r.1.succAbove i), hR _⟩
      (sidePos (R (r.1.succAbove i)) (r.1.succAbove i)) -
        f ⟨R (r.1.succAbove i), hR _⟩ (sidePos (R (r.1.succAbove i)) z) := fun i => by
    have := key r ⟨R (r.1.succAbove i), hR _⟩ (r.1.succAbove i) (Fin.succAbove_ne _ _).symm (hne _)
    rwa [sidePos_succAbove] at this
  simp only [← e]
  ring

/-- A 3-2 move keeps rigidity. -/
theorem OrderedTriangulation.Shape.IsThreeTwoMove.isRigid_iff {α : X.Shape} {β : Y.Shape}
    {ℓ ℓ' : ℝ} (h : α.IsThreeTwoMove β ℓ ℓ' B) : X.IsRigid ↔ Y.IsRigid := by
  obtain ⟨D, -⟩ := h.exists_data
  rw [isRigid_iff_forall_isHeight, isRigid_iff_forall_isHeight]
  have hpq := D.pq_lt
  constructor
  · intro HX k hk
    obtain ⟨H, hH⟩ := exists_eq_sub (fun c => k (D.v (.inl c))) (z := D.a)
      (fun hz => by have := D.mem_a; tauto) (fun x => by
        by_cases hx : x = D.p
        exacts [⟨D.q, Or.inr rfl, by rw [hx]; exact hpq.ne'⟩, ⟨D.p, Or.inl rfl, Ne.symm hx⟩])
      fun c c' m l hm hl i j => by
        have := (hk (D.v (.inl c), m)).1 i j
        rwa [D.glue_two c c' m l hm hl] at this
    let h : X.Tet → Fin 4 → ℤ := fun t i =>
      Sum.elim (fun r => H (r.1.succAbove i)) (fun o => k (D.v (.inr o)) i) (D.u.symm t)
    have hpot : D.IsPotential h k H := ⟨fun r i j => by simp [h], hH, fun o i j => by simp [h]⟩
    have hh := HX h (hpot.isHeight_iff.2 hk)
    have hc : ∀ x y, H x = H y := by
      have pts : ∀ p q x y : Fin 5, p < q → ∃ r i j, (r ≠ p ∧ r ≠ q) ∧ r.succAbove i = x ∧
          r.succAbove j = y := by decide
      intro x y
      obtain ⟨r, i, j, hr, rfl, rfl⟩ := pts _ _ x y hpq
      rw [← sub_eq_zero, ← hpot.1 ⟨r, hr⟩, hh _ i j, sub_self]
    intro t i j
    rw [← sub_eq_zero]
    obtain ⟨c | o, rfl⟩ := D.v.surjective t
    · rw [hpot.2.1, hc, sub_self]
    · rw [← hpot.2.2, hh _ i j, sub_self]
  · intro HY h hh
    obtain ⟨H, hH⟩ := exists_eq_sub (fun r => h (D.u (.inl r))) (z := D.p)
      (fun hz => hz.1 rfl) (fun x => by
        by_cases hx : x = D.a
        exacts [⟨D.a', D.mem_a', by rw [hx]; exact D.a_lt.ne'⟩, ⟨D.a, D.mem_a, Ne.symm hx⟩])
      fun r r' m l hm hl i j => by
        have := (hh (D.u (.inl r), m)).1 i j
        rwa [D.glue_three r r' m l hm hl] at this
    let k : Y.Tet → Fin 4 → ℤ := fun t i =>
      Sum.elim (fun r => H (r.1.succAbove i)) (fun o => h (D.u (.inr o)) i) (D.v.symm t)
    have hpot : D.IsPotential h k H := ⟨hH, fun r i j => by simp [k], fun o i j => by simp [k]⟩
    have hk := HY k (hpot.isHeight_iff.1 hh)
    have hc : ∀ x y, H x = H y := by
      have h1 : ∀ c, (c = D.p ∨ c = D.q) → ∀ x y, c ≠ x → c ≠ y → H x = H y := by
        intro c hc x y hx hy
        rw [← succAbove_sidePos hx, ← succAbove_sidePos hy, ← sub_eq_zero, ← hpot.2.1 ⟨c, hc⟩,
          hk _ _ (sidePos c y), sub_self]
      have h2 : ∀ x, H x = H D.a := fun x => by
        by_cases hx : x = D.p
        · exact h1 D.q (Or.inr rfl) _ _ (by rw [hx]; exact hpq.ne') D.mem_a.2.symm
        · exact h1 D.p (Or.inl rfl) _ _ (Ne.symm hx) D.mem_a.1.symm
      exact fun x y => (h2 x).trans (h2 y).symm
    intro t i j
    rw [← sub_eq_zero]
    obtain ⟨r | o, rfl⟩ := D.u.surjective t
    · rw [hpot.1, hc, sub_self]
    · rw [hpot.2.2, hk _ i j, sub_self]

end QuantumTeichmuller
