import Canon.Lemmas.Subfactor.ADE.CupTransfer

/-!
# Flat functions with a prescribed highest profile

Let `o` be a vertex of a graph with a height `ht`, `0` only at `o`, changing by one along each
edge, and injective below a height `k`. For every closed walk `w` at `o` of length `2 j ≤ 2 k`
there is a flat function, made by inserting cups, that vanishes on the closed walks at `o` whose
heights are not below those of `w` and is positive on those with the heights of `w`
(`Subfactor.StringGraph.EpsilonData.exists_isFlatFun_profile`).
-/

namespace Subfactor

namespace StringGraph

variable {K : StringGraph}

/-- The function vanishes on the walks that do not end where they start. -/
def IsClosedFun (F : List K.V → ℂ) : Prop :=
  ∀ a p, (a :: p).getLast (List.cons_ne_nil a p) ≠ a → F (a :: p) = 0

/-- The value of an inserted cup at a split list. -/
theorem cupIns_apply : ∀ (l : List K.V) (F : List K.V → ℂ) (c x y : K.V) (q : List K.V),
    K.cupIns l.length F (l ++ c :: x :: y :: q) =
      if c = y then ((Real.sqrt (K.μ x / K.μ c) : ℝ) : ℂ) * F (l ++ c :: q) else 0
  | [], _, _, _, _, _ => rfl
  | _ :: l, F, c, x, y, q => cupIns_apply l (fun r => F (_ :: r)) c x y q

/-- A list with at least three entries after the first `i` splits there. -/
theorem exists_eq_append : ∀ (i : ℕ) (w : List K.V), i + 3 ≤ w.length →
    ∃ l c x y q, w = l ++ c :: x :: y :: q ∧ l.length = i
  | 0, c :: x :: y :: q, _ => ⟨[], c, x, y, q, rfl, rfl⟩
  | 0, [], h => by simp at h
  | 0, [_], h => by simp at h
  | 0, [_, _], h => by simp at h
  | i + 1, [], h => by simp at h
  | i + 1, a :: w, h => by
    simp only [List.length_cons] at h
    obtain ⟨l, c, x, y, q, rfl, rfl⟩ := exists_eq_append i w (by omega)
    exact ⟨a :: l, c, x, y, q, rfl, rfl⟩

/-- An inserted cup keeps the property of vanishing on the walks that are not closed. -/
theorem IsClosedFun.cupIns {F : List K.V → ℂ} (hF : IsClosedFun F) (i : ℕ) :
    IsClosedFun (K.cupIns i F) := by
  intro a p h
  by_cases hl : i + 3 ≤ (a :: p).length
  · obtain ⟨l, c, x, y, q, hw, rfl⟩ := exists_eq_append i (a :: p) hl
    rw [hw, cupIns_apply]
    split_ifs with hcy
    · subst hcy
      obtain ⟨b, r, hr⟩ := List.exists_cons_of_ne_nil (l := l ++ c :: q) (by simp)
      rw [hr, hF b r, mul_zero]
      intro hb
      apply h
      have e1 : (a :: p).getLast? = (b :: r).getLast? := by
        rw [hw, ← hr]
        cases q <;> simp [List.getLast?_cons_cons, List.getLast?_append]
      have e2 : (a :: p).head? = (b :: r).head? := by
        rw [hw, ← hr]
        cases l <;> simp
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some_inj, hb] at e1
      exact e1.trans (Option.some_inj.mp e2).symm
    · rfl
  · clear h hF
    generalize a :: p = w at hl ⊢
    induction i generalizing F w with
    | zero =>
      match w, hl with
      | [], _ => rfl
      | [_], _ => rfl
      | [_, _], _ => rfl
      | _ :: _ :: _ :: _, h => simp at h
    | succ i ih =>
      match w, hl with
      | [], _ => rfl
      | _ :: w, h => exact ih w (by simp at h ⊢; omega)

/-- A height along the edges: `0` only at `o`, changing by one along an edge, injective below
`k`. -/
structure HeightData (K : StringGraph) (o : K.V) (k : ℕ) where
  /-- The height. -/
  ht : K.V → ℕ
  /-- It is `0` only at `o`. -/
  eq_zero_iff : ∀ v, ht v = 0 ↔ v = o
  /-- It changes by one along an edge. -/
  step : ∀ {a b}, K.adj a b → ht b = ht a + 1 ∨ ht a = ht b + 1
  /-- It is injective below `k`. -/
  inj : ∀ {a b}, ht a = ht b → ht a < k → a = b

namespace HeightData

variable {o : K.V} {k : ℕ} (D : HeightData K o k)

/-- The heights at the end of a walk are bounded by the number of steps. -/
theorem ht_le_add : ∀ (l : List K.V) (x : K.V) (r : List K.V), List.IsChain K.adj (l ++ x :: r) →
    D.ht x ≤ D.ht ((l ++ x :: r).head (by simp)) + l.length ∧
      D.ht x ≤ D.ht ((l ++ x :: r).getLast (by simp)) + r.length
  | [], x, [], _ => by simp
  | [], x, b :: r, h => by
    have := (ht_le_add [] b r (List.isChain_cons_cons.mp h).2).2
    have hs := D.step (List.isChain_cons_cons.mp h).1
    simp only [List.nil_append, List.getLast_cons (List.cons_ne_nil b r), List.length_cons,
      List.head_cons, List.length_nil] at this ⊢
    omega
  | a :: l, x, r, h => by
    obtain ⟨b, m, hm⟩ := List.exists_cons_of_ne_nil (l := l ++ x :: r) (by simp)
    rw [List.cons_append, hm, List.isChain_cons_cons, ← hm] at h
    obtain ⟨h1, h2⟩ := ht_le_add l x r h.2
    have hs := D.step h.1
    simp only [hm, List.head_cons] at h1
    simp only [List.cons_append, List.head_cons, List.length_cons,
      List.getLast_cons (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil x r))]
    omega

/-- A walk that first rises and ends no higher than it starts has a peak. -/
theorem exists_peak : ∀ (p : List K.V) (a b : K.V), List.IsChain K.adj (a :: b :: p) →
    D.ht b = D.ht a + 1 → D.ht ((b :: p).getLast (by simp)) ≤ D.ht a →
    ∃ l c x y q, a :: b :: p = l ++ c :: x :: y :: q ∧ D.ht x = D.ht c + 1 ∧
      D.ht x = D.ht y + 1
  | [], a, b, _, h1, h2 => by simp at h2; omega
  | e :: p, a, b, hw, h1, h2 => by
    simp only [List.isChain_cons_cons] at hw
    rcases D.step hw.2.1 with h | h
    · obtain ⟨l, c, x, y, q, hl, hx, hy⟩ := exists_peak p b e
        (List.isChain_cons_cons.mpr hw.2) h
        (by rw [List.getLast_cons (List.cons_ne_nil e p)] at h2; omega)
      exact ⟨a :: l, c, x, y, q, by rw [List.cons_append, ← hl], hx, hy⟩
    · exact ⟨[], a, b, e, p, rfl, h1, h⟩

/-- Comparison of the profiles, with an entry pair inserted. -/
theorem forall₂_insert {R : K.V → K.V → Prop} : ∀ (l' l : List K.V) {c c' x x' : K.V}
    {q q' : List K.V}, l'.length = l.length → List.Forall₂ R (l' ++ c' :: q') (l ++ c :: q) →
    (R c' c → R x' x) → List.Forall₂ R (l' ++ c' :: x' :: c' :: q') (l ++ c :: x :: c :: q)
  | [], [], c, c', x, x', q, q', _, h, hx => by
    rcases h with _ | ⟨h1, h2⟩
    exact .cons h1 (.cons (hx h1) (.cons h1 h2))
  | [], _ :: _, _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, h, _, _ => by simp at h
  | _ :: l', _ :: l, _, _, _, _, _, _, hl, h, hx => by
    rcases h with _ | ⟨h1, h2⟩
    exact .cons h1 (forall₂_insert l' l (by simpa using hl) h2 hx)

/-- The entry at a split of two comparable lists. -/
theorem map_eq_append {f : K.V → ℕ} : ∀ (l' l : List K.V) {c c' x x' y y' : K.V}
    {q q' : List K.V}, l'.length = l.length →
    (l' ++ c' :: x' :: y' :: q').map f = (l ++ c :: x :: y :: q).map f →
    f c' = f c ∧ f y' = f y ∧ f x' = f x ∧ (l' ++ c' :: q').map f = (l ++ c :: q).map f
  | [], [], c, c', x, x', y, y', q, q', _, h => by
    simp only [List.nil_append, List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨h.1, h.2.2.1, h.2.1, h.1, h.2.2.2⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, _, _, _, h, _ => by simp at h
  | _ :: l', _ :: l, _, _, _, _, _, _, _, _, hl, h => by
    simp only [List.cons_append, List.map_cons, List.cons.injEq] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := map_eq_append l' l (by simpa using hl) h.2
    exact ⟨h1, h2, h3, h.1, h4⟩

end HeightData

/-- A list is a closed walk at `o` of length `n`. -/
def IsWalkAt (K : StringGraph) (o : K.V) (n : ℕ) (w : List K.V) : Prop :=
  w.length = n + 1 ∧ List.IsChain K.adj w ∧ w.head? = some o ∧ w.getLast? = some o

/-- Removing a cup from a closed walk at `o` leaves one. -/
theorem IsWalkAt.remove {o : K.V} {n : ℕ} {l : List K.V} {c x : K.V} {q : List K.V}
    (h : IsWalkAt K o (n + 2) (l ++ c :: x :: c :: q)) : IsWalkAt K o n (l ++ c :: q) := by
  obtain ⟨hl, hw, hh, ht⟩ := h
  refine ⟨by simp at hl ⊢; omega, ?_, ?_, ?_⟩
  · rw [List.isChain_append] at hw ⊢
    simp only [List.isChain_cons_cons] at hw
    exact ⟨hw.1, hw.2.1.2.2, by simpa using hw.2.2⟩
  · cases l <;> simpa using hh
  · cases q <;> simpa [List.getLast?_append, List.getLast?_cons_cons] using ht

namespace EpsilonData

variable (d : EpsilonData K) {o : K.V} {k : ℕ} (D : HeightData K o k)

/-- **A flat function with a prescribed highest profile.** -/
theorem exists_isFlatFun_profile : ∀ j, j ≤ k → ∀ w, IsWalkAt K o (2 * j) w →
    ∃ F, K.IsFlatFun d.ε (2 * j) F ∧ IsClosedFun F ∧ ∀ w', IsWalkAt K o (2 * j) w' →
      (F w' ≠ 0 → List.Forall₂ (fun a b => D.ht a ≤ D.ht b) w' w) ∧
        (w'.map D.ht = w.map D.ht → ∃ r : ℝ, 0 < r ∧ F w' = (r : ℂ))
  | 0, _, w, hw => by
    refine ⟨fun l => if l.head? = l.getLast? then 1 else 0, ?_, ?_, ?_⟩
    · intro a c p hp _ _
      rw [List.length_eq_zero_iff.mp hp, transfer]
      simp
    · intro a p h
      refine if_neg fun he => h ?_
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a p)] at he
      exact (Option.some_inj.mp he).symm
    · intro w' hw'
      match w, hw, w', hw' with
      | [a], hw, [b], hw' =>
        have ha : a = o := by simpa using hw.2.2.1
        have hb : b = o := by simpa using hw'.2.2.1
        subst ha hb
        exact ⟨fun _ => .cons le_rfl .nil, fun _ => ⟨1, one_pos, by simp⟩⟩
      | [], hw, _, _ => exact absurd hw.1 (by simp)
      | _ :: _ :: _, hw, _, _ => exact absurd hw.1 (by simp)
      | _, _, [], hw' => exact absurd hw'.1 (by simp)
      | _, _, _ :: _ :: _, hw' => exact absurd hw'.1 (by simp)
  | j + 1, hj, w, hw => by
    obtain ⟨l, c, x, q, rfl, hx, hck⟩ : ∃ l c x q, w = l ++ c :: x :: c :: q ∧
        D.ht x = D.ht c + 1 ∧ D.ht c < k := by
      obtain ⟨hl, hch, hh, ht⟩ := hw
      match w, hl, hch, hh, ht with
      | [], hl, _, _, _ => simp at hl
      | [_], hl, _, _, _ => simp at hl
      | a :: b :: p, hl, hch, hh, ht =>
        have ha : a = o := by simpa using hh
        have hlast : (b :: p).getLast (List.cons_ne_nil _ _) = o := by
          rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ht
          exact Option.some_inj.mp ht
        have h0 : D.ht o = 0 := (D.eq_zero_iff o).mpr rfl
        obtain ⟨l, c, x, y, q, he, hx, hy⟩ := D.exists_peak p a b hch (by
          have := D.step (List.isChain_cons_cons.mp hch).1
          rw [ha, h0] at this ⊢
          omega) (by rw [hlast, h0]; exact Nat.zero_le _)
        have hch' : List.IsChain K.adj ((l ++ [c]) ++ x :: y :: q) := by simpa [← he] using hch
        obtain ⟨h1, h2⟩ := D.ht_le_add (l ++ [c]) x (y :: q) hch'
        have e1 : ((l ++ [c]) ++ x :: y :: q).head (by simp) = o := by
          simp only [List.append_assoc, List.singleton_append]
          simp only [← he, List.head_cons, ha]
        have e2 : ((l ++ [c]) ++ x :: y :: q).getLast (by simp) = o := by
          simp only [List.append_assoc, List.singleton_append]
          simp only [← he, List.getLast_cons (List.cons_ne_nil b p), hlast]
        rw [e1, h0] at h1
        rw [e2, h0] at h2
        have hlen := congrArg List.length he
        simp at hl hlen h1 h2
        have hck : D.ht c < k := by omega
        exact ⟨l, c, x, q, by rw [he, D.inj (hx.symm.trans hy |> Nat.succ_injective) hck], hx, hck⟩
    obtain ⟨F, hF, hFc, hFv⟩ := exists_isFlatFun_profile j (by omega) (l ++ c :: q) (IsWalkAt.remove
      (show IsWalkAt K o (2 * j + 2) (l ++ c :: x :: c :: q) from hw))
    have hlen : l.length ≤ 2 * j := by have := hw.1; simp at this; omega
    refine ⟨K.cupIns l.length F, d.isFlatFun_cupIns hlen hF, hFc.cupIns _, fun w' hw' => ?_⟩
    obtain ⟨l', c', x', y', q', rfl, hl'⟩ := exists_eq_append l.length w'
      (by have := hw'.1; omega)
    rw [← hl', cupIns_apply]
    have hstep : K.adj c' x' := by
      have := hw'.2.1
      rw [List.isChain_append] at this
      simp only [List.isChain_cons_cons] at this
      exact this.2.1.1
    constructor
    · intro h
      split_ifs at h with hcy
      swap
      · exact absurd rfl h
      subst hcy
      refine HeightData.forall₂_insert l' l hl'
        ((hFv _ (IsWalkAt.remove (show IsWalkAt K o (2 * j + 2) _ from hw'))).1
          (fun h0 => h (by rw [h0, mul_zero]))) fun hc => ?_
      have := D.step hstep
      omega
    · intro h
      obtain ⟨h1, h2, -, h4⟩ := HeightData.map_eq_append l' l hl' h
      have hcy : c' = y' := D.inj (h1.trans h2.symm) (h1 ▸ hck)
      subst hcy
      obtain ⟨r, hr, hr'⟩ := (hFv _ (IsWalkAt.remove
        (show IsWalkAt K o (2 * j + 2) _ from hw'))).2 h4
      refine ⟨Real.sqrt (K.μ x' / K.μ c') * r,
        mul_pos (Real.sqrt_pos.mpr (div_pos (K.μ_pos _) (K.μ_pos _))) hr, ?_⟩
      rw [if_pos rfl, hr', Complex.ofReal_mul]

end EpsilonData

end StringGraph

end Subfactor
