/-
Short gaps of a state on the edges of a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Closure
import Canon.Lemmas.NormalSurfaces.Pattern.Sides

/-!
# Short gaps

If a component of either side meets an edge in more than one run, some run of the edge has both
its outer neighbours in one component: the components are the nodes of a tree, and a closed walk
in a tree turns back somewhere.  So a state that is not closed has a short run of either colour.

## Main results

* `NormalSurfaces.State.exists_short_gap`: the run inside a given interval.
* `NormalSurfaces.State.exists_short_of_not_isClosed`: a state that is not closed has one.
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- **A turn of the walk along an edge.**  Two points of one component with a point of the other
colour between them enclose two points of one component with only the other colour between. -/
theorem exists_short_gap {t : τ} {a b : Fin 4} (hab : a ≠ b) {p q r : Point N}
    (hp : ∀ c, c ≠ a → c ≠ b → p.1 c = 0) (hq : ∀ c, c ≠ a → c ≠ b → q.1 c = 0)
    (hr : ∀ c, c ≠ a → c ≠ b → r.1 c = 0) (hpr : (Q.faceRegions t).component p r)
    (hpq : p.1 b < q.1 b) (hqr : q.1 b < r.1 b) (hcol : ¬ (q ∈ Q.pts t ↔ p ∈ Q.pts t)) :
    ∃ p' r' : Point N, (∀ c, c ≠ a → c ≠ b → p'.1 c = 0 ∧ r'.1 c = 0) ∧ p.1 b ≤ p'.1 b ∧
      p'.1 b + 1 < r'.1 b ∧ r'.1 b ≤ r.1 b ∧ (Q.faceRegions t).component p' r' ∧
      ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → p'.1 b < x.1 b → x.1 b < r'.1 b →
        ¬ (x ∈ Q.pts t ↔ p' ∈ Q.pts t) := by
  let e : ℕ → Point N := fun k => edgePoint N a b hab ⟨min k (N + 1), by omega⟩
  have he0 : ∀ k c, c ≠ a → c ≠ b → (e k).1 c = 0 := fun k => (edgePoint_apply hab _).2.2
  have heb : ∀ k, k ≤ N + 1 → (e k).1 b = k := fun k hk =>
    (edgePoint_apply hab _).2.1.trans (min_eq_left hk)
  have hex : ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) → e (x.1 b) = x := fun x hx =>
    Point.eq_of_edge hab (he0 _) hx (heb _ (x.le_succ b))
  have hadj : ∀ k, k + 1 ≤ N + 1 → (e k).Adj (e (k + 1)) := by
    intro k hk
    refine ⟨a, b, hab, fun c h h' => ⟨he0 k c h h', he0 _ c h h'⟩, ?_, ?_⟩
    · have h1 := Point.weight_add hab (he0 k)
      have h2 := Point.weight_add hab (he0 (k + 1))
      rw [heb k (by omega)] at h1
      rw [heb (k + 1) hk] at h2
      omega
    · rw [heb k (by omega), heb (k + 1) hk]
  have hcolour : ∀ {x y}, (Q.faceRegions t).component x y → (x ∈ Q.pts t ↔ y ∈ Q.pts t) := by
    intro x y h
    rcases Q.component_iff.1 h with h | h
    · exact iff_of_true h.1 h.2.1
    · exact iff_of_false h.1 h.2.1
  -- the statement on the numbers of the points
  suffices main : ∀ n i j, j = i + n → j ≤ N + 1 → (Q.faceRegions t).component (e i) (e j) →
      (∃ m, i < m ∧ m < j ∧ ¬ (e m ∈ Q.pts t ↔ e i ∈ Q.pts t)) →
      ∃ i' j', i ≤ i' ∧ i' + 1 < j' ∧ j' ≤ j ∧ (Q.faceRegions t).component (e i') (e j') ∧
        ∀ m, i' < m → m < j' → ¬ (e m ∈ Q.pts t ↔ e i' ∈ Q.pts t) by
    obtain ⟨i, j, hi, hij, hj, hc, hgap⟩ := main (r.1 b - p.1 b) (p.1 b) (r.1 b) (by omega)
      (r.le_succ b) (by rwa [hex p hp, hex r hr])
      ⟨q.1 b, hpq, hqr, by rwa [hex p hp, hex q hq]⟩
    have := r.le_succ b
    refine ⟨e i, e j, fun c h h' => ⟨he0 i c h h', he0 j c h h'⟩, ?_, ?_, ?_, hc, ?_⟩
    · rwa [heb i (by omega)]
    · rwa [heb i (by omega), heb j (by omega)]
    · rwa [heb j (by omega)]
    · intro x hx h1 h2
      rw [heb i (by omega)] at h1
      rw [heb j (by omega)] at h2
      have := hgap _ h1 h2
      rwa [hex x hx] at this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro i j rfl hj hc ⟨m, him, hmj, hm⟩
    -- the first step from `i`
    by_cases hstep : e (i + 1) ∈ Q.pts t ↔ e i ∈ Q.pts t
    · have hne : i + 1 ≠ m := fun e' => hm (e' ▸ hstep)
      have hstep' : (Q.faceRegions t).component (e i) (e (i + 1)) := by
        rw [component_iff]
        by_cases hi : e i ∈ Q.pts t
        · exact Or.inl (Q.conn_of_adj (hadj i (by omega)) hi (hstep.2 hi))
        · exact Or.inr (Q.dual.conn_of_adj (hadj i (by omega)) hi fun h => hi (hstep.1 h))
      obtain ⟨i', j', h1, h2, h3, h4⟩ := ih (n - 1) (by omega) (i + 1) (i + n) (by omega) hj
        (Setoid.trans' _ (Setoid.symm' _ hstep') hc)
        ⟨m, by omega, hmj, fun h => hm (h.trans hstep)⟩
      exact ⟨i', j', by omega, h2, h3, h4⟩
    · obtain ⟨f, hfi, hfk⟩ := (hadj i (by omega)).exists_onFace
      obtain ⟨s, hs, hne, hsep⟩ := (Q.faceRegions t).exists_separation (a₀ := f)
        (u := ⟨e i, hfi⟩) (w := ⟨e (i + 1), hfk⟩) (hadj i (by omega))
        (fun h => hstep (hcolour ((Q.faceRegions t).component_of_regions h)).symm)
      -- somewhere the separating function changes back
      obtain ⟨k, hik, hkj, hk⟩ : ∃ k, i + 1 ≤ k ∧ k < i + n ∧ s (e k) ≠ s (e (k + 1)) := by
        by_contra! hno
        refine hne ?_
        have : ∀ k, i + 1 ≤ k → k ≤ i + n → s (e (i + 1)) = s (e k) := by
          intro k h1 h2
          induction k, h1 using Nat.le_induction with
          | base => rfl
          | succ k hk' ihk => exact (ihk (by omega)).trans (hno k hk' (by omega))
        exact (hs _ _ hc).trans (this (i + n) (by omega) le_rfl).symm
      obtain ⟨f', hfk', hfk''⟩ := (hadj k (by omega)).exists_onFace
      rcases hsep f' ⟨e k, hfk'⟩ ⟨e (k + 1), hfk''⟩ (hadj k (by omega)) hk with
        ⟨h1, -⟩ | ⟨h1, h2⟩
      · have h1 : (Q.faceRegions t).component (e k) (e i) := h1
        obtain ⟨i', j', h2, h3, h4, h5⟩ := ih (k - i) (by omega) i k (by omega) (by omega)
          (Setoid.symm' _ h1) ⟨i + 1, by omega,
            lt_of_le_of_ne hik fun e' => hstep (by rw [e']; exact hcolour h1), hstep⟩
        exact ⟨i', j', h2, h3, by omega, h5⟩
      · have h1 : (Q.faceRegions t).component (e k) (e (i + 1)) := h1
        have h2 : (Q.faceRegions t).component (e (k + 1)) (e i) := h2
        by_cases hin : ∃ l, i + 1 < l ∧ l < k ∧ ¬ (e l ∈ Q.pts t ↔ e (i + 1) ∈ Q.pts t)
        · obtain ⟨i', j', h3, h4, h5, h6⟩ := ih (k - (i + 1)) (by omega) (i + 1) k (by omega)
            (by omega) (Setoid.symm' _ h1) hin
          exact ⟨i', j', by omega, h4, by omega, h6⟩
        · refine ⟨i, k + 1, le_rfl, by omega, by omega, Setoid.symm' _ h2, fun l hl hl' h => ?_⟩
          refine hstep (Iff.trans ?_ h)
          rcases eq_or_ne l (i + 1) with rfl | hl1
          · exact Iff.rfl
          rcases eq_or_ne l k with rfl | hl2
          · exact (hcolour h1).symm
          by_contra hno
          exact hin ⟨l, by omega, by omega, fun h' => hno h'.symm⟩

/-- **A state that is not closed has a short run**: two points of one component of either side
on an edge with one or more points between, all of the other colour. -/
theorem exists_short_of_not_isClosed (h : ¬ Q.IsClosed) :
    ∃ (t : τ) (a b : Fin 4) (p r : Point N), a ≠ b ∧
      (∀ c, c ≠ a → c ≠ b → p.1 c = 0 ∧ r.1 c = 0) ∧ p.1 b + 1 < r.1 b ∧
      ((Q.Conn t p r ∧ ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) →
          p.1 b < x.1 b → x.1 b < r.1 b → x ∉ Q.pts t) ∨
        (Q.dual.Conn t p r ∧ ∀ x : Point N, (∀ c, c ≠ a → c ≠ b → x.1 c = 0) →
          p.1 b < x.1 b → x.1 b < r.1 b → x ∈ Q.pts t)) := by
  simp only [IsClosed, not_forall] at h
  obtain ⟨t, p, q, r, hc, ⟨a, b, hab, h0, hle, hle'⟩, hq⟩ := h
  have hp0 := fun c h h' => (h0 c h h').1
  have hq0 := fun c h h' => (h0 c h h').2.1
  have hr0 := fun c h h' => (h0 c h h').2.2
  obtain ⟨p', r', h0', -, hlt, -, hc', hgap⟩ := exists_short_gap hab hp0 hq0 hr0
    (Q.component_iff.2 (Or.inl hc))
    (lt_of_le_of_ne hle fun e => hq (Point.eq_of_edge hab hp0 hq0 e ▸ hc.1))
    (lt_of_le_of_ne hle' fun e => hq (Point.eq_of_edge hab hr0 hq0 e.symm ▸ hc.2.1))
    (fun e => hq (e.2 hc.1))
  refine ⟨t, a, b, p', r', hab, h0', hlt, ?_⟩
  rcases Q.component_iff.1 hc' with hc' | hc'
  · exact Or.inl ⟨hc', fun x hx h1 h2 hx' => hgap x hx h1 h2 (iff_of_true hx' hc'.1)⟩
  · exact Or.inr ⟨hc', fun x hx h1 h2 => by_contra fun hx' =>
      hgap x hx h1 h2 (iff_of_false hx' hc'.1)⟩

end NormalSurfaces.State
