import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins

/-!
# The code of a sliced diagram is planar

A circulation on the code below a line of a sliced diagram has a potential: a number for each
region, that grows by the flow of an edge from its right side to its left. Crossings, minima and
maxima keep this, so the code of a closed sliced diagram is planar.

## Main results

* `Canon.SlicedTangle.isPlanar_linkDiagram`
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

namespace PartialCode

variable {t : List (TangleEnd κ)}

/-- A place that a partial code has: a slot of one of its crossings or a point of the line. -/
def HasPlace (p : PartialCode ([] : List (TangleEnd κ)) t) : Place → Prop
  | .inl x => x.1 < p.1
  | .inr j => j < t.length

theorem Joins.hasPlace {p : PartialCode ([] : List (TangleEnd κ)) t} {x y : Place}
    (h : p.Joins x y) : p.HasPlace x := by
  obtain ⟨a, rfl, -⟩ := h
  rcases a with a | i | j
  exacts [a.1.2, i.elim0, j.2]

theorem exists_joins (p : PartialCode ([] : List (TangleEnd κ)) t) {x : Place}
    (h : p.HasPlace x) : ∃ y, p.Joins x y := by
  rcases x with ⟨c, q⟩ | j
  · exact ⟨_, .inl (⟨c, h⟩, q), rfl, rfl⟩
  · exact ⟨_, .inr (.inr ⟨j, h⟩), rfl, rfl⟩

/-- Every circulation below the line has a potential; the value at a point of the line is that of
the region to its left, the one after the last point that of the region to the right of all. -/
def HasPotential (p : PartialCode ([] : List (TangleEnd κ)) t) : Prop :=
  ∀ z : Place → ℝ, (∀ x y, p.Joins x y → z y = -z x) →
    (∀ c < p.1, ∑ q, z (.inl (c, q)) = 0) →
    ∃ ψ : Place → ℝ, (∀ x y, p.Joins x y → ψ y = ψ x + z x) ∧
      (∀ c < p.1, ∀ q, ψ (.inl (c, q + 1)) = ψ (.inl (c, q)) + z (.inl (c, q))) ∧
      ∀ j < t.length, ψ (.inr (j + 1)) = ψ (.inr j) + z (.inr j)

theorem hasPotential_initial :
    (PartialCode.initial ([] : List (TangleEnd κ))).HasPotential := fun z _ _ => by
  refine ⟨fun _ => 0, fun x y h => ?_, fun c hc => absurd hc (Nat.not_lt_zero c),
    fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  obtain ⟨a, -, -⟩ := h
  rcases a with ⟨c, _⟩ | i | i <;> first | exact c.elim0 | exact i.elim0

variable {l r : List (TangleEnd κ)}

theorem hasPotential_addCrossing (a b : TangleEnd κ) (o : Bool)
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))} (hp : p.HasPotential) :
    (p.addCrossing l r a b o).HasPotential := by
  intro z hz hsum
  set k := firstSlot a b o
  set L := l.length with hL
  set f := crossingShift L p.1 k with hf
  have hc : (p.addCrossing l r a b o).1 = p.1 + 1 := by obtain ⟨c, sgn, n, σ⟩ := p; rfl
  have hlen : (l ++ ([a, b] ++ r)).length = (l ++ ([b, a] ++ r)).length := by simp
  have fL : f (.inr L) = .inl (p.1, 3 - k) := by simp [hf, crossingShift]
  have fR : f (.inr (L + 1)) = .inl (p.1, 0 - k) := by simp [hf, crossingShift]
  have fne : ∀ j, j ≠ L → j ≠ L + 1 → f (.inr j) = .inr j := fun j h h' => by
    simp [hf, crossingShift, h, h']
  obtain ⟨ψ, hedge, hturn, hline⟩ := hp (z ∘ f)
    (fun x y h => hz _ _ (joins_addCrossing l r a b o h))
    fun c h => hsum c (by omega)
  -- the four slots of the new crossing
  set w : Fin 4 → ℝ := fun q => z (.inl (p.1, q - k))
  have hw : ∑ q, w q = 0 := by
    rw [Fintype.sum_equiv (Equiv.subRight k) w (fun q => z (.inl (p.1, q))) fun q => rfl]
    exact hsum _ (by omega)
  rw [Fin.sum_univ_four] at hw
  have hL0 : L < (l ++ ([a, b] ++ r)).length := by simp [hL]
  have hL1 : L + 1 < (l ++ ([a, b] ++ r)).length := by simp [hL]
  have e₀ : ψ (.inr (L + 1)) = ψ (.inr L) + w 3 := by
    simpa [w, fL] using hline L hL0
  have e₁ : ψ (.inr (L + 1 + 1)) = ψ (.inr (L + 1)) + w 0 := by
    simpa [w, fR] using hline (L + 1) hL1
  let v : Fin 4 → ℝ := ![ψ (.inr (L + 1)), ψ (.inr (L + 1 + 1)), ψ (.inr (L + 1 + 1)) + w 1,
    ψ (.inr L)]
  have hv : ∀ q, v (q + 1) = v q + w q := by
    intro q
    fin_cases q <;> simp [v] <;> linarith
  let φ : Place → ℝ := Sum.elim
    (fun x => if x.1 = p.1 then v (x.2 + k) else ψ (.inl x))
    fun j => if j = L + 1 then ψ (.inr (L + 1 + 1)) + w 1 else ψ (.inr j)
  have hφ : ∀ x, p.HasPlace x → φ (f x) = ψ x := by
    rintro (⟨c, q⟩ | j) h
    · exact if_neg (Nat.ne_of_lt h)
    · by_cases h₀ : j = L
      · subst h₀; simp [fL, φ, v]
      by_cases h₁ : j = L + 1
      · subst h₁; simp [fR, φ, v]
      · simp [fne j h₀ h₁, φ, h₁]
  obtain ⟨hnewL, hnewR⟩ := joins_addCrossing_left l r a b o p
  have step : ∀ {x y}, (p.addCrossing l r a b o).Joins x y → φ y = φ x + z x → φ x = φ y + z y :=
    fun h e => by rw [hz _ _ h]; linarith
  have hnew : φ (.inl (p.1, 2 - k)) = φ (.inr L) + z (.inr L) ∧
      φ (.inl (p.1, 1 - k)) = φ (.inr (L + 1)) + z (.inr (L + 1)) := by
    have z₂ : z (.inr L) = -w 2 := hz _ _ hnewL.symm
    have z₁ : z (.inr (L + 1)) = -w 1 := hz _ _ hnewR.symm
    rw [z₂, z₁]
    simp [φ, v]
    linarith
  refine ⟨φ, fun x y h => ?_, fun c hc' q => ?_, fun j hj => ?_⟩
  · -- every place is an old one moved or one of the two new ones
    have hx : (∃ x', p.HasPlace x' ∧ f x' = x) ∨ x = .inr L ∨ x = .inr (L + 1) ∨
        x = .inl (p.1, 2 - k) ∨ x = .inl (p.1, 1 - k) := by
      have hh := h.hasPlace
      rcases x with ⟨c, q⟩ | j
      · simp only [HasPlace, hc] at hh
        rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hlt | rfl
        · exact Or.inl ⟨.inl (c, q), hlt, rfl⟩
        obtain ⟨q, rfl⟩ : ∃ q', q = q' - k := ⟨q + k, (add_sub_cancel_right q k).symm⟩
        fin_cases q
        exacts [Or.inl ⟨.inr (L + 1), hL1, fR⟩, Or.inr (Or.inr (Or.inr (Or.inr rfl))),
          Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inl ⟨.inr L, hL0, fL⟩]
      · by_cases h₀ : j = L
        · exact Or.inr (Or.inl (by rw [h₀]))
        by_cases h₁ : j = L + 1
        · exact Or.inr (Or.inr (Or.inl (by rw [h₁])))
        exact Or.inl ⟨.inr j, (show j < _ from hh).trans_eq hlen.symm, fne j h₀ h₁⟩
    rcases hx with ⟨x', hx', rfl⟩ | rfl | rfl | rfl | rfl
    · obtain ⟨y', hy'⟩ := p.exists_joins hx'
      rw [h.unique (joins_addCrossing l r a b o hy'), hφ x' hx', hφ y' hy'.symm.hasPlace]
      exact hedge _ _ hy'
    · rw [h.unique hnewL]; exact hnew.1
    · rw [h.unique hnewR]; exact hnew.2
    · rw [h.unique hnewL.symm]; exact step hnewL hnew.1
    · rw [h.unique hnewR.symm]; exact step hnewR hnew.2
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (hc ▸ hc') with hlt | rfl
    · simpa [φ, hlt.ne, hf, crossingShift] using hturn c hlt q
    · have := hv (q + k)
      simpa [φ, w, add_right_comm] using this
  · by_cases h₀ : j = L
    · subst h₀
      rw [hz _ _ hnewL.symm]
      simp [φ, v]
      linarith
    by_cases h₁ : j = L + 1
    · subst h₁
      rw [hz _ _ hnewR.symm]
      simp [φ]
      simp [w] at *
      linarith
    · simpa [φ, h₀, h₁, fne j h₀ h₁] using hline j (hlen ▸ hj)

theorem hasPotential_addCup (a : TangleEnd κ)
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))} (hp : p.HasPotential) :
    (p.addCup l r a).HasPotential := by
  intro z hz hsum
  set L := l.length with hL
  set f := cupShift L with hf
  have hc : (p.addCup l r a).1 = p.1 := by obtain ⟨c, sgn, n, σ⟩ := p; rfl
  have hlen : (l ++ ([a, a.flip] ++ r)).length = (l ++ ([] ++ r)).length + 2 := by
    simp; omega
  have flo : ∀ j < L, f (.inr j) = .inr j := fun j h => by simp [hf, cupShift, h]
  have fhi : ∀ j, L ≤ j → f (.inr j) = .inr (j + 2) := fun j h => by
    simp [hf, cupShift, Nat.not_lt.2 h]
  obtain ⟨ψ, hedge, hturn, hline⟩ := hp (z ∘ f) (fun x y h => hz _ _ (joins_addCup l r a h))
    fun c h => hsum c (hc ▸ h)
  have hnew := joins_addCup_new l r a p
  have hneg : z (.inr (L + 1)) = -z (.inr L) := hz _ _ hnew
  let φ : Place → ℝ := Sum.elim (fun x => ψ (.inl x)) fun j =>
    if j ≤ L then ψ (.inr j) else if j = L + 1 then ψ (.inr L) + z (.inr L) else ψ (.inr (j - 2))
  have hφ : ∀ x, φ (f x) = ψ x := by
    rintro (x | j)
    · rfl
    rcases Nat.lt_or_ge j L with h | h
    · simp [flo j h, φ, h.le]
    · simp [fhi j h, φ, show ¬ j + 2 ≤ L by omega, show j + 2 ≠ L + 1 by omega]
  refine ⟨φ, fun x y h => ?_, fun c h q => hturn c (hc ▸ h) q, fun j hj => ?_⟩
  · have hx : (∃ x', p.HasPlace x' ∧ f x' = x) ∨ x = .inr L ∨ x = .inr (L + 1) := by
      have hh := h.hasPlace
      rcases x with ⟨c, q⟩ | j
      · exact Or.inl ⟨.inl (c, q), (show c < _ from hh).trans_eq hc, rfl⟩
      simp only [HasPlace, hlen] at hh
      rcases Nat.lt_or_ge j L with h₀ | h₀
      · exact Or.inl ⟨.inr j, by simp [HasPlace, hL] at h₀ ⊢; omega, flo j h₀⟩
      by_cases h₂ : j < L + 2
      · rcases (by omega : j = L ∨ j = L + 1) with rfl | rfl
        exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
      · refine Or.inl ⟨.inr (j - 2), show j - 2 < _ by omega, ?_⟩
        rw [fhi _ (by omega), Nat.sub_add_cancel (by omega)]
    rcases hx with ⟨x', hx', rfl⟩ | rfl | rfl
    · obtain ⟨y', hy'⟩ := p.exists_joins hx'
      rw [h.unique (joins_addCup l r a hy'), hφ, hφ]
      exact hedge _ _ hy'
    · rw [h.unique hnew]; simp [φ, ← hL]
    · rw [h.unique hnew.symm]; simp [φ, ← hL, hneg]
  · by_cases h₀ : j < L
    · have := hline j (by simp [hL] at h₀ ⊢; omega)
      simpa [φ, flo j h₀, h₀.le, Nat.succ_le_of_lt h₀] using this
    by_cases h₁ : j = L
    · subst h₁; simp [φ]
    by_cases h₂ : j = L + 1
    · subst h₂
      simp [φ, hneg]
    · have := hline (j - 2) (by omega)
      simp only [Function.comp_apply, fhi (j - 2) (by omega)] at this
      rw [Nat.sub_add_cancel (by omega : 2 ≤ j)] at this
      simpa [φ, show ¬ j ≤ L by omega, h₂, show ¬ j + 1 ≤ L by omega,
        show j + 1 - 2 = j - 2 + 1 by omega, show j ≠ L by omega] using this

theorem hasPotential_addCap (a : TangleEnd κ)
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))} (hp : p.HasPotential) :
    (p.addCap l r a).HasPotential := by
  intro z hz hsum
  set L := l.length with hL
  set g := capShift L with hg
  have hc : (p.addCap l r a).1 = p.1 := by obtain ⟨c, sgn, n, σ⟩ := p; rfl
  have hlen : (l ++ ([a, a.flip] ++ r)).length = (l ++ ([] ++ r)).length + 2 := by simp; omega
  let gone : Place → Prop := fun x => x = .inr L ∨ x = .inr (L + 1)
  have kept : ∀ {x y}, p.Joins x y → ¬gone x → ¬gone y →
      (p.addCap l r a).Joins (g x) (g y) := fun h hx hy =>
    joins_addCap_of_kept l r a h (fun e => hx (Or.inl e)) (fun e => hx (Or.inr e))
      (fun e => hy (Or.inl e)) fun e => hy (Or.inr e)
  have hirrefl : ∀ {x}, ¬p.Joins x x := by
    rintro x ⟨w, hw, hw'⟩
    have := p.2.2.2.2.2 w
    rw [place_injective (hw'.trans hw.symm)] at this
    simp at this
  obtain ⟨y₀, hy₀⟩ := p.exists_joins (x := .inr L) (by simp [HasPlace, hL])
  obtain ⟨y₁, hy₁⟩ := p.exists_joins (x := .inr (L + 1)) (by simp [HasPlace, hL])
  -- the flows on the two points that go
  let z₁ : ℝ := if y₀ = .inr (L + 1) then 0 else -z (g y₁)
  let w : Place → ℝ := fun x =>
    if x = .inr L then -z₁ else if x = .inr (L + 1) then z₁ else z (g x)
  have hkeep : ∀ x, ¬gone x → w x = z (g x) := fun x hx => by
    simp only [gone, not_or] at hx
    simp [w, hx.1, hx.2]
  have hw₀ : ∀ y, p.Joins (.inr L) y → w y = z₁ := fun y hy => by
    rw [hy.unique hy₀]
    have n₀ : y₀ ≠ .inr L := fun e => hirrefl (e ▸ hy₀)
    by_cases e : y₀ = .inr (L + 1)
    · simp [w, e]
    rw [hkeep y₀ (not_or.2 ⟨n₀, e⟩)]
    have n₁ : ¬gone y₁ := by
      rintro (e₁ | e₁)
      · exact e (hy₀.unique (e₁ ▸ hy₁).symm)
      · exact hirrefl (e₁ ▸ hy₁)
    have hj := joins_addCap_of_bridge l r a hy₀.symm hy₁ n₀ e
      (fun e' => n₁ (Or.inl e')) fun e' => n₁ (Or.inr e')
    simp only [z₁, e, if_false]
    linarith [hz _ _ hj]
  have hw₁ : ∀ y, p.Joins (.inr (L + 1)) y → w y = -z₁ := fun y hy => by
    rw [hy.unique hy₁]
    by_cases e : y₀ = .inr (L + 1)
    · rw [hy₁.unique (e ▸ hy₀).symm]
      simp [w]
    have n₁ : ¬gone y₁ := by
      rintro (e₁ | e₁)
      · exact e (hy₀.unique (e₁ ▸ hy₁).symm)
      · exact hirrefl (e₁ ▸ hy₁)
    simp [hkeep y₁ n₁, z₁, e]
  obtain ⟨ψ, hedge, hturn, hline⟩ := hp w
    (fun x y h => by
      by_cases hx₀ : x = .inr L
      · subst hx₀; rw [hw₀ y h]; simp [w]
      by_cases hx₁ : x = .inr (L + 1)
      · subst hx₁; rw [hw₁ y h]; simp [w]
      by_cases hy₀' : y = .inr L
      · subst hy₀'; rw [hw₀ x h.symm]; simp [w]
      by_cases hy₁' : y = .inr (L + 1)
      · subst hy₁'; rw [hw₁ x h.symm]; simp [w]
      rw [hkeep x (not_or.2 ⟨hx₀, hx₁⟩), hkeep y (not_or.2 ⟨hy₀', hy₁'⟩)]
      exact hz _ _ (kept h (not_or.2 ⟨hx₀, hx₁⟩) (not_or.2 ⟨hy₀', hy₁'⟩)))
    fun c h => by
      simp only [fun q => hkeep (.inl (c, q)) (by simp [gone])]
      exact hsum c (hc ▸ h)
  have hL0 : L < (l ++ ([a, a.flip] ++ r)).length := by simp [hL]
  have e₀ := hline L hL0
  have e₁ := hline (L + 1) (by simp [hL])
  simp only [w, if_pos rfl] at e₀
  rw [show w (.inr (L + 1)) = z₁ by simp [w]] at e₁
  have hF : ψ (.inr (L + 1 + 1)) = ψ (.inr L) := by linarith
  let φ : Place → ℝ := Sum.elim (fun x => ψ (.inl x))
    fun j => if j ≤ L then ψ (.inr j) else ψ (.inr (j + 2))
  have hφ : ∀ x, ¬gone x → φ (g x) = ψ x := by
    rintro (x | j) h
    · rfl
    simp only [gone, Sum.inr.injEq, not_or] at h
    rcases Nat.lt_or_ge j L with h' | h'
    · simp [hg, capShift, φ, h', h'.le]
    · rcases Nat.lt_or_ge (j - 2) (L + 1) with h'' | h''
      · obtain rfl : j = L + 1 + 1 := by omega
        simp [hg, capShift, φ, show ¬ L + 1 + 1 < L by omega, hF]
      · simp [hg, capShift, φ, Nat.not_lt.2 h', show ¬ j - 2 ≤ L by omega,
          Nat.sub_add_cancel (show 2 ≤ j by omega)]
  refine ⟨φ, fun x y h => ?_, fun c h q => ?_, fun j hj => ?_⟩
  · -- a place above comes from one below that stays
    obtain ⟨x', hx', hxg, rfl⟩ : ∃ x', p.HasPlace x' ∧ ¬gone x' ∧ g x' = x := by
      have hh := h.hasPlace
      rcases x with ⟨c, q⟩ | j
      · exact ⟨.inl (c, q), (show c < _ from hh).trans_eq hc, by simp [gone], rfl⟩
      simp only [HasPlace] at hh
      rcases Nat.lt_or_ge j L with h₀ | h₀
      · exact ⟨.inr j, show j < _ by omega, by simp [gone]; omega, by simp [hg, capShift, h₀]⟩
      · exact ⟨.inr (j + 2), show j + 2 < _ by omega, by simp [gone]; omega,
          by simp [hg, capShift, show ¬ j + 2 < L by omega]⟩
    obtain ⟨y', hy'⟩ := p.exists_joins hx'
    by_cases hy'g : gone y'
    · rcases hy'g with rfl | rfl
      · have n₁ : ¬gone y₁ := by
          rintro (e₁ | e₁)
          · exact hxg (Or.inr (hy'.symm.unique (e₁ ▸ hy₁).symm))
          · exact hirrefl (e₁ ▸ hy₁)
        rw [h.unique (joins_addCap_of_bridge l r a hy' hy₁ (fun e => hxg (Or.inl e))
          (fun e => hxg (Or.inr e)) (fun e => n₁ (Or.inl e)) fun e => n₁ (Or.inr e)),
          hφ x' hxg, hφ y₁ n₁, ← hkeep x' hxg]
        have := hedge _ _ hy₁
        rw [show w (.inr (L + 1)) = z₁ by simp [w]] at this
        linarith [hedge _ _ hy', hF, e₁]
      · have n₀ : ¬gone y₀ := by
          rintro (e | e)
          · exact hirrefl (e ▸ hy₀)
          · exact hxg (Or.inl (hy'.symm.unique (e ▸ hy₀).symm))
        rw [h.unique (joins_addCap_of_bridge l r a hy₀.symm hy'.symm (fun e => n₀ (Or.inl e))
          (fun e => n₀ (Or.inr e)) (fun e => hxg (Or.inl e)) fun e => hxg (Or.inr e)).symm,
          hφ x' hxg, hφ y₀ n₀, ← hkeep x' hxg]
        have := hedge _ _ hy₀
        simp only [w, if_pos rfl] at this
        linarith [hedge _ _ hy', hF, e₁]
    · rw [h.unique (kept hy' hxg hy'g), hφ x' hxg, hφ y' hy'g, ← hkeep x' hxg]
      exact hedge _ _ hy'
  · have := hturn c (hc ▸ h) q
    rw [hkeep _ (by simp [gone])] at this
    exact this
  · rcases Nat.lt_or_ge j L with h₀ | h₀
    · have := hline j (by omega)
      rw [hkeep _ (by simp [gone]; omega)] at this
      simpa [φ, hg, capShift, h₀, h₀.le, Nat.succ_le_of_lt h₀] using this
    · have := hline (j + 2) (by omega)
      rw [hkeep _ (by simp [gone]; omega)] at this
      rcases h₀.eq_or_lt with rfl | h₁
      · simpa [φ, hg, capShift, hF] using this
      · simpa [φ, hg, capShift, show ¬ j + 2 < L by omega, show ¬ j ≤ L by omega,
          show ¬ j + 1 ≤ L by omega] using this

theorem hasPotential_addWord :
    ∀ {t u : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      {p : PartialCode ([] : List (TangleEnd κ)) t}, p.HasPotential →
      (p.addWord w h).HasPotential
  | _, _, [], h, p, hp => by cases h; exact hp
  | _, _, ⟨l, g, r⟩ :: w, h, p, hp => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    refine hasPotential_addWord w h₂ ?_
    cases g with
    | crossing a b o => exact hasPotential_addCrossing a b o hp
    | cup a => exact hasPotential_addCup a hp
    | cap a => exact hasPotential_addCap a hp
    | coupon box => exact nomatch box

end PartialCode

/-- The code of a closed sliced diagram is planar. -/
theorem isPlanar_linkDiagram (d : SlicedTangle κ (NoCoupon κ) [] []) :
    d.linkDiagram.IsPlanar := by
  suffices key : ∀ V : VirtualTangleDiagram _, V = d.code → V.toLinkDiagram.IsPlanar from
    key _ rfl
  intro V hV
  have hp := PartialCode.hasPotential_addWord d.slices d.isPath
    (PartialCode.hasPotential_initial (κ := κ))
  unfold code at hV
  split at hV
  rename_i c sgn m σ heq
  rw [heq] at hp
  subst hV
  refine UnorientedDiagram.isPlanar_of_exists_potential fun z hz hs => ?_
  let zp : PartialCode.Place → ℝ := fun x => match x with
    | .inl (i, q) => if h : i < c then z (⟨i, h⟩, q) else 0
    | .inr _ => 0
  have hzp : ∀ x : Fin c × Fin 4, zp (.inl (x.1.1, x.2)) = z x := fun x => dif_pos x.1.2
  have hedge : ∀ x : Fin c × Fin 4, ∃ y, σ.1 (.inl x) = .inl y := fun x => by
    rcases σ.1 (.inl x) with y | i | i
    exacts [⟨y, rfl⟩, i.elim0, i.elim0]
  obtain ⟨ψ, h₁, h₂, -⟩ := hp zp (fun u v huv => by
      obtain ⟨a, rfl, rfl⟩ := huv
      rcases a with x | i | i <;> (try exact i.elim0)
      obtain ⟨y, hy⟩ := hedge x
      change zp (PartialCode.place (σ.1 (.inl x))) = _
      rw [hy]
      refine (hzp y).trans (Eq.trans ?_ ((hz x).trans (congrArg Neg.neg (hzp x).symm)))
      refine congrArg z ?_
      change y = Equiv.sumEmpty _ (Fin 0) (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (.inl x)))
      rw [hy]
      rfl) fun i hi => by simpa [zp, hi] using hs ⟨i, hi⟩
  have hψ : ∀ x : Fin c × Fin 4,
      ψ (PartialCode.place (σ.1 (.inl x))) = ψ (.inl (x.1.1, x.2)) + z x := fun x => by
    have := h₁ _ _ ⟨.inl x, rfl, rfl⟩
    exact this.trans (congrArg (ψ (PartialCode.place (.inl x)) + ·) (hzp x))
  refine ⟨fun x => ψ (.inl (x.1.1, x.2)), fun x => ?_, fun x => ?_⟩
  all_goals
    obtain ⟨y, hy⟩ := hedge x
    have hxy := hψ x
    rw [hy] at hxy
    simp only [PartialCode.place] at hxy
    have he : ∀ w, w = Equiv.sumEmpty _ (Fin 0)
        (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (.inl x))) → w = y := fun w hw => by
      rw [hw, hy]; rfl
  · refine (congrArg (fun w : Fin c × Fin 4 => ψ (.inl (w.1.1, w.2 + 1))) (he _ rfl)).trans ?_
    have ht := h₂ y.1.1 y.1.2 y.2
    rw [hzp] at ht
    have hzy := hz x
    rw [show z y = -z x from (congrArg z (he _ rfl)).symm.trans hzy] at ht
    linarith
  · refine (congrArg (fun v => v - ψ (.inl (x.1.1, x.2)))
      (congrArg (fun w : Fin c × Fin 4 => ψ (.inl (w.1.1, w.2))) (he _ rfl))).trans ?_
    linarith

end Canon.SlicedTangle
