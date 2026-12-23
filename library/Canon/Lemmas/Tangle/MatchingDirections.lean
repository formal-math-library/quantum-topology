/-
Reversing the arcs of two tangles so that their directions match on the common face.
-/
import Canon.Lemmas.Tangle.FramedReverse
import Canon.Lemmas.Tangle.GraphDiagram

/-!
# Matching directions

Two tangles that meet a common face in the same points can be glued after some of their arcs have
been reversed.  Indeed the arcs form curves, and each of these curves has a direction.

## Main results

* `TangleB.exists_bool_of_meet`: curves whose ends meet in pairs can be directed coherently.
* `TangleB.exists_reverse_match`: the arcs of two tangles can be reversed so that the directions on
  the common face agree.
-/

open Equiv Function Set

namespace TangleB

variable {a c a₁ c₁ a₂ c₂ : ℕ}

/-- Two pairings of a set have a common two-colouring: two involutions without fixed points change
the values of some function to `Bool`. -/
theorem exists_bool_of_involutive {α : Type*} {σ τ : α → α} (hσ : Involutive σ)
    (hτ : Involutive τ) (h0 : ∀ x, σ x ≠ x) (h1 : ∀ x, τ x ≠ x) :
    ∃ u : α → Bool, ∀ x, u (σ x) = !u x ∧ u (τ x) = !u x := by
  classical
  let s : Perm α := hσ.toPerm σ
  let ρ : Perm α := hτ.toPerm τ * s
  have hs : ∀ x, s (s x) = x := hσ
  have hρ : ∀ x, ρ x = τ (s x) := fun _ => rfl
  -- the involution `s` reverses the orbits of `ρ`
  have hinv : ∀ (n : ℤ) x, (ρ ^ n) (s ((ρ ^ n) x)) = s x := by
    have h : SemiconjBy s ρ ρ⁻¹ := by
      ext x
      exact Perm.eq_inv_iff_eq.2 (show ρ (s (ρ x)) = s x by rw [hρ (s (ρ x)), hs, hρ, hτ])
    intro n x
    have h2 := congrArg (fun p : Perm α => p x) ((h.zpow_right n).eq)
    simp only [Perm.mul_apply] at h2
    rw [h2, inv_zpow, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  have key : ∀ x, ¬ ρ.SameCycle x (s x) := by
    rintro x ⟨n, hn⟩
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · refine h0 ((ρ ^ m) x) ((ρ ^ m).injective ((hinv m x).trans ?_))
      rw [← hn, two_mul, zpow_add, Perm.mul_apply]
    · refine h1 (s ((ρ ^ m) x)) (((ρ ^ m).injective ((hinv m x).trans ?_)).symm)
      rw [← hρ, ← hn, two_mul, add_assoc, zpow_add, Perm.mul_apply, add_comm m 1, zpow_one_add,
        Perm.mul_apply]
  let S := Perm.SameCycle.setoid ρ
  let _ : LinearOrder (Quotient S) := linearOrderOfSTO WellOrderingRel
  have hne : ∀ x, (⟦x⟧ : Quotient S) ≠ ⟦s x⟧ := fun x e => key x (Quotient.eq.1 e)
  have hc : ∀ x, (⟦ρ x⟧ : Quotient S) = ⟦x⟧ := fun x =>
    Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl ρ x))
  have h2 : ∀ x, (⟦τ x⟧ : Quotient S) = ⟦s x⟧ := fun x => by rw [← hc (s x), hρ, hs]
  have h3 : ∀ x, (⟦s (τ x)⟧ : Quotient S) = ⟦x⟧ := fun x => by rw [← hc (s (τ x)), hρ, hs, hτ]
  refine ⟨fun x => decide ((⟦x⟧ : Quotient S) < ⟦s x⟧), fun x => ?_⟩
  have h4 : decide ((⟦s x⟧ : Quotient S) < ⟦x⟧) = !decide ((⟦x⟧ : Quotient S) < ⟦s x⟧) := by
    rw [← decide_not, decide_eq_decide, not_lt]
    exact ⟨le_of_lt, fun h => h.lt_of_ne (hne x).symm⟩
  beta_reduce
  rw [h2, h3, show σ x = s x from rfl, hs]
  exact ⟨h4, h4⟩

/-- **Curves whose ends meet in pairs can be directed coherently.** Here `σ` takes every end to the
other end of its curve, and two different ends meet when `p` takes them to the same place. -/
theorem exists_bool_of_meet {α β : Type*} {σ : α → α} (hσ : Involutive σ) (h0 : ∀ x, σ x ≠ x)
    {p : α → β} (hp : ∀ x y z, p x = p y → p x = p z → x = y ∨ x = z ∨ y = z) :
    ∃ u : α → Bool, (∀ x, u (σ x) = !u x) ∧ ∀ x y, p x = p y → x ≠ y → u y = !u x := by
  classical
  let τ : α × Bool → α × Bool := fun x =>
    if h : ∃ y, y ≠ x.1 ∧ p y = p x.1 then (h.choose, x.2) else (x.1, !x.2)
  have hpos : ∀ (x y : α) b, p x = p y → x ≠ y → τ (x, b) = (y, b) := by
    intro x y b h hne
    have h' : ∃ y, y ≠ x ∧ p y = p x := ⟨y, hne.symm, h.symm⟩
    have e : τ (x, b) = (h'.choose, b) := dif_pos h'
    rw [e]
    have h2 := h'.choose_spec
    obtain e | e | e := hp x y h'.choose h h2.2.symm
    exacts [(hne e).elim, (h2.1 e.symm).elim, by rw [← e]]
  have hneg : ∀ (x : α) b, (¬ ∃ y, y ≠ x ∧ p y = p x) → τ (x, b) = (x, !b) := fun x b h => dif_neg h
  obtain ⟨u, hu⟩ := exists_bool_of_involutive (σ := fun x : α × Bool => (σ x.1, x.2)) (τ := τ)
    (fun x => by simp [hσ x.1]) (fun x => by
      by_cases h : ∃ y, y ≠ x.1 ∧ p y = p x.1
      · obtain ⟨y, h1, h2⟩ := h
        rw [show x = (x.1, x.2) from rfl, hpos x.1 y x.2 h2.symm h1.symm, hpos y x.1 x.2 h2 h1]
      · rw [show x = (x.1, x.2) from rfl, hneg _ _ h, hneg _ _ h, Bool.not_not])
    (fun x e => h0 x.1 (congrArg Prod.fst e)) (fun x e => by
      by_cases h : ∃ y, y ≠ x.1 ∧ p y = p x.1
      · obtain ⟨y, h1, h2⟩ := h
        rw [show x = (x.1, x.2) from rfl, hpos x.1 y x.2 h2.symm h1.symm] at e
        exact h1 (congrArg Prod.fst e)
      · rw [show x = (x.1, x.2) from rfl, hneg _ _ h] at e
        exact Bool.not_ne_self _ (congrArg Prod.snd e))
  exact ⟨fun x => u (x, true), fun x => (hu (x, true)).1, fun x y h hne =>
    (congrArg u (hpos x y true h hne)).symm.trans (hu (x, true)).2⟩

theorem mem_orientedCarrier_of_reverse {T : TangleB a c} {s : Fin a → Bool} {r : Fin c → Bool}
    {p v : ℝ × ℝ × ℝ} (h : (p, v) ∈ (T.reverse s r).orientedCarrier) :
    (p, v) ∈ T.orientedCarrier ∨ (p, -v) ∈ T.orientedCarrier := by
  obtain ⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩ := h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hd : deriv ((T.reverse s r).arc i) t = _ :=
      deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t
    rw [hd]
    cases hs : s i
    · exact Or.inl (Or.inl ⟨i, _, revParam_mem_Icc (s i) ht, k, hk, by simp [reverse_arc, hs]⟩)
    · exact Or.inr (Or.inl ⟨i, _, revParam_mem_Icc (s i) ht, k, hk, by simp [reverse_arc, hs]⟩)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hd : deriv ((T.reverse s r).circle j) t = _ := deriv_comp_negParam (r j) (T.circle j) t
    rw [hd]
    cases hr : r j
    · exact Or.inl (Or.inr ⟨j, negParam false t, k, hk, by simp [reverse_circle, hr]⟩)
    · exact Or.inr (Or.inr ⟨j, negParam true t, k, hk, by simp [reverse_circle, hr]⟩)

/-- When `u` tells the final points of the arcs from the initial ones, the arcs can be directed in
this way. -/
theorem exists_endPoint_reverse_iff (T : TangleB a c) {u : Fin a × Bool → Bool}
    (hu : ∀ i b, u (i, !b) = !u (i, b)) (r : Fin c → Bool) (b : Bool) (p : ℝ × ℝ × ℝ) :
    (∃ i, (T.reverse (fun i => u (i, false)) r).endPoint (i, b) = p) ↔
      ∃ e, T.endPoint e = p ∧ u e = b := by
  have h : ∀ i, (T.reverse (fun i => u (i, false)) r).endPoint (i, b) =
      T.endPoint (i, xor b (u (i, false))) := fun i => by
    simp only [endPoint, reverse_arc]
    cases u (i, false) <;> cases b <;> simp [revParam]
  have h' : ∀ i, u (i, true) = !u (i, false) := fun i => hu i false
  constructor
  · rintro ⟨i, e⟩
    refine ⟨_, (h i).symm.trans e, ?_⟩
    cases hb : u (i, false) <;> cases b <;> simp [h', hb]
  · rintro ⟨⟨i, b'⟩, e, rfl⟩
    refine ⟨i, (h i).trans ((congrArg (fun b => T.endPoint (i, b)) ?_).trans e)⟩
    cases hb : u (i, false) <;> cases b' <;> simp [h', hb]

/-- **Matching directions.** If two tangles meet the common face in the same points, then some arcs
can be reversed in such a way that the directions there agree. -/
theorem exists_reverse_match (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (h : ∀ x, (x, 0, T₁.height) ∈ T₁.carrier ↔ (x, 0, 0) ∈ T₂.carrier) :
    ∃ (s₁ : Fin a₁ → Bool) (s₂ : Fin a₂ → Bool), ∀ r₁ r₂ x,
      ((∃ i, (T₂.reverse s₂ r₂).arc i 0 = (x, 0, 0)) ↔
        ∃ i, (T₁.reverse s₁ r₁).arc i 1 = (x, 0, T₁.height)) ∧
      ((∃ i, (T₂.reverse s₂ r₂).arc i 1 = (x, 0, 0)) ↔
        ∃ i, (T₁.reverse s₁ r₁).arc i 0 = (x, 0, T₁.height)) := by
  -- the ends of both tangles, in the order of the heights
  let p : (Fin a₁ × Bool) ⊕ (Fin a₂ × Bool) → ℝ × ℝ × ℝ :=
    Sum.elim T₁.endPoint fun e => T₂.endPoint e + (0, 0, T₁.height)
  have h1 : ∀ e e', p (.inl e) = p (.inl e') → e = e' := fun e e' h => T₁.endPoint_injective h
  have h2 : ∀ e e', p (.inr e) = p (.inr e') → e = e' := fun e e' h =>
    T₂.endPoint_injective (add_right_cancel h)
  obtain ⟨u, hu, hm⟩ := exists_bool_of_meet
    (σ := Sum.map (fun e : Fin a₁ × Bool => (e.1, !e.2)) fun e : Fin a₂ × Bool => (e.1, !e.2))
    (by rintro (e | e) <;> simp) (by rintro (e | e) h <;> simp [Prod.ext_iff] at h) (p := p) (by
      rintro (x | x) (y | y) (z | z) e e'
      · exact Or.inl (congrArg _ (h1 _ _ e))
      · exact Or.inl (congrArg _ (h1 _ _ e))
      · exact Or.inr (Or.inl (congrArg _ (h1 _ _ e')))
      · exact Or.inr (Or.inr (congrArg _ (h2 _ _ (e.symm.trans e'))))
      · exact Or.inr (Or.inr (congrArg _ (h1 _ _ (e.symm.trans e'))))
      · exact Or.inr (Or.inl (congrArg _ (h2 _ _ e')))
      · exact Or.inl (congrArg _ (h2 _ _ e))
      · exact Or.inl (congrArg _ (h2 _ _ e)))
  have hz₁ : ∀ x, (x, 0, T₁.height) ∈ T₁.carrier ↔ ∃ e, T₁.endPoint e = (x, 0, T₁.height) :=
    fun x => ⟨fun hx => T₁.range_endPoint.ge ⟨hx, Or.inr rfl⟩,
      fun ⟨e, he⟩ => he ▸ T₁.endPoint_mem_carrier e⟩
  have hz₂ : ∀ x, (x, 0, 0) ∈ T₂.carrier ↔ ∃ e, T₂.endPoint e = (x, 0, 0) :=
    fun x => ⟨fun hx => T₂.range_endPoint.ge ⟨hx, Or.inl rfl⟩,
      fun ⟨e, he⟩ => he ▸ T₂.endPoint_mem_carrier e⟩
  have key : ∀ b x, (∃ e, T₂.endPoint e = (x, 0, 0) ∧ u (.inr e) = b) ↔
      ∃ e, T₁.endPoint e = (x, 0, T₁.height) ∧ u (.inl e) = !b := by
    have hp : ∀ {e e' x}, T₁.endPoint e = (x, 0, T₁.height) → T₂.endPoint e' = (x, 0, 0) →
        u (.inr e') = !u (.inl e) := fun {e e' x} he he' => hm (.inl e) (.inr e') (by
      simp [p, he, he']) Sum.inl_ne_inr
    intro b x
    constructor
    · rintro ⟨e', he', rfl⟩
      obtain ⟨e, he⟩ := (hz₁ x).1 ((h x).2 ((hz₂ x).2 ⟨e', he'⟩))
      exact ⟨e, he, by rw [hp he he', Bool.not_not]⟩
    · rintro ⟨e, he, hb⟩
      obtain ⟨e', he'⟩ := (hz₂ x).1 ((h x).1 ((hz₁ x).2 ⟨e, he⟩))
      exact ⟨e', he', by rw [hp he he', hb, Bool.not_not]⟩
  refine ⟨fun i => u (.inl (i, false)), fun i => u (.inr (i, false)), fun r₁ r₂ x => ?_⟩
  have e₁ := fun b => exists_endPoint_reverse_iff T₁ (u := fun e => u (.inl e))
    (fun i b => hu (.inl (i, b))) r₁ b (x, 0, T₁.height)
  have e₂ := fun b => exists_endPoint_reverse_iff T₂ (u := fun e => u (.inr e))
    (fun i b => hu (.inr (i, b))) r₂ b (x, 0, 0)
  exact ⟨(e₂ false).trans ((key false x).trans (e₁ true).symm),
    (e₂ true).trans ((key true x).trans (e₁ false).symm)⟩

end TangleB
