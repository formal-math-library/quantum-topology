import Canon.Lemmas.LinkPoly.FoamEvaluation.SuccessorParity

/-!
# Uncrossing directed circles

Directed circles are given by a permutation of their edges.  Where two of them pass through one
point they may be reconnected there, and each reconnection changes their number by one.  If the
edges are of two kinds, the kind changes along the circles exactly at such points, and the
reconnected circles of the first kind pass through an even number of them, the circles are as many
modulo two as those of the two kinds together.

* `Equiv.Perm.card_cycles_subtypePerm_add`: the cycles inside and outside an invariant set.
* `Equiv.Perm.card_cycles_sigmaCongrRight`: the cycles of a family of permutations.
* `Equiv.Perm.exists_uncrossed`: the reconnected circles and their number modulo two.
-/

namespace Equiv.Perm

variable {E V : Type*}

/-- The cycles of a permutation are those inside an invariant set and those outside it. -/
theorem card_cycles_subtypePerm_add [Finite E] (f : Perm E) {p : E → Prop}
    (h : ∀ x, p (f x) ↔ p x) :
    Nat.card (Quotient (SameCycle.setoid (f.subtypePerm h))) +
        Nat.card (Quotient (SameCycle.setoid
          (f.subtypePerm (p := fun x => ¬ p x) fun x => not_congr (h x)))) =
      Nat.card (Quotient (SameCycle.setoid f)) := by
  classical
  rw [← card_cycles_sumCongr]
  exact card_cycles_eq_of_equiv (Equiv.sumCompl p) (by rintro (x | x) <;> rfl)

/-- The cycles of a family of permutations, taken together, are those of its members. -/
theorem card_cycles_sigmaCongrRight {ι : Type*} {X : ι → Type*} [Fintype ι] [∀ i, Finite (X i)]
    (f : ∀ i, Perm (X i)) :
    Nat.card (Quotient (SameCycle.setoid (sigmaCongrRight f))) =
      ∑ i, Nat.card (Quotient (SameCycle.setoid (f i))) := by
  rw [← Nat.card_sigma]
  let mk : (Σ i, X i) → Σ i, Quotient (SameCycle.setoid (f i)) := fun x => ⟨x.1, Quotient.mk _ x.2⟩
  refine Nat.card_congr
    { toFun := Quotient.lift mk fun x y h => SameCycle.rel_of_forall_rel_apply
        (r := fun u v => mk u = mk v) ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
        (fun u => congrArg (Sigma.mk u.1) (Quotient.sound (s := SameCycle.setoid (f u.1))
          ⟨1, by rw [zpow_one]; rfl⟩)) h
      invFun := fun q => Quotient.liftOn q.2 (fun x => Quotient.mk _ ⟨q.1, x⟩) fun x y h =>
        SameCycle.rel_of_forall_rel_apply
          (r := fun u v => (Quotient.mk (SameCycle.setoid (sigmaCongrRight f)) ⟨q.1, u⟩) =
            Quotient.mk _ ⟨q.1, v⟩) ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩
          (fun u => Quotient.sound ⟨1, by simp⟩) h
      left_inv := fun q => Quotient.inductionOn q fun x => rfl
      right_inv := by
        rintro ⟨i, q⟩
        exact Quotient.inductionOn q fun x => rfl }

/-- Let `σ` be the successor permutation of a family of directed circles whose edges `e` lead from
`s e` to `t e` and are of two kinds.  At a point with two edges leading to it, these are of
different kinds and the circles change the kind; elsewhere they keep it.  Then the edges of either
kind form directed circles, and if a mark `μ` on those of the first kind changes along these exactly
at the points with two edges, the three families have an even number of circles. -/
theorem exists_uncrossed [Finite E] {s t : E → V} (σ : Perm E) (hσ : ∀ e, s (σ e) = t e)
    (p : E → Prop) (μ : E → Bool)
    (kind : ∀ e f, e ≠ f → t e = t f → (p e ↔ ¬ p f))
    (keep : ∀ e, (∀ f, t f = t e → f = e) → (p (σ e) ↔ p e) ∧ (p e → μ (σ e) = μ e))
    (change : ∀ e f, e ≠ f → t e = t f → (p (σ f) ↔ p e) ∧ (p e → μ (σ f) ≠ μ e)) :
    ∃ (κ : Perm {e // p e}) (β : Perm {e // ¬ p e}),
      (∀ e, s (κ e).1 = t e.1) ∧ (∀ e, s (β e).1 = t e.1) ∧
        Even (Nat.card (Quotient (SameCycle.setoid σ)) +
          (Nat.card (Quotient (SameCycle.setoid κ)) +
            Nat.card (Quotient (SameCycle.setoid β)))) := by
  classical
  cases nonempty_fintype E
  -- the other edge that leads to the same point
  have hother : ∀ e, ∃ f, t f = t e ∧ ((∃ g, t g = t e ∧ g ≠ e) → f ≠ e) := fun e => by
    by_cases h : ∃ g, t g = t e ∧ g ≠ e
    · obtain ⟨g, hg, hne⟩ := h
      exact ⟨g, hg, fun _ => hne⟩
    · exact ⟨e, rfl, fun h' => absurd h' h⟩
  choose o ho ho' using hother
  have uniq : ∀ e f g, f ≠ e → g ≠ e → t f = t e → t g = t e → f = g := by
    intro e f g hf hg hf' hg'
    by_contra hfg
    have h1 := kind e f hf.symm hf'.symm
    have h2 := kind e g hg.symm hg'.symm
    have h3 := kind f g hfg (hf'.trans hg'.symm)
    tauto
  have hinv : Function.Involutive o := by
    intro e
    by_cases h : o e = e
    · rw [h, h]
    · have h1 : o (o e) ≠ o e := ho' (o e) ⟨e, (ho e).symm, fun h' => h h'.symm⟩
      by_contra h2
      exact h1 (uniq e _ _ h2 h ((ho _).trans (ho e)) (ho e))
  have alone : ∀ e, o e = e → ∀ f, t f = t e → f = e := fun e h f hf => by
    by_contra hne
    exact ho' e ⟨f, hf, hne⟩ h
  let τ : Perm E := hinv.toPerm
  have hp : ∀ e, p ((σ * τ) e) ↔ p e := fun e => by
    show p (σ (o e)) ↔ p e
    by_cases h : o e = e
    · rw [h]
      exact (keep e (alone e h)).1
    · exact (change e (o e) (fun h' => h h'.symm) (ho e).symm).1
  let κ := (σ * τ).subtypePerm hp
  let β := (σ * τ).subtypePerm (p := fun e => ¬ p e) fun e => not_congr (hp e)
  have hμ : ∀ e : {e // p e}, μ e.1 ≠ μ (κ e).1 ↔ o e.1 ≠ e.1 := fun e => by
    show μ e.1 ≠ μ (σ (o e.1)) ↔ _
    by_cases h : o e.1 = e.1
    · simp [h, (keep e.1 (alone e.1 h)).2 e.2]
    · simp only [ne_eq, h, not_false_eq_true, iff_true]
      exact fun h' => (change e.1 (o e.1) (fun h' => h h'.symm) (ho e.1).symm).2 e.2 h'.symm
  have hmoved : Nat.card {e // τ e ≠ e} = 2 * Nat.card {e : {e // p e} // o e.1 ≠ e.1} := by
    let el : {e : {e // p e} // o e.1 ≠ e.1} → {e // τ e ≠ e} := fun e => ⟨e.1.1, e.2⟩
    let er : {e : {e // p e} // o e.1 ≠ e.1} → {e // τ e ≠ e} := fun e =>
      ⟨o e.1.1, fun h => e.2 (hinv.injective h)⟩
    have hk : ∀ e, o e ≠ e → (p e ↔ ¬ p (o e)) := fun e h =>
      kind e (o e) h.symm (ho e).symm
    rw [two_mul, ← Nat.card_sum]
    refine (Nat.card_eq_of_bijective (Sum.elim el er) ⟨?_, ?_⟩).symm
    · rintro (a | a) (b | b) h <;> replace h := congrArg Subtype.val h <;>
        simp only [Sum.elim_inl, Sum.elim_inr, el, er] at h
      · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
      · exact absurd (h ▸ a.1.2) ((hk _ b.2).1 b.1.2)
      · exact absurd (h ▸ b.1.2) ((hk _ a.2).1 a.1.2)
      · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (hinv.injective h)))
    · rintro ⟨e, he⟩
      by_cases h : p e
      · exact ⟨Sum.inl ⟨⟨e, h⟩, he⟩, rfl⟩
      · refine ⟨Sum.inr ⟨⟨o e, not_not.1 (mt (hk e he).2 h)⟩, fun h' => he ?_⟩,
          Subtype.ext (hinv e)⟩
        exact hinv.injective h'
  refine ⟨κ, β, fun e => (hσ _).trans (ho _), fun e => (hσ _).trans (ho _), ?_⟩
  have h1 := even_card_cycles_mul_involution σ τ hinv hmoved
  have h2 := even_card_apply_ne κ fun e => μ e.1
  have h3 : Nat.card {e : {e // p e} // μ e.1 ≠ μ (κ e).1} =
      Nat.card {e : {e // p e} // o e.1 ≠ e.1} :=
    Nat.card_congr (Equiv.subtypeEquivRight hμ)
  rw [h3] at h2
  have h4 : Nat.card (Quotient (SameCycle.setoid κ)) +
      Nat.card (Quotient (SameCycle.setoid β)) = _ := card_cycles_subtypePerm_add (σ * τ) hp
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [← h4] at ha
  exact ⟨a - b, by omega⟩

end Equiv.Perm
