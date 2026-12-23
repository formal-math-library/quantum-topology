/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.LinkPoly.Contraction

/-!
# Exchanging the sides at two points of a flag surface

Two flags `a` and `b` with different sides are sewn to one another instead, so the flags that
were their mates are sewn as well.  The circles of the changed pairing with any involution are one
more, as many, or one fewer than before.  The defect of a flag surface, twice the number of its
components less its Euler characteristic, rises in such an exchange at most by the number that
the points fail to be one more.

## Main definitions

* `NormalSurfaces.FlagMove.repair`: the pairing after the exchange.
* `NormalSurfaces.FlagMove.defect`: twice the components less the Euler characteristic.
* `NormalSurfaces.FlagMove.IsSpherical`: the defect vanishes.

## Main results

* `NormalSurfaces.FlagMove.numCircles_repair`: the three cases of the count.
* `NormalSurfaces.FlagMove.defect_repair_le`: the defect of a step that adds a point.
* `NormalSurfaces.FlagMove.defect_repair_le_of_split`,
  `NormalSurfaces.FlagMove.defect_repair_le_of_tube`: the two kinds of first steps.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.FlagMove

variable {Φ : Type*}

/-- Twice the number of components less the Euler characteristic. -/
noncomputable def defect (r₀ r₁ r₂ : Perm Φ) : ℤ :=
  2 * Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) - eulerChar r₀ r₁ r₂

/-- Every component is a sphere: the Euler characteristic is twice the number of components. -/
def IsSpherical (r₀ r₁ r₂ : Perm Φ) : Prop :=
  defect r₀ r₁ r₂ = 0

/-- A flag surface has at most twice as many classes of the two products as components. -/
theorem card_quotient_sameCycle_sup_le [Finite Φ] {r₀ r₁ r₂ : Perm Φ}
    (h : IsFlagSurface r₀ r₁ r₂) :
    Nat.card (Quotient (Perm.SameCycle.setoid (r₂ * r₁) ⊔ Perm.SameCycle.setoid (r₁ * r₀))) ≤
      2 * Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) := by
  classical
  set R := Perm.SameCycle.setoid (r₂ * r₁) ⊔ Perm.SameCycle.setoid (r₁ * r₀) with hR
  have ha : ∀ {u v : Φ}, (r₂ * r₁).SameCycle u v → R u v := fun huv =>
    (le_sup_left : Perm.SameCycle.setoid (r₂ * r₁) ≤ R) huv
  have hb : ∀ {u v : Φ}, (r₁ * r₀).SameCycle u v → R u v := fun huv =>
    (le_sup_right : Perm.SameCycle.setoid (r₁ * r₀) ≤ R) huv
  have h0 : ∀ φ, R (r₁ φ) (r₀ φ) := fun φ =>
    Setoid.symm' R (hb ⟨1, by simp [h.invol₀]⟩)
  have h2 : ∀ φ, R (r₁ φ) (r₂ φ) := fun φ => ha ⟨1, by simp [h.invol₁]⟩
  have hflip : R ≤ Setoid.comap r₁ R := by
    refine sup_le (fun u v huv => ?_) fun u v huv => ?_
    · exact ha ((sameCycle_alpha_iff h.invol₁ h.invol₂ u v).2 huv)
    · have h1 := hb ((sameCycle_alpha_iff h.invol₀ h.invol₁ u v).2 huv)
      exact Setoid.trans' R (h0 u) (Setoid.trans' R h1 (Setoid.symm' R (h0 v)))
  let f : Quotient (flagSetoid r₀ r₁ r₂) × Bool → Quotient R := fun p =>
    Quotient.mk R (if p.2 then r₁ p.1.out else p.1.out)
  have hflip' : ∀ {u v : Φ}, R u v → R (r₁ u) (r₁ v) := fun huv => hflip huv
  let S : Setoid Φ := ⟨fun φ ψ => R φ ψ ∨ R (r₁ φ) ψ,
    fun φ => Or.inl (Setoid.refl' R φ), ?_, ?_⟩
  · have hle : flagSetoid r₀ r₁ r₂ ≤ S :=
      flagSetoid_le (fun φ => Or.inr (h0 φ)) (fun φ => Or.inr (Setoid.refl' R _))
        fun φ => Or.inr (h2 φ)
    have hf : Function.Surjective f := fun q => by
      induction q using Quotient.inductionOn with
      | _ ψ =>
        rcases hle (Quotient.exact (Quotient.out_eq (Quotient.mk (flagSetoid r₀ r₁ r₂) ψ))) with
          e | e
        · exact ⟨(Quotient.mk _ ψ, false), Quotient.sound e⟩
        · exact ⟨(Quotient.mk _ ψ, true), Quotient.sound e⟩
    have := Nat.card_le_card_of_surjective f hf
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at this
  · rintro φ ψ (e | e)
    · exact Or.inl (Setoid.symm' R e)
    · exact Or.inr (Setoid.symm' R (by simpa [h.invol₁] using hflip' e))
  · rintro φ ψ χ (e | e) (e' | e')
    · exact Or.inl (Setoid.trans' R e e')
    · exact Or.inr (Setoid.trans' R (hflip' e) e')
    · exact Or.inr (Setoid.trans' R e e')
    · exact Or.inl (Setoid.trans' R (by simpa [h.invol₁] using hflip' e) e')

/-- The defect of a flag surface is not negative. -/
theorem defect_nonneg [Finite Φ] {r₀ r₁ r₂ : Perm Φ} (h : IsFlagSurface r₀ r₁ r₂) :
    0 ≤ defect r₀ r₁ r₂ := by
  classical
  obtain ⟨g, hg⟩ := Perm.exists_genus (r₂ * r₁) (r₁ * r₀)
  have hab : r₂ * r₁ * (r₁ * r₀) = r₂ * r₀ := by
    ext φ; simp [h.invol₁]
  rw [hab, card_sameCycle_quotient h.invol₁ h.ne₁ h.invol₂ h.ne₂,
    card_sameCycle_quotient h.invol₀ h.ne₀ h.invol₁ h.ne₁,
    card_sameCycle_quotient h.invol₀ h.ne₀ h.invol₂ h.ne₂, h.card_eq_four_mul] at hg
  have := card_quotient_sameCycle_sup_le h
  unfold defect eulerChar
  omega

variable [DecidableEq Φ]

/-- The pairing `τ` with `a` sewn to `b` and their former mates to one another. -/
def repair (τ : Perm Φ) (a b : Φ) : Perm Φ :=
  swap (τ a) b * τ * swap (τ a) b

variable {τ : Perm Φ} {a b : Φ}

/-- The exchanged pairing is an involution. -/
theorem repair_repair (hτ : ∀ x, τ (τ x) = x) (x : Φ) :
    repair τ a b (repair τ a b x) = x := by
  simp [repair, hτ]

/-- The exchanged pairing has no fixed point. -/
theorem repair_ne (hτ' : ∀ x, τ x ≠ x) (x : Φ) : repair τ a b x ≠ x := fun e =>
  hτ' (swap (τ a) b x) <| (swap (τ a) b).injective <| by
    rw [swap_apply_self]; exact e

/-- The values of the exchanged pairing. -/
theorem repair_apply (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) :
    repair τ a b a = b ∧ repair τ a b b = a ∧ repair τ a b (τ a) = τ b ∧
      repair τ a b (τ b) = τ a := by
  have h1 : swap (τ a) b a = a := swap_apply_of_ne_of_ne (hτ' a).symm hab
  have h2 : swap (τ a) b (τ b) = τ b :=
    swap_apply_of_ne_of_ne (fun e => hab (τ.injective e.symm)) (hτ' b)
  have h3 : repair τ a b a = b := by simp [repair, h1]
  have h4 : repair τ a b (τ a) = τ b := by simp [repair, h2]
  exact ⟨h3, (congrArg (repair τ a b) h3).symm.trans (repair_repair hτ a), h4,
    (congrArg (repair τ a b) h4).symm.trans (repair_repair hτ (τ a))⟩

/-- Elsewhere the pairing is as before. -/
theorem repair_of_ne (hτ : ∀ x, τ (τ x) = x) {x : Φ} (ha : x ≠ a) (ha' : x ≠ τ a) (hb : x ≠ b)
    (hb' : x ≠ τ b) : repair τ a b x = τ x := by
  have h1 : swap (τ a) b x = x := swap_apply_of_ne_of_ne ha' hb
  have h2 : τ x ≠ τ a := fun e => ha (τ.injective e)
  have h3 : τ x ≠ b := fun e => hb' (by rw [← e, hτ])
  simp [repair, h1, swap_apply_of_ne_of_ne h2 h3]

variable [Finite Φ] {α : Perm Φ}

/-- **The circles after an exchange**: two merge into one; or one splits in two; or one is cut
and joined up again. -/
theorem numCircles_repair (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) (hab' : τ a ≠ b) :
    numCircles α (repair τ a b) + 1 = numCircles α τ ∧
        ¬ circleSetoid α τ a b ∧ circleSetoid α (repair τ a b) a (τ a) ∨
      numCircles α (repair τ a b) = numCircles α τ + 1 ∧
        circleSetoid α τ a b ∧ ¬ circleSetoid α (repair τ a b) a (τ a) ∨
      numCircles α (repair τ a b) = numCircles α τ ∧
        circleSetoid α τ a b ∧ circleSetoid α (repair τ a b) a (τ a) ∧
        ¬ ∃ ε : Φ → Bool, (∀ x, ε (α x) = !ε x) ∧ (∀ x, ε (τ x) = !ε x) ∧ ε a ≠ ε b := by
  set a' := τ a with ha'
  set b' := τ b with hb'
  set S : Set Φ := {a, a', b, b'} with hS
  have ta : τ a' = a := hτ a
  have tb : τ b' = b := hτ b
  have n1 : a ≠ a' := (hτ' a).symm
  have n2 : a ≠ b' := fun e => hab' (by rw [ha', e, tb])
  have n3 : a' ≠ b' := fun e => hab (τ.injective e)
  have n4 : b ≠ b' := (hτ' b).symm
  have hmem : ∀ x, τ x ∈ S ↔ x ∈ S := by
    intro x
    simp only [hS, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl (by rw [← hτ x, h]))
      · exact Or.inl (τ.injective h)
      · exact Or.inr (Or.inr (Or.inr (by rw [← hτ x, h])))
      · exact Or.inr (Or.inr (Or.inl (τ.injective h)))
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inr (Or.inl rfl), Or.inl ta, Or.inr (Or.inr (Or.inr rfl)),
        Or.inr (Or.inr (Or.inl tb))]
  classical
  let τ₀' : Φ → Φ := fun x => if x ∈ S then x else τ x
  have hinv : Function.Involutive τ₀' := fun x => by
    by_cases hx : x ∈ S
    · simp [τ₀', hx]
    · simp [τ₀', hx, hmem, hτ]
  let τ₀ : Perm Φ := Function.Involutive.toPerm τ₀' hinv
  have hfix : ∀ x, τ₀ x = x ↔ x = a ∨ x = a' ∨ x = b ∨ x = b' := by
    intro x
    by_cases hx : x ∈ S
    · simp only [τ₀, Function.Involutive.coe_toPerm, τ₀', hx, if_true, true_iff]
      simpa [hS] using hx
    · simp only [τ₀, Function.Involutive.coe_toPerm, τ₀', hx, if_false, hτ' x, false_iff]
      simpa [hS] using hx
  have hoff : ∀ x, x ≠ a → x ≠ a' → x ≠ b → x ≠ b' → τ x = τ₀ x := fun x h h₁ h₂ h₃ => by
    have hx : x ∉ S := by simp [hS, h, h₁, h₂, h₃]
    simp [τ₀, τ₀', hx]
  obtain ⟨r1, r2, r3, r4⟩ := repair_apply hτ hτ' hab
  let τ₃ : Φ → Φ := fun x => if x = a then b' else if x = b' then a
    else if x = a' then b else if x = b then a' else τ x
  have h₃ : ∀ x, x ≠ a → x ≠ a' → x ≠ b → x ≠ b' → τ₃ x = τ₀ x := fun x h h₁ h₂ h₄ => by
    simp [τ₃, h, h₁, h₂, h₄, hoff x h h₁ h₂ h₄]
  have h₂ : ∀ x, x ≠ a → x ≠ a' → x ≠ b → x ≠ b' → repair τ a b x = τ₀ x := fun x h h₁ h₅ h₄ => by
    rw [repair_of_ne hτ h h₁ h₅ h₄, hoff x h h₁ h₅ h₄]
  have f1 : τ₀ a = a := (hfix a).2 (Or.inl rfl)
  have f2 : τ₀ a' = a' := (hfix a').2 (Or.inr (Or.inl rfl))
  have f3 : τ₀ b = b := (hfix b).2 (Or.inr (Or.inr (Or.inl rfl)))
  have f4 : τ₀ b' = b' := (hfix b').2 (Or.inr (Or.inr (Or.inr rfl)))
  have e₁ : circleSetoid α τ = circleSetoid α τ₀ ⊔ Setoid.ofPair a a' ⊔ Setoid.ofPair b b' :=
    circleSetoid_eq_sup α τ₀ τ a a' b b' hoff ⟨f1, f2, f3, f4⟩ ⟨rfl, ta, rfl, tb⟩
  have e₂ : circleSetoid α (repair τ a b) =
      circleSetoid α τ₀ ⊔ Setoid.ofPair a b ⊔ Setoid.ofPair a' b' :=
    circleSetoid_eq_sup α τ₀ (repair τ a b) a b a' b'
      (fun x h h₁ h₅ h₄ => h₂ x h h₅ h₁ h₄) ⟨f1, f3, f2, f4⟩ ⟨r1, r2, r3, r4⟩
  rcases three_transitions_aux α τ₀ τ (repair τ a b) τ₃ a a' b b' hα hα' (fun x => hinv x) hfix
      n1 hab n2 hab' n3 n4 hoff ⟨rfl, ta, rfl, tb⟩ h₂ ⟨r1, r2, r3, r4⟩ h₃
      ⟨by simp [τ₃], by simp [τ₃, n2.symm], by simp [τ₃, n1.symm, n3],
        by simp [τ₃, hab.symm, n4, hab'.symm]⟩ with
    ⟨c1, c2, c3, c4, c5, -, -⟩ | ⟨c1, c2, c3, c4, c5, -, -⟩ | ⟨c1, c2, c3, c4, c5, c6, col⟩
  · refine Or.inl ⟨c5, ?_, ?_⟩
    · rw [e₁, Setoid.sup_ofPair_eq_self _ c1, Setoid.sup_ofPair_eq_self _ c4]
      exact c2
    · rw [e₂]
      exact (le_sup_left.trans le_sup_left : circleSetoid α τ₀ ≤ _) c1
  · refine Or.inr (Or.inl ⟨c5.symm, ?_, ?_⟩)
    · rw [e₁]
      exact (le_sup_left.trans le_sup_left : circleSetoid α τ₀ ≤ _) c1
    · rw [e₂, Setoid.sup_ofPair_eq_self _ c1, Setoid.sup_ofPair_eq_self _ c4]
      exact c2
  · refine Or.inr (Or.inr ⟨by omega, ?_, ?_, ?_⟩)
    · rw [e₁]
      exact Setoid.trans' _ ((le_sup_right.trans le_sup_left :
          Setoid.ofPair a a' ≤ _) (Setoid.ofPair_rel _ _))
        ((le_sup_left.trans le_sup_left : circleSetoid α τ₀ ≤ _) c4)
    · rw [e₂]
      exact Setoid.trans' _ ((le_sup_left.trans le_sup_left : circleSetoid α τ₀ ≤ _) c1)
        (Setoid.symm' _ ((le_sup_right : Setoid.ofPair a' b' ≤ _) (Setoid.ofPair_rel _ _)))
    · rintro ⟨ε, hεα, hετ, hne⟩
      refine hne ?_
      have := col ε hεα fun x hx => by
        have hx' := (not_congr (hfix x)).1 hx
        simp only [not_or] at hx'
        rw [← hoff x hx'.1 hx'.2.1 hx'.2.2.1 hx'.2.2.2, hετ]
      rw [hb', hετ] at this
      exact (Bool.not_inj this).symm

/-- An exchange makes at most one circle more. -/
theorem numCircles_repair_le (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) (hab' : τ a ≠ b) :
    numCircles α (repair τ a b) ≤ numCircles α τ + 1 := by
  rcases numCircles_repair hα hα' hτ hτ' hab hab' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega

variable {r₀ r₂ : Perm Φ}

omit [Finite Φ] in
/-- The exchanged surface is a flag surface. -/
theorem isFlagSurface_repair (h : IsFlagSurface r₀ τ r₂) (a b : Φ) :
    IsFlagSurface r₀ (repair τ a b) r₂ :=
  ⟨h.invol₀, repair_repair h.invol₁, h.invol₂, h.ne₀, repair_ne h.ne₁, h.ne₂, h.comm, h.ne₀₂⟩

omit [Finite Φ] in
/-- Old connections survive an exchange once the two new sides at `a` are joined. -/
theorem flagSetoid_le_repair_sup (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b) :
    flagSetoid r₀ τ r₂ ≤ flagSetoid r₀ (repair τ a b) r₂ ⊔ Setoid.ofPair a (τ a) := by
  obtain ⟨h1, h2, h3, h4⟩ := repair_apply h.invol₁ h.ne₁ hab
  set T := flagSetoid r₀ (repair τ a b) r₂ ⊔ Setoid.ofPair a (τ a) with hT
  have hl : flagSetoid r₀ (repair τ a b) r₂ ≤ T := le_sup_left
  have hp : T a (τ a) :=
    (le_sup_right : Setoid.ofPair a (τ a) ≤ T) (Setoid.ofPair_rel _ _)
  have hs := fun x => hl (flagSetoid_apply₁ r₀ (repair τ a b) r₂ x)
  refine flagSetoid_le (fun x => hl (flagSetoid_apply₀ _ _ _ x)) (fun x => ?_)
    fun x => hl (flagSetoid_apply₂ _ _ _ x)
  have ha := hs a
  have ha' := hs (τ a)
  rw [h1] at ha
  rw [h3] at ha'
  have hb : T b (τ b) := Setoid.trans' _ (Setoid.symm' _ ha) (Setoid.trans' _ hp ha')
  by_cases e1 : x = a
  · subst e1; exact hp
  by_cases e2 : x = τ a
  · subst e2; rw [h.invol₁]; exact Setoid.symm' _ hp
  by_cases e3 : x = b
  · subst e3; exact hb
  by_cases e4 : x = τ b
  · subst e4; rw [h.invol₁]; exact Setoid.symm' _ hb
  rw [← repair_of_ne h.invol₁ e1 e2 e3 e4]
  exact hs x

omit [DecidableEq Φ] [Finite Φ] in
/-- The circles at one end lie in the component. -/
theorem flagSetoid_of_circle {r₁ : Perm Φ} {x y : Φ}
    (e : circleSetoid r₀ r₁ x y ∨ circleSetoid r₂ r₁ x y) : flagSetoid r₀ r₁ r₂ x y := by
  rcases e with e | e
  · exact (le_sup_left : circleSetoid r₀ r₁ ≤ flagSetoid r₀ r₁ r₂) e
  · rw [Contraction.circleSetoid_comm] at e
    exact (le_sup_right : circleSetoid r₁ r₂ ≤ flagSetoid r₀ r₁ r₂) e

/-- An exchange makes at most one component more, and none unless it separates both circles. -/
theorem card_components_repair (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b) :
    Nat.card (Quotient (flagSetoid r₀ (repair τ a b) r₂)) ≤
        Nat.card (Quotient (flagSetoid r₀ τ r₂)) + 1 ∧
      (circleSetoid r₀ (repair τ a b) a (τ a) ∨ circleSetoid r₂ (repair τ a b) a (τ a) →
        Nat.card (Quotient (flagSetoid r₀ (repair τ a b) r₂)) ≤
            Nat.card (Quotient (flagSetoid r₀ τ r₂)) ∧
          (¬ flagSetoid r₀ τ r₂ a b →
            Nat.card (Quotient (flagSetoid r₀ (repair τ a b) r₂)) + 1 ≤
              Nat.card (Quotient (flagSetoid r₀ τ r₂)))) := by
  have hle := flagSetoid_le_repair_sup h hab hab'
  refine ⟨?_, fun e => ?_⟩
  · have h1 := Setoid.card_quotient_le_sup_ofPair_add_one
      (flagSetoid r₀ (repair τ a b) r₂) a (τ a)
    have h2 := Setoid.card_quotient_le_of_le hle
    omega
  · have e' := flagSetoid_of_circle e
    rw [Setoid.sup_ofPair_eq_self _ e'] at hle
    refine ⟨Setoid.card_quotient_le_of_le hle, fun hn => ?_⟩
    have h' : flagSetoid r₀ τ r₂ ⊔ Setoid.ofPair a b ≤ flagSetoid r₀ (repair τ a b) r₂ := by
      refine sup_le hle (Setoid.eqvGen_le ?_)
      rintro x y ⟨rfl, rfl⟩
      have := flagSetoid_apply₁ r₀ (repair τ x y) r₂ x
      rwa [(repair_apply h.invol₁ h.ne₁ hab).1] at this
    have := Setoid.card_quotient_sup_ofPair_of_not_rel _ hn
    have := Setoid.card_quotient_le_of_le h'
    omega

/-- **An exchange that adds a point does not raise the defect.** -/
theorem defect_repair_le (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hpoints : numCircles r₂ (repair τ a b) = numCircles r₂ τ + 1) :
    defect r₀ (repair τ a b) r₂ ≤ defect r₀ τ r₂ := by
  obtain ⟨hk, hk'⟩ := card_components_repair h hab hab'
  have hc := Contraction.numCircles_comm (H := Φ)
  rcases numCircles_repair h.invol₀ h.ne₀ h.invol₁ h.ne₁ hab hab' with
    ⟨hF, -, e⟩ | ⟨hF, -, -⟩ | ⟨hF, -, e, -⟩
  · have := (hk' (Or.inl e)).1
    unfold defect eulerChar
    rw [hc (repair τ a b) r₂, hc τ r₂]
    omega
  · unfold defect eulerChar
    rw [hc (repair τ a b) r₂, hc τ r₂]
    omega
  · have := (hk' (Or.inl e)).1
    unfold defect eulerChar
    rw [hc (repair τ a b) r₂, hc τ r₂]
    omega

/-- **A first exchange that splits a polygon**: two points become one and the defect does not
rise.  That the polygon splits follows from a sign that changes along it. -/
theorem defect_repair_le_of_split (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hPQ : ¬ circleSetoid r₂ τ a b) (hsame : circleSetoid r₀ τ a b) {ε : Φ → Bool}
    (hε₀ : ∀ x, ε (r₀ x) = !ε x) (hε₁ : ∀ x, ε (τ x) = !ε x) (hεab : ε a ≠ ε b) :
    numCircles r₂ (repair τ a b) + 1 = numCircles r₂ τ ∧
      defect r₀ (repair τ a b) r₂ ≤ defect r₀ τ r₂ := by
  obtain ⟨-, hk'⟩ := card_components_repair h hab hab'
  have hc := Contraction.numCircles_comm (H := Φ)
  rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab' with
    ⟨hV, -, eV⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
  · refine ⟨hV, ?_⟩
    have hkk := (hk' (Or.inr eV)).1
    rcases numCircles_repair h.invol₀ h.ne₀ h.invol₁ h.ne₁ hab hab' with
      ⟨-, e, -⟩ | ⟨hF, -⟩ | ⟨-, -, -, hno⟩
    · exact absurd hsame e
    · unfold defect eulerChar
      rw [hc (repair τ a b) r₂, hc τ r₂]
      omega
    · exact absurd ⟨ε, hε₀, hε₁, hεab⟩ hno
  · exact absurd e hPQ
  · exact absurd e hPQ

/-- **A first exchange between two components**: two points become one and the defect does not
rise. -/
theorem defect_repair_le_of_tube (h : IsFlagSurface r₀ τ r₂) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hcomp : ¬ flagSetoid r₀ τ r₂ a b) :
    numCircles r₂ (repair τ a b) + 1 = numCircles r₂ τ ∧
      defect r₀ (repair τ a b) r₂ ≤ defect r₀ τ r₂ := by
  obtain ⟨-, hk'⟩ := card_components_repair h hab hab'
  have hc := Contraction.numCircles_comm (H := Φ)
  rcases numCircles_repair h.invol₂ h.ne₂ h.invol₁ h.ne₁ hab hab' with
    ⟨hV, -, eV⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
  · refine ⟨hV, ?_⟩
    have hkk := (hk' (Or.inr eV)).2 hcomp
    rcases numCircles_repair h.invol₀ h.ne₀ h.invol₁ h.ne₁ hab hab' with
      ⟨hF, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    · unfold defect eulerChar
      rw [hc (repair τ a b) r₂, hc τ r₂]
      omega
    · exact absurd (flagSetoid_of_circle (Or.inl e)) hcomp
    · exact absurd (flagSetoid_of_circle (Or.inl e)) hcomp
  · exact absurd (flagSetoid_of_circle (Or.inr e)) hcomp
  · exact absurd (flagSetoid_of_circle (Or.inr e)) hcomp

end NormalSurfaces.FlagMove
