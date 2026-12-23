/-
The curves and components after a band.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Band

/-!
# Curves after a band

What was joined before a band is joined after it, up to joining the two new chords. In
particular a band between two curves joins them into one.

## Main results

* `NormalSurfaces.Knottedness.rel_repair_or`: an old pairing through an exchanged one.
* `NormalSurfaces.Knottedness.circleSetoid_repair_of_not`: an exchange between two circles joins
  them.
* `PatternedComplex.Pattern.isConnected_of_flags`: connectedness, read on the flags.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagMove

variable {Φ : Type*} [DecidableEq Φ] {τ α : Perm Φ} {a b : Φ}

omit [DecidableEq Φ] in
/-- The setoid that also joins the classes of two points. -/
theorem rel_or_le {r : Setoid Φ} {u v : Φ} {x y : Φ}
    (h : Relation.EqvGen (fun x y => r x y ∨ (r u x ∨ r v x) ∧ (r u y ∨ r v y)) x y) :
    r x y ∨ (r u x ∨ r v x) ∧ (r u y ∨ r v y) := by
  induction h with
  | rel x y hxy => exact hxy
  | refl x => exact Or.inl (Setoid.refl' _ x)
  | symm x y _ ih => exact ih.imp (Setoid.symm' _) And.symm
  | trans x y z _ _ ih ih' =>
    have move : ∀ {x y}, r x y → (r u y ∨ r v y) → (r u x ∨ r v x) := fun {x y} e =>
      Or.imp (fun e' => Setoid.trans' _ e' (Setoid.symm' _ e))
        fun e' => Setoid.trans' _ e' (Setoid.symm' _ e)
    rcases ih with e | e <;> rcases ih' with e' | e'
    · exact Or.inl (Setoid.trans' _ e e')
    · exact Or.inr ⟨move e e'.1, e'.2⟩
    · exact Or.inr ⟨e.1, move (Setoid.symm' _ e') e.2⟩
    · exact Or.inr ⟨e.1, e'.2⟩

/-- **An old chord through the exchanged ones**: it is kept, or its ends are joined to the ends
of the chord at `a`. -/
theorem rel_repair_or (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) {r : Setoid Φ}
    (hr : ∀ x, r x (repair τ a b x)) (x : Φ) :
    r x (τ x) ∨ (r a x ∨ r (τ a) x) ∧ (r a (τ x) ∨ r (τ a) (τ x)) := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ' hab
  have hb : r a b := v1 ▸ hr a
  have hb' : r (τ a) (τ b) := v3 ▸ hr (τ a)
  have hK : ∀ z, z = a ∨ z = τ a ∨ z = b ∨ z = τ b → r a z ∨ r (τ a) z := by
    rintro z (rfl | rfl | rfl | rfl)
    exacts [Or.inl (Setoid.refl' _ _), Or.inr (Setoid.refl' _ _), Or.inl hb, Or.inr hb']
  by_cases h : x = a ∨ x = τ a ∨ x = b ∨ x = τ b
  · refine Or.inr ⟨hK x h, hK _ ?_⟩
    rcases h with rfl | rfl | rfl | rfl <;> simp [hτ]
  · simp only [not_or] at h
    exact Or.inl ((repair_of_ne hτ h.1 h.2.1 h.2.2.1 h.2.2.2) ▸ hr x)

/-- With the ends of one old chord joined every old chord is joined. -/
theorem rel_repair_of_rel (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b)
    {r : Setoid Φ} (hr : ∀ x, r x (repair τ a b x)) (ha : r a (τ a)) (x : Φ) : r x (τ x) := by
  rcases rel_repair_or hτ hτ' hab hr x with e | ⟨e, e'⟩
  · exact e
  have key : ∀ z, r a z ∨ r (τ a) z → r a z := fun z hz => hz.elim id (Setoid.trans' _ ha)
  exact Setoid.trans' _ (Setoid.symm' _ (key x e)) (key _ e')

/-- Points of one circle stay so or lie on those of the chord at `a` after an exchange. -/
theorem circleSetoid_repair_or (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b)
    {x y : Φ} (h : circleSetoid τ α x y) :
    circleSetoid (repair τ a b) α x y ∨
      (circleSetoid (repair τ a b) α a x ∨ circleSetoid (repair τ a b) α (τ a) x) ∧
        (circleSetoid (repair τ a b) α a y ∨ circleSetoid (repair τ a b) α (τ a) y) := by
  refine rel_or_le (circleSetoid_le (r := Relation.EqvGen.setoid _) (fun z => ?_) (fun z => ?_) h)
  · exact Relation.EqvGen.rel _ _ (rel_repair_or hτ hτ' hab (circleSetoid_left _ _) z)
  · exact Relation.EqvGen.rel _ _ (Or.inl (circleSetoid_right _ _ z))

/-- **An exchange between two circles joins them.** -/
theorem circleSetoid_repair_of_not [Finite Φ] (hα : ∀ x, α (α x) = x) (hα' : ∀ x, α x ≠ x)
    (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) (hab' : τ a ≠ b)
    (hne : ¬ circleSetoid τ α a b) :
    circleSetoid (repair τ a b) α a (τ a) ∧
      ∀ {x y}, circleSetoid τ α x y → circleSetoid (repair τ a b) α x y := by
  have hpair : circleSetoid (repair τ a b) α a (τ a) := by
    rw [Contraction.circleSetoid_comm] at hne ⊢
    rcases numCircles_repair hα hα' hτ hτ' hab hab' with ⟨-, -, e⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩
    exacts [e, absurd e hne, absurd e hne]
  exact ⟨hpair, fun {x y} h => circleSetoid_le
    (rel_repair_of_rel hτ hτ' hab (circleSetoid_left _ _) hpair)
    (circleSetoid_right _ _) h⟩

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {p q : Point P.count}

/-- All flags in one class make a connected pattern. -/
theorem isConnected_of_flags
    (h : FlagSurface.IsConnected P.arc P.flipPoint P.gluePoint) : P.IsConnected := fun p q =>
  FlagSurface.flagSetoid_le (r := Relation.EqvGen.setoid fun x y : Point P.count =>
      y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x)
    (fun _ => Relation.EqvGen.rel _ _ (Or.inl rfl))
    (fun _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    (fun _ => Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) (h p q)

/-- The new chord of a band in a lake. -/
theorem arc_band_of_lake (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) :
    (band h).arc p = q ∧ (band h).arc (P.arc p) = P.arc q := by
  obtain ⟨v1, -, v3, -⟩ := repair_apply P.arc_arc P.arc_ne h.facing.ne
  have e : (band h).arc = repair P.arc p q := band_eq_repair_of_lake h hp
  rw [e]
  exact ⟨v1, v3⟩

/-- The points of a band are on one curve after it. -/
theorem sameCurve_band_self (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) :
    (band h).SameCurve p q := by
  have := (band h).sameCurve_arc p
  rwa [(arc_band_of_lake h hp).1] at this

/-- Points of one curve stay so or lie on those of the chord at `p`. -/
theorem sameCurve_band_cases (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued) {x y : Point P.count}
    (hxy : P.SameCurve x y) : (band h).SameCurve x y ∨
      ((band h).SameCurve p x ∨ (band h).SameCurve (P.arc p) x) ∧
        ((band h).SameCurve p y ∨ (band h).SameCurve (P.arc p) y) := by
  have e : (band h).arc = repair P.arc p q := band_eq_repair_of_lake h hp
  have key := circleSetoid_repair_or (a := p) (b := q) P.arc_arc P.arc_ne h.facing.ne
    (α := P.flipPoint) hxy
  rw [← e] at key
  exact key

/-- **A band between two curves joins them.** -/
theorem sameCurve_band_of_not (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    (hne : ¬ P.SameCurve p q) : (band h).SameCurve p (P.arc p) ∧
      ∀ {x y : Point P.count}, P.SameCurve x y → (band h).SameCurve x y := by
  have e : (band h).arc = repair P.arc p q := band_eq_repair_of_lake h hp
  have key := circleSetoid_repair_of_not (α := P.flipPoint) P.flipPoint_flipPoint P.flipPoint_ne
    P.arc_arc P.arc_ne h.facing.ne h.facing.arc_ne hne
  rw [← e] at key
  exact key

/-- Flags joined before a band are joined after it or to the chord at `p`. -/
theorem flagSetoid_band_cases (h : P.IsBandable p q) (hp : C.kind p.1 ≠ .glued)
    {x y : Point P.count}
    (hxy : FlagSurface.flagSetoid P.arc P.flipPoint P.gluePoint x y) :
    let r := FlagSurface.flagSetoid (band h).arc (band h).flipPoint (band h).gluePoint
    r x y ∨ (r p x ∨ r (P.arc p) x) ∧ (r p y ∨ r (P.arc p) y) := by
  intro r
  have e : (band h).arc = repair P.arc p q := band_eq_repair_of_lake h hp
  refine rel_or_le (FlagSurface.flagSetoid_le (r := Relation.EqvGen.setoid _)
    (fun z => ?_) (fun z => ?_) (fun z => ?_) hxy)
  · refine Relation.EqvGen.rel _ _ (rel_repair_or P.arc_arc P.arc_ne h.facing.ne (r := r) ?_ z)
    intro w
    rw [← e]
    exact FlagSurface.flagSetoid_apply₀ _ _ _ w
  · exact Relation.EqvGen.rel _ _
      (Or.inl (FlagSurface.flagSetoid_apply₁ (band h).arc (band h).flipPoint (band h).gluePoint z))
  · exact Relation.EqvGen.rel _ _
      (Or.inl (FlagSurface.flagSetoid_apply₂ (band h).arc (band h).flipPoint (band h).gluePoint z))

/-- Flags of one curve are of one component. -/
theorem flagSetoid_of_sameCurve {x y : Point P.count} (h : P.SameCurve x y) :
    FlagSurface.flagSetoid P.arc P.flipPoint P.gluePoint x y :=
  circleSetoid_le (FlagSurface.flagSetoid_apply₀ _ _ _) (FlagSurface.flagSetoid_apply₁ _ _ _) h

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
