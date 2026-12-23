/-
Exchanges that pinch a loop off a curve.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveBand

/-!
# Pinched curves

An exchange at two flags whose mates are already joined pinches a loop of four flags off, and all
other flags keep their circles. An exchange inside a union of circles keeps it one. The circles
of a part of a pattern are the old ones.

## Main results

* `Knottedness.circleSetoid_repair_of_pinched`, `Knottedness.repair_iff`.
* `PatternedComplex.Pattern.sameCurve_part_iff`.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagMove

variable {Φ : Type*} [DecidableEq Φ] {α τ : Perm Φ} {a b : Φ}

/-- An exchange among flags alike keeps what the old pairing keeps. -/
theorem repair_iff (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x) (hab : a ≠ b) {S : Φ → Prop}
    (hS : ∀ x, S (τ x) ↔ S x) (h : S a ↔ S b) (x : Φ) : S (repair τ a b x) ↔ S x := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ' hab
  by_cases c1 : x = a
  · rw [c1, v1]; exact h.symm
  by_cases c2 : x = τ a
  · rw [c2, v3, hS, hS]; exact h.symm
  by_cases c3 : x = b
  · rw [c3, v2]; exact h
  by_cases c4 : x = τ b
  · rw [c4, v4, hS, hS]; exact h
  rw [repair_of_ne hτ c1 c2 c3 c4]
  exact hS x

/-- **An exchange that pinches off a loop** of four flags keeps the circles of all others. -/
theorem circleSetoid_repair_of_pinched (hτ : ∀ x, τ (τ x) = x) (hτ' : ∀ x, τ x ≠ x)
    (hα : ∀ x, α (α x) = x) (hab : a ≠ b) (hp : τ (α a) = α b)
    (ha : τ a ≠ b ∧ τ a ≠ α a ∧ τ a ≠ α b)
    (hb : τ b ≠ α a ∧ τ b ≠ α b) {x y : Φ} (hxy : circleSetoid τ α x y)
    (hx : x ≠ a ∧ x ≠ b ∧ x ≠ α a ∧ x ≠ α b) (hy : y ≠ a ∧ y ≠ b ∧ y ≠ α a ∧ y ≠ α b) :
    circleSetoid (repair τ a b) α x y := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply hτ hτ' hab
  let P : Φ → Prop := fun z => z = a ∨ z = b ∨ z = α a ∨ z = α b
  let f : Φ → Φ := fun z => if z = a ∨ z = b ∨ z = α a ∨ z = α b then τ a else z
  have hout : ∀ {z}, ¬ P z → f z = z := fun {z} hz => if_neg hz
  have hin : ∀ {z}, P z → f z = τ a := fun {z} hz => if_pos hz
  have hTa : ¬ P (τ a) := by
    rintro (e | e | e | e)
    exacts [hτ' a e, ha.1 e, ha.2.1 e, ha.2.2 e]
  have hTb : ¬ P (τ b) := by
    rintro (e | e | e | e)
    exacts [ha.1 (by rw [← e, hτ]), hτ' b e, hb.1 e, hb.2 e]
  have hR : ∀ z, circleSetoid (repair τ a b) α z (repair τ a b z) := circleSetoid_left _ _
  have := circleSetoid_le (r := (circleSetoid (repair τ a b) α).comap f) (fun z => ?_) (fun z => ?_)
    hxy
  · have e : circleSetoid (repair τ a b) α (f x) (f y) := this
    rwa [hout (by simp [P, hx]), hout (by simp [P, hy])] at e
  · show circleSetoid (repair τ a b) α (f z) (f (τ z))
    by_cases hz : P z
    · rw [hin hz]
      rcases hz with rfl | rfl | rfl | rfl
      · rw [hout hTa]
      · rw [hout hTb, ← v3]; exact hR _
      · rw [hp, hin (Or.inr (Or.inr (Or.inr rfl)))]
      · rw [← hp, hτ, hin (Or.inr (Or.inr (Or.inl rfl)))]
    rw [hout hz]
    by_cases c2 : z = τ a
    · rw [c2, hτ, hin (Or.inl rfl)]
    by_cases c4 : z = τ b
    · rw [c4, hτ, hin (Or.inr (Or.inl rfl)), ← v4]; exact hR _
    have hz' : ¬ P (τ z) := by
      rintro (e | e | e | e)
      · exact c2 (by rw [← e, hτ])
      · exact c4 (by rw [← e, hτ])
      · exact hz (Or.inr (Or.inr (Or.inr (by rw [← hτ z, e, hp]))))
      · exact hz (Or.inr (Or.inr (Or.inl (by rw [← hτ z, e, ← hp, hτ]))))
    rw [hout hz', ← repair_of_ne hτ (fun e => hz (Or.inl e)) c2 (fun e => hz (Or.inr (Or.inl e)))
      c4]
    exact hR z
  · show circleSetoid (repair τ a b) α (f z) (f (α z))
    by_cases hz : P z
    · rw [hin hz, hin (z := α z) ?_]
      rcases hz with rfl | rfl | rfl | rfl <;> simp [P, hα]
    · have hz' : ¬ P (α z) := by
        rintro (e | e | e | e)
        · exact hz (Or.inr (Or.inr (Or.inl (by rw [← e, hα]))))
        · exact hz (Or.inr (Or.inr (Or.inr (by rw [← e, hα]))))
        · exact hz (Or.inl (α.injective e))
        · exact hz (Or.inr (Or.inl (α.injective e)))
      rw [hout hz, hout hz']
      exact circleSetoid_right (repair τ a b) α z

namespace PatternedComplex.Pattern

variable {C : PatternedComplex} {P : C.Pattern} {keep : Point P.count → Prop}

/-- **The curves of a part are the old ones.** -/
theorem sameCurve_part_iff (hK : P.IsPartition keep) {u v : Point (part hK).count} :
    (part hK).SameCurve u v ↔ P.SameCurve (oldPoint keep u) (oldPoint keep v) := by
  constructor
  · refine fun h => circleSetoid_le (r := (circleSetoid P.arc P.flipPoint).comap (oldPoint keep))
      (fun z => ?_) (fun z => ?_) h
    · show P.SameCurve (oldPoint keep z) (oldPoint keep ((part hK).arc z))
      exact (oldPoint_partArc hK z).symm ▸ P.sameCurve_arc _
    · show P.SameCurve (oldPoint keep z) (oldPoint keep ((part hK).flipPoint z))
      exact (oldPoint_flipPoint hK z).symm ▸ P.sameCurve_flipPoint _
  intro h
  classical
  let c : Point P.count → Option (Quotient (circleSetoid (part hK).arc (part hK).flipPoint)) :=
    fun x => if hx : keep x then
      some (Quotient.mk _ (exists_oldPoint keep hx).choose) else none
  have hc : ∀ z, c (oldPoint keep z) = some (Quotient.mk _ z) := fun z => by
    simp only [c, dif_pos (keep_oldPoint keep z)]
    exact congrArg (fun w => some (Quotient.mk _ w))
      (oldPoint_injective keep (exists_oldPoint keep (keep_oldPoint keep z)).choose_spec)
  have step : ∀ (f : Point P.count → Point P.count) (g : Point (part hK).count →
      Point (part hK).count), (∀ x, keep (f x) ↔ keep x) →
      (∀ z, oldPoint keep (g z) = f (oldPoint keep z)) → (∀ z, (part hK).SameCurve z (g z)) →
      ∀ x, c x = c (f x) := fun f g hf hg hE x => by
    by_cases hx : keep x
    · obtain ⟨z, rfl⟩ := exists_oldPoint keep hx
      refine (hc z).trans (Eq.trans ?_ ((hc (g z)).symm.trans (congrArg c (hg z))))
      exact congrArg some (Quotient.sound (hE z))
    · simp only [c, dif_neg hx, dif_neg (mt (hf x).1 hx)]
  have e := circleSetoid_le (r := Setoid.ker c)
    (step P.arc (part hK).arc hK.arc (oldPoint_partArc hK) (part hK).sameCurve_arc)
    (step P.flipPoint (part hK).flipPoint hK.flip (oldPoint_flipPoint hK)
      (part hK).sameCurve_flipPoint) h
  exact Quotient.exact (Option.some.inj ((hc u).symm.trans (Eq.trans e (hc v))))

end PatternedComplex.Pattern

end NormalSurfaces.Knottedness
