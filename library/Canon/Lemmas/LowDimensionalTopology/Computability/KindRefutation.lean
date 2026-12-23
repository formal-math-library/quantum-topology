/-
Refutations assembled from refutations on classes of objects.
-/
import Mathlib.Computability.Primrec.List

/-!
# Refutation by kinds

A problem is refutable on a class when primitive recursive certificates exist that are sound on
all objects and complete on the negative objects of the class.  Refutability passes to smaller
classes and to unions of two, and two kinds with no positive question between them make a
refutable class.

## Main definitions

* `LowDimensionalTopology.HasRefutation`: certificates against a property, complete on a class.

## Main results

* `LowDimensionalTopology.HasRefutation.union`, `LowDimensionalTopology.HasRefutation.of_test`.
* `LowDimensionalTopology.HasRefutation.cross`.
-/

namespace LowDimensionalTopology

variable {π : Type} [Primcodable π]

/-- Certificates against `P`, sound on `H` and complete on the negative objects of `C` in `H`. -/
def HasRefutation (H P C : π → Prop) : Prop :=
  ∃ (κ : Type) (_ : Primcodable κ) (refute : π → κ → Bool), Primrec₂ refute ∧
    (∀ p a, H p → refute p a = true → ¬ P p) ∧
    ∀ p, H p → C p → ¬ P p → ∃ a, refute p a = true

namespace HasRefutation

variable {H P C C' : π → Prop}

/-- Refutability passes to smaller classes. -/
theorem mono (h : HasRefutation H P C) (hC : ∀ p, H p → C' p → C p) : HasRefutation H P C' := by
  obtain ⟨κ, i, r, hr, hs, hc⟩ := h
  exact ⟨κ, i, r, hr, hs, fun p hH hp => hc p hH (hC p hH hp)⟩

/-- **Refutability passes to unions.** -/
theorem union (h : HasRefutation H P C) (h' : HasRefutation H P C') :
    HasRefutation H P fun p => C p ∨ C' p := by
  obtain ⟨κ, i, r, hr, hs, hc⟩ := h
  obtain ⟨κ', i', r', hr', hs', hc'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, fun p => Sum.elim (r p) (r' p), ?_, ?_, ?_⟩
  · refine (Primrec.sumCasesOn (Primrec.snd (α := π) (β := κ ⊕ κ'))
      (hr.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hr'.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq fun z => ?_
    rcases z.2 with a | a <;> rfl
  · rintro p (a | a) hH ha
    · exact hs p a hH ha
    · exact hs' p a hH ha
  · rintro p hH (hp | hp) hP
    · exact (hc p hH hp hP).elim fun a ha => ⟨.inl a, ha⟩
    · exact (hc' p hH hp hP).elim fun a ha => ⟨.inr a, ha⟩

/-- A test that is passed only by negative objects refutes where all objects pass it. -/
theorem of_test {α : Type} [Primcodable α] {test : π → α → Bool} (htest : Primrec₂ test)
    (hneg : ∀ p a, H p → test p a = true → ¬ P p)
    (hC : ∀ p, H p → C p → ∃ a, test p a = true) : HasRefutation H P C :=
  ⟨α, inferInstance, test, htest, hneg, fun p hH hp _ => hC p hH hp⟩

/-- **Two kinds without positive questions between them are refutable**, in both orders. -/
theorem cross {ξ ε α β : Type} [Primcodable ξ] [Primcodable ε] [Primcodable α] [Primcodable β]
    {H P : (ξ × ξ) × ε → Prop} {kind : ξ → α → Bool} {kind' : ξ → β → Bool}
    (hk : Primrec₂ kind) (hk' : Primrec₂ kind')
    (hne : ∀ p : (ξ × ξ) × ε, ∀ a b, H p →
      (kind p.1.1 a = true ∧ kind' p.1.2 b = true ∨ kind' p.1.1 b = true ∧ kind p.1.2 a = true) →
        ¬ P p) :
    HasRefutation H P fun p => (∃ a b, kind p.1.1 a = true ∧ kind' p.1.2 b = true) ∨
      ∃ a b, kind' p.1.1 b = true ∧ kind p.1.2 a = true := by
  refine of_test (test := fun p (q : α × β) =>
    kind p.1.1 q.1 && kind' p.1.2 q.2 || kind' p.1.1 q.2 && kind p.1.2 q.1) ?_ ?_ ?_
  · exact (Primrec.or.comp
      (Primrec.and.comp
        (hk.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (hk'.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.and.comp
        (hk'.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (hk.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))).to₂
  · intro p q hH hq
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hq
    exact hne p q.1 q.2 hH hq
  · rintro p - (⟨a, b, ha, hb⟩ | ⟨a, b, hb, ha⟩) <;> exact ⟨(a, b), by simp [ha, hb]⟩

/-- **A kind whose certificates decide the questions within it is refutable.** -/
theorem within {ξ ε α : Type} [Primcodable ξ] [Primcodable ε] [Primcodable α]
    {H P : (ξ × ξ) × ε → Prop} {kind : ξ → α → Bool} {same : α → α → Bool}
    (hk : Primrec₂ kind) (hsame : Primrec₂ same)
    (hdecide : ∀ (p : (ξ × ξ) × ε) a b, H p → kind p.1.1 a = true → kind p.1.2 b = true →
      (same a b = true ↔ P p)) :
    HasRefutation H P fun p => (∃ a, kind p.1.1 a = true) ∧ ∃ b, kind p.1.2 b = true := by
  refine ⟨α × α, inferInstance,
    fun p q => kind p.1.1 q.1 && kind p.1.2 q.2 && !same q.1 q.2, ?_, ?_, ?_⟩
  · exact (Primrec.and.comp
      (Primrec.and.comp
        (hk.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (hk.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.not.comp
        (hsame.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂
  · intro p q hH hq hP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    rw [(hdecide p q.1 q.2 hH hq.1.1 hq.1.2).2 hP] at hq
    exact Bool.false_ne_true hq.2.symm
  · rintro p hH ⟨⟨a, ha⟩, b, hb⟩ hP
    exact ⟨(a, b), by
      simp [ha, hb, Bool.eq_false_iff.2 fun h => hP ((hdecide p a b hH ha hb).1 h)]⟩

end HasRefutation

end LowDimensionalTopology

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
