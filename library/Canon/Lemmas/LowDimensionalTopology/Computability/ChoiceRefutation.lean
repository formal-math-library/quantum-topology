/-
Refutations through choices with linear systems and witnesses.
-/
import Canon.Lemmas.Computability.IntegerSystem

/-!
# Refutation through choices

An object has searchable descriptions, and a description has finitely many computed choices, each
with a linear system.  If the object is positive then some choice has a solvable system and no
witness against it; if it is negative then every choice with a solvable system has a witness.
So negativity has certificates: a description, and for each choice an obstruction of its system or
a witness.

## Main results

* `LowDimensionalTopology.exists_refutation_of_choices`.
-/

open Computability.IntegerSystem

namespace LowDimensionalTopology

variable {π δ γ ω : Type*}

/-- The item disposes of the choice: it obstructs its system, or it is a witness against it. -/
def disposes (system : δ → γ → List (List ℤ × ℤ)) (bad : π → δ → γ → ω → Bool) (p : π) (D : δ)
    (c : γ) : (ℕ × List ℤ) ⊕ ω → Bool
  | .inl a => obstructs (system D c) a
  | .inr w => bad p D c w

/-- Every choice is disposed of by one of the items. -/
def disposesAll (choices : δ → List γ) (system : δ → γ → List (List ℤ × ℤ))
    (bad : π → δ → γ → ω → Bool) (p : π) (D : δ) (l : List ((ℕ × List ℤ) ⊕ ω)) : Bool :=
  decide (∀ c ∈ choices D, ∃ a ∈ l, disposes system bad p D c a = true)

variable [Primcodable π] [Primcodable δ] [Primcodable γ] [Primcodable ω]

/-- The disposal of all choices is primitive recursive. -/
theorem primrec_disposesAll {choices : δ → List γ} {system : δ → γ → List (List ℤ × ℤ)}
    {bad : π → δ → γ → ω → Bool} (hchoices : Primrec choices) (hsystem : Primrec₂ system)
    (hbad : Primrec fun x : (π × δ) × γ × ω => bad x.1.1 x.1.2 x.2.1 x.2.2) :
    Primrec fun x : (π × δ) × List ((ℕ × List ℤ) ⊕ ω) =>
      disposesAll choices system bad x.1.1 x.1.2 x.2 := by
  have hdis : Primrec₂ fun (a : (ℕ × List ℤ) ⊕ ω) (z : (π × δ) × γ) =>
      disposes system bad z.1.1 z.1.2 z.2 a := by
    refine (Primrec.sumCasesOn (Primrec.fst : Primrec fun y :
      ((ℕ × List ℤ) ⊕ ω) × ((π × δ) × γ) => y.1)
      (primrec_obstructs.comp
        (hsystem.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd).to₂
      (hbad.comp (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))).to₂).of_eq
      fun y => ?_
    rcases y with ⟨a | a, z⟩ <;> rfl
  have h1 : PrimrecRel fun (l : List ((ℕ × List ℤ) ⊕ ω)) (z : (π × δ) × γ) =>
      ∃ a ∈ l, disposes system bad z.1.1 z.1.2 z.2 a = true :=
    PrimrecRel.exists_mem_list
      (R := fun a (z : (π × δ) × γ) => disposes system bad z.1.1 z.1.2 z.2 a = true)
      (Primrec.eq.comp₂ hdis (Primrec₂.const true))
  have h2 : PrimrecRel fun (cs : List γ) (x : (π × δ) × List ((ℕ × List ℤ) ⊕ ω)) =>
      ∀ c ∈ cs, ∃ a ∈ x.2, disposes system bad x.1.1 x.1.2 c a = true :=
    PrimrecRel.forall_mem_list (R := fun c (x : (π × δ) × List ((ℕ × List ℤ) ⊕ ω)) =>
        ∃ a ∈ x.2, disposes system bad x.1.1 x.1.2 c a = true)
      (h1.comp₂ (Primrec.snd.comp Primrec.snd).to₂
        (Primrec.pair (Primrec.fst.comp Primrec.snd) Primrec.fst).to₂)
  exact h2.decide.comp (hchoices.comp (Primrec.snd.comp Primrec.fst)) Primrec.id

/-- **Refutation through choices.** -/
theorem exists_refutation_of_choices {H P : π → Prop} {isDescr : π → δ → Bool}
    {choices : δ → List γ} {system : δ → γ → List (List ℤ × ℤ)}
    {bad : π → δ → γ → ω → Bool} (hdescr : Primrec₂ isDescr) (hchoices : Primrec choices)
    (hsystem : Primrec₂ system)
    (hbad : Primrec fun x : (π × δ) × γ × ω => bad x.1.1 x.1.2 x.2.1 x.2.2)
    (hgood : ∀ p D, H p → isDescr p D = true → P p →
      ∃ c ∈ choices D, IsSolvable (system D c) ∧ ∀ w, bad p D c w = false)
    (hwitness : ∀ p D, H p → isDescr p D = true → ¬ P p →
      ∀ c ∈ choices D, IsSolvable (system D c) → ∃ w, bad p D c w = true) :
    ∃ refute : π → δ × List ((ℕ × List ℤ) ⊕ ω) → Bool, Primrec₂ refute ∧
      (∀ p a, H p → refute p a = true → ¬ P p) ∧
      ∀ p, H p → (∃ D, isDescr p D = true) → ¬ P p → ∃ a, refute p a = true := by
  refine ⟨fun p x => isDescr p x.1 && disposesAll choices system bad p x.1 x.2, ?_, ?_, ?_⟩
  · exact Primrec.and.comp (hdescr.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      ((primrec_disposesAll hchoices hsystem hbad).comp (Primrec.pair
        (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)))
  · rintro p ⟨D, l⟩ hH ha hP
    simp only [Bool.and_eq_true, disposesAll, decide_eq_true_eq] at ha
    obtain ⟨c, hc, hsol, hnone⟩ := hgood p D hH ha.1 hP
    obtain ⟨a, -, hac⟩ := ha.2 c hc
    rcases a with a | w
    · simp [disposes, not_obstructs hsol] at hac
    · simp [disposes, hnone w] at hac
  · intro p hH ⟨D, hD⟩ hP
    have hex : ∀ c ∈ choices D, ∃ a, disposes system bad p D c a = true := fun c hc => by
      by_cases hsol : IsSolvable (system D c)
      · obtain ⟨w, hw⟩ := hwitness p D hH hD hP c hc hsol
        exact ⟨.inr w, hw⟩
      · obtain ⟨a, ha⟩ := exists_obstructs hsol
        exact ⟨.inl a, ha⟩
    choose a ha using hex
    refine ⟨(D, (choices D).attach.map fun c => a c.1 c.2), ?_⟩
    simp only [Bool.and_eq_true, disposesAll, decide_eq_true_eq]
    exact ⟨hD, fun c hc => ⟨_, List.mem_map.2 ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩, ha c hc⟩⟩

end LowDimensionalTopology

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
