import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# Witnesses of primitive recursive relations, and chains

* `rePred_exists`: having a witness of a primitive recursive relation is recursively enumerable.
* `primrecPred_isChain`: for a relation on a finite type, being a chain is a primitive recursive
  predicate on lists.
-/

namespace SharedLemmas.BraidConjugacy

open Primrec

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Having a witness of a primitive recursive relation is a recursively enumerable predicate. -/
theorem rePred_exists {p : α × β → Prop} (hp : PrimrecPred p) : REPred fun a => ∃ b, p (a, b) := by
  classical
  have hsearch : Primrec₂ fun (a : α) (n : ℕ) =>
      (Encodable.decode n : Option β).bind fun b => if p (a, b) then some b else none :=
    option_bind (Primrec.decode.comp snd)
      (Primrec.ite (hp.comp (Primrec.pair (fst.comp fst) snd)) (option_some.comp snd) (const none))
  refine (Partrec.rfindOpt hsearch.to_comp).dom_re.of_eq fun a => ?_
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    obtain ⟨b', -, hb'⟩ := Option.bind_eq_some_iff.1 hb
    exact ⟨b', by by_contra hp'; simp [hp'] at hb'⟩
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, b, by simp [hb]⟩

omit [Primcodable β] in
/-- For a relation on a finite type, being a chain is a primitive recursive predicate on lists. -/
theorem primrecPred_isChain [Finite α] (r : α → α → Prop) :
    PrimrecPred fun l : List α => l.IsChain r := by
  classical
  have hfold : ∀ l : List α, l.foldr (fun a s => (some a, s.2 && s.1.all fun b => r a b))
      (none, true) = (l.head?, decide (l.IsChain r)) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.foldr_cons, ih]
      cases l with
      | nil => simp
      | cons b l => simp [Bool.and_comm]
  have hprim : Primrec fun l : List α => l.foldr
      (fun a s => (some a, s.2 && s.1.all fun b => r a b)) ((none : Option α), true) :=
    list_foldr Primrec.id (const _)
      ((dom_finite fun p : α × Option α × Bool =>
        (some p.1, p.2.2 && p.2.1.all fun b => r p.1 b)).comp snd).to₂
  exact ⟨inferInstance, (snd.comp hprim).of_eq fun l => by rw [hfold]⟩

end SharedLemmas.BraidConjugacy
