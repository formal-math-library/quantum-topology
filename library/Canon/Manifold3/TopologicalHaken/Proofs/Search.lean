/-
Decision by two searches for certificates.
-/
import Mathlib.Computability.Partrec

/-!
# Decision by two searches

A property of the inputs of a promise problem is decided by a partial recursive function as soon
as both answers have certificates with computable tests: the two searches run side by side and
the first certificate found gives the answer.

## Main results

* `NormalSurfaces.Haken.exists_partrec_of_certificates`.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Haken

/-- **Two searches decide.**  If on the inputs in `H` the property `P` holds exactly when some
certificate passes the test `yes`, and fails exactly when some certificate passes the test `no`,
then a partial recursive function answers whether `P` holds on the inputs in `H`.  Only soundness
of each test and the existence of a certificate for one of the answers are assumed. -/
theorem exists_partrec_of_certificates {ι κ κ' : Type*} [Primcodable ι] [Primcodable κ]
    [Primcodable κ'] {yes : ι → κ → Bool} {no : ι → κ' → Bool} (hyes : Computable₂ yes)
    (hno : Computable₂ no) {P H : ι → Prop} (hsound : ∀ q a, H q → yes q a = true → P q)
    (hsound' : ∀ q a, H q → no q a = true → ¬ P q)
    (hcomplete : ∀ q, H q → (∃ a, yes q a = true) ∨ ∃ a, no q a = true) :
    ∃ f : ι →. Bool, Partrec f ∧ ∀ q, H q → ∃ b, b ∈ f q ∧ (b = true ↔ P q) := by
  let g : ι → ℕ → Option Bool := fun q k =>
    (Encodable.decode (α := κ ⊕ κ') k).bind fun s =>
      Sum.casesOn s (fun a => bif yes q a then some true else none)
        (fun a => bif no q a then some false else none)
  have hy : Computable₂ fun (x : (ι × ℕ) × (κ ⊕ κ')) (a : κ) =>
      bif yes x.1.1 a then some true else none :=
    (Computable.cond (hyes.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.const (some true)) (Computable.const none)).to₂
  have hn : Computable₂ fun (x : (ι × ℕ) × (κ ⊕ κ')) (a : κ') =>
      bif no x.1.1 a then some false else none :=
    (Computable.cond (hno.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.const (some false)) (Computable.const none)).to₂
  have hg : Computable₂ g :=
    (Computable.option_bind (Computable.decode.comp Computable.snd)
      (Computable.sumCasesOn Computable.snd hy hn).to₂).to₂
  refine ⟨fun q => Nat.rfindOpt (g q), Partrec.rfindOpt hg, fun q hq => ?_⟩
  have hdom : (Nat.rfindOpt (g q)).Dom := by
    rcases hcomplete q hq with ⟨a, ha⟩ | ⟨a, ha⟩
    · refine Nat.rfindOpt_dom.2 ⟨Encodable.encode (Sum.inl a : κ ⊕ κ'), true, ?_⟩
      simp only [g, Encodable.encodek, Option.mem_def, Option.bind_some, ha, cond_true]
    · refine Nat.rfindOpt_dom.2 ⟨Encodable.encode (Sum.inr a : κ ⊕ κ'), false, ?_⟩
      simp only [g, Encodable.encodek, Option.mem_def, Option.bind_some, ha, cond_true]
  refine ⟨_, Part.get_mem hdom, ?_⟩
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  simp only [g, Option.mem_def, Option.bind_eq_some_iff] at hk
  obtain ⟨s, -, hs⟩ := hk
  generalize (Nat.rfindOpt (g q)).get hdom = b at hs ⊢
  rcases s with a | a
  · cases h : yes q a <;> simp [h] at hs
    exact iff_of_true hs (hsound q a hq h)
  · cases h : no q a <;> simp [h] at hs
    exact iff_of_false (by simp [← hs]) (hsound' q a hq h)

end NormalSurfaces.Haken
