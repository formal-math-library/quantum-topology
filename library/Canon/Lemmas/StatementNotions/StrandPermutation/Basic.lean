/-
The rules for the permutations of the parallels of a cable.
-/
import Canon.StatementNotions.StrandPermutation

/-!
# The rules for the permutations of parallels

Braid cobordisms act, the exchanges of opposite parallels act, products act by composites, and
nothing else acts.

## Main results

In the namespace `StatementNotions.IsStrandPermutation.InTheory`:

* `braid`, `exchange`, `mul`: the rules.
* `induction`: nothing else acts.
-/

open scoped Manifold DirectSum
open Lasagna Metric

namespace StatementNotions.IsStrandPermutation.InTheory

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {c : (Fin m → ℕ) × (Fin m → ℕ)}

/-- A permutation that keeps the directions acts by the cobordism of a braid with this
permutation. -/
theorem braid {b : CableBraid c} {E : Diagram (fun _ : Unit => cable T c) (cable T c)}
    {f : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)} (hE : E.IsBraid T b)
    (hf : ActsBy A E f) :
    InTheory A T (fun i => Equiv.sumCongr (b.perm i).1 (b.perm i).2) f :=
  fun _ hb _ => hb c b E f hE hf

/-- The last two parallels of opposite directions are exchanged by `id - ⌣ ∘ ⌢`. -/
theorem exchange {i : Fin m}
    {E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))}
    {f : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T (addPair c i)) d)} (hE : IsCapCup T i E)
    (hf : ActsBy A E f) : InTheory A T (lastExchange c i) (1 - f) :=
  fun _ _ he => he c i E f hE hf

/-- A product acts by the composite. -/
theorem mul {σ τ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f g : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)} (hσ : InTheory A T σ f)
    (hτ : InTheory A T τ g) : InTheory A T (σ * τ) (f * g) :=
  fun S hb he => (S c).mul_mem (hσ S hb he) (hτ S hb he)

/-- **Induction**: what holds for braids, exchanges and products holds for all permutations. -/
theorem induction {P : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)}
      (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)))
      (f : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)), InTheory A T σ f → Prop}
    (braid : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} (b : CableBraid c)
      (E : Diagram (fun _ : Unit => cable T c) (cable T c)) f (hE : E.IsBraid T b)
      (hf : ActsBy A E f), P _ f (.braid hE hf))
    (exchange : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m)
      (E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))) f
      (hE : IsCapCup T i E) (hf : ActsBy A E f), P _ _ (.exchange hE hf))
    (mul : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)}
      {σ τ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))} {f g} (hσ : InTheory A T σ f)
      (hτ : InTheory A T τ g), P σ f hσ → P τ g hτ → P _ _ (hσ.mul hτ))
    {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d : ℤ × ℤ, Module.End R (A.space (cable T c) d)} (h : InTheory A T σ f) :
    P σ f h :=
  (h (fun _ => ⟨{p | ∃ h : InTheory A T p.1 p.2, P p.1 p.2 h},
      fun ⟨ha, hPa⟩ ⟨hb, hPb⟩ => ⟨ha.mul hb, mul ha hb hPa hPb⟩⟩)
    (fun _ b E f hE hf => ⟨.braid hE hf, braid b E f hE hf⟩)
    fun _ i E f hE hf => ⟨.exchange hE hf, exchange i E f hE hf⟩).elim fun _ hP => hP

end StatementNotions.IsStrandPermutation.InTheory
