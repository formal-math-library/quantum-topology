/-
The symmetric groups of the parallels of a cable act on its homology.
-/
import Canon.Lasagna.SphereProduct.Proofs.CabledColimit
import Canon.Lasagna.SphereProduct.Proofs.FixedClasses

/-!
# The action of the symmetric groups on the homology of a cable

On the `gl₂` Khovanov–Rozansky homology of a cable the braid group of all parallels of a component
acts through the symmetric group.  A braid that keeps the directions acts by its cobordism, and the
exchange of two parallels of opposite directions is `id - ⌣ ∘ ⌢`.  There is exactly one action of
the symmetric groups with these values, and `StatementNotions.IsStrandPermutation` is its graph.

## Main results

* `StatementNotions.exists_strandAction`: the action.
* `StatementNotions.isStrandPermutation_iff`: `σ` acts by `f` if and only if `f` is the value of the
  action at `σ`.
-/

open scoped Manifold
open Lasagna Metric

noncomputable section

namespace StatementNotions

variable {k : Type} [Field k] [CharZero k] (K : {A : Theory.{0} k 2 // FoamCat.IsFoamKhRAlgebra A})
  {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)

/-- **The symmetric groups act on the homology of the cables.**  There is an action of the
permutations of all parallels of the components for which a braid that keeps the directions acts by
its cobordism and the last two parallels of opposite directions are exchanged by `id - ⌣ ∘ ⌢`. -/
theorem exists_strandAction :
    ∃ ρ : ∀ c : (Fin m → ℕ) × (Fin m → ℕ), (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) →*
        ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d),
      (∀ c (b : CableBraid c) (E : Diagram (fun _ : Unit => cable T c) (cable T c)) f,
        E.IsBraid T b → ActsBy K.1 E f →
          ρ c (fun i => (b.perm i).1.sumCongr (b.perm i).2) = f) ∧
      ∀ c i (E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))) f,
        IsCapCup T i E → ActsBy K.1 E f → ρ (addPair c i) (lastExchange c i) = 1 - f := by
  have hK := GlTwo.isKhRTwo_of_isFoamKhRAlgebra K.2
  choose ρ hρ hu using fun (c : (Fin m → ℕ) × (Fin m → ℕ))
    (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) => existsUnique_isStrandPermutation K T σ
  refine ⟨fun c => ⟨⟨ρ c, ?_⟩, fun σ τ => ?_⟩, fun c b E f hE hf => ?_, fun c i E f hE hf => ?_⟩
  · exact (hu c 1 1 (isStrandPermutation_one (hK.factorsThroughSymmetricGroups T c))).symm
  · exact (hu c _ _ (IsStrandPermutation.InTheory.mul (hρ c σ) (hρ c τ))).symm
  · exact (hu c _ f (.braid hE hf)).symm
  · exact (hu _ _ (1 - f) (.exchange hE hf)).symm

variable {K T}

/-- **The relation is the graph of the action of the symmetric groups.**  Let `ρ` be an action of
the permutations of the parallels for which a braid that keeps the directions acts by its cobordism
and the last two parallels of opposite directions are exchanged by `id - ⌣ ∘ ⌢`.  Then `σ` acts by
the maps `f` if and only if they are the value of `ρ` at `σ`. -/
theorem isStrandPermutation_iff
    {ρ : ∀ c : (Fin m → ℕ) × (Fin m → ℕ), (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) →*
      ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d)}
    (hb : ∀ c (b : CableBraid c) (E : Diagram (fun _ : Unit => cable T c) (cable T c)) f,
      E.IsBraid T b → ActsBy K.1 E f → ρ c (fun i => (b.perm i).1.sumCongr (b.perm i).2) = f)
    (he : ∀ c i (E : Diagram (fun _ : Unit => cable T (addPair c i)) (cable T (addPair c i))) f,
      IsCapCup T i E → ActsBy K.1 E f → ρ (addPair c i) (lastExchange c i) = 1 - f)
    {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
    {f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d)} :
    IsStrandPermutation K T σ f ↔ ρ c σ = f := by
  have key : ∀ {c : (Fin m → ℕ) × (Fin m → ℕ)} {σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))}
      {f : ∀ d : ℤ × ℤ, Module.End k (K.1.space (cable T c) d)},
      IsStrandPermutation.InTheory K.1 T σ f → ρ c σ = f := by
    intro c σ f hf
    induction hf using IsStrandPermutation.InTheory.induction with
    | braid b E f hE hf => exact hb _ b E f hE hf
    | exchange i E f hE hf => exact he _ i E f hE hf
    | mul _ _ ih ih' => rw [map_mul, ih, ih']
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨f, hf, -⟩ := existsUnique_isStrandPermutation K T σ
  exact key hf ▸ hf

end StatementNotions

end
