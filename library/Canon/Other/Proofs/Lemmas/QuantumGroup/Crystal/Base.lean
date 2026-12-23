import Canon.Other.Proofs.QuantumGroup.Crystal.Basic
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Form

/-!
# Congruences modulo `q` and word vectors

The multiples `qL` of an `A₀`-module, rational functions vanishing at `q = 0`, and the vectors
`f̃_{i₁} ⋯ f̃_{iₖ} 1` of `f` and `f̃_{i₁} ⋯ f̃_{iₖ} v_λ` of `V(λ)` with the lattices they span in
each degree.
-/

noncomputable section

namespace Canon

namespace CrystalLattice

/-- A rational function that is `q` times one regular at zero. -/
def IsSmall (x : RatFunc ℚ) : Prop := x / RatFunc.X ∈ regularAtZero

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]

/-- The submodule `qL`. -/
def qMul (L : Submodule regularAtZero M) : Submodule regularAtZero M where
  carrier := {x | (RatFunc.X : RatFunc ℚ)⁻¹ • x ∈ L}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, smul_add] at hx hy ⊢
    exact L.add_mem hx hy
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [smul_comm]
    exact L.smul_mem c hx

lemma mem_qMul {L : Submodule regularAtZero M} {x : M} :
    x ∈ qMul L ↔ (RatFunc.X : RatFunc ℚ)⁻¹ • x ∈ L := Iff.rfl

end CrystalLattice

variable {I : Type*} (D : CartanDatum I)

namespace NegativeHalf

/-- The vector `f̃_{i₁} ⋯ f̃_{iₖ} 1` of the word `i₁, …, iₖ`. -/
def wordVector (w : List I) : NegativeHalf D := w.foldr (fun i => kashiwaraF D i) 1

/-- The span over `A₀` of the word vectors of weight `ν`. -/
def latticePart (ν : I →₀ ℕ) : Submodule regularAtZero (NegativeHalf D) :=
  Submodule.span regularAtZero {x | ∃ w : List I, wordWeight w = ν ∧ wordVector D w = x}

@[simp] lemma wordVector_nil : wordVector D [] = 1 := rfl

@[simp] lemma wordVector_cons (i : I) (w : List I) :
    wordVector D (i :: w) = kashiwaraF D i (wordVector D w) := rfl

end NegativeHalf

namespace QuantumGroup

variable (n : I → ℕ)

/-- The vector `f̃_{i₁} ⋯ f̃_{iₖ} v_λ` of the word `i₁, …, iₖ`. -/
def wordVector (w : List I) : HighestWeightModule D n :=
  w.foldr (fun i => (highestWeightModule_isIntegrable D n).kashiwaraF i) (highestWeightVector D n)

/-- The span over `A₀` of the word vectors of weight `ν`. -/
def latticePart (ν : I →₀ ℕ) : Submodule regularAtZero (HighestWeightModule D n) :=
  Submodule.span regularAtZero
    {x | ∃ w : List I, NegativeHalf.wordWeight w = ν ∧ wordVector D n w = x}

@[simp] lemma wordVector_nil : wordVector D n [] = highestWeightVector D n := rfl

@[simp] lemma wordVector_cons (i : I) (w : List I) :
    wordVector D n (i :: w) =
      (highestWeightModule_isIntegrable D n).kashiwaraF i (wordVector D n w) := rfl

end QuantumGroup

end Canon

end
