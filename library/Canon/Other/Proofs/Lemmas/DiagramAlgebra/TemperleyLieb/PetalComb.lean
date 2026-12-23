import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalModel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.TetrahedralNet

/-!
# Combs of a row of petals

The bundles of a row of petals behind a handle of colour `j` are joined one after the other to a
path of colours from `j` to `0`. The colours of the petals and of the path, up to the bounded
fibre next to the handle, are affine in the points of a lattice.

## Main definitions

* `Canon.StrandShift.pathColour`, `Canon.StrandShift.comb`: the comb at a point of the lattice;
* `Canon.StrandShift.IsInterior`: the points well inside the colours below a bound.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  {g : ℕ}

/-- The colours of the petals at a point of the lattice. -/
def petalColours (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) : Fin g → ℕ := fun i => (σ (.inl i)).toNat

/-- The colour before bundle `t` in the comb of colour `j` at a point of the lattice. -/
def pathColour (j : ℕ) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)) (t : ℕ) : ℤ :=
  if h₀ : t = 0 then j else if h₁ : t = 1 then
    (if h : 0 < g then σ (.inl ⟨0, h⟩) + 2 * l - j else 0)
  else if h : t < 2 * g - 1 then
    (if t % 2 = 1 then σ (.inl ⟨t / 2, by omega⟩) else 0) + 2 * σ (.inr ⟨t - 2, by omega⟩)
  else if h : t = 2 * g - 1 ∧ 0 < g then σ (.inl ⟨g - 1, by omega⟩) else 0

/-- The comb of bundles at a point of the lattice. -/
def comb (q : Kˣ) (j : ℕ) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)) : ℕ → R
  | 0 => S.projection q j
  | t + 1 => comb q j σ l t * S.forkOf q (pathColour j σ l t).toNat
      (if h : t / 2 < g then petalColours σ ⟨t / 2, h⟩ else 0) (pathColour j σ l (t + 1)).toNat

/-- The point is `w` inside the colours below `r`. -/
def IsInterior (j r w : ℕ) (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) : Prop :=
  (∀ i, (w + j : ℤ) ≤ σ (.inl i) ∧ 2 * σ (.inl i) + w + 2 * j + 4 ≤ 2 * (r : ℤ)) ∧
  ∀ (t : ℕ) (l : Fin (j + 1)), 1 ≤ t → ∀ ht : t + 1 < 2 * g,
    let p := pathColour j σ l t; let p' := pathColour j σ l (t + 1)
    let b := σ (.inl ⟨t / 2, by omega⟩)
    p + w ≤ p' + b ∧ p' + w ≤ p + b ∧ b + w ≤ p + p' ∧ p + p' + b + w + 4 ≤ 2 * (r : ℤ)

end Canon.StrandShift

end
