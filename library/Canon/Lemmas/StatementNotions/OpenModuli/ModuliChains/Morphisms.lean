/-
Families of open surfaces as morphisms in the category of chains.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Surfaces
import Canon.StatementNotions.OpenModuli.ModuliChains

/-!
# Families of surfaces as morphisms

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.surface`: the chain of a family, as a morphism.
-/

open CategoryTheory

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChains

variable {L K : Type u} [Field K] [CharZero K] {d e : ℤ} {n : ℕ} {X Y : ModuliChains K d L}

/-- A family of surfaces over a simplex with a section of the determinant lines, as a morphism. -/
def surface (x : TwistedSimplex (coefficients X Y) n e) : X ⟶ Y :=
  surfaceChain (E := coefficients X Y) x

end StatementNotions.OpenModuli.ModuliChains

end
