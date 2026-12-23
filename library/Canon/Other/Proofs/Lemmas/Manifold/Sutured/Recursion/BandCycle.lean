import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses

/-!
# Cycles of bands

Bands of a frame in the three-sphere can be joined in a cycle through distinct filled sutures. The
steps at each suture cancel, and the sum of their classes is not zero.

## Main definitions

* `Canon.Sutured.IsBandCycle`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {O : Set SphereThree} {P : Piece SphereThree}

/-- Bands joined in a cycle through distinct filled sutures, with steps that cancel on each. -/
structure IsBandCycle (F : Frame O P) (ψ : Set SphereThree → SphereThree → ℂ) {k : ℕ}
    (D : Fin (k + 1) → Set SphereThree) (a b : Fin (k + 1) → SphereThree)
    (n : Fin (k + 1) → ℤ) : Prop where
  mem_bands : ∀ i, D i ∈ F.bands
  injective : Injective D
  isSheet : ∀ i, ∃ Q : Piece SphereThree, Q.height = P.height ∧ Q.sign = P.sign ∧
    Q.IsSheet (ψ (D i)) ∧ Q.sheet (ψ (D i)) = D i
  crossings : ∀ i, D i ∩ P.sutures = {a i, b i} ∧ a i ≠ b i
  corner : ∀ i, b i ∈ connectedComponentIn P.filled (a (i + 1))
  distinct : Injective fun i => connectedComponentIn P.filled (a i)
  unit : ∀ i, n i = 1 ∨ n i = -1
  cancel : HasLiftOn (fun x => ∏ i, sheetClass (ψ (D i)) x ^ n i) P.filled
  not_lift : ¬ HasLiftOn (fun x => ∏ i, sheetClass (ψ (D i)) x ^ n i) P.side

end Canon.Sutured

end
