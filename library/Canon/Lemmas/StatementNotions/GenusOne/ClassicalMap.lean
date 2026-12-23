/-
The values of the functions of a reductive group in its quantum group at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.RootMonomials
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix

/-!
# The functions of `G` in the quantum group

The entries of `R₂₁ R` on the pull-backs of the representations of `G` are the values of an algebra
map from `O(G)` to the De Concini–Kac form `U` at a root of unity of order `l`.  Its values lie in
the even part of the `l`-centre of `U`.

* `HalfRMatrix.IsClassicalMap`: the map of `O(G)` that belongs to `R₂₁ R`;
* `lowerPower`, `raisePower`: the products of the `l`-th powers of the root vectors.
-/

open ChainFactorization QuantumGroup TensorProduct
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The map of `O(G)` whose values on coefficients are the entries of `R₂₁ R` on the pull-backs. -/
def HalfRMatrix.IsClassicalMap (P : HalfRMatrix G q) (hq : G.IsFrobeniusOrder q)
    (j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q) : Prop :=
  ∀ (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (ψ : Module.Dual ℂ V.V),
    j (ClassicalFunctions.coeff V v ψ) =
      entriesOf (P.matrix (pullFree hq V)) (ψ ∘ₗ LinearMap.applyₗ (R := ℂ) v)

variable [DecidableEq I] (G q) (w : List I) (n : Fin w.length → ℕ)

/-- The product of the powers of the central elements `F_β ^ l` of `U`. -/
def lowerPower : Uq.latticeSpecialization ℂ G.weightDatum q :=
  Uq.latticeSpecialization.ofRootLattice _ (Uq.specF G.cartan q w (orderOf q • n))

/-- The product of the powers of the central elements `E_β ^ l K_(-l β)` of `U`. -/
def raisePower : Uq.latticeSpecialization ℂ G.weightDatum q :=
  Uq.latticeSpecialization.ofRootLattice _ (Uq.specE G.cartan q w (orderOf q • n)) *
    Uq.latticeSpecialization.K ℂ _ q
      (-Uq.rootSum G.weightDatum (G.cartan.wordWeight w (orderOf q • n)))

end StatementNotions.GenusOne

end
