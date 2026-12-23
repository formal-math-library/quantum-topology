/-
The R-matrix of a reductive group with one leg in a Hopf algebra that acts on the objects.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixLegs

/-!
# The R-matrix of a reductive group with one leg in a Hopf algebra

Let a Hopf algebra `H` act on the objects of `Rep_q(G)`, for example the quantum group at `q` that
the `E_i`, the `F_i` and the torus of `G` generate.

* `StatementNotions.GenusOne.IsRMatrixLeg`: the R-matrix with one leg on an object and the other in
  `H`.
-/

open TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace StatementNotions.GenusOne

variable {I Λ : Type*} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {H : Type*} [Ring H] [HopfAlgebra ℂ H]

/-- **The R-matrix of `Rep_q(G)` with one leg in a Hopf algebra** that acts on the objects by `ρ`:
`L V` is `R` and `L' V` is `R₂₁`, with the first leg on `V`.  With the second leg on an object,
too, they are the R-matrices of the two objects. -/
structure IsRMatrixLeg (D : RibbonDatum G ℂ q)
    (ρ : ∀ V : FreeLusztigRep G ℂ q, H →ₐ[ℂ] Module.End ℂ V.obj.V)
    (L L' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] H) : Prop where
  isRMatrixOn : ∀ V, IsRMatrixOn (ρ V) (L V) (L' V)
  act_lower : ∀ V W, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (secondLeg _ (ρ W) (L V)) = rMatrix D V W
  act_upper : ∀ V W, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (secondLeg _ (ρ W) (L' V)) = rMatrixOp D V W

end StatementNotions.GenusOne

end
