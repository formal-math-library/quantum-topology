/-
`U_q sl(2) → U_q^H sl(2)` respects the Hopf algebra structures.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.Lift
import Canon.Lemmas.QuantumGroup.Unrolled
import Canon.Hopf.Representation

/-!
# The map to the unrolled quantum group and the Hopf structures

Whatever the construction of the Hopf structure of `U_q sl(2)` with `Δ E = 1 ⊗ E + E ⊗ K`,
`Δ F = K⁻¹ ⊗ F + F ⊗ 1`, `Δ K = K ⊗ K` and the standard antipode, the map to `U_q^H sl(2)` respects
coproduct and antipode; hence restriction along it respects tensor products and duals of
representations.  The structure is given here by maps with these values on the generators.

## Main results

* `QuantumGroup.SemiRestricted.map_toUnrolled_comp_comul`: the coproducts.
* `QuantumGroup.SemiRestricted.tensorRep_comp_toUnrolled`: tensor products of representations.
* `QuantumGroup.SemiRestricted.toUnrolled_antipode`: the antipodes.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace SemiRestricted

open UnrolledSl2

variable {k : Type*} [Field k] {q : kˣ}

/-- The map to the unrolled quantum group on the four generators. -/
theorem toUnrolled_generators :
    toUnrolled q (QuantumSlTwo.E q) = E ∧ toUnrolled q (QuantumSlTwo.F q) = F ∧
      toUnrolled q (QuantumSlTwo.K q) = K ∧ toUnrolled q (QuantumSlTwo.Kinv q) = Kinv := by
  simp [toUnrolled]

variable {Δ : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q}

/-- A coproduct of `U_q sl(2)` with the standard values on `E`, `F`, `K` is carried to the
coproduct of the unrolled quantum group. -/
theorem map_toUnrolled_comp_comul
    (hE : Δ (QuantumSlTwo.E q) =
      1 ⊗ₜ QuantumSlTwo.E q + QuantumSlTwo.E q ⊗ₜ QuantumSlTwo.K q)
    (hF : Δ (QuantumSlTwo.F q) =
      QuantumSlTwo.Kinv q ⊗ₜ QuantumSlTwo.F q + QuantumSlTwo.F q ⊗ₜ 1)
    (hK : Δ (QuantumSlTwo.K q) = QuantumSlTwo.K q ⊗ₜ QuantumSlTwo.K q) :
    (Algebra.TensorProduct.map (toUnrolled q) (toUnrolled q)).comp Δ =
      (Bialgebra.comulAlgHom k (UnrolledSl2 k q)).comp (toUnrolled q) := by
  obtain ⟨h1, h2, h3, h4⟩ := toUnrolled_generators (q := q)
  refine QuantumSlTwo.algHom_ext ?_ ?_ ?_
  · simp [hE, h1, h3]
  · simp [hF, h2, h4]
  · simp [hK, h3]

/-- Restriction to `U_q sl(2)` commutes with tensor products of representations. -/
theorem tensorRep_comp_toUnrolled {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (ρ : UnrolledSl2 k q →ₐ[k] Module.End k V)
    (σ : UnrolledSl2 k q →ₐ[k] Module.End k W)
    (hE : Δ (QuantumSlTwo.E q) =
      1 ⊗ₜ QuantumSlTwo.E q + QuantumSlTwo.E q ⊗ₜ QuantumSlTwo.K q)
    (hF : Δ (QuantumSlTwo.F q) =
      QuantumSlTwo.Kinv q ⊗ₜ QuantumSlTwo.F q + QuantumSlTwo.F q ⊗ₜ 1)
    (hK : Δ (QuantumSlTwo.K q) = QuantumSlTwo.K q ⊗ₜ QuantumSlTwo.K q) :
    (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := V) (N := W)).comp
        ((Algebra.TensorProduct.map (ρ.comp (toUnrolled q)) (σ.comp (toUnrolled q))).comp Δ) =
      (Hopf.tensorRep ρ σ).comp (toUnrolled q) := by
  rw [Algebra.TensorProduct.map_comp, AlgHom.comp_assoc,
    map_toUnrolled_comp_comul hE hF hK]
  rfl

/-- An antipode of `U_q sl(2)` (an anti-endomorphism with the standard values on `E`, `F`, `K`) is
carried to the antipode of the unrolled quantum group. -/
theorem toUnrolled_antipode {S : QuantumSlTwo q →ₗ[k] QuantumSlTwo q} (h1 : S 1 = 1)
    (hmul : ∀ x y, S (x * y) = S y * S x)
    (hE : S (QuantumSlTwo.E q) = -(QuantumSlTwo.E q * QuantumSlTwo.Kinv q))
    (hF : S (QuantumSlTwo.F q) = -(QuantumSlTwo.K q * QuantumSlTwo.F q))
    (hK : S (QuantumSlTwo.K q) = QuantumSlTwo.Kinv q) (x : QuantumSlTwo q) :
    toUnrolled q (S x) = HopfAlgebra.antipode k (toUnrolled q x) := by
  obtain ⟨g1, g2, g3, g4⟩ := toUnrolled_generators (q := q)
  let A : QuantumSlTwo q →ₐ[k] (UnrolledSl2 k q)ᵐᵒᵖ := AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ (toUnrolled q).toLinearMap ∘ₗ S)
    (by simp [h1]) (fun a b => by simp [hmul])
  let B : QuantumSlTwo q →ₐ[k] (UnrolledSl2 k q)ᵐᵒᵖ := AlgHom.ofLinearMap
    ((MulOpposite.opLinearEquiv k).toLinearMap ∘ₗ HopfAlgebra.antipode k ∘ₗ
      (toUnrolled q).toLinearMap)
    (by simp) (fun a b => by simp [HopfAlgebra.antipode_mul_antidistrib])
  have h : A = B := by
    refine QuantumSlTwo.algHom_ext ?_ ?_ ?_ <;>
      refine (congrArg MulOpposite.op ?_ :
        MulOpposite.op (toUnrolled q (S _)) =
          MulOpposite.op (HopfAlgebra.antipode k (toUnrolled q _)))
    · simp [hE, g1, g4]
    · simp [hF, g2, g3]
    · simp [hK, g3, g4]
  exact MulOpposite.op_injective (AlgHom.congr_fun h x)

end SemiRestricted

end QuantumGroup
