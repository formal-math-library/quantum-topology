/-
The hexagon identities for the braiding of the restricted quantum group on base changes of
lattice modules.
-/
import Canon.Lemmas.QuantumGroup.RestrictedHexagon
import Canon.Lemmas.Tilting.Ribbon.LatticeClass

/-!
# The hexagon identities on base changes of lattice modules

Let `k` be a field of characteristic zero, `s` a unit of `k` and `C` a Cartan datum of finite
type.  On modules of the restricted quantum group at `q = s ^ D` that are base changes of
lattice modules (`QuantumGroup.RestrictedUq.IsLatticeBaseChange`), the braiding of the R-matrix
along a reduced word of the longest element of the Weyl group satisfies the two hexagon
identities:

* `QuantumGroup.RestrictedUq.IsLatticeBaseChange.braiding_tensorRep_left`: the braiding of
  `ρ ⊗ σ` and `τ` is the braiding of `σ` and `τ` followed by the braiding of `ρ` and `τ`;
* `QuantumGroup.RestrictedUq.IsLatticeBaseChange.braiding_tensorRep_right`: the braiding of `ρ`
  and `σ ⊗ τ` is the braiding of `ρ` and `σ` followed by the braiding of `ρ` and `τ`.

Here `q` may be a root of unity.  The identities hold over `ℚ[T, T⁻¹]` at `T ^ D`, which is not
a root of unity, and are carried to `k` by the evaluation `T ↦ s`
(`QuantumGroup.RestrictedUq.braiding_tensorRep_left_of_baseChange`).
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  [Algebra ℚ k] {s : kˣ} {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- **The first hexagon identity on base changes of lattice modules.**  For a Cartan datum of
finite type and base changes `ρ`, `σ`, `τ` of lattice modules at `q = s ^ D`, the braiding of
`ρ ⊗ σ` and `τ` along a reduced word of the longest element of the Weyl group is the braiding
of `σ` and `τ` followed by the braiding of `ρ` and `τ`, up to the associativity
isomorphisms. -/
theorem IsLatticeBaseChange.braiding_tensorRep_left (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ)
    (hτ : IsLatticeBaseChange C s τ) {w : List I} (hw : C.IsLongestWord w) :
    braiding C s (Hopf.tensorRep ρ σ) τ w =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
  obtain ⟨n₁, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨n₂, σ₀, c, hσ₀, hc⟩ := hσ
  obtain ⟨n₃, τ₀, d, hτ₀, hd⟩ := hτ
  exact braiding_tensorRep_left_of_baseChange (B₀ := LaurentPolynomial ℚ)
    (laurentT_index_pow_ne_one C hC) hρ₀ hσ₀ hτ₀ (Pi.basisFun (LaurentPolynomial ℚ) (Fin n₁))
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n₂)) (Pi.basisFun (LaurentPolynomial ℚ) (Fin n₃))
    (laurentEvalAt s) (map_laurentT s) b c d hb hc hd hw

/-- **The second hexagon identity on base changes of lattice modules.**  For a Cartan datum of
finite type and base changes `ρ`, `σ`, `τ` of lattice modules at `q = s ^ D`, the braiding of
`ρ` and `σ ⊗ τ` along a reduced word of the longest element of the Weyl group is the braiding
of `ρ` and `σ` followed by the braiding of `ρ` and `τ`, up to the associativity
isomorphisms. -/
theorem IsLatticeBaseChange.braiding_tensorRep_right (hC : C.IsFiniteType)
    (hρ : IsLatticeBaseChange C s ρ) (hσ : IsLatticeBaseChange C s σ)
    (hτ : IsLatticeBaseChange C s τ) {w : List I} (hw : C.IsLongestWord w) :
    braiding C s ρ (Hopf.tensorRep σ τ) w =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap := by
  obtain ⟨n₁, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨n₂, σ₀, c, hσ₀, hc⟩ := hσ
  obtain ⟨n₃, τ₀, d, hτ₀, hd⟩ := hτ
  exact braiding_tensorRep_right_of_baseChange (B₀ := LaurentPolynomial ℚ)
    (laurentT_index_pow_ne_one C hC) hρ₀ hσ₀ hτ₀ (Pi.basisFun (LaurentPolynomial ℚ) (Fin n₁))
    (Pi.basisFun (LaurentPolynomial ℚ) (Fin n₂)) (Pi.basisFun (LaurentPolynomial ℚ) (Fin n₃))
    (laurentEvalAt s) (map_laurentT s) b c d hb hc hd hw

end QuantumGroup.RestrictedUq
