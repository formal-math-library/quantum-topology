import Canon.Lemmas.Algebra.SubringTensor
import Canon.Lemmas.Bordism.CircleAlgebraIso
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.Verlinde.RankOneCharacter
import Canon.Lemmas.Verlinde.TypeA1
import Canon.Verlinde.Basic

/-!
# Theories whose value on the circle is a ring with complex coefficients

Let `S` be a subring of a commutative Frobenius algebra `A` over `K` with `K ⊗[ℤ] S = A`, such
as the Verlinde ring of `sl₂` in its complexification.  A two-dimensional theory whose value on
the circle is identified with `K ⊗[ℤ] S`, compatibly with the unit, the product and the trace of
`S`, has its value on the circle identified with the Frobenius algebra `A`.

## Main results

* `BordismB.TQFT.exists_isHom_of_tensor_linearEquiv`: the identification of the value on the
  circle with `A`.
* `CommFrobAlgCat.ofTracesAlgEquiv`: the algebra underlying the semisimple Frobenius algebra
  with given projector traces is the algebra of functions, whatever the traces.
* `Verlinde.TypeA1.mem_levelWeights_zero`: at level `0` the only weight of `sl₂` is `0`.
* `Verlinde.TypeA1.exists_linearEquiv_level_zero`: at level `0` the Verlinde ring of `sl₂` is
  the ring of integers, and its complexification is `ℂ ⊗[ℤ]` of it.
-/

open scoped TensorProduct

universe u

noncomputable section

namespace BordismB

namespace TQFT

/-- Let `S` be a subring of a commutative Frobenius algebra `A` over `K` such that
`e : z ⊗ a ↦ z • a` is a linear isomorphism from `K ⊗[ℤ] S` onto `A`, and let
`φ : K ⊗[ℤ] S → R(S¹)` be a linear isomorphism onto the value on the circle of a theory `R`
which carries `1 ⊗ 1` to the unit, the products of the tensors `1 ⊗ a` to products, and along
which the counit of `R(S¹)` is the counit of `A` on `S`.  Then `e ∘ φ⁻¹` identifies `R(S¹)`,
with the four maps that `R` induces, with the Frobenius algebra `A`. -/
theorem exists_isHom_of_tensor_linearEquiv {K : Type u} [CommRing K] {A : Type u} [CommRing A]
    [Algebra K A] [Coalgebra K A] [FrobeniusAlgebra K A] (S : Subring A)
    {R : TQFT 1 (ModuleCat.{u} K)} (e : K ⊗[ℤ] S ≃ₗ[K] A)
    (he : ∀ (z : K) (a : S), e (z ⊗ₜ a) = z • (a : A)) (φ : K ⊗[ℤ] S ≃ₗ[K] R.obj circle)
    (hunit : φ (1 ⊗ₜ 1) = R.circleUnit 1)
    (hmul : ∀ a b : S, φ (1 ⊗ₜ (a * b)) = R.circleMul (φ (1 ⊗ₜ a) ⊗ₜ φ (1 ⊗ₜ b)))
    (hcounit : ∀ a : S, R.circleCounit (φ (1 ⊗ₜ a)) = Coalgebra.counit (a : A)) :
    ∃ ψ : R.obj circle ≃ₗ[K] A,
      FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
        (LinearMap.mul' K A) (Algebra.linearMap K A) Coalgebra.comul Coalgebra.counit
        ψ.toLinearMap ∧ ∀ a : S, ψ (φ (1 ⊗ₜ a)) = (a : A) := by
  have he1 : ∀ a : S, e (1 ⊗ₜ a) = (a : A) := fun a => by rw [he, one_smul]
  have hφ : ∀ s t : K ⊗[ℤ] S, φ (s * t) = R.circleMul (φ s ⊗ₜ φ t) :=
    TensorProduct.map_mul_of_map_one_tmul_mul R.circleMul φ.toLinearMap hmul
  have hemul : ∀ s t : K ⊗[ℤ] S, e (s * t) = e s * e t :=
    TensorProduct.map_mul_of_map_one_tmul_mul (LinearMap.mul' K A) e.toLinearMap fun a b => by
      rw [LinearEquiv.coe_coe, he1, he1, he1, LinearMap.mul'_apply, Subring.coe_mul]
  have hc : (Coalgebra.counit : A →ₗ[K] K) ∘ₗ e.toLinearMap = R.circleCounit ∘ₗ φ.toLinearMap :=
    TensorProduct.linearMap_ext_one_tmul fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        he1, hcounit]
  refine ⟨φ.symm.trans e, isHom_of_linearEquiv_algebra (φ.symm.trans e) ?_ (fun x y => ?_)
    fun x => ?_, fun a => ?_⟩
  · rw [← hunit, LinearEquiv.trans_apply, φ.symm_apply_apply, he1, Subring.coe_one]
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← hemul,
      ← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← hφ, φ.symm_apply_apply,
      φ.apply_symm_apply, φ.apply_symm_apply]
  · have h := LinearMap.congr_fun hc (φ.symm x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      φ.apply_symm_apply] at h
    exact h
  · rw [LinearEquiv.trans_apply, φ.symm_apply_apply, he1]

end TQFT

end BordismB

namespace CommFrobAlgCat

/-- The algebra underlying the semisimple Frobenius algebra with projector traces `θ` is the
algebra of the functions on the index set, whatever the traces: the identity map, as an
isomorphism of algebras. -/
def ofTracesAlgEquiv {k : Type u} [Field k] {ι : Type u} [Fintype ι] [DecidableEq ι]
    (θ : ι → k) : ofTraces θ ≃ₐ[k] (ι → k) :=
  AlgEquiv.refl

end CommFrobAlgCat

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum

namespace TypeA1

/-- At level `0` the only weight of `sl₂` is `0`. -/
theorem mem_levelWeights_zero (x : Fin 1 → ℤ) : x ∈ levelWeights (typeA 1) 0 ↔ x = 0 := by
  rw [levelWeights, CartanDatum.levelWeights_eq_alcoveLong, dif_pos (alcoveLong_finite _),
    Set.Finite.mem_toFinset, mem_alcoveLong, dualCoxeterNumber_eq]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    funext j
    rw [Subsingleton.elim j 0, Pi.zero_apply]
    omega
  · rintro rfl
    simp

/-- At level `0` the class of the trivial representation of `sl₂` is the unit, and the Verlinde
ring is the ring of integers in the algebra of the complex functions on the one weight: its
scalars extended to `ℂ`, it is this algebra, by `z ⊗ a ↦ z • a`. -/
theorem exists_linearEquiv_level_zero :
    ∃ e : ℂ ⊗[ℤ] ring (typeA 1) 0 ≃ₗ[ℂ] CommFrobAlgCat.ofTraces
        fun σ : {σ // σ ∈ levelWeights (typeA 1) 0} => (projectorTrace (typeA 1) 0 σ : ℂ),
      ∀ (z : ℂ) (a : ring (typeA 1) 0), e (z ⊗ₜ a) = z • a.1 := by
  have hmem := mem_levelWeights_zero
  have hne : Nonempty {σ // σ ∈ levelWeights (typeA 1) 0} := ⟨⟨0, (hmem 0).2 rfl⟩⟩
  have hsub : Subsingleton {σ // σ ∈ levelWeights (typeA 1) 0} :=
    ⟨fun σ τ => Subtype.ext (((hmem σ.1).1 σ.2).trans ((hmem τ.1).1 τ.2).symm)⟩
  have hV : simpleClass (typeA 1) 0 0 = 1 := by
    funext σ
    change (((typeA 1).weylCharacter 0).coeff.sum
      fun μ m => (m : ℂ) * torusCharacter (typeA 1) 0 μ σ) = 1
    have h0 : (0 : Fin 1 → ℤ) = fun _ => ((0 : ℕ) : ℤ) := by
      funext _
      simp
    rw [h0, sum_coeff_weylCharacter (fun μ => torusCharacter (typeA 1) 0 μ σ) 0]
    simp [torusCharacter, scaledWeightForm_eq]
  have hle : ring (typeA 1) 0 ≤ ⊥ := by
    refine Subring.closure_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [(hmem x).1 (Finset.mem_coe.1 hx), hV]
    exact one_mem _
  refine Subring.exists_linearEquiv_tensor (ring (typeA 1) 0) (fun _ : Unit => 1) ?_ ?_
    (fun _ => one_mem _) fun a ha => ?_
  · rw [linearIndependent_unique_iff]
    intro h
    obtain ⟨σ⟩ := hne
    exact one_ne_zero (congrFun h σ)
  · rw [Fintype.card_unit]
    refine ((Module.finrank_fintype_fun_eq_card ℂ).trans ?_).symm
    exact Fintype.card_eq_one_iff.2 ⟨hne.some, fun σ => Subsingleton.elim _ _⟩
  · obtain ⟨n, rfl⟩ := Subring.mem_bot.1 (hle ha)
    exact ⟨fun _ => n, by simp⟩

end TypeA1

end Verlinde
