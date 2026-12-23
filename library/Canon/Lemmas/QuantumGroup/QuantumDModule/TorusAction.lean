/-
Representations of the braid group of the torus with a quadratic relation, and the DAHA.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantOperators
import Canon.Topology.EllipticBraid.Presentation

/-!
# Representations of the braid group of the torus that factor through the DAHA

* `Hopf.RibbonCompletion.powerBraiding_quadratic`: a quadratic relation of `σ = c_{V,V}` passes to
  every braiding of neighbouring factors of a tensor power.
* `Hopf.RibbonCompletion.quadratic_of_braidOperator`: it passes to every map of a subspace of
  `V^{⊗ n} ⊗ M` that is such a braiding.
* `EllipticBraid.DAHA.exists_lift`: a representation with these relations factors through the DAHA.
-/

universe u

open TensorProduct

namespace EllipticBraid.DAHA

/-- A representation of the braid group of the torus in which each `T_i` satisfies the quadratic
relation factors through the DAHA. -/
theorem exists_lift {k : Type u} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {n : ℕ}
    (q p : kˣ) (ρ : TorusBraidGroup n →* (W ≃ₗ[k] W))
    (hρ : ∀ i : Fin (n - 1),
      ((ρ (PresentedGroup.of (Generator.T i))).toLinearMap - ((q⁻¹ * p : kˣ) : k) • 1) *
        ((ρ (PresentedGroup.of (Generator.T i))).toLinearMap + ((q⁻¹ * p⁻¹ : kˣ) : k) • 1) = 0) :
    ∃ φ : DAHA k n q p →ₐ[k] Module.End k W,
      ∀ g, φ (DAHA.ofGroup k n q p g) = (ρ g).toLinearMap := by
  let F : MonoidAlgebra k (TorusBraidGroup n) →ₐ[k] Module.End k W :=
    MonoidAlgebra.lift k (Module.End k W) (TorusBraidGroup n)
      (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ)
  have hF : ∀ ⦃x y⦄, DAHA.Rel k n q p x y → F x = F y := by
    rintro x y ⟨i, rfl, rfl⟩
    simp only [DAHA.t, F, map_mul, map_sub, map_add, map_zero, MonoidAlgebra.lift_of,
      AlgHom.commutes]
    simp only [Algebra.algebraMap_eq_smul_one]
    exact hρ i
  refine ⟨RingQuot.liftAlgHom k ⟨F, hF⟩, fun g => ?_⟩
  show RingQuot.liftAlgHom k ⟨F, hF⟩ (RingQuot.mkAlgHom k _ (MonoidAlgebra.of k _ g)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [F]

end EllipticBraid.DAHA

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- A quadratic relation of the braiding holds for all braidings of neighbouring factors. -/
theorem powerBraiding_quadratic (V : FDRep k U) (hV : 𝓡.category V) {a b : k}
    (h : (𝓡.braiding V V hV hV - a • (1 : Module.End k (V.V ⊗[k] V.V))) *
      (𝓡.braiding V V hV hV + b • (1 : Module.End k (V.V ⊗[k] V.V))) = 0) :
    ∀ n i, i + 1 < n → (𝓡.powerBraiding V hV n i - a • (1 : Module.End k (tensorPower V n).V)) *
      (𝓡.powerBraiding V hV n i + b • (1 : Module.End k (tensorPower V n).V)) = 0
  | 0, _, hi => absurd hi (by omega)
  | 1, _, hi => absurd hi (by omega)
  | n + 2, i, hi => by
    by_cases hn : i = n
    · have h' := congrArg (fun f =>
        (TensorProduct.assoc k (tensorPower V n).V V.V V.V).symm.conjAlgEquiv k
          (Module.End.lTensorAlgHom k (V.V ⊗[k] V.V) (tensorPower V n).V f)) h
      simp only [map_mul, map_sub, map_add, map_smul, map_one, map_zero] at h'
      rw [powerBraiding_self V hV hn]
      exact h'
    · have h' := congrArg (Module.End.rTensorAlgHom k (tensorPower V (n + 1)).V V.V)
        (powerBraiding_quadratic V hV h (n + 1) i (by omega))
      simp only [map_mul, map_sub, map_add, map_smul, map_one, map_zero] at h'
      rw [powerBraiding_of_ne V hV hn]
      exact h'

/-- A map of a subspace of `V^{⊗ n} ⊗ M` that is a braiding of neighbouring factors satisfies the
quadratic relation of the braiding. -/
theorem quadratic_of_braidOperator (V : FDRep k U) (hV : 𝓡.category V) {a b : k}
    (h : (𝓡.braiding V V hV hV - a • (1 : Module.End k (V.V ⊗[k] V.V))) *
      (𝓡.braiding V V hV hV + b • (1 : Module.End k (V.V ⊗[k] V.V))) = 0) {n i : ℕ}
    (hi : i + 1 < n) {M : Type*} [AddCommGroup M] [Module k M]
    {I : Submodule k ((tensorPower V n).V ⊗[k] M)} {T : Module.End k I}
    (hT : ∀ z : I, (T z : (tensorPower V n).V ⊗[k] M) = 𝓡.braidOperator M V hV n i z) :
    (T - a • (1 : Module.End k I)) * (T + b • (1 : Module.End k I)) = 0 := by
  refine LinearMap.ext fun z => Subtype.ext ?_
  have h := LinearMap.congr_fun (congrArg (Module.End.rTensorAlgHom k (tensorPower V n).V M)
    (powerBraiding_quadratic V hV h n i hi)) z.1
  simp only [map_mul, map_sub, map_add, map_smul, map_one, map_zero] at h
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply, map_add, map_smul,
    Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul, hT, ZeroMemClass.coe_zero] at h ⊢
  exact h

end Hopf.RibbonCompletion
