/-
Maps that intertwine a module with the pullback of another along an endomorphism.
-/
import Canon.Lemmas.QuantumGroup.GTL.Action
import Canon.QuantumGroup.Yangian

/-!
# Maps into pulled-back modules, checked on generators

A linear map `f : M → N` is a map of modules from `M` to the pullback of `N` along an endomorphism
`φ` of the algebra when `f (y • m) = φ y • f m` for all `y`.  For the Yangian it is enough to know
this for the generators, and for the quantum loop algebra, unless some `q_i` is `±1`, for the
currents `x^±_{i,k}`, `φ^±_{i,±n}` and the central element.

## Main results

* `StatementNotions.MeromorphicTensor.map_smul_of_generators`
* `StatementNotions.MeromorphicTensor.map_smul_of_currents`
-/

noncomputable section

namespace StatementNotions.MeromorphicTensor

open QuantumGroup

universe u v w

variable {I : Type u} {C : CartanDatum I} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]

/-- **Maps of Yangian modules into a pullback are known on the generators.** -/
theorem map_smul_of_generators {ħ : ℂ} [Module (Yangian C ħ) M] [IsScalarTower ℂ (Yangian C ħ) M]
    [Module (Yangian C ħ) N] [IsScalarTower ℂ (Yangian C ħ) N]
    (φ : Yangian C ħ →ₐ[ℂ] Yangian C ħ) {f : M →ₗ[ℂ] N}
    (hxi : ∀ i r m, f (Yangian.xi C ħ i r • m) = φ (Yangian.xi C ħ i r) • f m)
    (hx : ∀ ε i r m, f (Yangian.x C ħ ε i r • m) = φ (Yangian.x C ħ ε i r) • f m)
    (y : Yangian C ħ) (m : M) : f (y • m) = φ y • f m := by
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Yangian.Rel C ħ) y
  induction z using FreeAlgebra.induction generalizing m with
  | grade0 c => simp [AlgHom.commutes, algebraMap_smul]
  | grade1 g =>
    rcases g with ⟨ε, i, r⟩ | ⟨i, r⟩
    exacts [hx ε i r m, hxi i r m]
  | mul z₁ z₂ h₁ h₂ => simp [mul_smul, h₁, h₂]
  | add z₁ z₂ h₁ h₂ => simp [add_smul, h₁, h₂]

/-- **Maps of quantum loop modules into a pullback are known on the currents**, when no `q_i` is
`±1`. -/
theorem map_smul_of_currents {q : ℂˣ}
    (hq : ∀ i, (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0)
    [Module (QuantumAffine C q) M] [IsScalarTower ℂ (QuantumAffine C q) M]
    [Module (QuantumAffine C q) N] [IsScalarTower ℂ (QuantumAffine C q) N]
    (ψ : QuantumAffine C q →ₐ[ℂ] QuantumAffine C q) {f : M →ₗ[ℂ] N}
    (hc : ∀ m, f (QuantumAffine.cHalf C q 1 • m) = ψ (QuantumAffine.cHalf C q 1) • f m)
    (hphi : ∀ (s : ℤˣ) i (n : ℕ) m, f (QuantumAffine.phi C q s i ((s : ℤ) * n) • m) =
      ψ (QuantumAffine.phi C q s i ((s : ℤ) * n)) • f m)
    (hx : ∀ s i k m, f (QuantumAffine.x C q s i k • m) = ψ (QuantumAffine.x C q s i k) • f m)
    (y : QuantumAffine C q) (m : M) : f (y • m) = ψ y • f m := by
  let ρ : QuantumAffine C q →ₐ[ℂ] Module.End ℂ (M × N) := (LinearMap.prodMapAlgHom ℂ M N).comp
    ((Algebra.lsmul ℂ ℂ M).prod ((Algebra.lsmul ℂ ℂ N).comp ψ))
  let g : (M × N) ≃ₗ[ℂ] M × N :=
    LinearEquiv.skewProd (LinearEquiv.refl ℂ M) (LinearEquiv.refl ℂ N) f
  have key : ∀ z, (∀ m, f (z • m) = ψ z • f m) → (g.conjAlgEquiv ℂ).toAlgHom (ρ z) = ρ z :=
    fun z hz => LinearMap.ext fun ⟨m, n⟩ => by
      simp [g, ρ, LinearEquiv.conjAlgEquiv_apply, hz, smul_sub]
  have := GTL.algHom_eq_of_phi hq (f := (g.conjAlgEquiv ℂ).toAlgHom.comp ρ) (g := ρ)
    (fun s i k => key _ (hx s i k)) (key _ hc) (fun s i n => key _ (hphi s i n))
  refine (neg_add_eq_zero.1 ?_).symm
  simpa [g, ρ, LinearEquiv.conjAlgEquiv_apply] using
    congrArg Prod.snd (LinearMap.congr_fun (AlgHom.congr_fun this y) (m, 0))

end StatementNotions.MeromorphicTensor

end
