/-
The De Concini–Kac form acts on lattices over the functions regular at a value of the parameter.
-/
import Canon.Lemmas.StatementNotions.AzumayaFibre.FormLattice

/-!
# The De Concini–Kac form acts on lattices

An object over the functions regular at `q` has a generic fibre, on which the quantum group of the
root lattice acts.  If the object is free it lies in its generic fibre and is stable under the
De Concini–Kac form.

## Main results

* `StatementNotions.AzumayaFibre.exists_formAction`
-/

open QuantumGroup
open scoped TensorProduct

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The De Concini–Kac form acts on every free object over the functions regular at `q`. -/
theorem exists_formAction (X : LusztigRep G (regularAt ℂ (q : ℂ)) (Uq.regularAtParameter q))
    [Module.Free (regularAt ℂ (q : ℂ)) X.V] :
    ∃ σ : Uq.dckLocalForm ℂ G.cartan q →+* Module.End (regularAt ℂ (q : ℂ)) X.V,
      (∀ s u, σ (Uq.localSMul s u) = s • σ u) ∧
      (∀ i, σ (Uq.localE G.cartan q i) = X.ρ (RestrictedUq.E G.latticeDatum _ _ i 1)) ∧
      (∀ i, σ (Uq.localF G.cartan q i) = X.ρ (RestrictedUq.F G.latticeDatum _ _ i 1)) ∧
      ∀ μ, σ (Uq.localK G.cartan q μ) =
        X.ρ (RestrictedUq.K G.latticeDatum _ _ (Uq.rootSum G.latticeDatum μ)) := by
  let S := regularAt ℂ (q : ℂ)
  have hqL : (genericParameter ℂ : RatFunc ℂ) = algebraMap S (RatFunc ℂ)
      (Uq.regularAtParameter q : S) := rfl
  have hq : ∀ i, ((genericParameter ℂ ^ G.cartan.d i : (RatFunc ℂ)ˣ) : RatFunc ℂ) -
      (((genericParameter ℂ ^ G.cartan.d i)⁻¹ : (RatFunc ℂ)ˣ) : RatFunc ℂ) ≠ 0 := fun i =>
    val_sub_val_inv_ne_zero _
      (pow_zpow_eq_one (genericParameter ℂ) ratFuncX_zpow_eq_one (G.cartan.d_pos i).ne')
  let τ : Uq (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice G.cartan) →ₐ[RatFunc ℂ]
      Module.End (RatFunc ℂ) (RatFunc ℂ ⊗[S] X.V) :=
    (RestrictedUq.fractionRep G.latticeDatum (Uq.regularAtParameter q) hqL hq X.ρ).comp
      (Uq.ofRootLattice (genericParameter ℂ) G.latticeDatum)
  have hinj : ∀ x y : X.V, (1 : RatFunc ℂ) ⊗ₜ[S] x = 1 ⊗ₜ y → x = y := fun x y h =>
    (TensorProduct.lid S X.V).symm.injective (Module.Flat.rTensor_preserves_injective_linearMap
      (M := X.V) (Algebra.linearMap S (RatFunc ℂ)) Subtype.val_injective (by simpa using h))
  have hE : ∀ i x, τ (Uq.E _ _ _ i) (1 ⊗ₜ x) =
      1 ⊗ₜ X.ρ (RestrictedUq.E G.latticeDatum _ _ i 1) x := fun i x => by
    rw [AlgHom.comp_apply, Uq.ofRootLattice_E, RestrictedUq.fractionRep_E,
      LinearMap.baseChange_tmul]
  have hF : ∀ i x, τ (Uq.F _ _ _ i) (1 ⊗ₜ x) =
      1 ⊗ₜ X.ρ (RestrictedUq.F G.latticeDatum _ _ i 1) x := fun i x => by
    rw [AlgHom.comp_apply, Uq.ofRootLattice_F, RestrictedUq.fractionRep_F,
      LinearMap.baseChange_tmul]
  have hK : ∀ μ x, τ (Uq.K _ _ _ μ) (1 ⊗ₜ x) =
      1 ⊗ₜ X.ρ (RestrictedUq.K G.latticeDatum _ _ (Uq.rootSum G.latticeDatum μ)) x := fun μ x => by
    rw [AlgHom.comp_apply, Uq.ofRootLattice_K, RestrictedUq.fractionRep_K,
      LinearMap.baseChange_tmul]
  have hs : ∀ (s : S) (x : X.V), (s : RatFunc ℂ) • ((1 : RatFunc ℂ) ⊗ₜ[S] x) = 1 ⊗ₜ (s • x) :=
    fun s x => by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      rfl
  have hex : ∀ u ∈ Uq.dckForm S (genericParameter ℂ) G.cartan, ∃ f : Module.End S X.V,
      ∀ x, τ u (1 ⊗ₜ x) = 1 ⊗ₜ f x := fun u hu => by
    induction hu using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with (⟨i, rfl⟩ | ⟨μ, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨_, hF i⟩
      · exact ⟨_, hK μ⟩
      · exact ⟨_, hE i⟩
    | algebraMap r => exact ⟨r • 1, fun x => (LinearMap.congr_fun
        (AlgHom.commutes τ (r : RatFunc ℂ)) _).trans (hs r x)⟩
    | add u v _ _ hu hv =>
      obtain ⟨f, hf⟩ := hu
      obtain ⟨g, hg⟩ := hv
      exact ⟨f + g, fun x => by
        rw [map_add, LinearMap.add_apply, hf, hg, LinearMap.add_apply, TensorProduct.tmul_add]⟩
    | mul u v _ _ hu hv =>
      obtain ⟨f, hf⟩ := hu
      obtain ⟨g, hg⟩ := hv
      exact ⟨f * g, fun x => by rw [map_mul, Module.End.mul_apply, hg, hf, Module.End.mul_apply]⟩
  choose f hf using hex
  have huniq : ∀ u hu (g : Module.End S X.V),
      (∀ x, τ u (1 ⊗ₜ x) = 1 ⊗ₜ g x) → f u hu = g := fun u hu g h =>
    LinearMap.ext fun x => hinj _ _ ((hf u hu x).symm.trans (h x))
  refine ⟨{
    toFun := fun u => f u u.2
    map_one' := huniq _ _ _ fun x => LinearMap.congr_fun (map_one τ) _
    map_mul' := fun u w => huniq _ _ _ fun x => (LinearMap.congr_fun (map_mul τ _ _) _).trans
      ((congrArg (τ u) (hf w w.2 x)).trans (hf u u.2 _))
    map_zero' := huniq _ _ _ fun x => (LinearMap.congr_fun (map_zero τ) _).trans
      (TensorProduct.tmul_zero _ _).symm
    map_add' := fun u w => huniq _ _ _ fun x => (LinearMap.congr_fun (map_add τ _ _) _).trans
      ((congrArg₂ (· + ·) (hf u u.2 x) (hf w w.2 x)).trans (TensorProduct.tmul_add _ _ _).symm) },
    fun s u => huniq _ _ _ fun x => (LinearMap.congr_fun (map_smul τ _ _) _).trans
      ((congrArg ((s : RatFunc ℂ) • ·) (hf u u.2 x)).trans (hs s _)),
    fun i => huniq _ _ _ (hE i), fun i => huniq _ _ _ (hF i), fun μ => huniq _ _ _ (hK μ)⟩

end StatementNotions.AzumayaFibre

end
