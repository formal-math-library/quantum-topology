/-
The twisted Shapovalov forms are invariant under all elements of the quantum group.
-/
import Canon.Lemmas.Supplements.TwistedShapovalov.InverseForm
import Canon.Lemmas.Supplements.TwistedShapovalov.TorusCommute
import Canon.Lemmas.FurtherNotions.TensorBar.FactorwiseForm
import Canon.Lemmas.QuantumGroup.IteratedComulHom
import Canon.QuantumGroup.UqAntiInvolution
import Canon.QuantumGroup.UqBar

/-!
# The Shapovalov forms of a tensor product are invariant

Let `τ` be the antilinear antiautomorphism of the quantum group with `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`,
`τ(F_i) = q_i⁻¹ K_i E_i` and `τ(K_h) = K_{-h}`: the antiinvolution of Khovanov and Lauda followed by
the bar involution.  On `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` the quantum group acts through the coproduct
`F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` and through its bar-conjugate `F_i ⊗ K_i + 1 ⊗ F_i`.  For every element `u`
of the quantum group, `⟨u x, y⟩ = ⟨x, τ(u) y⟩` holds

* for the first action and the form `⟨x, Θ⁻¹ y⟩_Ш` (`piTensorShapovalov_inverse_apply_uq`),
* for the second action and the form `⟨Θ x, y⟩_Ш` (`piTensorShapovalov_quasiR_apply_uq`).

Here `⟨-, -⟩_Ш` is the factor-wise q-Shapovalov form and `Θ` the quasi-R-matrix.
-/

open scoped TensorProduct

namespace Supplements.TwistedShapovalov

open FurtherNotions.TensorBar QuantumGroup QuantumGroup.IntegrableModule
  QuantumGroup.IntegrableModule.RootForm

section General

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  (ρ : Uq (RatFunc ℚ) Udot.indeterminate R →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V)
  (B : V →ₛₗ[ratFuncBar] V →ₗ[RatFunc ℚ] RatFunc ℚ)

/-- The antiautomorphism `τ`, the antiinvolution `ρ` of Khovanov and Lauda followed by the bar
involution, on the generators. -/
theorem barInvolution_antiInvolution :
    (∀ i, Uq.barInvolution R (Uq.antiInvolution (RatFunc ℚ) Udot.indeterminate R (Uq.E _ _ R i)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (Uq.K _ _ R (-R.root i) * Uq.F _ _ R i)) ∧
    (∀ i, Uq.barInvolution R (Uq.antiInvolution (RatFunc ℚ) Udot.indeterminate R (Uq.F _ _ R i)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ • (Uq.K _ _ R (R.root i) * Uq.E _ _ R i)) ∧
    ∀ μ, Uq.barInvolution R (Uq.antiInvolution (RatFunc ℚ) Udot.indeterminate R (Uq.K _ _ R μ)) =
      Uq.K _ _ R (-μ) := by
  obtain ⟨-, -, -, hE, hF, hK⟩ :=
    (Uq.existsUnique_rho (k := RatFunc ℚ) (q := Udot.indeterminate) R).choose_spec.1
  obtain ⟨-, bs, bE, bF, bK⟩ := (Uq.existsUnique_bar R).choose_spec.1
  have hq : ∀ i, ratFuncBar (((Udot.indeterminate ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ := fun i => by
    rw [Units.val_pow_eq_pow_val, map_pow, ← inv_pow]
    exact congrArg (· ^ C.d i) ratFuncBar_X
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · refine (congrArg (Uq.barInvolution R) (hE i)).trans ((bs _ _).trans ?_)
    rw [hq, map_mul]
    exact congrArg _ (congrArg₂ (· * ·) (bK _) (bF i))
  · refine (congrArg (Uq.barInvolution R) (hF i)).trans ((bs _ _).trans ?_)
    rw [hq, map_mul]
    exact congrArg _ (congrArg₂ (· * ·) ((bK _).trans (by rw [neg_neg])) (bE i))
  · exact (congrArg (Uq.barInvolution R) (hK μ)).trans (bK μ)

/-- If `⟨u x, y⟩ = ⟨x, τ(u) y⟩` holds for the generators `u` of the quantum group, it holds for all
elements. -/
theorem sesquilinear_apply_uq
    (hE : ∀ i x y, B (ρ (Uq.E _ _ R i) x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      ρ (Uq.K _ _ R (-R.root i)) (ρ (Uq.F _ _ R i) y)))
    (hF : ∀ i x y, B (ρ (Uq.F _ _ R i) x) y = B x (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
      ρ (Uq.K _ _ R (R.root i)) (ρ (Uq.E _ _ R i) y)))
    (hK : ∀ μ x y, B (ρ (Uq.K _ _ R μ) x) y = B x (ρ (Uq.K _ _ R (-μ)) y))
    (u : Uq (RatFunc ℚ) Udot.indeterminate R) (x y : V) :
    B (ρ u x) y = B x (ρ (Uq.barInvolution R (Uq.antiInvolution _ _ R u)) y) := by
  obtain ⟨tE, tF, tK⟩ := barInvolution_antiInvolution R
  obtain ⟨a1, am, -⟩ :=
    (Uq.existsUnique_rho (k := RatFunc ℚ) (q := Udot.indeterminate) R).choose_spec.1
  obtain ⟨-, bs, -⟩ := (Uq.existsUnique_bar R).choose_spec.1
  induction u using Uq.induction_on generalizing x y with
  | algebraMap r =>
    have h : Uq.barInvolution R (Uq.antiInvolution _ _ R (algebraMap _ _ r)) =
        algebraMap _ _ (ratFuncBar r) := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      refine (bs _ _).trans ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact congrArg _ ((congrArg (Uq.barInvolution R) a1).trans (map_one _))
    rw [h, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul]
  | E i => rw [hE, tE, map_smul ρ, map_mul, LinearMap.smul_apply, Module.End.mul_apply]
  | F i => rw [hF, tF, map_smul ρ, map_mul, LinearMap.smul_apply, Module.End.mul_apply]
  | K μ => rw [hK, tK]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv]
  | mul u v hu hv =>
    have h : Uq.antiInvolution (RatFunc ℚ) Udot.indeterminate R (u * v) =
      Uq.antiInvolution _ _ R v * Uq.antiInvolution _ _ R u := am u v
    rw [h, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hu, hv]

end General


variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The tensor product of the modules `V(λ_m)` is a module over the quantum group: there is exactly
one algebra map to its endomorphisms with the values `piTensorE`, `piTensorF` and
`K_h ⊗ ⋯ ⊗ K_h` on the generators. -/
theorem existsUnique_algHom_piTensor :
    ∃! ρ : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)),
      (∀ i, ρ (Uq.E _ _ _ i) = piTensorE W lam hlam i) ∧
      (∀ i, ρ (Uq.F _ _ _ i) = piTensorF W lam hlam i) ∧
      ∀ h, ρ (Uq.K _ _ _ h) = PiTensorProduct.map fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h) := by
  let M : MultilinearMap (RatFunc ℚ)
      (fun _ : Fin l => Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum)
      (Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) :=
    (PiTensorProduct.mapMultilinear (RatFunc ℚ) (fun m => IntegrableModule W (lam m) (hlam m))
      (fun m => IntegrableModule W (lam m) (hlam m))).compLinearMap fun m =>
        (Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))).toLinearMap
  have hM : ∀ u, M u = PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m)) (u m) :=
    fun u => rfl
  let A := PiTensorProduct.liftAlgHom M
    (by rw [hM]; simp only [Pi.one_apply, map_one]; exact PiTensorProduct.map_one)
    (fun u v => by
      rw [hM, hM, hM, ← PiTensorProduct.map_mul]
      simp only [Pi.mul_apply, map_mul])
  have hA : ∀ u, A (PiTensorProduct.tprod (RatFunc ℚ) u) = PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m)) (u m) :=
    fun u => (PiTensorProduct.liftAlgHom_apply ..).trans (PiTensorProduct.lift.tprod u)
  have hE : ∀ i, A.comp (Uq.iteratedComul (RatFunc ℚ) _ _ l) (Uq.E _ _ _ i) =
      piTensorE W lam hlam i := fun i => by
    rw [AlgHom.comp_apply, Uq.iteratedComul_E, Uq.iteratedComulE, map_sum,
      IntegrableModule.piTensorE_eq_sum_lsmul]
    exact Finset.sum_congr rfl fun m _ => hA _
  have hF : ∀ i, A.comp (Uq.iteratedComul (RatFunc ℚ) _ _ l) (Uq.F _ _ _ i) =
      piTensorF W lam hlam i := fun i => by
    rw [AlgHom.comp_apply, Uq.iteratedComul_F, Uq.iteratedComulF, map_sum,
      IntegrableModule.piTensorF_eq_sum_lsmul]
    exact Finset.sum_congr rfl fun m _ => hA _
  have hK : ∀ h, A.comp (Uq.iteratedComul (RatFunc ℚ) _ _ l) (Uq.K _ _ _ h) = _ := fun h => by
    rw [AlgHom.comp_apply, Uq.iteratedComul_K, hA]
  exact ⟨A.comp (Uq.iteratedComul (RatFunc ℚ) _ _ l), ⟨hE, hF, hK⟩, fun ρ hρ => Uq.hom_ext
    (fun i => (hρ.1 i).trans (hE i).symm) (fun i => (hρ.2.1 i).trans (hF i).symm)
      fun h => (hρ.2.2 h).trans (hK h).symm⟩

/-- **The form `⟨x, Θ⁻¹ y⟩_Ш` is invariant under the quantum group.** For every element `u` of the
quantum group, acting through the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i ⊗ E_i`, and the
antilinear antiautomorphism `τ` with `τ(E_i) = q_i⁻¹ K_i⁻¹ F_i`, `τ(F_i) = q_i⁻¹ K_i E_i` and
`τ(K_h) = K_{-h}`, `⟨u x, y⟩ = ⟨x, τ(u) y⟩`. -/
theorem piTensorShapovalov_inverse_apply_uq
    {ρ : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))}
    (hE : ∀ i, ρ (Uq.E _ _ _ i) = piTensorE W lam hlam i)
    (hF : ∀ i, ρ (Uq.F _ _ _ i) = piTensorF W lam hlam i)
    (hK : ∀ h, ρ (Uq.K _ _ _ h) = PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h))
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (ρ u x) (Ring.inverse (quasiR W lam hlam) y) =
      piTensorShapovalov W lam hlam x (Ring.inverse (quasiR W lam hlam)
        (ρ (Uq.barInvolution W.torusDatum (Uq.antiInvolution _ _ W.torusDatum u)) y)) := by
  have h1 : ∀ i x y, piTensorShapovalov W lam hlam (ρ (Uq.E _ _ _ i) x)
      (Ring.inverse (quasiR W lam hlam) y) = piTensorShapovalov W lam hlam x
        (Ring.inverse (quasiR W lam hlam) (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          ρ (Uq.K _ _ _ (-W.torusDatum.root i)) (ρ (Uq.F _ _ _ i) y))) := fun i x y => by
    rw [hE, hF, hK]
    exact piTensorShapovalov_piTensorE_inverse W lam hlam i x y
  have h2 : ∀ i x y, piTensorShapovalov W lam hlam (ρ (Uq.F _ _ _ i) x)
      (Ring.inverse (quasiR W lam hlam) y) = piTensorShapovalov W lam hlam x
        (Ring.inverse (quasiR W lam hlam) (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
          ρ (Uq.K _ _ _ (W.torusDatum.root i)) (ρ (Uq.E _ _ _ i) y))) := fun i x y => by
    rw [hE, hF, hK]
    exact piTensorShapovalov_piTensorF_inverse W lam hlam i x y
  have h3 : ∀ h x y, piTensorShapovalov W lam hlam (ρ (Uq.K _ _ _ h) x)
      (Ring.inverse (quasiR W lam hlam) y) = piTensorShapovalov W lam hlam x
        (Ring.inverse (quasiR W lam hlam) (ρ (Uq.K _ _ _ (-h)) y)) := fun h x y => by
    have h1 := LinearMap.congr_fun (quasiR_commute_map_lsmul_K W lam hlam (-h)).eq
      (Ring.inverse (quasiR W lam hlam) y)
    rw [Module.End.mul_apply, Module.End.mul_apply, quasiR_inverse_quasiR] at h1
    rw [hK, hK, piTensorShapovalov_map_lsmul_K, ← h1, inverse_quasiR_quasiR]
  exact sesquilinear_apply_uq W.torusDatum ρ
    ((piTensorShapovalov W lam hlam).compl₂ (Ring.inverse (quasiR W lam hlam))) h1 h2 h3 u x y

/-- The tensor product of the modules `V(λ_m)` is also a module over the quantum group through the
bar-conjugate coproduct: there is exactly one algebra map to its endomorphisms with the values
`actE`, `actF` and `K_h ⊗ ⋯ ⊗ K_h` on the generators. -/
theorem existsUnique_algHom_act :
    ∃! ρ : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum →ₐ[RatFunc ℚ]
        Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)),
      (∀ i, ρ (Uq.E _ _ _ i) = actE W lam hlam i) ∧
      (∀ i, ρ (Uq.F _ _ _ i) = actF W lam hlam i) ∧
      ∀ h, ρ (Uq.K _ _ _ h) = PiTensorProduct.map fun m =>
        Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h) := by
  obtain ⟨ρ, ⟨hE, hF, hK⟩, -⟩ := existsUnique_algHom_piTensor W lam hlam
  let e : (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) ≃ₗ[RatFunc ℚ]
      ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m) :=
    LinearEquiv.ofLinearMap (Ring.inverse (quasiR W lam hlam)) (quasiR W lam hlam)
      (LinearMap.ext (inverse_quasiR_quasiR W lam hlam))
      (LinearMap.ext (quasiR_inverse_quasiR W lam hlam))
  have he : ∀ {f g : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))},
      quasiR W lam hlam * g = f * quasiR W lam hlam → e.conjAlgEquiv (RatFunc ℚ) f = g :=
    fun {f g} h => LinearMap.ext fun x => by
      have h1 := congrArg (fun z => Ring.inverse (quasiR W lam hlam) z) (LinearMap.congr_fun h x)
      exact h1.symm.trans (inverse_quasiR_quasiR W lam hlam (g x))
  have hE' : ∀ i, (e.conjAlgEquiv (RatFunc ℚ)).toAlgHom.comp ρ (Uq.E _ _ _ i) =
      actE W lam hlam i := fun i => (congrArg (e.conjAlgEquiv (RatFunc ℚ)) (hE i)).trans (he (by
    rw [actE_eq, piTensorE_eq]
    exact quasiR_mul_piTensorEBar C (fun m => labels W (lam m)) i))
  have hF' : ∀ i, (e.conjAlgEquiv (RatFunc ℚ)).toAlgHom.comp ρ (Uq.F _ _ _ i) =
      actF W lam hlam i := fun i => (congrArg (e.conjAlgEquiv (RatFunc ℚ)) (hF i)).trans (he (by
    rw [actF_eq, piTensorF_eq]
    exact quasiR_mul_piTensorFBar C (fun m => labels W (lam m)) i))
  have hK' : ∀ h, (e.conjAlgEquiv (RatFunc ℚ)).toAlgHom.comp ρ (Uq.K _ _ _ h) = _ := fun h =>
    (congrArg (e.conjAlgEquiv (RatFunc ℚ)) (hK h)).trans
      (he (quasiR_commute_map_lsmul_K W lam hlam h).eq)
  exact ⟨_, ⟨hE', hF', hK'⟩, fun ρ' h' => Uq.hom_ext (fun i => (h'.1 i).trans (hE' i).symm)
    (fun i => (h'.2.1 i).trans (hF' i).symm) fun h => (h'.2.2 h).trans (hK' h).symm⟩

/-- **The form `⟨Θ x, y⟩_Ш` is invariant under the quantum group** acting through the bar-conjugate
coproduct `F_i ⊗ K_i + 1 ⊗ F_i`, `E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`: for every element `u` of the quantum
group, `⟨u x, y⟩ = ⟨x, τ(u) y⟩`. -/
theorem piTensorShapovalov_quasiR_apply_uq
    {ρ : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))}
    (hE : ∀ i, ρ (Uq.E _ _ _ i) = actE W lam hlam i)
    (hF : ∀ i, ρ (Uq.F _ _ _ i) = actF W lam hlam i)
    (hK : ∀ h, ρ (Uq.K _ _ _ h) = PiTensorProduct.map fun m =>
      Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W (lam m) (hlam m))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h))
    (u : Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum)
    (x y : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) :
    piTensorShapovalov W lam hlam (quasiR W lam hlam (ρ u x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x)
        (ρ (Uq.barInvolution W.torusDatum (Uq.antiInvolution _ _ W.torusDatum u)) y) := by
  have h1 : ∀ i x y, piTensorShapovalov W lam hlam (quasiR W lam hlam (ρ (Uq.E _ _ _ i) x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x) (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        ρ (Uq.K _ _ _ (-W.torusDatum.root i)) (ρ (Uq.F _ _ _ i) y)) := fun i x y => by
    rw [hE, hF, hK]
    exact piTensorShapovalov_quasiR_actE W lam hlam i x y
  have h2 : ∀ i x y, piTensorShapovalov W lam hlam (quasiR W lam hlam (ρ (Uq.F _ _ _ i) x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x) (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ •
        ρ (Uq.K _ _ _ (W.torusDatum.root i)) (ρ (Uq.E _ _ _ i) y)) := fun i x y => by
    rw [hE, hF, hK]
    exact piTensorShapovalov_quasiR_actF W lam hlam i x y
  have h3 : ∀ h x y, piTensorShapovalov W lam hlam (quasiR W lam hlam (ρ (Uq.K _ _ _ h) x)) y =
      piTensorShapovalov W lam hlam (quasiR W lam hlam x) (ρ (Uq.K _ _ _ (-h)) y) :=
    fun h x y => by
      have h1 := LinearMap.congr_fun (quasiR_commute_map_lsmul_K W lam hlam h).eq x
      rw [Module.End.mul_apply, Module.End.mul_apply] at h1
      rw [hK, hK, h1, piTensorShapovalov_map_lsmul_K]
  exact sesquilinear_apply_uq W.torusDatum ρ
    ((piTensorShapovalov W lam hlam).comp (quasiR W lam hlam)) h1 h2 h3 u x y

end Supplements.TwistedShapovalov
