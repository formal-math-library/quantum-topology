/-
The modules `V_γ` in the category of representations of a Hopf algebra with generators of
`U_q sl(2)` at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfModules

/-!
# The modules `V_γ` as objects

A representation carried to `V_γ`, `γ ∉ ℤ`, on the generators satisfies `E ^ r = F ^ r = 0`, has
diagonalisable `K`, degree `γ + r - 1` and only scalar endomorphisms; two of them are isomorphic
exactly when their parameters differ by a multiple of `2r`, and otherwise have no morphisms
between them.

## Main results

* `QuantumGroup.SemiRestricted.HopfGenerators.typical_properties`: the properties of one module.
* `QuantumGroup.SemiRestricted.HopfGenerators.typical_end_scalar`: its endomorphisms.
* `QuantumGroup.SemiRestricted.HopfGenerators.exists_eq_add_of_hom_ne_zero`: morphisms.
* `QuantumGroup.SemiRestricted.HopfGenerators.nonempty_iso_typical_iff`: isomorphism classes.
-/

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace SemiRestricted

namespace HopfGenerators

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} {A : Type*} [Ring A] [HopfAlgebra ℂ A] {e f k k' : A}
  (h : HopfGenerators r e f k k') {α β : ℂ} {M N : Hopf.FDRep ℂ A}
  {Φ : (Fin r → ℂ) ≃ₗ[ℂ] M.V} {Ψ : (Fin r → ℂ) ≃ₗ[ℂ] N.V}
  (hM : ∀ x : Fin r → ℂ, M.ρ e (Φ x) = Φ ((typicalModule r α).obj.ρ E x) ∧
    M.ρ f (Φ x) = Φ ((typicalModule r α).obj.ρ F x) ∧
    M.ρ k (Φ x) = Φ ((typicalModule r α).obj.ρ K x) ∧
    M.ρ k' (Φ x) = Φ ((typicalModule r α).obj.ρ Kinv x))
  (hN : ∀ x : Fin r → ℂ, N.ρ e (Ψ x) = Ψ ((typicalModule r β).obj.ρ E x) ∧
    N.ρ f (Ψ x) = Ψ ((typicalModule r β).obj.ρ F x) ∧
    N.ρ k (Ψ x) = Ψ ((typicalModule r β).obj.ρ K x) ∧
    N.ρ k' (Ψ x) = Ψ ((typicalModule r β).obj.ρ Kinv x))

include hM

omit h in
/-- A representation carried to `V_α` has `E ^ r = F ^ r = 0`, diagonalisable `K` and degree
`α + r - 1`. -/
theorem typical_properties (hr : 0 < r) :
    M.ρ e ^ r = 0 ∧ M.ρ f ^ r = 0 ∧ (⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ = ⊤) ∧
      M.ρ k ^ r = Complex.exp (Real.pi * Complex.I * (α + r - 1)) • 1 := by
  have hpow : ∀ (T : Module.End ℂ M.V) (U : Module.End ℂ (Fin r → ℂ)),
      (∀ x, T (Φ x) = Φ (U x)) → ∀ (n : ℕ) x, (T ^ n) (Φ x) = Φ ((U ^ n) x) := by
    intro T U hu n
    induction n with
    | zero => simp
    | succ n ih => intro x; rw [pow_succ, pow_succ, Module.End.mul_apply, hu, ih,
        Module.End.mul_apply]
  obtain ⟨-, -, hE, hF⟩ := (typicalModule r α).property
  have hzero : ∀ (T : Module.End ℂ M.V) (U : Module.End ℂ (Fin r → ℂ)),
      (∀ x, T (Φ x) = Φ (U x)) → U ^ r = 0 → T ^ r = 0 := fun T U hu hU => by
    refine LinearMap.ext fun v => ?_
    obtain ⟨x, rfl⟩ := Φ.surjective v
    rw [hpow T U hu, hU]
    simp
  have hb : ∀ i : Fin r, M.ρ k (Φ (Pi.single i 1)) =
      CGP.qPow r (α + r - 1 - 2 * (i : ℕ)) • Φ (Pi.single i 1) := fun i => by
    rw [(hM _).2.2.1, ← map_smul,
      (typicalModule r α).K_apply (μ := α + r - 1 - 2 * (i : ℕ)) (highestWeightRep_H_single _ i)]
  refine ⟨hzero _ _ (fun x => (hM x).1) hE, hzero _ _ (fun x => (hM x).2.1) hF, ?_, ?_⟩
  · exact Module.End.iSup_eigenspace_eq_top_of_basis _
      ((Pi.basisFun ℂ (Fin r)).map Φ) (fun i => CGP.qPow r (α + r - 1 - 2 * (i : ℕ)))
      fun i => by rw [Module.Basis.map_apply, Pi.basisFun_apply]; exact hb i
  · refine ((Pi.basisFun ℂ (Fin r)).map Φ).ext fun i => ?_
    rw [Module.Basis.map_apply, Pi.basisFun_apply,
      Module.End.HasEigenvector.pow_apply ⟨Module.End.mem_eigenspace_iff.mpr (hb i), fun h0 =>
        one_ne_zero (α := ℂ) (by simpa using congrFun (Φ.map_eq_zero_iff.mp h0) i)⟩ r,
      LinearMap.smul_apply, Module.End.one_apply, CGP.qPow_eq_exp, ← Complex.exp_nat_mul]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-(i : ℕ), ?_⟩
    have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    field_simp
    push_cast
    ring

omit h in
/-- The endomorphisms of a representation carried to `V_α`, `α ∉ ℤ`, are scalars. -/
theorem typical_end_scalar (hr : 0 < r) (hα : ∀ a : ℤ, α ≠ a) (T : M ⟶ M) :
    ∃ a : ℂ, T = a • 𝟙 M := by
  let T' : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) := Φ.symm.toLinearMap ∘ₗ T.1 ∘ₗ Φ.toLinearMap
  have hT : ∀ (x : A) (u : Module.End ℂ (Fin r → ℂ)), (∀ z, M.ρ x (Φ z) = Φ (u z)) →
      T' ∘ₗ u = u ∘ₗ T' := fun x u hu => by
    refine LinearMap.ext fun z => Φ.injective ?_
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, ← hu, LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (T.2 x) (Φ z)
  have h1 := typicalModule_linearMap_eq hr hα (hT e _ fun z => (hM z).1)
    (hT f _ fun z => (hM z).2.1)
  refine ⟨T' (Pi.single ⟨0, hr⟩ 1) ⟨0, hr⟩, Hopf.FDRep.hom_ext (LinearMap.ext fun v => ?_)⟩
  obtain ⟨z, rfl⟩ := Φ.surjective v
  have h2 := congrArg Φ (LinearMap.congr_fun h1 z)
  rw [LinearMap.smul_apply, LinearMap.id_apply, map_smul] at h2
  refine Eq.trans ?_ h2
  simp [T']

include hN

omit h in
/-- A non-zero morphism between `V_α` and `V_β`, `β ∉ ℤ`, forces `β ∈ α + 2rℤ`. -/
theorem exists_eq_add_of_hom_ne_zero (hr : 0 < r) (hβ : ∀ a : ℤ, β ≠ a) (T : M ⟶ N)
    (hT : T ≠ 0) : ∃ m : ℤ, β = α + 2 * r * m := by
  let T' : (Fin r → ℂ) →ₗ[ℂ] (Fin r → ℂ) := Ψ.symm.toLinearMap ∘ₗ T.1 ∘ₗ Φ.toLinearMap
  have h1 : ∀ (x : A) (u w : Module.End ℂ (Fin r → ℂ)), (∀ z, M.ρ x (Φ z) = Φ (u z)) →
      (∀ z, N.ρ x (Ψ z) = Ψ (w z)) → T' ∘ₗ u = w ∘ₗ T' := fun x u w hu hw => by
    refine LinearMap.ext fun z => Ψ.injective ?_
    simp only [T', LinearMap.comp_apply, LinearEquiv.coe_coe, ← hu, ← hw,
      LinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (T.2 x) (Φ z)
  refine exists_eq_add_of_linearMap_ne_zero hr hβ
    (h1 e _ _ (fun z => (hM z).1) fun z => (hN z).1)
    (h1 f _ _ (fun z => (hM z).2.1) fun z => (hN z).2.1)
    (h1 k _ _ (fun z => (hM z).2.2.1) fun z => (hN z).2.2.1) fun h0 => hT ?_
  refine Hopf.FDRep.hom_ext (LinearMap.ext fun v => Ψ.symm.injective ?_)
  obtain ⟨z, rfl⟩ := Φ.surjective v
  rw [Hopf.FDRep.zero_val, LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun h0 z

include h

/-- `V_α ≅ V_β` exactly when `β ∈ α + 2rℤ`, for `β ∉ ℤ`. -/
theorem nonempty_iso_typical_iff (hr : 0 < r) (hβ : ∀ a : ℤ, β ≠ a) :
    Nonempty (M ≅ N) ↔ ∃ m : ℤ, β = α + 2 * r * m := by
  constructor
  · rintro ⟨i⟩
    refine exists_eq_add_of_hom_ne_zero hM hN hr hβ i.hom fun h0 => ?_
    have h1 : (i.hom ≫ i.inv).1 (Φ (Pi.single ⟨0, hr⟩ 1)) = Φ (Pi.single ⟨0, hr⟩ 1) := by
      rw [i.hom_inv_id]
      rfl
    rw [h0, Limits.zero_comp, Hopf.FDRep.zero_val, LinearMap.zero_apply] at h1
    exact one_ne_zero (α := ℂ)
      (by simpa using congrFun (Φ.map_eq_zero_iff.mp h1.symm) ⟨0, hr⟩)
  · rintro ⟨m, rfl⟩
    obtain ⟨hE, hK, -⟩ := typicalModule_rho_add hr.ne' α m
    have key : ∀ (x : A) (u : UnrolledSl2 ℂ (rootQ r)),
        (∀ z, M.ρ x (Φ z) = Φ ((typicalModule r α).obj.ρ u z)) →
        (∀ z, N.ρ x (Ψ z) = Ψ ((typicalModule r (α + 2 * r * m)).obj.ρ u z)) →
        (typicalModule r (α + 2 * r * m)).obj.ρ u = (typicalModule r α).obj.ρ u →
        (Φ.symm.trans Ψ).toLinearMap ∘ₗ M.ρ x = N.ρ x ∘ₗ (Φ.symm.trans Ψ).toLinearMap := by
      intro x u hu hw he
      refine LinearMap.ext fun v => ?_
      obtain ⟨z, rfl⟩ := Φ.surjective v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, hu,
        LinearEquiv.symm_apply_apply, hw, he]
    exact ⟨Hopf.FDRep.isoOfLinearEquiv (Φ.symm.trans Ψ) (h.isRepHom_of_comm
      (key e E (fun z => (hM z).1) (fun z => (hN z).1)
        ((highestWeightRep_E ..).trans
          ((congrArg Matrix.toLin' hE).trans (highestWeightRep_E ..).symm)))
      (key f F (fun z => (hM z).2.1) (fun z => (hN z).2.1)
        ((highestWeightRep_F ..).trans (highestWeightRep_F ..).symm))
      (key k K (fun z => (hM z).2.2.1) (fun z => (hN z).2.2.1)
        ((highestWeightRep_K ..).trans
          ((congrArg Matrix.toLin' hK).trans (highestWeightRep_K ..).symm))))⟩

end HopfGenerators

end SemiRestricted

end QuantumGroup
