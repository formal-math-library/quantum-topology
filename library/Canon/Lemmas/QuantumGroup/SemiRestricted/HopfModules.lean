/-
The representations of generic degree of a Hopf algebra with generators of `U_q sl(2)` at a root
of unity.
-/
import Canon.Lemmas.QuantumGroup.SemiRestricted.HopfGenerators
import Canon.Lemmas.QuantumGroup.SemiRestricted.Simples
import Canon.Lemmas.QuantumGroup.SemiRestricted.Homogeneous

/-!
# Degrees and simple objects in the category of representations

Let `A` be a Hopf algebra with generators of `U_q sl(2)` at `q = exp (π i / r)`.  A linear map
commuting with `E`, `F`, `K` is a morphism of representations; the degree given by `K ^ r` adds on
tensor products and changes sign on duals; in a degree outside `ℤ` a representation of the class
considered is a sum of modules `V_γ`, is one of them if its endomorphisms are scalars, and the
dual of `V_α` is `V_(-α)`.

## Main results

* `QuantumGroup.SemiRestricted.HopfGenerators.isRepHom_of_comm`: morphisms from the generators.
* `QuantumGroup.SemiRestricted.HopfGenerators.tensorRep_K_pow`, `dualRep_K_pow`: degrees.
* `QuantumGroup.SemiRestricted.HopfGenerators.hom_eq_zero_of_degree_ne`: no morphisms between
  different degrees.
* `QuantumGroup.SemiRestricted.HopfGenerators.exists_decomposition`: semisimplicity.
* `QuantumGroup.SemiRestricted.HopfGenerators.exists_typical_of_end_scalar`: the simple objects.
* `QuantumGroup.SemiRestricted.HopfGenerators.nonempty_dual_typical`: their duals.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace SemiRestricted

namespace HopfGenerators

open UnrolledSl2 UnrolledSl2.WeightModuleB

variable {r : ℕ} {A : Type*} [Ring A] [HopfAlgebra ℂ A] {e f k k' : A}
  (h : HopfGenerators r e f k k')

include h

/-- A linear map commuting with the actions of `E`, `F` and `K` is a morphism. -/
theorem isRepHom_of_comm {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : A →ₐ[ℂ] Module.End ℂ V} {σ : A →ₐ[ℂ] Module.End ℂ W} {T : V →ₗ[ℂ] W}
    (he : T ∘ₗ ρ e = σ e ∘ₗ T) (hf : T ∘ₗ ρ f = σ f ∘ₗ T) (hk : T ∘ₗ ρ k = σ k ∘ₗ T) :
    Hopf.IsRepHom ρ σ T := by
  have hk' : T ∘ₗ ρ k' = σ k' ∘ₗ T := by
    refine LinearMap.ext fun v => ?_
    have h1 := congrArg (σ k') (LinearMap.congr_fun hk (ρ k' v))
    simp only [LinearMap.comp_apply] at h1
    rw [← Module.End.mul_apply (ρ k), ← map_mul, h.mul_inv, map_one, Module.End.one_apply,
      ← Module.End.mul_apply (σ k') (σ k), ← map_mul, h.inv_mul, map_one,
      Module.End.one_apply] at h1
    exact h1.symm
  intro x
  have hx : x ∈ Algebra.adjoin ℂ ({e, f, k, k'} : Set A) := by
    rw [h.adjoin_eq_top]
    trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy => rcases hy with rfl | rfl | rfl | rfl <;> assumption
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, map_one, LinearMap.comp_smul,
      LinearMap.smul_comp]
    rfl
  | add y z _ _ hy hz => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hy, hz]
  | mul y z _ _ hy hz =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hy, LinearMap.comp_assoc, hz, ← LinearMap.comp_assoc]

/-- The degree of a tensor product is the sum of the degrees. -/
theorem tensorRep_K_pow {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : A →ₐ[ℂ] Module.End ℂ V} {σ : A →ₐ[ℂ] Module.End ℂ W} {g g' : ℂ}
    (hg : ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1)
    (hg' : σ k ^ r = Complex.exp (Real.pi * Complex.I * g') • 1) :
    Hopf.tensorRep ρ σ k ^ r = Complex.exp (Real.pi * Complex.I * (g + g')) • 1 := by
  rw [h.tensorRep_K, TensorProduct.map_pow, hg, hg', TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, smul_smul, ← Complex.exp_add, ← mul_add,
    TensorProduct.map_one]

/-- The degree of a dual is the negative of the degree. -/
theorem dualRep_K_pow {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : A →ₐ[ℂ] Module.End ℂ V}
    {g : ℂ} (hg : ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1) :
    Hopf.dualRep ρ k ^ r = Complex.exp (Real.pi * Complex.I * -g) • 1 := by
  have hinv : ρ k' ^ r = Complex.exp (Real.pi * Complex.I * -g) • 1 := by
    have h1 : ρ k' ^ r * ρ k ^ r = 1 := by
      rw [← Commute.mul_pow (show Commute (ρ k') (ρ k) by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, h.mul_inv, h.inv_mul]),
        ← map_mul, h.inv_mul, map_one, one_pow]
    rw [hg, mul_smul_comm, mul_one] at h1
    rw [← h1, smul_smul, ← Complex.exp_add, ← mul_add, neg_add_cancel, mul_zero,
      Complex.exp_zero, one_smul]
  have hpow : ∀ (n : ℕ) (φ : Module.Dual ℂ V) (v : V),
      (Hopf.dualRep ρ k ^ n) φ v = φ ((ρ k' ^ n) v) := by
    intro n
    induction n with
    | zero => intro φ v; rfl
    | succ n ih =>
      intro φ v
      rw [pow_succ', pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih, ← h.antipode_K]
      rfl
  refine LinearMap.ext fun φ => LinearMap.ext fun v => ?_
  rw [hpow, hinv]
  simp

omit h in
/-- There are no non-zero morphisms between representations of different degrees. -/
theorem hom_eq_zero_of_degree_ne {M N : Hopf.FDRep ℂ A} {g g' : ℂ}
    (hg : M.ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1)
    (hg' : N.ρ k ^ r = Complex.exp (Real.pi * Complex.I * g') • 1)
    (hne : (g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ g') (T : M ⟶ N) : T = 0 :=
  Hopf.FDRep.hom_ext <| linearMap_eq_zero_of_pow_ne (T.2 k) hg hg'
    fun hc => hne ((exp_mul_eq_iff g g').mp hc)

/-- A representation of degree `g ∉ ℤ` with `E ^ r = F ^ r = 0` and diagonalisable `K` is a sum
of modules `V_γ` with `γ + r - 1 ∈ g + 2ℤ`. -/
theorem exists_decomposition (hr : 0 < r)
    (hEF : e * f - f * e = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (k - k'))
    (M : Hopf.FDRep ℂ A) (hEr : M.ρ e ^ r = 0) (hFr : M.ρ f ^ r = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ = ⊤) {g : ℂ} (hg : ∀ a : ℤ, g ≠ a)
    (hdeg : M.ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1) :
    ∃ (n : ℕ) (γ : Fin n → ℂ) (Φ : (Fin n → Fin r → ℂ) ≃ₗ[ℂ] M.V),
      (∀ i, (∀ a : ℤ, γ i ≠ a) ∧
        ((γ i + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g) ∧
      ∀ x : Fin n → Fin r → ℂ,
        M.ρ e (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ E (x i)) ∧
        M.ρ f (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ F (x i)) ∧
        M.ρ k (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ K (x i)) ∧
        M.ρ k' (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ Kinv (x i)) := by
  classical
  obtain ⟨n, γ, Φ, hγ, hΦ⟩ := exists_typical_decomposition hr
    (E := M.ρ e) (F := M.ρ f) (K := M.ρ k) (K' := M.ρ k')
    (by rw [← map_mul, h.inv_mul, map_one])
    (by rw [← map_mul, ← map_mul, h.conj_E, map_smul])
    (by rw [← map_mul, ← map_mul, h.conj_F, map_smul])
    (by rw [← map_mul, ← map_mul, ← map_sub, ← map_sub, hEF, map_smul])
    hEr hFr hdiag fun _ _ hv0 hv => pow_two_mul_ne_one hg hdeg hv0 hv
  refine ⟨n, γ, Φ, fun i => ⟨hγ i, ?_⟩, hΦ⟩
  let x : Fin n → Fin r → ℂ := Pi.single i (Pi.single ⟨0, hr⟩ 1)
  have hx : M.ρ k (Φ x) = CGP.qPow r (γ i + r - 1) • Φ x := by
    rw [(hΦ x).2.2.1, ← map_smul]
    congr 1
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Pi.smul_apply, show x j = Pi.single ⟨0, hr⟩ 1 from Pi.single_eq_same _ _,
        (typicalModule r (γ j)).K_apply (μ := γ j + r - 1) (by
          exact (highestWeightRep_H_single _ (⟨0, hr⟩ : Fin r)).trans (by simp))]
    · rw [Pi.smul_apply, show x j = 0 from Pi.single_eq_of_ne hj _]
      simp
  have hx0 : Φ x ≠ 0 := fun h0 => one_ne_zero (α := ℂ)
    (by simpa [x] using congrFun (congrFun (Φ.map_eq_zero_iff.mp h0) i) ⟨0, hr⟩)
  have hpow : (M.ρ k ^ r) (Φ x) = CGP.qPow r (γ i + r - 1) ^ r • Φ x :=
    Module.End.HasEigenvector.pow_apply ⟨Module.End.mem_eigenspace_iff.mpr hx, hx0⟩ r
  rw [hdeg, LinearMap.smul_apply, Module.End.one_apply] at hpow
  refine (exp_mul_eq_iff _ _).mp ?_
  rw [smul_left_injective ℂ hx0 hpow, CGP.qPow_eq_exp, ← Complex.exp_nat_mul]
  congr 1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp

/-- In a degree `g ∉ ℤ` a non-zero representation of the class whose endomorphisms are scalars is
one module `V_γ` with `γ + r - 1 ∈ g + 2ℤ`. -/
theorem exists_typical_of_end_scalar (hr : 0 < r)
    (hEF : e * f - f * e = ((rootQ r : ℂ) - (rootQ r : ℂ)⁻¹)⁻¹ • (k - k'))
    (M : Hopf.FDRep ℂ A) [Nontrivial M.V] (hEr : M.ρ e ^ r = 0) (hFr : M.ρ f ^ r = 0)
    (hdiag : ⨆ μ : ℂ, Module.End.eigenspace (M.ρ k) μ = ⊤) {g : ℂ} (hg : ∀ a : ℤ, g ≠ a)
    (hdeg : M.ρ k ^ r = Complex.exp (Real.pi * Complex.I * g) • 1)
    (hend : ∀ T : M ⟶ M, ∃ a : ℂ, T = a • 𝟙 M) :
    ∃ (γ : ℂ) (Φ : (Fin r → ℂ) ≃ₗ[ℂ] M.V), (∀ a : ℤ, γ ≠ a) ∧
      ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g ∧
      ∀ x : Fin r → ℂ,
        M.ρ e (Φ x) = Φ ((typicalModule r γ).obj.ρ E x) ∧
        M.ρ f (Φ x) = Φ ((typicalModule r γ).obj.ρ F x) ∧
        M.ρ k (Φ x) = Φ ((typicalModule r γ).obj.ρ K x) ∧
        M.ρ k' (Φ x) = Φ ((typicalModule r γ).obj.ρ Kinv x) := by
  obtain ⟨n, γ, Φ, hγ, hΦ⟩ := h.exists_decomposition hr hEF M hEr hFr hdiag hg hdeg
  have hn : n = 1 := by
    rcases n with _ | _ | n
    · exact absurd (Φ.toEquiv.subsingleton_congr.mp inferInstance) (not_subsingleton M.V)
    · rfl
    · exfalso
      let P : Module.End ℂ M.V := Φ.toLinearMap ∘ₗ
        LinearMap.single ℂ (fun _ => Fin r → ℂ) 0 ∘ₗ LinearMap.proj 0 ∘ₗ Φ.symm.toLinearMap
      have hP : ∀ (a : A) (u : UnrolledSl2 ℂ (rootQ r)),
          (∀ x, M.ρ a (Φ x) = Φ (fun i => (typicalModule r (γ i)).obj.ρ u (x i))) →
          P ∘ₗ M.ρ a = M.ρ a ∘ₗ P := fun a u ha => by
        refine LinearMap.ext fun v => ?_
        obtain ⟨x, rfl⟩ := Φ.surjective v
        simp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, ha, LinearEquiv.symm_apply_apply,
          LinearMap.proj_apply]
        congr 1
        funext i
        by_cases hi : i = 0
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
      obtain ⟨a, ha⟩ := hend ⟨P, h.isRepHom_of_comm (hP e _ fun x => (hΦ x).1)
        (hP f _ fun x => (hΦ x).2.1) (hP k _ fun x => (hΦ x).2.2.1)⟩
      have hv : ∀ y, P (Φ y) = a • Φ y := fun y =>
        LinearMap.congr_fun (congrArg Subtype.val ha) (Φ y)
      have e1 := congrArg Φ.symm (hv (Pi.single 0 (Pi.single ⟨0, hr⟩ 1)))
      have e2 := congrArg Φ.symm (hv (Pi.single 1 (Pi.single ⟨0, hr⟩ 1)))
      simp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        map_smul, LinearMap.proj_apply] at e1 e2
      have f1 := congrFun (congrFun e1 0) ⟨0, hr⟩
      have f2 := congrFun (congrFun e2 1) ⟨0, hr⟩
      simp at f1 f2
      rw [← f1] at f2
      exact one_ne_zero f2.symm
  subst hn
  refine ⟨γ 0, (LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm.trans Φ, (hγ 0).1, (hγ 0).2,
    fun x => ?_⟩
  have hc : ∀ u : UnrolledSl2 ℂ (rootQ r),
      (fun i => (typicalModule r (γ i)).obj.ρ u
        ((LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm x i)) =
      (LinearEquiv.funUnique (Fin 1) ℂ (Fin r → ℂ)).symm
        ((typicalModule r (γ 0)).obj.ρ u x) := fun u => funext fun i => by
    rw [Subsingleton.elim i 0]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [LinearEquiv.trans_apply, (hΦ _).1, (hΦ _).2.1, (hΦ _).2.2.1, (hΦ _).2.2.2, hc]

/-- The dual of `V_α`, `α ∉ ℤ`, is `V_(-α)`. -/
theorem nonempty_dual_typical [NeZero r] {α : ℂ} (hα : ∀ a : ℤ, α ≠ a) {M : Hopf.FDRep ℂ A}
    (Φ : (Fin r → ℂ) ≃ₗ[ℂ] M.V)
    (hM : ∀ x : Fin r → ℂ, M.ρ e (Φ x) = Φ ((typicalModule r α).obj.ρ E x) ∧
      M.ρ f (Φ x) = Φ ((typicalModule r α).obj.ρ F x) ∧
      M.ρ k (Φ x) = Φ ((typicalModule r α).obj.ρ K x) ∧
      M.ρ k' (Φ x) = Φ ((typicalModule r α).obj.ρ Kinv x)) :
    ∃ Ψ : (Fin r → ℂ) ≃ₗ[ℂ] Module.Dual ℂ M.V, ∀ x : Fin r → ℂ,
      Hopf.dualRep M.ρ e (Ψ x) = Ψ ((typicalModule r (-α)).obj.ρ E x) ∧
      Hopf.dualRep M.ρ f (Ψ x) = Ψ ((typicalModule r (-α)).obj.ρ F x) ∧
      Hopf.dualRep M.ρ k (Ψ x) = Ψ ((typicalModule r (-α)).obj.ρ K x) ∧
      Hopf.dualRep M.ρ k' (Ψ x) = Ψ ((typicalModule r (-α)).obj.ρ Kinv x) := by
  obtain ⟨i⟩ := nonempty_rightDual_typicalModule_iso (r := r) hα
  let i₀ : (Fin r → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin r → ℂ) :=
    LinearEquiv.ofLinearMap i.hom.hom.1 i.inv.hom.1
      (congrArg (fun T => T.hom.1) i.inv_hom_id) (congrArg (fun T => T.hom.1) i.hom_inv_id)
  let Ψ := i₀.trans Φ.symm.dualMap
  have key : ∀ (a : A) (u : UnrolledSl2 ℂ (rootQ r)),
      (∀ x, M.ρ (HopfAlgebra.antipode ℂ a) (Φ x) =
        Φ ((typicalModule r α).obj.ρ (HopfAlgebra.antipode ℂ u) x)) →
      ∀ x, Hopf.dualRep M.ρ a (Ψ x) = Ψ ((typicalModule r (-α)).obj.ρ u x) := by
    intro a u hau x
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := Φ.surjective v
    change i₀ x (Φ.symm (M.ρ (HopfAlgebra.antipode ℂ a) (Φ y))) =
      i₀ ((typicalModule r (-α)).obj.ρ u x) (Φ.symm (Φ y))
    rw [hau, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (LinearMap.congr_fun (i.hom.hom.2 u) x) y).symm
  refine ⟨Ψ, fun x => ⟨key e E ?_ x, key f F ?_ x, key k K ?_ x, key k' Kinv ?_ x⟩⟩ <;> intro y
  · rw [h.antipode_E, UnrolledSl2.antipode_E, map_neg, map_neg, map_mul, map_mul,
      LinearMap.neg_apply, LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply,
      (hM y).2.2.2, (hM _).1, map_neg]
  · rw [h.antipode_F, UnrolledSl2.antipode_F, map_neg, map_neg, map_mul, map_mul,
      LinearMap.neg_apply, LinearMap.neg_apply, Module.End.mul_apply, Module.End.mul_apply,
      (hM y).2.1, (hM _).2.2.1, map_neg]
  · rw [h.antipode_K, UnrolledSl2.antipode_K]
    exact (hM y).2.2.2
  · rw [h.antipode_Kinv, UnrolledSl2.antipode_Kinv]
    exact (hM y).2.2.1

end HopfGenerators

end SemiRestricted

end QuantumGroup
