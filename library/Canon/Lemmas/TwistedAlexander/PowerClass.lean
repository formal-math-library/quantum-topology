/-
The twisted Alexander module of a multiple of a class.
-/
import Canon.Lemmas.LaurentPolynomial.ExpandModule
import Canon.Lemmas.TwistedAlexander.Rational
import Canon.Lemmas.TwistedAlexander.Space

/-!
# The twisted Alexander module of a multiple of a class

The coefficient module of `q φ` is the extension of that of `φ` along `T ↦ T ^ q`, and homology
keeps such extensions, as it does for each short complex.  So a monic twisted Alexander polynomial
of `q φ` comes from a monic one of `φ` with `q` times its breadth.

## Main results

* `TwistedAlexanderB.exists_semilinearMap_groupModule_pow`: the module of `q φ`.
* `TwistedAlexanderB.exists_isMonic_of_isModuleOrder_pow`: the polynomials.
-/

open CategoryTheory LaurentPolynomial
open scoped LaurentPolynomial TensorProduct

universe v

namespace CategoryTheory.ShortComplex

variable {q : ℕ} (S S' : ShortComplex (ModuleCat.{v} ℤ[T;T⁻¹]))
  (φ₁ : S.X₁ →ₛₗ[expandHom q] S'.X₁) (φ₂ : S.X₂ →ₛₗ[expandHom q] S'.X₂)
  (φ₃ : S.X₃ →ₛₗ[expandHom q] S'.X₃)
  (h₁₂ : ∀ x, φ₂ (S.f.hom x) = S'.f.hom (φ₁ x)) (h₂₃ : ∀ x, φ₃ (S.g.hom x) = S'.g.hom (φ₂ x))

/-- A map of short complexes that exhibits extensions along `T ↦ T ^ q` exhibits one on the
homology. -/
theorem bijective_residueSum_moduleCatHomologyMapₛₗ (hb₁ : Function.Bijective (residueSum φ₁))
    (hb₂ : Function.Bijective (residueSum φ₂)) (hb₃ : Function.Bijective (residueSum φ₃)) :
    Function.Bijective (residueSum (moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃)) := by
  have hf : ∀ y, S'.f.hom (residueSum φ₁ y) = residueSum φ₂ fun j => S.f.hom (y j) := fun y => by
    rw [residueSum_apply, residueSum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h₁₂]
  have hg : ∀ y, S'.g.hom (residueSum φ₂ y) = residueSum φ₃ fun j => S.g.hom (y j) := fun y => by
    rw [residueSum_apply, residueSum_apply, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h₂₃]
  have hsum : ∀ w : Fin q → LinearMap.ker S.g.hom,
      residueSum (moduleCatHomologyMapₛₗ S S' φ₁ φ₂ φ₃ h₁₂ h₂₃)
        (fun j => S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk (w j))) =
      S'.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk
        (residueSum (moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃) w)) := by
    intro w
    rw [residueSum_apply, residueSum_apply, ← Submodule.mkQ_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, map_smul, moduleCatHomologyMapₛₗ_symm_mk]
      rfl
  have hval : ∀ w : Fin q → LinearMap.ker S.g.hom,
      (residueSum (moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃) w : S'.X₂) =
        residueSum φ₂ fun j => (w j : S.X₂) := fun w => by
    rw [residueSum_apply, residueSum_apply, Submodule.coe_sum]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    choose w hw using fun j => Submodule.Quotient.mk_surjective _
      (S.moduleCatHomologyLinearEquiv (x j))
    obtain rfl : x = fun j => S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk (w j)) :=
      funext fun j => by rw [hw, LinearEquiv.symm_apply_apply]
    rw [hsum, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y', hy'⟩ := hx
    obtain ⟨y, rfl⟩ := hb₁.2 y'
    have hy : S'.f.hom (residueSum φ₁ y) = residueSum φ₂ fun j => (w j : S.X₂) :=
      (congrArg Subtype.val hy').trans (hval w)
    rw [hf] at hy
    funext j
    rw [Pi.zero_apply, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
    exact ⟨y j, Subtype.ext (congrFun (hb₂.1 hy) j)⟩
  · intro y
    obtain ⟨z', hz'⟩ := Submodule.Quotient.mk_surjective _ (S'.moduleCatHomologyLinearEquiv y)
    obtain ⟨c, hc⟩ := hb₂.2 (z' : S'.X₂)
    have hcyc : (fun j => S.g.hom (c j)) = 0 := hb₃.1 (by
      rw [← hg, hc, map_zero]
      exact z'.2)
    let w : Fin q → LinearMap.ker S.g.hom := fun j => ⟨c j, congrFun hcyc j⟩
    refine ⟨fun j => S.moduleCatHomologyLinearEquiv.symm (Submodule.Quotient.mk (w j)), ?_⟩
    rw [hsum, show residueSum (moduleCatCyclesMapₛₗ S S' φ₂ φ₃ h₂₃) w = z' from
      Subtype.ext ((hval w).trans hc), hz', LinearEquiv.symm_apply_apply]

end CategoryTheory.ShortComplex

namespace Finsupp

/-- A map that exhibits an extension along `T ↦ T ^ q` exhibits one on finitely supported
functions. -/
theorem bijective_residueSum_mapRange {q : ℕ} {α M N : Type*} [AddCommGroup M]
    [_root_.Module ℤ[T;T⁻¹] M] [AddCommGroup N] [_root_.Module ℤ[T;T⁻¹] N]
    {f : M →ₛₗ[expandHom q] N} (hf : Function.Bijective (residueSum f)) :
    Function.Bijective (residueSum (mapRange.linearMap f : (α →₀ M) →ₛₗ[expandHom q] α →₀ N)) := by
  constructor
  · intro x y h
    funext j
    ext a
    have key : ∀ z : Fin q → α →₀ M,
        residueSum (mapRange.linearMap f : (α →₀ M) →ₛₗ[expandHom q] α →₀ N) z a =
          residueSum f fun j => z j a := fun z => by
      rw [residueSum_apply, residueSum_apply, Finsupp.finsetSum_apply]
      rfl
    exact congrFun (hf.1 ((key x).symm.trans ((DFunLike.congr_fun h a).trans (key y)))) j
  · intro x
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add u v hu hv =>
      obtain ⟨u', rfl⟩ := hu
      obtain ⟨v', rfl⟩ := hv
      exact ⟨u' + v', map_add _ _ _⟩
    | single a n =>
      obtain ⟨m, rfl⟩ := hf.2 n
      refine ⟨fun j => single a (m j), ?_⟩
      rw [residueSum_apply, residueSum_apply, Finsupp.single_finsetSum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finsupp.smul_single, mapRange.linearMap_apply, mapRange_single]

end Finsupp

namespace TwistedAlexanderB

variable {π V : Type} [Group π] [AddCommGroup V] [_root_.Module ℤ V]

/-- **The twisted module of a multiple.**  The module of `q φ` is the extension of that of `φ`
along `T ↦ T ^ q`. -/
theorem exists_semilinearMap_groupModule_pow (φ : π →* Multiplicative ℤ)
    (α : Representation ℤ π V) {q : ℕ} (hq : q ≠ 0) (i : ℕ) :
    ∃ F : groupModule φ α i →ₛₗ[expandHom q] groupModule (φ ^ q) α i,
      Function.Bijective (residueSum F) := by
  let X : ℤ[T;T⁻¹] →ₗ[ℤ] ℤ[T;T⁻¹] := (expandHom q).toAddMonoidHom.toIntLinearMap
  let f₀ : ℤ[T;T⁻¹] ⊗[ℤ] V →ₗ[ℤ] ℤ[T;T⁻¹] ⊗[ℤ] V := X.rTensor V
  have hf₀ : ∀ (p : ℤ[T;T⁻¹]) (v : V), f₀ (p ⊗ₜ v) = expandHom q p ⊗ₜ v := fun _ _ => rfl
  let f : Rep.of (coefficientRep φ α) →ₛₗ[expandHom q] Rep.of (coefficientRep (φ ^ q) α) :=
    { toFun := f₀
      map_add' := map_add f₀
      map_smul' := fun a x => by
        change ℤ[T;T⁻¹] ⊗[ℤ] V at x
        change f₀ (a • x) = expandHom q a • f₀ x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
        | tmul p v =>
          rw [TensorProduct.smul_tmul', hf₀, hf₀, TensorProduct.smul_tmul', smul_eq_mul,
            smul_eq_mul, map_mul] }
  have hf : ∀ (g : π) (x : Rep.of (coefficientRep φ α)),
      f ((Rep.of (coefficientRep φ α)).ρ g x) =
        (Rep.of (coefficientRep (φ ^ q) α)).ρ g (f x) := by
    intro g x
    change ℤ[T;T⁻¹] ⊗[ℤ] V at x
    change f₀ (coefficientRep φ α g x) = coefficientRep (φ ^ q) α g (f₀ x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | tmul p v =>
      rw [coefficientRep_apply_tmul, hf₀, hf₀, coefficientRep_apply_tmul, map_mul, expandHom_T,
        MonoidHom.pow_apply, toAdd_pow, nsmul_eq_mul]
  have hbij : Function.Bijective (residueSum f) := by
    let E : ℤ[T;T⁻¹] ≃ₗ[ℤ] (Fin q → ℤ[T;T⁻¹]) :=
      (AddEquiv.ofBijective _ (bijective_residueSum_expandHom hq)).toIntLinearEquiv.symm
    let G : ℤ[T;T⁻¹] ⊗[ℤ] V ≃ₗ[ℤ] (Fin q → ℤ[T;T⁻¹] ⊗[ℤ] V) :=
      (E.rTensor V).trans (TensorProduct.piLeft ℤ V fun _ : Fin q => ℤ[T;T⁻¹])
    have hG : ∀ x, residueSum f (G x) = x := by
      intro x
      change ℤ[T;T⁻¹] ⊗[ℤ] V at x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul p v =>
        have hp : residueSum (expandHom (q : ℤ)).toSemilinearMap (E p) = p :=
          E.symm_apply_apply p
        conv_rhs => rw [← hp, residueSum_apply, TensorProduct.sum_tmul]
        rw [residueSum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (T (j : ℤ) : ℤ[T;T⁻¹]) • f₀ ((TensorProduct.piLeft ℤ V (fun _ : Fin q => ℤ[T;T⁻¹]) (E p ⊗ₜ[ℤ] v)) j) = _
        simp only [TensorProduct.piLeft, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
          TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
        rw [hf₀, TensorProduct.smul_tmul']
        rfl
    refine ⟨fun m m' h => ?_, fun x => ⟨G x, hG x⟩⟩
    obtain ⟨x, rfl⟩ := G.surjective m
    obtain ⟨x', rfl⟩ := G.surjective m'
    rw [hG, hG] at h
    rw [h]
  exact ⟨groupHomology.mapₛₗ _ _ f hf i,
    ShortComplex.bijective_residueSum_moduleCatHomologyMapₛₗ _ _ _ _ _ _ _
      (Finsupp.bijective_residueSum_mapRange hbij) (Finsupp.bijective_residueSum_mapRange hbij)
      (Finsupp.bijective_residueSum_mapRange hbij)⟩

/-- **Monic polynomials of a multiple come from monic polynomials.** -/
theorem exists_isMonic_of_isModuleOrder_pow {N : Type} [TopologicalSpace N]
    {x₀ : N} (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation ℤ (FundamentalGroup N x₀) V) {q : ℕ} (hq : q ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsModuleOrder (φ ^ q) α 1 Δ) (hmon : Δ.IsMonic) :
    ∃ Δ₀ : ℤ[T;T⁻¹], IsModuleOrder φ α 1 Δ₀ ∧ Δ₀.IsMonic ∧
      Δ.breadth = Δ₀.breadth.map (q * ·) := by
  obtain ⟨F, hF⟩ := exists_semilinearMap_groupModule_pow φ α hq 1
  have h1 : _root_.Module.IsOrderB ℤ[T;T⁻¹] (groupModule (φ ^ q) α 1) Δ :=
    (isModuleOrder_iff_isGroupPolynomial _ _ le_rfl Δ).1 hΔ
  obtain ⟨Δ₀, hΔ₀, hmon₀, hbr⟩ := h1.exists_isMonic_of_bijective_residueSum hq hF hmon
  exact ⟨Δ₀, (isModuleOrder_iff_isGroupPolynomial _ _ le_rfl Δ₀).2 hΔ₀, hmon₀, hbr⟩

end TwistedAlexanderB
