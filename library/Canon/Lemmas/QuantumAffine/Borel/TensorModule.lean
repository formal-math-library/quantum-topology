import Canon.Lemmas.QuantumAffine.Borel.Coproduct
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tensor products of modules over the Borel algebra

The coproduct gives, for every finite family of modules over the Borel algebra, a module on their
tensor product on which the generators act by the iterated coproduct formulas.

## Main definitions

* `QuantumGroup.QuantumAffine.Loop.piConsEquiv`: splitting the first factor off a tensor product.

## Main statements

* `QuantumGroup.QuantumAffine.Loop.exists_comulBorel`: the coproduct on every `e_0`.
* `QuantumGroup.QuantumAffine.Loop.exists_borelTensor`: tensor products exist.
-/

open Module TensorProduct PiTensorProduct
open scoped ModuleCat

namespace QuantumGroup.QuantumAffine.Loop

open _root_.QuantumAffine

section Split

variable {n : ℕ} (M : Fin (n + 1) → Type*) [∀ r, AddCommGroup (M r)] [∀ r, Module ℂ (M r)]

/-- The first factor joined with the tensor product of the others. -/
noncomputable def piConsMap : M 0 ⊗[ℂ] (⨂[ℂ] r : Fin n, M r.succ) →ₗ[ℂ] ⨂[ℂ] r, M r :=
  TensorProduct.lift (PiTensorProduct.lift.toLinearMap ∘ₗ (PiTensorProduct.tprod ℂ).curryLeft)

/-- The first factor split off a tensor product. -/
noncomputable def piSplitMap : (⨂[ℂ] r, M r) →ₗ[ℂ] M 0 ⊗[ℂ] (⨂[ℂ] r : Fin n, M r.succ) :=
  PiTensorProduct.lift (LinearMap.uncurryLeft
    { toFun := fun x => (TensorProduct.mk ℂ _ _ x).compMultilinearMap (PiTensorProduct.tprod ℂ)
      map_add' := fun x y => MultilinearMap.ext fun v => by simp
      map_smul' := fun c x => MultilinearMap.ext fun v => by simp [TensorProduct.smul_tmul'] })

/-- The tensor product of a family with its first factor split off. -/
noncomputable def piConsEquiv : M 0 ⊗[ℂ] (⨂[ℂ] r : Fin n, M r.succ) ≃ₗ[ℂ] ⨂[ℂ] r, M r :=
  LinearEquiv.ofLinearMap (piConsMap M) (piSplitMap M)
    (PiTensorProduct.ext (MultilinearMap.ext fun v => by simp [piConsMap, piSplitMap]))
    (TensorProduct.ext' fun x y => by
      induction y using PiTensorProduct.induction_on with
      | smul_tprod c v => simp [piConsMap, piSplitMap, TensorProduct.tmul_smul]
      | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb])

/-- The value of `piConsEquiv`. -/
theorem piConsEquiv_tmul (x : M 0) (v : (r : Fin n) → M r.succ) :
    piConsEquiv M (x ⊗ₜ PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ (Fin.cons x v) := by
  simp [piConsEquiv, piConsMap]

/-- The value of the inverse of `piConsEquiv`. -/
theorem piConsEquiv_symm_tprod (v : (r : Fin (n + 1)) → M r) :
    (piConsEquiv M).symm (PiTensorProduct.tprod ℂ v) =
      v 0 ⊗ₜ PiTensorProduct.tprod ℂ fun r : Fin n => v r.succ := by
  rw [LinearEquiv.symm_apply_eq, piConsEquiv_tmul]
  exact congrArg _ (Fin.cons_self_tail v).symm

end Split

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)

/-- The monomial of the node `0` is `k_θ⁻¹`. -/
theorem kBorel_nodeRoot_none : kBorel C q (nodeRoot C none) = Borel.kZero C q 1 := by
  refine Subtype.ext ?_
  show toLoop C q (kWeight C q (nodeRoot C none) : QuantumAffine C q) = _
  simp only [kWeight, nodeRoot, Borel.kZero]
  congr
  funext i
  simp

include hC hind hq

/-- **The coproduct of the Borel algebra on every generator.** -/
theorem exists_comulBorel : ∃ Δ : borel C q →ₐ[ℂ] borel C q ⊗[ℂ] borel C q,
    (∀ s i, Δ (Borel.k C q s i) = Borel.k C q s i ⊗ₜ Borel.k C q s i) ∧
    (∀ i, Δ (Borel.e C q i) = Borel.e C q i ⊗ₜ 1 + Borel.k C q 1 i ⊗ₜ Borel.e C q i) ∧
    ∀ (l : List I) (j : I) (hlj : IsHighestRootPath C l j),
      let e : borel C q := ⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, hlj, rfl⟩))⟩
      Δ e = e ⊗ₜ 1 + Borel.kZero C q 1 ⊗ₜ e := by
  obtain ⟨e₀, f₀, hpair⟩ := exists_nodeZeroPair hC hind hq
  obtain ⟨Δ, hΔ⟩ := exists_isBorelCoproduct hC hind hq hpair
  refine ⟨Δ, fun s i => ?_, fun i => ?_, fun l j hlj => ?_⟩
  · rw [← kBorel_single, hΔ.kBorel]
  · have h := hΔ.nodeE (some i)
    rwa [show kBorel C q (nodeRoot C (some i)) = Borel.k C q 1 i by
      rw [← kBorel_single]; simp [nodeRoot]] at h
  · intro e
    obtain ⟨c, hc⟩ := exists_eq_smul_of_path hC hq hpair hlj
    have h := hΔ.nodeE none
    rw [kBorel_nodeRoot_none] at h
    rw [show e = c • e₀ from hc, map_smul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      ← smul_add]
    exact congrArg (c • ·) h

/-- The actions of the tensor products, with the values of the generators. -/
theorem exists_tensorAction (n : ℕ) :
    ∀ M : Fin n → ModuleCat.{0} (borel C q),
      ∃ ρ : borel C q →ₐ[ℂ] End ℂ (⨂[ℂ] r, M r), ∀ v : (r : Fin n) → M r,
        (∀ s i, ρ (Borel.k C q s i) (PiTensorProduct.tprod ℂ v) =
          PiTensorProduct.tprod ℂ fun r => Borel.k C q s i • v r) ∧
        (∀ i, ρ (Borel.e C q i) (PiTensorProduct.tprod ℂ v) = ∑ r, PiTensorProduct.tprod ℂ fun t =>
          if t < r then Borel.k C q 1 i • v t else if t = r then Borel.e C q i • v t else v t) ∧
        ∀ (l : List I) (j : I) (h : IsHighestRootPath C l j),
          let e : borel C q := ⟨_, Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩
          ρ e (PiTensorProduct.tprod ℂ v) = ∑ r, PiTensorProduct.tprod ℂ fun t =>
            if t < r then Borel.kZero C q 1 • v t else if t = r then e • v t else v t := by
  induction n with
  | zero =>
    intro M
    obtain ⟨χ, hk, he, hz⟩ := exists_borelCharacter hC hind hq (fun _ => 1)
    refine ⟨(Algebra.ofId ℂ _).comp χ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
    · rw [AlgHom.comp_apply, ← kBorel_single, hk]
      simp only [one_zpow, Finset.prod_const_one, Units.val_one, map_one,
        Module.End.one_apply]
      exact congrArg _ (funext fun r => r.elim0)
    · simp [he]
    · simp [hz l j h]
  | succ n ih =>
    intro M
    obtain ⟨Δ, hΔk, hΔe, hΔz⟩ := exists_comulBorel hC hind hq
    obtain ⟨ρ', hρ'⟩ := ih fun r => M r.succ
    let ρ : borel C q →ₐ[ℂ] End ℂ (⨂[ℂ] r, M r) :=
      ((piConsEquiv fun r => (M r : Type)).conjAlgEquiv ℂ).toAlgHom.comp
        ((Module.endTensorEndAlgHom.comp
          (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ (M 0)) ρ')).comp Δ)
    have hval : ∀ (b a a' : borel C q), Δ b = a ⊗ₜ a' → ∀ v, ρ b (PiTensorProduct.tprod ℂ v) =
        piConsEquiv (fun r => (M r : Type))
          ((a • v 0) ⊗ₜ ρ' a' (PiTensorProduct.tprod ℂ fun r => v r.succ)) := by
      intro b a a' hb v
      simp [ρ, hb, LinearEquiv.conjAlgEquiv_apply, piConsEquiv_symm_tprod,
        Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_eq]
    have hsum : ∀ (b a a' a'' : borel C q), Δ b = a ⊗ₜ 1 + a' ⊗ₜ a'' →
        ∀ v, ρ b (PiTensorProduct.tprod ℂ v) =
        piConsEquiv (fun r => (M r : Type))
            ((a • v 0) ⊗ₜ PiTensorProduct.tprod ℂ fun r => v r.succ) +
          piConsEquiv (fun r => (M r : Type))
            ((a' • v 0) ⊗ₜ ρ' a'' (PiTensorProduct.tprod ℂ fun r => v r.succ)) := by
      intro b a a' a'' hb v
      simp [ρ, hb, LinearEquiv.conjAlgEquiv_apply, piConsEquiv_symm_tprod,
        Module.endTensorEndAlgHom_apply, AlgebraTensorModule.map_eq]
    have hcons : ∀ (g : (r : Fin (n + 1)) → M r) (x : M 0) (w : (r : Fin n) → M r.succ),
        g 0 = x → (∀ r, g r.succ = w r) → Fin.cons x w = g := fun g x w h0 hs => by
      rw [← Fin.cons_self_tail g, h0]
      congr
      exact (funext hs).symm
    have hterm : ∀ (k a : borel C q) (v : (r : Fin (n + 1)) → M r),
        piConsEquiv (fun r => (M r : Type))
            ((a • v 0) ⊗ₜ PiTensorProduct.tprod ℂ fun r => v r.succ) +
          piConsEquiv (fun r => (M r : Type))
            ((k • v 0) ⊗ₜ ∑ r : Fin n, PiTensorProduct.tprod ℂ fun t : Fin n =>
            if t < r then k • v t.succ else if t = r then a • v t.succ else v t.succ) =
        ∑ r, PiTensorProduct.tprod ℂ
          fun t => if t < r then k • v t else if t = r then a • v t else v t := by
      intro k a v
      rw [Fin.sum_univ_succ, TensorProduct.tmul_sum, map_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun r _ => ?_)
      · rw [piConsEquiv_tmul]
        exact congrArg _ (hcons _ _ _ (by simp) fun t => by simp)
      · rw [piConsEquiv_tmul]
        exact congrArg _ (hcons _ _ _ (by simp) fun t => by simp)
    refine ⟨ρ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
    · rw [hval _ _ _ (hΔk s i), (hρ' _).1, piConsEquiv_tmul]
      exact congrArg _ (hcons _ _ _ rfl fun t => rfl)
    · rw [hsum _ _ _ _ (hΔe i), (hρ' _).2.1]
      exact hterm _ _ v
    · intro e
      rw [hsum _ _ _ _ (hΔz l j h), (hρ' _).2.2 l j h]
      exact hterm _ _ v

/-- **Tensor products of finite families of modules over the Borel algebra exist.** -/
theorem exists_borelTensor {n : ℕ} (M : Fin n → ModuleCat.{0} (borel C q)) :
    ∃ T, Borel.IsTensorProduct C q M T := by
  obtain ⟨ρ, hρ⟩ := exists_tensorAction hC hind hq n M
  refine ⟨RepModule.cat ρ, RepModule.toCat ρ, fun v => ⟨fun s i => ?_, fun i => ?_,
    fun l j h => ?_⟩⟩
  · rw [RepModule.smul_toCat, (hρ v).1 s i]
  · rw [RepModule.smul_toCat, (hρ v).2.1 i, map_sum]
  · rw [RepModule.smul_toCat, (hρ v).2.2 l j h, map_sum]

end QuantumGroup.QuantumAffine.Loop
