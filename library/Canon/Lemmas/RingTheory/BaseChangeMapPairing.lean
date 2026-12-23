import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Base change of a tensor product with a module over a smaller ring

If `u : M → M'` is a base change map along `φ : R → S` and `N` is a module over a ring `A` mapping
to `R`, then so is `M ⊗[A] N → M' ⊗[A] N`. The two tensor products are given by bijective pairings,
as they occur as sections of sheaves.

## Main results

* `RingHom.IsBaseChangeMap.of_pairing`.
-/

universe u

open TensorProduct

namespace RingHom.IsBaseChangeMap

variable {A R S : Type u} [CommRing A] [CommRing R] [CommRing S] {φ : R →+* S}
  {M M' N T T' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module S M']
  [AddCommGroup N] [Module A N] [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module S T']
  [Module A M] [Module A M'] {u : M →+ M'}

/-- If `M'` is the base change of `M` and `T`, `T'` are `M ⊗[A] N`, `M' ⊗[A] N`, then a map
`T → T'` induced by `u` is a base change map. -/
theorem of_pairing (hu : φ.IsBaseChangeMap u) (ψ : A →+* R)
    (hM : ∀ (a : A) (m : M), a • m = ψ a • m) (hM' : ∀ (a : A) (m : M'), a • m = φ (ψ a) • m)
    (e : M ⊗[A] N →+ T) (hbij : Function.Bijective e)
    (he : ∀ (r : R) m n, e ((r • m) ⊗ₜ n) = r • e (m ⊗ₜ n))
    (e' : M' ⊗[A] N →+ T') (hbij' : Function.Bijective e')
    (he' : ∀ (s : S) m n, e' ((s • m) ⊗ₜ n) = s • e' (m ⊗ₜ n))
    (v : T →+ T') (hv : ∀ m n, v (e (m ⊗ₜ n)) = e' (u m ⊗ₜ n)) : φ.IsBaseChangeMap v where
  map_smul r z := by
    obtain ⟨x, rfl⟩ := hbij.2 z
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n => rw [← he, hv, hv, hu.map_smul, he']
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  existsUnique P _ _ f hf := by
    choose g hg _ using fun n : N ↦ hu.existsUnique P
      (AddMonoidHom.mk' (fun m ↦ f (e (m ⊗ₜ n))) fun a b ↦ by simp [add_tmul])
      fun r m ↦ by simp [he, hf]
    have hg' (n : N) (m : M) : g n (u m) = f (e (m ⊗ₜ n)) := hg n m
    let G : M' →+ N →+ P := AddMonoidHom.mk'
      (fun x ↦ AddMonoidHom.mk' (fun n ↦ g n x) fun a b ↦ by
        have : g (a + b) = g a + g b := hu.hom_ext fun m ↦ by simp [hg', tmul_add]
        rw [this, LinearMap.add_apply])
      fun x y ↦ by ext n; simp
    have hG (a : A) (x : M') (n : N) : G (a • x) n = G x (a • n) := by
      change g n (a • x) = g (a • n) x
      have : g (a • n) = φ (ψ a) • g n := hu.hom_ext fun m ↦ by
        rw [LinearMap.smul_apply, hg', hg', ← smul_tmul, hM, he, hf]
      rw [this, LinearMap.smul_apply, hM', LinearMap.map_smul]
    let E' := AddEquiv.ofBijective e' hbij'
    let W : T' →+ P := (TensorProduct.liftAddHom G hG).comp E'.symm.toAddMonoidHom
    have hW (x : M') (n : N) : W (e' (x ⊗ₜ n)) = g n x := by
      change TensorProduct.liftAddHom G hG (E'.symm (E' (x ⊗ₜ n))) = g n x
      rw [E'.symm_apply_apply]
      rfl
    refine ⟨{ W with map_smul' := fun s z ↦ ?_ }, fun z ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hbij'.2 z
      change W (s • e' x) = s • W (e' x)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x n => rw [← he', hW, hW, LinearMap.map_smul]
      | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    · obtain ⟨x, rfl⟩ := hbij.2 z
      change W (v (e x)) = f (e x)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => rw [hv, hW, hg']
      | add x y hx hy => simp only [map_add, hx, hy]
    · refine LinearMap.ext fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hbij'.2 z
      change w (e' x) = W (e' x)
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul x n =>
        let wn : M' →ₗ[S] P :=
          { toFun := fun x ↦ w (e' (x ⊗ₜ n))
            map_add' := fun a b ↦ by simp [add_tmul]
            map_smul' := fun s a ↦ by simp [he'] }
        have : wn = g n := hu.hom_ext fun m ↦ by
          change w (e' (u m ⊗ₜ n)) = _
          rw [← hv, hw, hg']
        rw [hW, ← this]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]

end RingHom.IsBaseChangeMap
