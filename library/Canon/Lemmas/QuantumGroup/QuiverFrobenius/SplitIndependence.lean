/-
Algebraic independence across a split product of algebras.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Independence across an injective multiplication map

If `b ⊗ c ↦ ι b * κ c` is injective, a map of polynomials in two sets of variables into the
algebra is injective when its two restrictions are, as maps into the factors.

* `QuantumGroup.QuiverFrobenius.algHom_injective_of_split`: the criterion.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {σ τ : Type*}

/-- Two maps of polynomials, injective after any lift to the factors, give an injective map of the
polynomials in both sets of variables. -/
theorem algHom_injective_of_split [Nontrivial A] (ι : B →ₐ[k] A) (κ : C →ₐ[k] A)
    (hmul : Function.Injective (TensorProduct.lift
      ((LinearMap.mul k A).compl₁₂ ι.toLinearMap κ.toLinearMap)))
    (φ : MvPolynomial (σ ⊕ τ) k →ₐ[k] A) (b : σ → B) (c : τ → C)
    (hb : ∀ i, φ (MvPolynomial.X (.inl i)) = ι (b i))
    (hc : ∀ j, φ (MvPolynomial.X (.inr j)) = κ (c j))
    (hB : ∀ φ' : MvPolynomial σ k →ₐ[k] B, (∀ i, φ' (MvPolynomial.X i) = b i) →
      Function.Injective φ')
    (hC : ∀ φ' : MvPolynomial τ k →ₐ[k] C, (∀ j, φ' (MvPolynomial.X j) = c j) →
      Function.Injective φ') :
    Function.Injective φ := by
  set μ := TensorProduct.lift ((LinearMap.mul k A).compl₁₂ ι.toLinearMap κ.toLinearMap) with hμ
  have : Nontrivial B := ι.toRingHom.domain_nontrivial
  have : Nontrivial C := κ.toRingHom.domain_nontrivial
  have hι : Function.Injective ι := fun x y hxy => by
    have := hmul (a₁ := x ⊗ₜ[k] (1 : C)) (a₂ := y ⊗ₜ[k] (1 : C)) (by simpa [μ] using hxy)
    exact Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := B)
      (RingHom.injective (algebraMap k C)) this
  have hκ : Function.Injective κ := fun x y hxy => by
    have := hmul (a₁ := (1 : B) ⊗ₜ[k] x) (a₂ := (1 : B) ⊗ₜ[k] y) (by simpa [μ] using hxy)
    exact Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap k B)) this
  have hrl : ∀ x, φ (MvPolynomial.rename Sum.inl x) ∈ ι.range := fun x => by
    induction x using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap k B r, by simp [← MvPolynomial.algebraMap_eq]⟩
    | add x y hx hy => simpa using add_mem hx hy
    | mul_X x i hx =>
      simpa [hb] using mul_mem hx (⟨b i, rfl⟩ : ι (b i) ∈ ι.range)
  have hrr : ∀ x, φ (MvPolynomial.rename Sum.inr x) ∈ κ.range := fun x => by
    induction x using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap k C r, by simp [← MvPolynomial.algebraMap_eq]⟩
    | add x y hx hy => simpa using add_mem hx hy
    | mul_X x j hx =>
      simpa [hc] using mul_mem hx (⟨c j, rfl⟩ : κ (c j) ∈ κ.range)
  let φB : MvPolynomial σ k →ₐ[k] B := ((AlgEquiv.ofInjective ι hι).symm.toAlgHom).comp
    ((φ.comp (MvPolynomial.rename Sum.inl)).codRestrict _ hrl)
  let φC : MvPolynomial τ k →ₐ[k] C := ((AlgEquiv.ofInjective κ hκ).symm.toAlgHom).comp
    ((φ.comp (MvPolynomial.rename Sum.inr)).codRestrict _ hrr)
  have eB : ∀ x, ι (φB x) = φ (MvPolynomial.rename Sum.inl x) := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective ι hι).apply_symm_apply
      ((φ.comp (MvPolynomial.rename Sum.inl)).codRestrict _ hrl x))
  have eC : ∀ x, κ (φC x) = φ (MvPolynomial.rename Sum.inr x) := fun x =>
    congrArg Subtype.val ((AlgEquiv.ofInjective κ hκ).apply_symm_apply
      ((φ.comp (MvPolynomial.rename Sum.inr)).codRestrict _ hrr x))
  have iB := hB φB fun i => hι (by rw [eB, MvPolynomial.rename_X, hb])
  have iC := hC φC fun j => hκ (by rw [eC, MvPolynomial.rename_X, hc])
  let e := Algebra.TensorProduct.productMap
    (MvPolynomial.rename (R := k) (Sum.inl : σ → σ ⊕ τ)) (MvPolynomial.rename Sum.inr)
  have he' : Function.Surjective e := fun a => by
    induction a using MvPolynomial.induction_on with
    | C r => exact ⟨algebraMap k _ r, by rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]⟩
    | add a a' ha ha' =>
      obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := ha, ha'
      exact ⟨x + y, map_add _ _ _⟩
    | mul_X a i ha =>
      obtain ⟨x, rfl⟩ := ha
      rcases i with i | j
      · exact ⟨x * (MvPolynomial.X i ⊗ₜ 1), by rw [map_mul]; simp [e]⟩
      · exact ⟨x * (1 ⊗ₜ MvPolynomial.X j), by rw [map_mul]; simp [e]⟩
  suffices h : Function.Injective (φ.comp e) by
    intro a a' haa
    obtain ⟨x, rfl⟩ := he' a
    obtain ⟨y, rfl⟩ := he' a'
    exact congrArg e (h haa)
  have he : (φ.comp e).toLinearMap =
      μ.comp (TensorProduct.map φB.toLinearMap φC.toLinearMap) :=
    TensorProduct.ext' fun x y => by
      show φ (e (x ⊗ₜ y)) = ι (φB x) * κ (φC y)
      rw [eB, eC, ← map_mul]
      congr 1
  have hmap : Function.Injective (TensorProduct.map φB.toLinearMap φC.toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat φB.toLinearMap φC.toLinearMap iB iC
  exact fun x y hxy => hmap (hmul (by
    have h := DFunLike.congr_fun he
    simpa using (h x).symm.trans (hxy.trans (h y))))

end QuantumGroup.QuiverFrobenius
