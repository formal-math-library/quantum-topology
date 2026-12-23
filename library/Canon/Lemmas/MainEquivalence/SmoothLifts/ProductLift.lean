/-
Charts of a correspondence over a closed subscheme extend to the ambient smooth scheme.
-/
import Canon.Lemmas.MainEquivalence.SmoothLifts.CommonLift

/-!
# Common smooth lifts over products

Let `R` and `R₁` be smooth over `k`, and let `B` be smooth over the products of both with the closed
subscheme `P ⧸ I` of the spectrum of `P`. Near each point `B` is the part over this subscheme of an
algebra that is smooth over the products of `R` and `R₁` with `P`.

## Main results

* `Algebra.exists_product_lift`: **this lift.**
-/

universe u

open scoped TensorProduct

namespace Algebra

/-- **A correspondence that is smooth over two products with a closed subscheme extends near each
point to one that is smooth over the products with the ambient scheme.** -/
theorem exists_product_lift {k P R R₁ B : Type u} [CommRing k] [CommRing P] [CommRing R]
    [CommRing R₁] [CommRing B] [Algebra k P] [Algebra k R] [Algebra k R₁] [Algebra k B]
    [Smooth k R] [Smooth k R₁] {I : Ideal P} {α : (P ⧸ I) ⊗[k] R →ₐ[k] B}
    {β : (P ⧸ I) ⊗[k] R₁ →ₐ[k] B} (hα : α.toRingHom.Smooth) (hβ : β.toRingHom.Smooth)
    (h : ∀ x, α (x ⊗ₜ 1) = β (x ⊗ₜ 1)) (q : Ideal B) [q.IsPrime] :
    ∃ s ∉ q, ∃ (B' : Type u) (_ : CommRing B') (_ : Algebra k B') (α' : P ⊗[k] R →ₐ[k] B')
      (β' : P ⊗[k] R₁ →ₐ[k] B') (π : B' →ₐ[k] Localization.Away s), α'.toRingHom.Smooth ∧
        β'.toRingHom.Smooth ∧ (∀ x, α' (x ⊗ₜ 1) = β' (x ⊗ₜ 1)) ∧ Function.Surjective π ∧
          RingHom.ker π = I.map (α'.comp Algebra.TensorProduct.includeLeft) ∧
            (∀ x r, π (α' (x ⊗ₜ r)) = algebraMap B _ (α (Ideal.Quotient.mk I x ⊗ₜ r))) ∧
              ∀ x r, π (β' (x ⊗ₜ r)) = algebraMap B _ (β (Ideal.Quotient.mk I x ⊗ₜ r)) := by
  let p : P ⊗[k] R →ₐ[k] (P ⧸ I) ⊗[k] R :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k R)
  let p₁ : P ⊗[k] R₁ →ₐ[k] (P ⧸ I) ⊗[k] R₁ :=
    Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k R₁)
  let _ : Algebra (P ⊗[k] R) ((P ⧸ I) ⊗[k] R) := p.toAlgebra
  let _ : Algebra (P ⊗[k] R₁) ((P ⧸ I) ⊗[k] R₁) := p₁.toAlgebra
  let _ : Algebra ((P ⧸ I) ⊗[k] R) B := α.toAlgebra
  let _ : Algebra ((P ⧸ I) ⊗[k] R₁) B := β.toAlgebra
  have : Smooth ((P ⧸ I) ⊗[k] R) B := hα
  have : Smooth ((P ⧸ I) ⊗[k] R₁) B := hβ
  have hp : Function.Surjective p :=
    _root_.TensorProduct.map_surjective Ideal.Quotient.mk_surjective Function.surjective_id
  have hp₁ : Function.Surjective p₁ :=
    _root_.TensorProduct.map_surjective Ideal.Quotient.mk_surjective Function.surjective_id
  have hpI : RingHom.ker p = I.map (algebraMap P (P ⊗[k] R)) :=
    (Algebra.TensorProduct.rTensor_ker (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective).trans
      (congrArg _ (Ideal.Quotient.mkₐ_ker k I))
  have hpI₁ : RingHom.ker p₁ = I.map (algebraMap P (P ⊗[k] R₁)) :=
    (Algebra.TensorProduct.rTensor_ker (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective).trans
      (congrArg _ (Ideal.Quotient.mkₐ_ker k I))
  obtain ⟨s, hs, B', _, α', β', π, hα', hβ', hαβ, hπ, hπI, hπα, hπβ⟩ :=
    exists_common_lift_away (P := P) (S := P ⊗[k] R) (T := P ⊗[k] R₁) hp hp₁ hpI hpI₁
      (RingHom.ext fun x => h (Ideal.Quotient.mk I x)) q
  let _ : Algebra k B' := (α'.comp (algebraMap k (P ⊗[k] R))).toAlgebra
  refine ⟨s, hs, B', _, _, { α' with commutes' := fun _ => rfl }, { β' with
    commutes' := fun c => (DFunLike.congr_fun hαβ (algebraMap k P c)).symm }, { π with
    commutes' := fun c => ?_ }, hα', hβ', DFunLike.congr_fun hαβ, hπ, hπI, fun x r =>
      DFunLike.congr_fun hπα (x ⊗ₜ r), fun x r => DFunLike.congr_fun hπβ (x ⊗ₜ r)⟩
  refine (DFunLike.congr_fun hπα (algebraMap k (P ⊗[k] R) c)).trans ?_
  exact (congrArg _ ((α.comp p).commutes c)).trans (IsScalarTower.algebraMap_apply k B _ c).symm

end Algebra
