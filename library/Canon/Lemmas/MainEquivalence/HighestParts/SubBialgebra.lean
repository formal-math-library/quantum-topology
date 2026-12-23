import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Bialgebras of subalgebras

Over a field the tensor square of a subalgebra `S` of a bialgebra `L` is a subalgebra of `L ⊗ L`.
If this contains the coproducts of the elements of `S`, then `S` is a bialgebra.
-/

open TensorProduct

universe u

/-- A subalgebra `S` of a commutative bialgebra over a field such that the coproducts of elements
of `S` are sums of tensors of elements of `S` is the image of a bialgebra. -/
theorem Subalgebra.exists_bialgebra {k L : Type u} [Field k] [CommRing L] [Bialgebra k L]
    (S : Subalgebra k L) (hS : ∀ a ∈ S, Coalgebra.comul (R := k) a ∈
      (Algebra.TensorProduct.map S.val S.val).range) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Bialgebra k B) (i : B →ₐc[k] L),
      Function.Injective i ∧ (i : B →ₐ[k] L).range = S := by
  have hi : Function.Injective S.val := Subtype.val_injective
  have inj {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D] [Algebra k A]
      [Algebra k B] [Algebra k C] [Algebra k D] {f : A →ₐ[k] B} {g : C →ₐ[k] D}
      (hf : Function.Injective f) (hg : Function.Injective g) :
      Function.Injective (Algebra.TensorProduct.map f g) :=
    TensorProduct.map_injective_of_flat_flat f.toLinearMap g.toLinearMap hf hg
  let j := Algebra.TensorProduct.map S.val S.val
  have hj : Function.Injective j := inj hi hi
  let Δ : S →ₐ[k] S ⊗[k] S := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    (((Bialgebra.comulAlgHom k L).comp S.val).codRestrict j.range fun a ↦ hS a a.2)
  have hΔ (a : S) : j (Δ a) = Coalgebra.comul (R := k) (a : L) :=
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _)
  let ε : S →ₐ[k] k := (Bialgebra.counitAlgHom k L).comp S.val
  have h₁ : (Algebra.TensorProduct.assoc k k k S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map Δ (.id k S)).comp Δ) =
        (Algebra.TensorProduct.map (.id k S) Δ).comp Δ := by
    have e₀ : (Algebra.TensorProduct.map S.val j).comp
        (Algebra.TensorProduct.assoc k k k S S S).toAlgHom =
        (Algebra.TensorProduct.assoc k k k L L L).toAlgHom.comp
          (Algebra.TensorProduct.map j S.val) := by
      ext a <;> simp [j, Algebra.TensorProduct.one_def]
    have e₁ : (Algebra.TensorProduct.map j S.val).comp (Algebra.TensorProduct.map Δ (.id k S)) =
        (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k L) (.id k L)).comp j := by
      ext a
      · simp [j, hΔ]
      · simp [j]
    have e₂ : (Algebra.TensorProduct.map S.val j).comp (Algebra.TensorProduct.map (.id k S) Δ) =
        (Algebra.TensorProduct.map (.id k L) (Bialgebra.comulAlgHom k L)).comp j := by
      ext a
      · simp [j]
      · simp [j, hΔ]
    ext a
    apply inj hi hj
    refine (DFunLike.congr_fun e₀ _).trans (.trans ?_ (DFunLike.congr_fun e₂ (Δ a)).symm)
    refine (congrArg _ (DFunLike.congr_fun e₁ (Δ a))).trans ?_
    simp only [AlgHom.comp_apply, hΔ]
    exact Coalgebra.coassoc_apply (R := k) (a : L)
  have h₂ : (Algebra.TensorProduct.map ε (.id k S)).comp Δ =
      (Algebra.TensorProduct.lid k S).symm := by
    have e : (Algebra.TensorProduct.map (.id k k) S.val).comp
        (Algebra.TensorProduct.map ε (.id k S)) =
        (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k L) (.id k L)).comp j := by
      ext a <;> simp [j, ε]
    ext a
    apply inj (f := .id k k) Function.injective_id hi
    refine (DFunLike.congr_fun e (Δ a)).trans ?_
    simp only [AlgHom.comp_apply, hΔ]
    refine (Coalgebra.rTensor_counit_comul (R := k) (a : L)).trans ?_
    simp
  have h₃ : (Algebra.TensorProduct.map (.id k S) ε).comp Δ =
      (Algebra.TensorProduct.rid k k S).symm := by
    have e : (Algebra.TensorProduct.map S.val (.id k k)).comp
        (Algebra.TensorProduct.map (.id k S) ε) =
        (Algebra.TensorProduct.map (.id k L) (Bialgebra.counitAlgHom k L)).comp j := by
      ext a <;> simp [j, ε]
    ext a
    apply inj (g := .id k k) hi Function.injective_id
    refine (DFunLike.congr_fun e (Δ a)).trans ?_
    simp only [AlgHom.comp_apply, hΔ]
    refine (Coalgebra.lTensor_counit_comul (R := k) (a : L)).trans ?_
    simp
  let := Bialgebra.ofAlgHom Δ ε h₁ h₂ h₃
  exact ⟨S, inferInstance, this, .ofAlgHom S.val rfl (AlgHom.ext hΔ), hi, S.range_val⟩
