import Canon.CategoryTheory.Monoidal.Fusion.Examples.Bimodule
import Canon.RepresentationTheory.Modular.GAlgebra
import Mathlib.Tactic.LinearCombination


universe u

namespace CharacterBimodule

open CategoryTheory MonoidalCategory Limits
open scoped TensorProduct
open AlgCat.Bimodules

noncomputable instance abelian (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Abelian (AlgCat.Bimodules k A) :=
  inferInstanceAs
    (Abelian (Bimod (ModuleCat.MonModuleEquivalenceAlgebra.inverse.obj (AlgCat.of k A)) _))

section Character

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

noncomputable def charBimodule (φ ψ : A →ₐ[k] k) : AlgCat.Bimodules k A where
  X := ModuleCat.of k k
  actLeft := ModuleCat.ofHom <| TensorProduct.lift <| LinearMap.mul k k ∘ₗ φ.toLinearMap
  actRight := ModuleCat.ofHom <| TensorProduct.lift <|
    ((LinearMap.mul k k).flip ∘ₗ ψ.toLinearMap).flip
  one_actLeft := ModuleCat.MonoidalCategory.tensor_ext fun (c : k) (d : k) => by
    change φ (algebraMap k A c) * d = c * d
    rw [AlgHom.commutes]
    rfl
  left_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a b : A) (d : k) => by
    change φ (a * b) * d = φ a * (φ b * d)
    rw [map_mul, mul_assoc]
  actRight_one := ModuleCat.MonoidalCategory.tensor_ext fun (d : k) (c : k) => by
    change d * ψ (algebraMap k A c) = c * d
    rw [AlgHom.commutes]
    exact mul_comm d c
  right_assoc := ModuleCat.MonoidalCategory.tensor_ext₃ fun (d : k) (a b : A) => by
    change d * ψ (a * b) = d * ψ a * ψ b
    rw [map_mul, mul_assoc]
  middle_assoc := ModuleCat.MonoidalCategory.tensor_ext₃' fun (a : A) (d : k) (b : A) => by
    change φ a * d * ψ b = φ a * (d * ψ b)
    rw [mul_assoc]

theorem lsmul_charBimodule (φ ψ : A →ₐ[k] k) (a : A) (m : (charBimodule φ ψ).X) :
    lsmul (charBimodule φ ψ) a m = φ a * (show k from m) := rfl

theorem rsmul_charBimodule (φ ψ : A →ₐ[k] k) (a : A) (m : (charBimodule φ ψ).X) :
    rsmul (charBimodule φ ψ) m a = (show k from m) * ψ a := rfl

theorem id_charBimodule_ne_zero (φ ψ : A →ₐ[k] k) : 𝟙 (charBimodule φ ψ).X ≠ 0 := fun h => by
  have h1 : (1 : k) = 0 := congrArg (fun f : (charBimodule φ ψ).X ⟶ (charBimodule φ ψ).X =>
    (show k from f.hom (show (charBimodule φ ψ).X from (1 : k)))) h
  exact one_ne_zero h1

end Character

section Unit

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A]

noncomputable def unitMul (a : A) : 𝟙_ (AlgCat.Bimodules k A) ⟶ 𝟙_ (AlgCat.Bimodules k A) :=
  homMk (LinearMap.mulLeft k a)
    (fun b x => show a * (b * toA x) = b * (a * toA x) from mul_left_comm a b (toA x))
    (fun b x => show a * (toA x * b) = a * toA x * b from (mul_assoc a (toA x) b).symm)

theorem unitMul_apply (a : A) (x : (𝟙_ (AlgCat.Bimodules k A)).X) :
    toA ((unitMul a).hom.hom x) = a * toA x := rfl

theorem toA_hom_ofA (f : 𝟙_ (AlgCat.Bimodules k A) ⟶ 𝟙_ (AlgCat.Bimodules k A)) (b : A) :
    toA (f.hom.hom (ofA b)) = b * toA (f.hom.hom (ofA 1)) := by
  have h := hom_lsmul f b (ofA (k := k) (1 : A))
  rw [lsmul_unit, lsmul_unit] at h
  have h2 := congrArg toA h
  simpa only [toA_ofA, mul_one] using h2

noncomputable def evalUnit : End (𝟙_ (AlgCat.Bimodules k A)) →+* A where
  toFun f := toA (f.hom.hom (ofA 1))
  map_one' := rfl
  map_mul' f g := by
    show toA ((g ≫ f).hom.hom (ofA 1)) = toA (f.hom.hom (ofA 1)) * toA (g.hom.hom (ofA 1))
    rw [AlgCat.Bimodules.comp_apply, mul_comm]
    exact toA_hom_ofA f (toA (g.hom.hom (ofA 1)))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalUnit_injective : Function.Injective (evalUnit (k := k) (A := A)) := fun f g h =>
  hom_ext fun x => by
    have hf := toA_hom_ofA f (toA x)
    have hg := toA_hom_ofA g (toA x)
    change toA (f.hom.hom (ofA (toA x))) = toA (g.hom.hom (ofA (toA x)))
    rw [hf, hg]
    exact congrArg (toA x * ·) h

theorem evalUnit_unitMul (a : A) : evalUnit (unitMul (k := k) a) = a := mul_one a

theorem isPrimitiveIdempotentElem_of_evalUnit {e : End (𝟙_ (AlgCat.Bimodules k A))}
    (h : IsPrimitiveIdempotentElem (evalUnit e)) : IsPrimitiveIdempotentElem e where
  isIdempotentElem := evalUnit_injective (by rw [map_mul]; exact h.isIdempotentElem.eq)
  ne_zero := fun h0 => h.ne_zero (by rw [h0, map_zero])
  eq_zero_or_eq_zero f g hf hg hfg hgf hsum := by
    rcases h.eq_zero_or_eq_zero (evalUnit f) (evalUnit g)
      (by unfold IsIdempotentElem; rw [← map_mul, hf.eq])
      (by unfold IsIdempotentElem; rw [← map_mul, hg.eq])
      (by rw [← map_mul, hfg, map_zero]) (by rw [← map_mul, hgf, map_zero])
      (by rw [← map_add, hsum]) with h0 | h0
    · exact Or.inl (evalUnit_injective (by rw [h0, map_zero]))
    · exact Or.inr (evalUnit_injective (by rw [h0, map_zero]))

end Unit

section Primitive

variable {k : Type u} [Field k]

theorem isPrimitiveIdempotentElem_one_zero : IsPrimitiveIdempotentElem ((1, 0) : k × k) where
  isIdempotentElem := by simp [IsIdempotentElem]
  ne_zero := by simp
  eq_zero_or_eq_zero := fun ⟨a, b⟩ ⟨c, d⟩ _ _ hfg _ hsum => by
    simp only [Prod.mk_mul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Prod.mk.injEq] at hfg hsum ⊢
    have hb : b = 0 := mul_self_eq_zero.1 (by linear_combination b * hsum.2 - hfg.2)
    have hd : d = 0 := by simpa [hb] using hsum.2
    rcases mul_eq_zero.1 hfg.1 with ha | hc
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hc, hd⟩

theorem isPrimitiveIdempotentElem_zero_one : IsPrimitiveIdempotentElem ((0, 1) : k × k) where
  isIdempotentElem := by simp [IsIdempotentElem]
  ne_zero := by simp
  eq_zero_or_eq_zero := fun ⟨a, b⟩ ⟨c, d⟩ _ _ hfg _ hsum => by
    simp only [Prod.mk_mul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, Prod.mk.injEq] at hfg hsum ⊢
    have ha : a = 0 := mul_self_eq_zero.1 (by linear_combination a * hsum.1 - hfg.1)
    have hc : c = 0 := by simpa [ha] using hsum.1
    rcases mul_eq_zero.1 hfg.2 with hb | hd
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hc, hd⟩

end Primitive

end CharacterBimodule
