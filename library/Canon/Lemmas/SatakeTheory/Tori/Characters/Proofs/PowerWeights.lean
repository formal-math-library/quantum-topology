import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TorusWeights

/-!
# Weights of finite powers

If sheaves on products with `B` split into weights, they do for the products with a finite power of
`B`, and the weights are the families of weights of `B`.

## Main results

* `SatakeTheory.Tori.HasWeights.pi`: the weights of finite powers.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Limits (Fan IsLimit)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- **The weights of finite powers** are the products of pulled back weights. -/
theorem HasWeights.pi {L : Type*} {BG : Prestack k} {c : L → SheafClasses BG}
    (hB : HasWeights BG c) (J : Type*) [Fintype J] : ∀ {B : Prestack k} {p : J → (B ⟶ BG)}
      (_ : IsLimit (Fan.mk B p)),
      HasWeights B fun l : J → L => ∏ j, pullbackClass (p j) (c (l j)) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ {B : Prestack k} {p : J → (B ⟶ BG)}
    (_ : IsLimit (Fan.mk B p)), HasWeights B fun l : J → L => ∏ j, pullbackClass (p j) (c (l j)))
    (fun J J' _ e ih B p h => ?_) (fun {B p} h => ?_) (fun J _ ih B p h => ?_) J
  · let _ := Fintype.ofEquiv J' e.symm
    exact (ih (Fan.isLimitEquivOfEquiv e _ h)).reindex (e.symm.arrowCongr (Equiv.refl L))
      fun l => (e.prod_comp _).symm
  · have : IsIso (toPoint B) := ⟨Fan.IsLimit.lift h fun j => j.elim,
      Fan.IsLimit.hom_ext h _ _ fun j => j.elim, toPoint_ext _ _⟩
    exact (hasWeights_of_isPointwiseEquivalence_toPoint
      (isPointwiseEquivalence_of_isIso (toPoint B))).reindex (Equiv.refl _) fun _ => rfl
  · have := hasFiniteProducts_prestack k
    let P := ∏ᶜ fun _ : J => BG
    let e : B ⟶ Prestack.prod BG P := prod.lift (p none) (Limits.Pi.lift fun j => p (some j))
    let t : Prestack.prod BG P ⟶ B := Fan.IsLimit.lift h fun j =>
      j.elim (prod.fst BG P) fun j => prod.snd BG P ≫ Limits.Pi.π _ j
    have ht : ∀ j, t ≫ p j = j.elim (prod.fst BG P) fun j => prod.snd BG P ≫ Limits.Pi.π _ j :=
      Fan.IsLimit.fac h _
    have he : ∀ j, e ≫ prod.snd BG P ≫ Limits.Pi.π _ j = p (some j) := fun j => by
      rw [← Category.assoc, prod.lift_snd, Limits.Pi.lift_π]
    have : IsIso e := by
      refine ⟨t, Fan.IsLimit.hom_ext h _ _ fun j => ?_,
        prod.hom_ext ?_ (Limits.Pi.hom_ext _ _ fun j => ?_)⟩
      · change (e ≫ t) ≫ p j = 𝟙 B ≫ p j
        rw [Category.assoc, ht, Category.id_comp]
        exact match j with
          | none => prod.lift_fst _ _
          | some j => he j
      · rw [Category.assoc, prod.lift_fst, ht, Category.id_comp]
        rfl
      · rw [Category.assoc, Category.assoc, he, ht, Category.id_comp]
        rfl
    refine ((hB.prod (ih (Limits.productIsProduct fun _ : J => BG))).of_isPointwiseEquivalence
      (isPointwiseEquivalence_of_isIso e)).reindex (Equiv.piOptionEquivProd (β := fun _ => L))
        fun l => ?_
    rw [Fintype.prod_option, map_mul, pullbackClass_pullbackClass, prod.lift_fst,
      pullbackClass_pullbackClass, map_prod]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    rw [pullbackClass_pullbackClass, Category.assoc]
    exact congrArg (fun f => pullbackClass f _) (he j).symm

end SatakeTheory.Tori

end
