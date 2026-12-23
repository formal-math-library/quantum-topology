/-
Transparent objects under the pairing of the coend.
-/
import Canon.Lemmas.TensorCat.Centralizer
import Canon.TensorCat.CoendPairing
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Transparent objects under the pairing of the coend

In a braided monoidal category with left duals let `F` with `i X : X ⊗ ᘁX ⟶ F` be the coend and
`ω` a morphism with the components of its pairing.  The leg of a transparent object pairs like
the counit, so `ω` cannot tell it from a multiple of the leg of the unit object
(`TensorCat.evaluation_pairing_of_mugerCenter`, `TensorCat.tensorHom_pairing_eq_zero`).

Transparent objects are closed under duals, tensor products, subobjects and quotients when
tensoring is exact.  An object through whose identity finitely many morphisms to and from the
unit object factor is a finite direct sum of copies of the unit object when that has scalar
endomorphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

section Closure

/-- A subobject of a transparent object is transparent when tensoring preserves
monomorphisms. -/
theorem mugerCenter_of_mono {X X' : C} (hX : mugerCenter C X) (f : X' ⟶ X) [Mono f]
    (hmono : ∀ Y : C, Mono (Y ◁ f) ∧ Mono (f ▷ Y)) : mugerCenter C X' := fun Y hY => by
  have := (hmono Y).2
  refine (cancel_mono (f ▷ Y)).1 ?_
  rw [Category.id_comp, Category.assoc]
  conv_lhs => rw [← doubleBraiding_naturality_left f Y, hX Y hY]
  exact Category.comp_id _

/-- A quotient of a transparent object is transparent when tensoring preserves
epimorphisms. -/
theorem mugerCenter_of_epi {X X' : C} (hX : mugerCenter C X) (f : X ⟶ X') [Epi f]
    (hepi : ∀ Y : C, Epi (f ▷ Y)) : mugerCenter C X' := fun Y hY => by
  have := hepi Y
  refine (cancel_epi (f ▷ Y)).1 ?_
  rw [doubleBraiding_naturality_left f Y, ← Category.assoc, hX Y hY, Category.comp_id]
  exact Category.id_comp _

end Closure

variable [LeftRigidCategory C]

/-- The left dual of a transparent object is transparent. -/
theorem mugerCenter_leftDual {X : C} (hX : mugerCenter C X) : mugerCenter C (ᘁX : C) :=
  fun Y hY => (hX Y hY).of_exactPairing_left (X' := (ᘁX : C))

/-- The components of the pairing at a transparent object are the two evaluations. -/
theorem coendPairingTangle_of_mugerCenter {X : C} (hX : mugerCenter C X) (Y : C) :
    coendPairingTangle X Y = (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom := by
  have h : (β_ (ᘁX : C) Y).hom ≫ (β_ Y (ᘁX : C)).hom = 𝟙 _ := mugerCenter_leftDual hX Y trivial
  simp only [coendPairingTangle, h, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, Iso.hom_inv_id_assoc]

variable {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}

/-- An element of the coend supported at a transparent object pairs with every component as its
value under the evaluation times the evaluation. -/
theorem evaluation_pairing_of_mugerCenter
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) {X : C} (hX : mugerCenter C X)
    (x : 𝟙_ C ⟶ X ⊗ (ᘁX : C)) (Y : C) :
    i Y ≫ (λ_ F).inv ≫ (x ≫ i X) ▷ F ≫ ω =
      (λ_ _).inv ≫ ((x ≫ ε_ (ᘁX : C) X) ⊗ₘ ε_ (ᘁY : C) Y) ≫ (λ_ (𝟙_ C)).hom := by
  rw [leftUnitor_inv_naturality_assoc, comp_whiskerRight, Category.assoc]
  congr 1
  rw [whisker_exchange_assoc, ← tensorHom_def'_assoc, hω, coendPairingTangle_of_mugerCenter hX,
    ← tensorHom_id, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]

section Linear

variable [Preadditive C] [MonoidalPreadditive C]

/-- The difference between the leg of a transparent object and its evaluation followed by an
element `u` of evaluation `1` at another transparent object is killed by the pairing, on every
component. -/
theorem tensorHom_pairing_eq_zero
    (hω : ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = coendPairingTangle X Y) {X O : C}
    (hX : mugerCenter C X) (hO : mugerCenter C O)
    {u : 𝟙_ C ⟶ O ⊗ (ᘁO : C)} (hu : u ≫ ε_ (ᘁO : C) O = 𝟙 _) (Y : C) :
    ((i X - ε_ (ᘁX : C) X ≫ u ≫ i O) ⊗ₘ i Y) ≫ ω = 0 := by
  have h2 : ((ε_ (ᘁX : C) X ≫ u ≫ i O) ⊗ₘ i Y) ≫ ω = (i X ⊗ₘ i Y) ≫ ω := by
    rw [hω, coendPairingTangle_of_mugerCenter hX, ← Category.assoc,
      ← Category.id_comp (i Y), ← tensorHom_comp_tensorHom, Category.assoc, hω,
      coendPairingTangle_of_mugerCenter hO, ← Category.assoc, tensorHom_comp_tensorHom,
      Category.assoc, hu, Category.comp_id, Category.id_comp]
  rw [tensorHom_def, show (i X - ε_ (ᘁX : C) X ≫ u ≫ i O) ▷ (Y ⊗ (ᘁY : C)) =
      i X ▷ (Y ⊗ (ᘁY : C)) - (ε_ (ᘁX : C) X ≫ u ≫ i O) ▷ (Y ⊗ (ᘁY : C)) from
    (tensorRight (Y ⊗ (ᘁY : C))).map_sub, Preadditive.sub_comp,
    ← tensorHom_def, ← tensorHom_def, Preadditive.sub_comp, h2, sub_self]

end Linear

omit [BraidedCategory C] [LeftRigidCategory C] in
/-- An object whose identity is a finite sum of morphisms through the unit object is a finite
direct sum of copies of the unit object, when its endomorphisms are the scalars. -/
theorem exists_bicone_unit_of_sum_comp_eq_id [Preadditive C] (k : Type w) [Field k] [Linear k C]
    (hend : ∀ e : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, e = c • 𝟙 _) {W : C}
    [Module.Finite k (𝟙_ C ⟶ W)] {r : ℕ} (b : Fin r → (W ⟶ 𝟙_ C)) (a : Fin r → (𝟙_ C ⟶ W))
    (h : ∑ t, b t ≫ a t = 𝟙 W) :
    ∃ (n : ℕ) (c : Bicone fun _ : Fin n => 𝟙_ C), Nonempty c.IsBilimit ∧ Nonempty (W ≅ c.pt) := by
  classical
  let e := Module.finBasis k (𝟙_ C ⟶ W)
  let p : Fin (Module.finrank k (𝟙_ C ⟶ W)) → (W ⟶ 𝟙_ C) := fun s =>
    ∑ t, (e.repr (a t) s) • b t
  have hp : ∑ s, p s ≫ e s = 𝟙 W := by
    rw [← h]
    simp only [p, Preadditive.sum_comp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [← e.sum_repr (a t), Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Linear.smul_comp, Linear.comp_smul]
  choose c hc using fun s t => hend (e s ≫ p t)
  have hδ : ∀ s t, c s t = if s = t then 1 else 0 := by
    intro s t
    have h' : ∑ t, c s t • e t = e s := by
      conv_rhs => rw [← Category.comp_id (e s), ← hp, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun t _ => by
        rw [← Category.assoc, hc, Linear.smul_comp, Category.id_comp]
    have := congrArg (fun x => e.repr x t) h'
    simpa [Finsupp.single_apply] using this
  let d : Bicone fun _ : Fin (Module.finrank k (𝟙_ C ⟶ W)) => 𝟙_ C :=
    { pt := W
      π := p
      ι := fun s => e s
      ι_π := fun s t => by
        rw [hc, hδ]
        split_ifs with hst
        · subst hst
          simp
        · simp }
  exact ⟨_, d, ⟨isBilimitOfTotal d hp⟩, ⟨Iso.refl W⟩⟩

end TensorCat
