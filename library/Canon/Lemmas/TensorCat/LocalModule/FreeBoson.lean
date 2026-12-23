import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.TensorCat.Centralizer.Subcategory

/-!
# Free local modules on invertible bosons

Let `A` be a commutative algebra in a braided monoidal category.  An object `X` that
centralizes `A`, with `X ⊗ X ≅ 𝟙` and with identity braiding with itself, gives a local module
of the same kind: the free module `X ⊗ A` has tensor square the unit local module and identity
braiding with itself, because the free module functor on the centralizer of `A` is braided
monoidal.  Such objects are carried back along braided monoidal equivalences.

## Main results

* `TensorCat.exists_boson_of_equivalence`: a braided monoidal equivalence reflects objects with
  tensor square the unit object, not isomorphic to the unit object, whose braiding with
  themselves is the identity.
* `TensorCat.LocalMod.exists_boson_of_centralize`: the free local module on such an object `X`
  of the centralizer of `A` is such an object, when no non-zero morphism goes from `X` to `A`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

universe u u₁

section Transport

variable {Z : Type u} [Category.{0} Z] [MonoidalCategory Z] [BraidedCategory Z]
  {W : Type u₁} [Category.{0} W] [MonoidalCategory W] [BraidedCategory W]

/-- A braided monoidal equivalence reflects invertible bosons other than the unit object: if
the target has an object `Y'` with `Y' ⊗ Y' ≅ 𝟙`, not isomorphic to the unit object, whose
braiding with itself is the identity, then so has the source. -/
theorem exists_boson_of_equivalence (H : Z ⥤ W) [H.Braided] [H.IsEquivalence] (Y' : W)
    (h₁ : Nonempty (Y' ⊗ Y' ≅ 𝟙_ W)) (h₂ : IsEmpty (Y' ≅ 𝟙_ W))
    (h₃ : (β_ Y' Y').hom = 𝟙 (Y' ⊗ Y')) :
    ∃ Y : Z, Nonempty (Y ⊗ Y ≅ 𝟙_ Z) ∧ IsEmpty (Y ≅ 𝟙_ Z) ∧ (β_ Y Y).hom = 𝟙 (Y ⊗ Y) := by
  obtain ⟨t⟩ := h₁
  let c : H.obj (H.objPreimage Y') ≅ Y' := H.objObjPreimageIso Y'
  refine ⟨H.objPreimage Y', ⟨H.preimageIso ((Functor.Monoidal.μIso H _ _).symm ≪≫
    (c ⊗ᵢ c) ≪≫ t ≪≫ Functor.Monoidal.εIso H)⟩, ⟨fun i => h₂.false
      (c.symm ≪≫ H.mapIso i ≪≫ (Functor.Monoidal.εIso H).symm)⟩, H.map_injective ?_⟩
  have hb : (β_ (H.obj (H.objPreimage Y')) (H.obj (H.objPreimage Y'))).hom = 𝟙 _ := by
    have hn := BraidedCategory.braiding_naturality c.hom c.hom
    rw [h₃, Category.comp_id] at hn
    rw [← cancel_mono (c.hom ⊗ₘ c.hom), Category.id_comp]
    exact hn.symm
  rw [← cancel_epi (Functor.LaxMonoidal.μ H (H.objPreimage Y') (H.objPreimage Y')),
    Functor.Braided.braided (F := H), hb, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.comp_id]

end Transport

section Free

variable {P : Type u} [Category.{0} P] [Preadditive P] [MonoidalCategory P] [BraidedCategory P]
  [MonoidalPreadditive P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : P} [MonObj A] [IsCommMonObj A]

/-- The free local module on an invertible boson is an invertible boson: if the object `X`
centralizes the commutative algebra `A`, `X ⊗ X ≅ 𝟙` and the braiding of `X` with itself is the
identity, then the free module `X ⊗ A` is a local module with tensor square the unit local
module and with identity braiding with itself.  If moreover no non-zero morphism goes from `X`
to `A` and the unit local module is not zero, the free module is not isomorphic to the unit
local module. -/
theorem LocalMod.exists_boson_of_centralize (hA : 𝟙 (𝟙_ (LocalMod A)) ≠ 0) (X : P)
    (hX : Centralize X A) (e : X ⊗ X ≅ 𝟙_ P) (hβ : (β_ X X).hom = 𝟙 (X ⊗ X))
    (h0 : ∀ g : X ⟶ A, g = 0) :
    ∃ Y : LocalMod A, Nonempty (Y ⊗ Y ≅ 𝟙_ (LocalMod A)) ∧ IsEmpty (Y ≅ 𝟙_ (LocalMod A)) ∧
      (β_ Y Y).hom = 𝟙 (Y ⊗ Y) := by
  let Q : ObjectProperty P := fun Y => Y = A
  let G : (centralizer Q).FullSubcategory ⥤ P := (centralizer Q).ι
  have hG : ∀ d, Centralize (G.obj d) A := fun d => d.property A rfl
  let d : (centralizer Q).FullSubcategory := ⟨X, fun Y hY => by rw [show Y = A from hY]; exact hX⟩
  let ed : d ⊗ d ≅ 𝟙_ (centralizer Q).FullSubcategory :=
    (centralizer Q).fullyFaithfulι.preimageIso e
  refine ⟨(LocalMod.freeFunctor G hG).obj d,
    ⟨Functor.Monoidal.μIso (LocalMod.freeFunctor G hG) d d ≪≫
      (LocalMod.freeFunctor G hG).mapIso ed ≪≫
      (Functor.Monoidal.εIso (LocalMod.freeFunctor G hG)).symm⟩, ⟨fun i => hA ?_⟩, ?_⟩
  · have hi : i.hom = 0 := LocalMod.freeFunctor_hom_ext G hG (by
      have h1 : LocalMod.freeFunctorGen G hG d ≫ i.hom.1 = 0 := h0 _
      rw [h1]
      exact comp_zero.symm)
    rw [← i.inv_hom_id, hi, comp_zero]
  · have hd : (β_ d d).hom = 𝟙 (d ⊗ d) := (centralizer Q).ι.map_injective hβ
    have hb := Functor.Braided.braided (F := LocalMod.freeFunctor G hG) d d
    rw [hd, CategoryTheory.Functor.map_id, Category.comp_id] at hb
    calc (β_ ((LocalMod.freeFunctor G hG).obj d) ((LocalMod.freeFunctor G hG).obj d)).hom
        = (β_ ((LocalMod.freeFunctor G hG).obj d) ((LocalMod.freeFunctor G hG).obj d)).hom ≫
            Functor.LaxMonoidal.μ (LocalMod.freeFunctor G hG) d d ≫
            Functor.OplaxMonoidal.δ (LocalMod.freeFunctor G hG) d d := by
          rw [Functor.Monoidal.μ_δ, Category.comp_id]
      _ = Functor.LaxMonoidal.μ (LocalMod.freeFunctor G hG) d d ≫
            Functor.OplaxMonoidal.δ (LocalMod.freeFunctor G hG) d d := by
          rw [← Category.assoc, ← hb]
      _ = 𝟙 _ := Functor.Monoidal.μ_δ _ _ _

end Free

end TensorCat
