import Canon.Lemmas.Subfactor.BimoduleTensor

/-!
# Tensoring with an invertible bimodule

Let `α` be a `B`-`C`-bimodule and `β` a `C`-`B`-bimodule over a commutative ring `k` with
`α ⊗_C β ≅ B` and `β ⊗_B α ≅ C`. Then tensoring with `α` on the right is fully faithful: for
`A`-`B`-bimodules `X` and `X'` the map `f ↦ f ⊗ α` is a linear isomorphism of the morphisms
`X ⟶ X'` onto the morphisms `X ⊗_B α ⟶ X' ⊗_B α`.

## Main definitions

* `Subfactor.bimodTensor.mapIso e e'`: the isomorphism `X ⊗_B Y ≅ X' ⊗_B Y'` induced by two
  isomorphisms.
* `Subfactor.bimodTensor.cancelRightIso e X`: the isomorphism `(X ⊗_B α) ⊗_C β ≅ X`.
* `Subfactor.bimodTensor.tensorRightEquiv e e' X X'`: the isomorphism `f ↦ f ⊗ α` of the
  morphisms `X ⟶ X'` onto the morphisms `X ⊗_B α ⟶ X' ⊗_B α`.
-/

open CategoryTheory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

namespace Subfactor

variable {k : Type w} [CommRing k]

namespace bimodTensor

variable {A B C : Type u} [Ring A] [Ring B] [Ring C] [Algebra k A] [Algebra k B] [Algebra k C]

/-- The isomorphism `X ⊗_B Y ≅ X' ⊗_B Y'` induced by isomorphisms of bimodules `X ≅ X'` and
`Y ≅ Y'`. -/
def mapIso {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} {Y Y' : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)}
    (e : X ≅ X') (e' : Y ≅ Y') : bimodTensor X Y ≅ bimodTensor X' Y' where
  hom := map e.hom e'.hom
  inv := map e.inv e'.inv
  hom_inv_id := by rw [map_comp, e.hom_inv_id, e'.hom_inv_id, map_id]
  inv_hom_id := by rw [map_comp, e.inv_hom_id, e'.inv_hom_id, map_id]

section Invertible

variable {α : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)} {β : ModuleCat.{u} (C ⊗[k] Bᵐᵒᵖ)}

/-- The isomorphism `(X ⊗_B α) ⊗_C β ≅ X` that an isomorphism `α ⊗_C β ≅ B` induces. -/
def cancelRightIso (e : bimodTensor α β ≅ regularBimod k B) (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    bimodTensor (bimodTensor X α) β ≅ X :=
  assocIso X α β ≪≫ mapIso (Iso.refl X) e ≪≫ rightUnitorIso X

/-- The isomorphism `(X ⊗_B α) ⊗_C β ≅ X` is natural in `X`. -/
theorem cancelRightIso_naturality (e : bimodTensor α β ≅ regularBimod k B)
    {X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)} (f : X ⟶ X') :
    map (map f (𝟙 α)) (𝟙 β) ≫ (cancelRightIso e X').hom = (cancelRightIso e X).hom ≫ f := by
  have h1 : map f (map (𝟙 α) (𝟙 β)) ≫ map (𝟙 X') e.hom = map (𝟙 X) e.hom ≫
      map f (𝟙 (regularBimod k B)) := by
    rw [map_comp, map_comp, map_id, Category.comp_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
  show map (map f (𝟙 α)) (𝟙 β) ≫ assocHom X' α β ≫ map (𝟙 X') e.hom ≫ rightUnitorHom X' =
    (assocHom X α β ≫ map (𝟙 X) e.hom ≫ rightUnitorHom X) ≫ f
  rw [← Category.assoc, assocHom_naturality, Category.assoc, ← Category.assoc (map f _), h1,
    Category.assoc, rightUnitorHom_naturality, Category.assoc, Category.assoc]

/-- Tensoring with a bimodule `α` that has a right inverse is faithful. -/
theorem map_id_right_injective (e : bimodTensor α β ≅ regularBimod k B)
    (X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    Function.Injective fun f : X ⟶ X' => map f (𝟙 α) := by
  intro f f' h
  have h1 := cancelRightIso_naturality e f
  have h2 := cancelRightIso_naturality e f'
  have h3 : map f (𝟙 α) = map f' (𝟙 α) := h
  rw [h3] at h1
  exact (cancel_epi (cancelRightIso e X).hom).1 (h1.symm.trans h2)

/-- The map `f ↦ f ⊗ α` on morphisms of bimodules, as a linear map. -/
def tensorRightₗ (α : ModuleCat.{u} (B ⊗[k] Cᵐᵒᵖ)) (X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    (X ⟶ X') →ₗ[k] (bimodTensor X α ⟶ bimodTensor X' α) where
  toFun f := map f (𝟙 α)
  map_add' f f' := map_add_left f f' (𝟙 α)
  map_smul' c f := by
    rw [RingHom.id_apply]
    exact map_smul_left c f (𝟙 α)

/-- **Tensoring with an invertible bimodule is fully faithful.** For a `B`-`C`-bimodule `α` and a
`C`-`B`-bimodule `β` with `α ⊗_C β ≅ B` and `β ⊗_B α ≅ C`, the map `f ↦ f ⊗ α` is a linear
isomorphism of the morphisms `X ⟶ X'` of `A`-`B`-bimodules onto the morphisms
`X ⊗_B α ⟶ X' ⊗_B α` of `A`-`C`-bimodules. -/
noncomputable def tensorRightEquiv (e : bimodTensor α β ≅ regularBimod k B)
    (e' : bimodTensor β α ≅ regularBimod k C) (X X' : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    (X ⟶ X') ≃ₗ[k] (bimodTensor X α ⟶ bimodTensor X' α) :=
  LinearEquiv.ofBijective (tensorRightₗ α X X')
    ⟨map_id_right_injective e X X', fun g => by
      refine ⟨(cancelRightIso e X).inv ≫ map g (𝟙 β) ≫ (cancelRightIso e X').hom, ?_⟩
      apply map_id_right_injective e' (bimodTensor X α) (bimodTensor X' α)
      have h := cancelRightIso_naturality e
        ((cancelRightIso e X).inv ≫ map g (𝟙 β) ≫ (cancelRightIso e X').hom)
      rw [Iso.hom_inv_id_assoc] at h
      exact (cancel_mono (cancelRightIso e X').hom).1 h⟩

/-- For an invertible `B`-`B`-bimodule `α` that commutes with a `B`-`B`-bimodule `G`, that is
with `α ⊗_B G ≅ G ⊗_B α`, the morphisms `(X ⊗_B α) ⊗_B G ⟶ X ⊗_B α` correspond to the morphisms
`X ⊗_B G ⟶ X`. -/
noncomputable def homTensorCommEquiv {α β G : ModuleCat.{u} (B ⊗[k] Bᵐᵒᵖ)}
    (e : bimodTensor α β ≅ regularBimod k B) (e' : bimodTensor β α ≅ regularBimod k B)
    (c : bimodTensor α G ≅ bimodTensor G α) (X : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ)) :
    (bimodTensor (bimodTensor X α) G ⟶ bimodTensor X α) ≃ₗ[k] (bimodTensor X G ⟶ X) :=
  (Linear.homCongr k (assocIso X α G ≪≫ mapIso (Iso.refl X) c ≪≫ (assocIso X G α).symm)
    (Iso.refl (bimodTensor X α))).trans (tensorRightEquiv e e' (bimodTensor X G) X).symm

end Invertible

end bimodTensor

end Subfactor
