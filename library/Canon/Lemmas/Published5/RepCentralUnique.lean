/-
The uniqueness of the central functor from the representations of a group to the equivariant
objects.
-/
import Canon.Lemmas.Published5.RepCentral
import Canon.Lemmas.Published5.RepEmbeddingHom
import Canon.Published5.RepCentralFunctor

/-!
# The values of the central functor from the representations of a group

The equivariant object `V ⊗ 𝟙` with the half-braiding that exchanges the vectors of `V` with the
other objects is unique up to an isomorphism that respects the vectors.

* `Published5.IsRepCentralFunctor.exists_iso_obj`: this isomorphism.
-/

noncomputable section

namespace Published5

open CategoryTheory MonoidalCategory Limits TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v u

section Aux

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- When half-braidings of `A` and `A'` exchange `a : 𝟙 ⟶ A` and `a' : 𝟙 ⟶ A'` with `U`, a morphism
from `A` to `A'` that takes `a` to `a'` commutes with them after `a`. -/
theorem whiskerRight_halfBraiding_comp {A A' U : C} {a : 𝟙_ C ⟶ A} {a' : 𝟙_ C ⟶ A'} {f : A ⟶ A'}
    {b : A ⊗ U ⟶ U ⊗ A} {b' : A' ⊗ U ⟶ U ⊗ A'} (hf : a ≫ f = a')
    (hb : a ▷ U ≫ b = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ a)
    (hb' : a' ▷ U ≫ b' = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ a') :
    a ▷ U ≫ f ▷ U ≫ b' = a ▷ U ≫ b ≫ U ◁ f := by
  rw [← comp_whiskerRight_assoc, hf, hb', reassoc_of% hb, ← whiskerLeft_comp, hf]

/-- Morphisms `i`, `j` and `l` that take given morphisms from the unit object to given ones commute
with the tensor products `m` and `m'` after these. -/
theorem tensorHom_comp_of_iso {A A' B B' D D' : C} {a : 𝟙_ C ⟶ A} {a' : 𝟙_ C ⟶ A'} {b : 𝟙_ C ⟶ B}
    {b' : 𝟙_ C ⟶ B'} {i : A ⟶ A'} {j : B ⟶ B'} {m : A ⊗ B ⟶ D} {m' : A' ⊗ B' ⟶ D'} {l : D ⟶ D'}
    (hi : a ≫ i = a') (hj : b ≫ j = b')
    (hl : ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b) ≫ m) ≫ l = (λ_ (𝟙_ C)).inv ≫ (a' ⊗ₘ b') ≫ m') :
    (a ⊗ₘ b) ≫ m ≫ l = (a ⊗ₘ b) ≫ (i ▷ B ≫ A' ◁ j) ≫ m' := by
  rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom_assoc, hi, hj,
    ← cancel_epi (λ_ (𝟙_ C)).inv, ← hl, Category.assoc, Category.assoc]

end Aux

variable {k : Type w} [Field k] {G : Type w} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] {T : GroupAction G C}
  {Φ Φ' : CentralFunctor (Rep.FinDim k G) (Equivariant T)}
  {e : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
  {e' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k]
    (𝟙_ C ⟶ ((Φ'.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}

/-- Two central functors `V ↦ V ⊗ 𝟙` have isomorphic values, by an isomorphism that respects the
vectors. -/
theorem IsRepCentralFunctor.exists_iso_obj (h : IsRepCentralFunctor Φ e)
    (h' : IsRepCentralFunctor Φ' e') (V : Rep.FinDim k G) :
    ∃ i : Φ.toFunctor.obj V ≅ Φ'.toFunctor.obj V, ∀ x, e V x ≫ i.hom.f.1 = e' V x := by
  obtain ⟨f, hf⟩ := (h.isRepEmbeddingVia.2.1 V _).2 (e' V)
  obtain ⟨f', hf'⟩ := (h'.isRepEmbeddingVia.2.1 V _).2 (e V)
  replace hf (x) : e V x ≫ f = e' V x := LinearMap.congr_fun hf x
  replace hf' (x) : e' V x ≫ f' = e V x := LinearMap.congr_fun hf' x
  let i : ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj ≅
      ((Φ'.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj :=
    { hom := f
      inv := f'
      hom_inv_id := (h.isRepEmbeddingVia.2.1 V _).1 (LinearMap.ext fun x => by
        change e V x ≫ f ≫ f' = e V x ≫ 𝟙 _
        rw [reassoc_of% hf x, hf', Category.comp_id])
      inv_hom_id := (h'.isRepEmbeddingVia.2.1 V _).1 (LinearMap.ext fun x => by
        change e' V x ≫ f' ≫ f = e' V x ≫ 𝟙 _
        rw [reassoc_of% hf' x, hf, Category.comp_id]) }
  have hi : Equivariant.IsHom ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V)
      ((Φ'.toFunctor ⋙ Center.forget (Equivariant T)).obj V) i.hom := fun g => by
    rw [← cancel_epi (((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).u g).inv,
      Iso.inv_hom_id_assoc]
    refine (h.isRepEmbeddingVia.2.1 V _).1 (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ : ∃ y, V.obj.ρ g y = x := ⟨V.obj.ρ g⁻¹ x, by
      rw [← Module.End.mul_apply, ← map_mul]
      simp⟩
    change e V _ ≫ _ ≫ _ = e V _ ≫ f
    rw [hf, ← h.isRepEmbeddingVia.2.2.1, ← h'.isRepEmbeddingVia.2.2.1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc]
    exact congrArg (fun t => _ ≫ (T.F g).map t ≫ _) (hf x)
  refine ⟨centerIsoMk (Equivariant.isoMk i hi) fun Y => Equivariant.hom_ext
    (((isUnitMultiple h.isRepEmbeddingVia V).map_hom_ext (tensorRight Y.obj)) fun x => ?_), hf⟩
  exact whiskerRight_halfBraiding_comp (hf x) (h.whiskerRight_halfBraiding V x Y)
    (h'.whiskerRight_halfBraiding V x Y)

end Published5

end
