/-
Re-bracketing of a triple Deligne tensor product of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.Dual.DenseMonoidalFunctor
import Canon.Lemmas.TensorCat.Dual.ProductAssociativeEquivalence
import Canon.Lemmas.TensorCat.Dual.ProductMonoidal
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.TC.Product

/-!
# Associativity of the product of finite tensor categories

Let `T₁₂`, `T₂₃` and `T` present finite tensor categories `E₁₂`, `E₂₃` and `W` as the Deligne
tensor products `C₁ ⊠ C₂`, `C₂ ⊠ C₃` and `C₁ ⊠ E₂₃`. Then `W` is also presented as `E₁₂ ⊠ C₃`,
by a presentation that is identified with `T` by the associativity constraint of the Deligne
tensor product (`FinTensorCat.Product.exists_isAssociative`).

The proof takes any Deligne tensor product `P'` of `E₁₂` and `C₃`, with its monoidal
structure; the equivalence `Φ : P' ⥤ W` of
`IsDeligneTensorProduct.exists_equivalence_associator` is monoidal because it is so on the
objects `(c₁ ⊠ c₂) ⊠ c₃` (`IsRexDense.exists_coreMonoidal`), and the presentation is the
composite of `E₁₂ × C₃ ⥤ P'` with `Φ`.

* `prodAssociatorMonoidal`, `μ_prodAssociator_comp`, `ε_prodAssociator_comp`: the associator
  functor `(C × D) × E ⥤ C × (D × E)` of product categories is monoidal, with identities as
  its structure morphisms.
* `FinTensorCat.Product.exists_isAssociative`: the re-bracketed presentation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Associator

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
variable (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]
variable (E : Type u₃) [Category.{v₃} E] [MonoidalCategory E]

/-- The associator functor `(C × D) × E ⥤ C × (D × E)` of product categories is monoidal for
the componentwise tensor products, with identities as its structure morphisms. -/
@[reducible] def prodAssociatorMonoidal : (prod.associator C D E).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z =>
        show 𝟙 ((prod.associator C D E).obj X ⊗ (prod.associator C D E).obj Y) ▷
              (prod.associator C D E).obj Z ≫
            𝟙 (((prod.associator C D E).obj X ⊗ (prod.associator C D E).obj Y) ⊗
              (prod.associator C D E).obj Z) ≫
            (α_ ((prod.associator C D E).obj X) ((prod.associator C D E).obj Y)
              ((prod.associator C D E).obj Z)).hom =
          (α_ ((prod.associator C D E).obj X) ((prod.associator C D E).obj Y)
              ((prod.associator C D E).obj Z)).hom ≫
            (prod.associator C D E).obj X ◁
              𝟙 ((prod.associator C D E).obj Y ⊗ (prod.associator C D E).obj Z) ≫
            𝟙 ((prod.associator C D E).obj X ⊗
              ((prod.associator C D E).obj Y ⊗ (prod.associator C D E).obj Z)) by
          rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp,
            Category.id_comp, Category.comp_id]
      left_unitality := fun X =>
        show (λ_ ((prod.associator C D E).obj X)).hom =
          𝟙 (𝟙_ (C × D × E)) ▷ (prod.associator C D E).obj X ≫
            𝟙 (𝟙_ (C × D × E) ⊗ (prod.associator C D E).obj X) ≫
            (λ_ ((prod.associator C D E).obj X)).hom by
          rw [id_whiskerRight, Category.id_comp, Category.id_comp]
      right_unitality := fun X =>
        show (ρ_ ((prod.associator C D E).obj X)).hom =
          (prod.associator C D E).obj X ◁ 𝟙 (𝟙_ (C × D × E)) ≫
            𝟙 ((prod.associator C D E).obj X ⊗ 𝟙_ (C × D × E)) ≫
            (ρ_ ((prod.associator C D E).obj X)).hom by
          rw [whiskerLeft_id, Category.id_comp, Category.id_comp] }

attribute [local instance] prodAssociatorMonoidal

variable {C D E} {W : Type*} [Category W] [MonoidalCategory W]

/-- The tensorator of a monoidal functor precomposed with the associator functor of product
categories is the tensorator of the functor. -/
theorem μ_prodAssociator_comp (G : C × D × E ⥤ W) [G.Monoidal] (X Y : (C × D) × E) :
    μ (prod.associator C D E ⋙ G) X Y =
      μ G ((prod.associator C D E).obj X) ((prod.associator C D E).obj Y) := by
  rw [comp_μ]
  change μ G _ _ ≫ G.map (𝟙 ((prod.associator C D E).obj X ⊗ (prod.associator C D E).obj Y)) =
    μ G _ _
  rw [G.map_id, Category.comp_id]

/-- The unit morphism of a monoidal functor precomposed with the associator functor of
product categories is the unit morphism of the functor. -/
theorem ε_prodAssociator_comp (G : C × D × E ⥤ W) [G.Monoidal] :
    ε (prod.associator C D E ⋙ G) = ε G := by
  rw [comp_ε]
  change ε G ≫ G.map (𝟙 (𝟙_ (C × D × E))) = ε G
  rw [G.map_id, Category.comp_id]

end Associator

namespace FinTensorCat.Product

attribute [local instance] prodAssociatorMonoidal

variable {k : Type w} [Field k] {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, w, w + 1} k}

/-- Let `T₁₂`, `T₂₃` and `T` present `E₁₂`, `E₂₃` and `W` as the products `C₁ ⊠ C₂`,
`C₂ ⊠ C₃` and `C₁ ⊠ E₂₃` of finite tensor categories. Then `W` has a presentation as the
product `E₁₂ ⊠ C₃` that is identified with `T` by the associativity constraint of the
Deligne tensor product. -/
theorem exists_isAssociative (T₁₂ : Product C₁ C₂ E₁₂) (T₂₃ : Product C₂ C₃ E₂₃)
    (T : Product C₁ E₂₃ W) : ∃ T' : Product E₁₂ C₃ W, IsAssociative T₁₂ T₂₃ T T' := by
  obtain ⟨P', _, _, _, T'', hP', hT''⟩ :=
    IsFiniteAbelian.exists_isDeligneTensorProduct (k := k) E₁₂.carrier C₃.carrier
  obtain ⟨_, _, hP't⟩ := hT''.exists_monoidalCategory E₁₂.tensor_bilinear C₃.tensor_bilinear
  obtain ⟨Φ, hΦe, hΦ, ⟨ι⟩⟩ := T₁₂.isDeligneTensorProduct.exists_equivalence_associator
    T₂₃.isDeligneTensorProduct (isDeligneTensorProduct_curry_uncurry hT'')
    T.isDeligneTensorProduct
  have hU : IsRexDense k (T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'') := by
    have := T₁₂.isDeligneTensorProduct.isRexDense
    rw [Functor.uncurry_obj_curry_obj] at this
    exact hT''.isRexDense_left this
  obtain ⟨c, hc₁, hc₂⟩ := hU.exists_coreMonoidal W.isFiniteAbelian.abelian hP't
    W.tensor_bilinear hΦ ι
  let mΦ : Φ.Monoidal := c.toMonoidal
  let e : T'' ⋙ (Functor.whiskeringRight C₃.carrier P' W.carrier).obj Φ ≅
      Functor.curry.obj (Functor.uncurry.obj T'' ⋙ Φ) :=
    NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _))
  have hD : IsDeligneTensorProduct k (Functor.curry.obj (Functor.uncurry.obj T'' ⋙ Φ)) :=
    (hT''.postcomp_of_isEquivalence Φ hΦ).of_iso e
  refine ⟨{ functor := Functor.uncurry.obj T'' ⋙ Φ
            monoidal := inferInstance
            isDeligneTensorProduct := hD },
    fun c₁ c₂ c₃ => (ι.app ((c₁, c₂), c₃)).symm, ?_, ?_, ?_⟩
  · intro c₁ c₁' c₂ c₂' c₃ c₃' f₁ f₂ f₃
    exact ι.inv.naturality (Prod.mkHom (Prod.mkHom f₁ f₂) f₃)
  · intro c₁ c₁' c₂ c₂' c₃ c₃'
    have h := hc₁ ((c₁, c₂), c₃) ((c₁', c₂'), c₃')
    have hA : μ (prod.associator C₁.carrier C₂.carrier C₃.carrier ⋙
          (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor) ((c₁, c₂), c₃) ((c₁', c₂'), c₃') =
        μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
          T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) := by
      rw [μ_prodAssociator_comp, comp_μ]
      rfl
    have hB : μ (Functor.uncurry.obj T'' ⋙ Φ) (T₁₂.functor.obj (c₁, c₂), c₃)
          (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
        (Functor.uncurry.obj T'' ⋙ Φ).map
          (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃'))) =
        (c.μIso ((T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'').obj ((c₁, c₂), c₃))
          ((T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'').obj
            ((c₁', c₂'), c₃'))).hom ≫
          Φ.map (μ (T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'') ((c₁, c₂), c₃)
            ((c₁', c₂'), c₃')) := by
      rw [comp_μ, comp_μ, Φ.map_comp, Category.assoc]
      rfl
    change μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
        T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
          ι.inv.app (((c₁, c₂), c₃) ⊗ ((c₁', c₂'), c₃')) =
      (ι.inv.app ((c₁, c₂), c₃) ⊗ₘ ι.inv.app ((c₁', c₂'), c₃')) ≫
        μ (Functor.uncurry.obj T'' ⋙ Φ) (T₁₂.functor.obj (c₁, c₂), c₃)
            (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
          (Functor.uncurry.obj T'' ⋙ Φ).map
            (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃')))
    have key : μ (prod.associator C₁.carrier C₂.carrier C₃.carrier ⋙
          (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor) ((c₁, c₂), c₃) ((c₁', c₂'), c₃') ≫
        ι.inv.app (((c₁, c₂), c₃) ⊗ ((c₁', c₂'), c₃')) =
        (ι.inv.app ((c₁, c₂), c₃) ⊗ₘ ι.inv.app ((c₁', c₂'), c₃')) ≫
          (c.μIso ((T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'').obj
              ((c₁, c₂), c₃))
            ((T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'').obj
              ((c₁', c₂'), c₃'))).hom ≫
          Φ.map (μ (T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'') ((c₁, c₂), c₃)
            ((c₁', c₂'), c₃')) := by
      rw [← cancel_mono (ι.hom.app (((c₁, c₂), c₃) ⊗ ((c₁', c₂'), c₃'))),
        ← cancel_epi (ι.hom.app ((c₁, c₂), c₃) ⊗ₘ ι.hom.app ((c₁', c₂'), c₃'))]
      simp only [Category.assoc]
      rw [h, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app, Iso.hom_inv_id_app,
        id_tensorHom_id, Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]
    rw [hB, ← key, hA]
    exact (Category.assoc _ _ _).symm
  · have hA : ε (prod.associator C₁.carrier C₂.carrier C₃.carrier ⋙
          (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor) =
        ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) := by
      rw [ε_prodAssociator_comp, comp_ε]
      rfl
    have hB : ε (Functor.uncurry.obj T'' ⋙ Φ) ≫ (Functor.uncurry.obj T'' ⋙ Φ).map
          (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier))) =
        c.εIso.hom ≫ Φ.map (ε (T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'')) := by
      rw [comp_ε, comp_ε, Φ.map_comp, Category.assoc]
      rfl
    change ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) ≫
        ι.inv.app (𝟙_ ((C₁.carrier × C₂.carrier) × C₃.carrier)) =
      ε (Functor.uncurry.obj T'' ⋙ Φ) ≫ (Functor.uncurry.obj T'' ⋙ Φ).map
        (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier)))
    have key : ε (prod.associator C₁.carrier C₂.carrier C₃.carrier ⋙
          (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor) ≫
        ι.inv.app (𝟙_ ((C₁.carrier × C₂.carrier) × C₃.carrier)) =
        c.εIso.hom ≫ Φ.map (ε (T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ Functor.uncurry.obj T'')) := by
      rw [← cancel_mono (ι.hom.app (𝟙_ ((C₁.carrier × C₂.carrier) × C₃.carrier)))]
      simp only [Category.assoc]
      rw [hc₂, Iso.inv_hom_id_app, Category.comp_id]
    rw [hB, ← key, hA]
    exact (Category.assoc _ _ _).symm

end FinTensorCat.Product

end TensorCat
