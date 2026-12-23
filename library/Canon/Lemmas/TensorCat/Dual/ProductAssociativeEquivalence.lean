/-
The Deligne tensor product of finite linear abelian categories is associative.
-/
import Canon.Lemmas.TensorCat.Dual.DenseComp
import Canon.Lemmas.TensorCat.Dual.RexParameter
import Mathlib.CategoryTheory.Products.Associator

/-!
# Associativity of the Deligne tensor product

Let `M₁`, `M₂`, `M₃` be finite linear abelian categories over a field `k`, with Deligne
tensor products `T₁₂ : M₁ × M₂ ⥤ P₁₂` and `T₂₃ : M₂ × M₃ ⥤ P₂₃`, and let
`T' : P₁₂ × M₃ ⥤ Q'` and `T : M₁ × P₂₃ ⥤ Q` be Deligne tensor products. Then `Q'` and `Q`
are equivalent, by a right exact linear equivalence `Φ` with isomorphisms
`Φ ((m₁ ⊠ m₂) ⊠ m₃) ≅ m₁ ⊠ (m₂ ⊠ m₃)` natural in the three variables
(`IsDeligneTensorProduct.exists_equivalence_associator`).

* `IsRexDense.equivalence_comp`: a dense functor precomposed with an equivalence is dense.
* `IsDeligneTensorProduct.exists_comp_iso`: a right exact bilinear functor factors through a
  Deligne tensor product.
* `IsDeligneTensorProduct.isRightExactLinear_curry_associator` and the three statements
  after it: the functors `m₁ ⊠ (m₂ ⊠ m₃)` and `(m₁ ⊠ m₂) ⊠ m₃` of three variables are right
  exact linear in each variable.
* `IsDeligneTensorProduct.exists_functor_iso_prod_left`,
  `IsDeligneTensorProduct.exists_functor_iso_prod_right`: a functor of three variables that is
  right exact linear in each of them factors through an iterated Deligne tensor product, for
  either bracketing.

The equivalence and its inverse are the two factorizations of the functors
`m₁ ⊠ (m₂ ⊠ m₃)` and `(m₁ ⊠ m₂) ⊠ m₃`; their composites are isomorphic to the identity
functors because they are so on the generating objects.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits

universe w v v₁ u₁ v₂ u₂ u

section Dense

variable {k : Type w} [Field k]
variable {X : Type u₁} [Category.{v₁} X] {X' : Type u₂} [Category.{v₂} X']
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A functor dense for right exact functors stays so after precomposition with an
equivalence of categories. -/
theorem IsRexDense.equivalence_comp {U : X ⥤ P} (hU : IsRexDense k U) (e : X' ≌ X) :
    IsRexDense k (e.functor ⋙ U) := by
  refine ⟨fun p => ?_, fun L _ _ _ F G hF hG τ => ?_⟩
  · obtain ⟨x, π, hπ⟩ := hU.1 p
    exact ⟨e.inverse.obj x, U.map (e.counit.app x) ≫ π, epi_comp _ _⟩
  · let τ' : U ⋙ F ⟶ U ⋙ G :=
      { app := fun x => F.map (U.map (e.counitInv.app x)) ≫ τ.app (e.inverse.obj x) ≫
          G.map (U.map (e.counit.app x))
        naturality := fun x y f => by
          have h₁ := τ.naturality (e.inverse.map f)
          have h₂ := e.counitInv.naturality f
          have h₃ := e.counit.naturality f
          simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
            Category.assoc] at h₁ h₂ h₃ ⊢
          rw [← F.map_comp_assoc, ← U.map_comp, h₂, U.map_comp, F.map_comp_assoc,
            reassoc_of% h₁, ← G.map_comp, ← U.map_comp, h₃, U.map_comp, G.map_comp] }
    obtain ⟨γ, hγ⟩ := hU.2 L F G hF hG τ'
    refine ⟨γ, fun x' => ?_⟩
    have h₁ := τ.naturality (e.unit.app x')
    simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at h₁
    change γ.app (U.obj (e.functor.obj x')) = τ.app x'
    rw [hγ]
    change F.map (U.map (e.counitInv.app (e.functor.obj x'))) ≫
      τ.app (e.inverse.obj (e.functor.obj x')) ≫
        G.map (U.map (e.counit.app (e.functor.obj x'))) = τ.app x'
    rw [Equivalence.counitInv_app_functor, reassoc_of% h₁, ← G.map_comp, ← U.map_comp,
      Equivalence.functor_unit_comp, U.map_id, G.map_id, Category.comp_id]

end Dense

section Descent

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The universal property of the Deligne tensor product on objects: a right exact bilinear
functor `G : M × N → L` to a linear abelian category is isomorphic to the composite of the
universal functor with a right exact linear functor `P ⥤ L`. -/
theorem IsDeligneTensorProduct.exists_comp_iso {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {G : M ⥤ N ⥤ L}
    (hG : IsRightExactBilinear k G) :
    ∃ Φ : P ⥤ L, IsRightExactLinear k Φ ∧
      Nonempty (T ⋙ (Functor.whiskeringRight N P L).obj Φ ≅ G) := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  have := hT.isEquivalence L
  let Ψ := postcompBilinear k L T hT.isRightExactBilinear
  exact ⟨(Ψ.objPreimage ⟨G, hG⟩).obj, (Ψ.objPreimage ⟨G, hG⟩).property,
    ⟨(rightExactBilinear k M N L).ι.mapIso (Ψ.objObjPreimageIso ⟨G, hG⟩)⟩⟩

end Descent

section Trilinear

variable {k : Type w} [Field k]
variable {M₁ : Type u} [Category.{v} M₁] [Preadditive M₁] [Linear k M₁]
variable {M₂ : Type u} [Category.{v} M₂] [Preadditive M₂] [Linear k M₂]
variable {M₃ : Type u} [Category.{v} M₃] [Preadditive M₃] [Linear k M₃]
variable {P₁₂ : Type u} [Category.{v} P₁₂] [Preadditive P₁₂] [Linear k P₁₂]
variable {P₂₃ : Type u} [Category.{v} P₂₃] [Preadditive P₂₃] [Linear k P₂₃]
variable {Q' : Type u} [Category.{v} Q'] [Preadditive Q'] [Linear k Q']
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
variable {T₁₂ : M₁ × M₂ ⥤ P₁₂} {T₂₃ : M₂ × M₃ ⥤ P₂₃} {T' : P₁₂ × M₃ ⥤ Q'} {T : M₁ × P₂₃ ⥤ Q}

/-- The functor `((m₁, m₂), m₃) ↦ m₁ ⊠ (m₂ ⊠ m₃)` into an iterated Deligne tensor product
is right exact linear in `m₃`. -/
theorem IsDeligneTensorProduct.isRightExactLinear_curry_associator
    (h₂₃ : IsDeligneTensorProduct k (Functor.curry.obj T₂₃))
    (h : IsDeligneTensorProduct k (Functor.curry.obj T)) (x : M₁ × M₂) :
    IsRightExactLinear k
      ((Functor.curry.obj (prod.associator M₁ M₂ M₃ ⋙ (𝟭 M₁).prod T₂₃ ⋙ T)).obj x) :=
  IsRightExactLinear.of_iso
    (F := (Functor.curry.obj T₂₃).obj x.2 ⋙ (Functor.curry.obj T).obj x.1)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ((h₂₃.isRightExactBilinear.1 x.2).comp (h.isRightExactBilinear.1 x.1))

/-- The functor `((m₁, m₂), m₃) ↦ m₁ ⊠ (m₂ ⊠ m₃)` into an iterated Deligne tensor product
is right exact linear in `m₁` and in `m₂`. -/
theorem IsDeligneTensorProduct.isRightExactBilinear_curry_associator
    (h₂₃ : IsDeligneTensorProduct k (Functor.curry.obj T₂₃))
    (h : IsDeligneTensorProduct k (Functor.curry.obj T)) (m₃ : M₃) :
    IsRightExactBilinear k (Functor.curry.obj
      ((Functor.curry.obj (prod.associator M₁ M₂ M₃ ⋙ (𝟭 M₁).prod T₂₃ ⋙ T)).flip.obj m₃)) :=
  ⟨fun m₁ => IsRightExactLinear.of_iso
      (F := (Functor.curry.obj T₂₃).flip.obj m₃ ⋙ (Functor.curry.obj T).obj m₁)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((h₂₃.isRightExactBilinear.2 m₃).comp (h.isRightExactBilinear.1 m₁)),
    fun m₂ => IsRightExactLinear.of_iso
      (F := (Functor.curry.obj T).flip.obj (T₂₃.obj (m₂, m₃)))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans ((congrArg (fun t => T.map (Prod.mkHom f t))
          (T₂₃.map_id (m₂, m₃)).symm).trans (Category.id_comp _).symm)))
      (h.isRightExactBilinear.2 _)⟩

/-- The functor `(m₁, (m₂, m₃)) ↦ (m₁ ⊠ m₂) ⊠ m₃` into an iterated Deligne tensor product
is right exact linear in `m₂` and in `m₃`. -/
theorem IsDeligneTensorProduct.isRightExactBilinear_curry_inverseAssociator
    (h₁₂ : IsDeligneTensorProduct k (Functor.curry.obj T₁₂))
    (h' : IsDeligneTensorProduct k (Functor.curry.obj T')) (m₁ : M₁) :
    IsRightExactBilinear k (Functor.curry.obj
      ((Functor.curry.obj (prod.inverseAssociator M₁ M₂ M₃ ⋙ T₁₂.prod (𝟭 M₃) ⋙ T')).obj m₁)) :=
  ⟨fun m₂ => IsRightExactLinear.of_iso
      (F := (Functor.curry.obj T').obj (T₁₂.obj (m₁, m₂)))
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans ((congrArg (fun t => T'.map (Prod.mkHom t f))
          (T₁₂.map_id (m₁, m₂)).symm).trans (Category.id_comp _).symm)))
      (h'.isRightExactBilinear.1 _),
    fun m₃ => IsRightExactLinear.of_iso
      (F := (Functor.curry.obj T₁₂).obj m₁ ⋙ (Functor.curry.obj T').flip.obj m₃)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      ((h₁₂.isRightExactBilinear.1 m₁).comp (h'.isRightExactBilinear.2 m₃))⟩

/-- The functor `(m₁, (m₂, m₃)) ↦ (m₁ ⊠ m₂) ⊠ m₃` into an iterated Deligne tensor product
is right exact linear in `m₁`. -/
theorem IsDeligneTensorProduct.isRightExactLinear_curry_inverseAssociator
    (h₁₂ : IsDeligneTensorProduct k (Functor.curry.obj T₁₂))
    (h' : IsDeligneTensorProduct k (Functor.curry.obj T')) (x : M₂ × M₃) :
    IsRightExactLinear k ((Functor.curry.obj
      (prod.inverseAssociator M₁ M₂ M₃ ⋙ T₁₂.prod (𝟭 M₃) ⋙ T')).flip.obj x) :=
  IsRightExactLinear.of_iso
    (F := (Functor.curry.obj T₁₂).flip.obj x.1 ⋙ (Functor.curry.obj T').flip.obj x.2)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ((h₁₂.isRightExactBilinear.2 x.1).comp (h'.isRightExactBilinear.2 x.2))

end Trilinear

section Extension

variable {k : Type w} [Field k]
variable {M₁ : Type (v + 1)} [Category.{v} M₁] [Preadditive M₁] [Linear k M₁]
  [IsFiniteAbelian k M₁]
variable {M₂ : Type (v + 1)} [Category.{v} M₂] [Preadditive M₂] [Linear k M₂]
  [IsFiniteAbelian k M₂]
variable {M₃ : Type (v + 1)} [Category.{v} M₃] [Preadditive M₃] [Linear k M₃]
  [IsFiniteAbelian k M₃]
variable {P₁₂ : Type (v + 1)} [Category.{v} P₁₂] [Preadditive P₁₂] [Linear k P₁₂]
variable {P₂₃ : Type (v + 1)} [Category.{v} P₂₃] [Preadditive P₂₃] [Linear k P₂₃]
variable {Q' : Type (v + 1)} [Category.{v} Q'] [Preadditive Q'] [Linear k Q']
variable {Q : Type (v + 1)} [Category.{v} Q] [Preadditive Q] [Linear k Q]
variable {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]
variable {T₁₂ : M₁ × M₂ ⥤ P₁₂} {T₂₃ : M₂ × M₃ ⥤ P₂₃} {T' : P₁₂ × M₃ ⥤ Q'} {T : M₁ × P₂₃ ⥤ Q}

/-- Let `T₁₂ : M₁ × M₂ ⥤ P₁₂` and `T' : P₁₂ × M₃ ⥤ Q'` be Deligne tensor products. A functor
`(M₁ × M₂) × M₃ ⥤ L` to a linear abelian category that is right exact linear in each of the
three variables is isomorphic to the composite of `((m₁, m₂), m₃) ↦ (m₁ ⊠ m₂) ⊠ m₃` with a
right exact linear functor `Q' ⥤ L`. -/
theorem IsDeligneTensorProduct.exists_functor_iso_prod_left
    (h₁₂ : IsDeligneTensorProduct k (Functor.curry.obj T₁₂))
    (h' : IsDeligneTensorProduct k (Functor.curry.obj T'))
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (S : (M₁ × M₂) × M₃ ⥤ L)
    (hS : ∀ x, IsRightExactLinear k ((Functor.curry.obj S).obj x))
    (hS' : ∀ m₃,
      IsRightExactBilinear k (Functor.curry.obj ((Functor.curry.obj S).flip.obj m₃))) :
    ∃ Φ : Q' ⥤ L, IsRightExactLinear k Φ ∧
      Nonempty ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ ≅ S) := by
  obtain ⟨G, hG, ⟨e₁⟩⟩ := h₁₂.exists_bifunctor_iso_left
    (IsLocallyFinite.abelian (k := k) (C := M₃)) hL (Functor.curry.obj S) hS hS'
  rw [Functor.uncurry_obj_curry_obj] at e₁
  obtain ⟨Φ, hΦ, ⟨e₂⟩⟩ := h'.exists_comp_iso hL hG
  let a : Functor.curry.obj ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ) ≅
      T₁₂ ⋙ Functor.curry.obj T' ⋙ (Functor.whiskeringRight M₃ Q' L).obj Φ :=
    NatIso.ofComponents (fun x => NatIso.ofComponents (fun m₃ => Iso.refl _))
  exact ⟨Φ, hΦ, ⟨Functor.fullyFaithfulCurry.preimageIso
    (a ≪≫ Functor.isoWhiskerLeft T₁₂ e₂ ≪≫ e₁)⟩⟩

/-- Let `T₂₃ : M₂ × M₃ ⥤ P₂₃` and `T : M₁ × P₂₃ ⥤ Q` be Deligne tensor products. A functor
`M₁ × (M₂ × M₃) ⥤ L` to a linear abelian category that is right exact linear in each of the
three variables is isomorphic to the composite of `(m₁, (m₂, m₃)) ↦ m₁ ⊠ (m₂ ⊠ m₃)` with a
right exact linear functor `Q ⥤ L`. -/
theorem IsDeligneTensorProduct.exists_functor_iso_prod_right
    (h₂₃ : IsDeligneTensorProduct k (Functor.curry.obj T₂₃))
    (h : IsDeligneTensorProduct k (Functor.curry.obj T))
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (S : M₁ × M₂ × M₃ ⥤ L)
    (hS : ∀ m₁, IsRightExactBilinear k (Functor.curry.obj ((Functor.curry.obj S).obj m₁)))
    (hS' : ∀ x, IsRightExactLinear k ((Functor.curry.obj S).flip.obj x)) :
    ∃ Ψ : Q ⥤ L, IsRightExactLinear k Ψ ∧
      Nonempty (((𝟭 M₁).prod T₂₃ ⋙ T) ⋙ Ψ ≅ S) := by
  obtain ⟨G, hG, ⟨e₁⟩⟩ := h₂₃.exists_functor_iso_uncurry hL (Functor.curry.obj S) hS
  rw [Functor.uncurry_obj_curry_obj] at e₁
  have hG' : IsRightExactBilinear k G := by
    refine ⟨hG, fun p => ?_⟩
    refine h₂₃.isRightExactLinear_flip_obj (IsLocallyFinite.abelian (k := k) (C := M₁)) hL G hG
      (fun m₂ m₃ => ?_) p
    exact IsRightExactLinear.of_iso (((flipFunctor _ _ _).mapIso e₁).app (m₂, m₃)).symm
      (hS' (m₂, m₃))
  obtain ⟨Ψ, hΨ, ⟨e₂⟩⟩ := h.exists_comp_iso hL hG'
  let a : Functor.curry.obj (((𝟭 M₁).prod T₂₃ ⋙ T) ⋙ Ψ) ≅
      (Functor.curry.obj T ⋙ (Functor.whiskeringRight P₂₃ Q L).obj Ψ) ⋙
        (Functor.whiskeringLeft (M₂ × M₃) P₂₃ L).obj T₂₃ :=
    NatIso.ofComponents (fun m₁ => NatIso.ofComponents (fun x => Iso.refl _))
  exact ⟨Ψ, hΨ, ⟨Functor.fullyFaithfulCurry.preimageIso
    (a ≪≫ Functor.isoWhiskerRight e₂ _ ≪≫ e₁)⟩⟩

/-- The Deligne tensor product of finite linear abelian categories is associative: if
`T₁₂ : M₁ × M₂ ⥤ P₁₂`, `T₂₃ : M₂ × M₃ ⥤ P₂₃`, `T' : P₁₂ × M₃ ⥤ Q'` and `T : M₁ × P₂₃ ⥤ Q`
are Deligne tensor products, there is a right exact linear equivalence `Φ : Q' ⥤ Q` with an
isomorphism `Φ ((m₁ ⊠ m₂) ⊠ m₃) ≅ m₁ ⊠ (m₂ ⊠ m₃)` natural in the three variables. -/
theorem IsDeligneTensorProduct.exists_equivalence_associator
    (h₁₂ : IsDeligneTensorProduct k (Functor.curry.obj T₁₂))
    (h₂₃ : IsDeligneTensorProduct k (Functor.curry.obj T₂₃))
    (h' : IsDeligneTensorProduct k (Functor.curry.obj T'))
    (h : IsDeligneTensorProduct k (Functor.curry.obj T)) :
    ∃ Φ : Q' ⥤ Q, Φ.IsEquivalence ∧ IsRightExactLinear k Φ ∧
      Nonempty ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ ≅
        prod.associator M₁ M₂ M₃ ⋙ (𝟭 M₁).prod T₂₃ ⋙ T) := by
  obtain ⟨Φ, hΦ, ⟨ι⟩⟩ := h₁₂.exists_functor_iso_prod_left h' h.abelian
    (prod.associator M₁ M₂ M₃ ⋙ (𝟭 M₁).prod T₂₃ ⋙ T)
    (h₂₃.isRightExactLinear_curry_associator h) (h₂₃.isRightExactBilinear_curry_associator h)
  obtain ⟨Ψ, hΨ, ⟨ι'⟩⟩ := h₂₃.exists_functor_iso_prod_right h h'.abelian
    (prod.inverseAssociator M₁ M₂ M₃ ⋙ T₁₂.prod (𝟭 M₃) ⋙ T')
    (h₁₂.isRightExactBilinear_curry_inverseAssociator h')
    (h₁₂.isRightExactLinear_curry_inverseAssociator h')
  have := h₁₂.isFiniteAbelian
  have := h₂₃.isFiniteAbelian
  have hV' : IsRexDense k (T₁₂.prod (𝟭 M₃) ⋙ T') := by
    have := h'.isRexDense_left h₁₂.isRexDense
    rwa [Functor.uncurry_obj_curry_obj, Functor.uncurry_obj_curry_obj] at this
  have hV : IsRexDense k ((𝟭 M₁).prod T₂₃ ⋙ T) := by
    have := h.isRexDense_right h₂₃.isRexDense
    rwa [Functor.uncurry_obj_curry_obj, Functor.uncurry_obj_curry_obj] at this
  let θ₁ : ((T₁₂.prod (𝟭 M₃) ⋙ T') ⋙ Φ) ⋙ Ψ ≅ T₁₂.prod (𝟭 M₃) ⋙ T' :=
    Functor.isoWhiskerRight ι Ψ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (prod.associator M₁ M₂ M₃) ι' ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (prod.associativity M₁ M₂ M₃).unitIso.symm _ ≪≫
      Functor.leftUnitor _
  let θ₂ : (((𝟭 M₁).prod T₂₃ ⋙ T) ⋙ Ψ) ⋙ Φ ≅ (𝟭 M₁).prod T₂₃ ⋙ T :=
    Functor.isoWhiskerRight ι' Φ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (prod.inverseAssociator M₁ M₂ M₃) ι ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (prod.associativity M₁ M₂ M₃).counitIso _ ≪≫
      Functor.leftUnitor _
  obtain ⟨γ₁, -⟩ := hV'.exists_natIso h'.abelian (hΦ.comp hΨ) isRightExactLinear_id
    (fun x => θ₁.app x) (fun f => θ₁.hom.naturality f)
  obtain ⟨γ₂, -⟩ := hV.exists_natIso h.abelian (hΨ.comp hΦ) isRightExactLinear_id
    (fun x => θ₂.app x) (fun f => θ₂.hom.naturality f)
  exact ⟨Φ, (CategoryTheory.Equivalence.mk Φ Ψ γ₁.symm γ₂).isEquivalence_functor, hΦ, ⟨ι⟩⟩

end Extension

end TensorCat
