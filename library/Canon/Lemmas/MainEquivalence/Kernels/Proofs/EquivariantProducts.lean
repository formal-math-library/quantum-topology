import Canon.Lemmas.MainEquivalence.DegreeParts.EquivariantMaps
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InvariantKernels

/-!
# Products of sheaves with actions

Products of sheaves with an action are natural in maps that respect the actions, and inverse images
along equivariant maps keep them.  Products with inverse images from a base on which the group does
not act do not change the action.

Original citation: Grothendieck, Sur quelques points d'algèbre homologique.
See more: Stacks Project, Definition 39.12.1 and Lemma 39.12.2 (after Grothendieck, 1957).

## Main results

* `ActedSheaf.isEquivariant_tensorHom`, `ActedSheaf.isEquivariant_associator`: products.
* `ActedSheaf.isEquivariant_μ`: inverse images of products.
* `ActedSheaf.isEquivariant_pullbackTensorIso`: the same when that of one factor is a product.
* `ActedSheaf.act_whiskerRight`: products with sheaves from the base.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

namespace SatakeTheory.MainEquivalence.ActedSheaf

variable {k : Type u} [Field k] [CharZero k] {H : Type*} [Group H] {P P' Q : Prestack k}
  {t : H → (P ⟶ P)} {ht : ∀ σ τ, t σ ≫ t τ = t (σ * τ)} {M M' N N' : ActedSheaf ht}

/-- Products of maps that respect the actions. -/
theorem isEquivariant_tensorHom {θ : M.obj ⟶ M'.obj} (hθ : M.IsEquivariant M' θ)
    {η : N.obj ⟶ N'.obj} (hη : N.IsEquivariant N' η) :
    (M.tensor N).IsEquivariant (M'.tensor N') (θ ⊗ₘ η) := fun σ => by
  change (((M.move σ).hom ⊗ₘ (N.move σ).hom) ≫ μ (colourPullback (t σ)) M.obj N.obj) ≫
    (colourPullback (t σ)).map (θ ⊗ₘ η) = (θ ⊗ₘ η) ≫ ((M'.move σ).hom ⊗ₘ (N'.move σ).hom) ≫
      μ (colourPullback (t σ)) M'.obj N'.obj
  rw [Category.assoc, ← μ_natural, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  exact congrArg₂ (fun x y => (x ⊗ₘ y) ≫ μ (colourPullback (t σ)) M'.obj N'.obj) (hθ σ) (hη σ)

/-- Products are associative. -/
theorem isEquivariant_associator (M N K : ActedSheaf ht) :
    ((M.tensor N).tensor K).IsEquivariant (M.tensor (N.tensor K)) (α_ M.obj N.obj K.obj).hom :=
  fun σ => by
  have h := Functor.LaxMonoidal.associativity (colourPullback (t σ)) M.obj N.obj K.obj
  change (((((M.move σ).hom ⊗ₘ (N.move σ).hom) ≫ μ (colourPullback (t σ)) M.obj N.obj) ⊗ₘ
      (K.move σ).hom) ≫ μ (colourPullback (t σ)) (M.obj ⊗ N.obj) K.obj) ≫
      (colourPullback (t σ)).map (α_ M.obj N.obj K.obj).hom =
    (α_ M.obj N.obj K.obj).hom ≫ ((M.move σ).hom ⊗ₘ (((N.move σ).hom ⊗ₘ (K.move σ).hom) ≫
      μ (colourPullback (t σ)) N.obj K.obj)) ≫ μ (colourPullback (t σ)) M.obj (N.obj ⊗ K.obj)
  have h₁ : ((((M.move σ).hom ⊗ₘ (N.move σ).hom) ≫ μ (colourPullback (t σ)) M.obj N.obj) ⊗ₘ
      (K.move σ).hom) = (((M.move σ).hom ⊗ₘ (N.move σ).hom) ⊗ₘ (K.move σ).hom) ≫
        μ (colourPullback (t σ)) M.obj N.obj ▷ _ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : ((M.move σ).hom ⊗ₘ (((N.move σ).hom ⊗ₘ (K.move σ).hom) ≫
      μ (colourPullback (t σ)) N.obj K.obj)) = ((M.move σ).hom ⊗ₘ ((N.move σ).hom ⊗ₘ
        (K.move σ).hom)) ≫ _ ◁ μ (colourPullback (t σ)) N.obj K.obj := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₁, h₂, Category.assoc, Category.assoc, h, associator_naturality_assoc, Category.assoc]

section Pullback

variable {s : H → (Q ⟶ Q)} (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)) (p : Q ⟶ P)
  (hp : ∀ σ, s σ ≫ p = p ≫ t σ)

/-- Inverse images of products. -/
theorem isEquivariant_μ (M N : ActedSheaf ht) :
    ((M.pullback hs p hp).tensor (N.pullback hs p hp)).IsEquivariant ((M.tensor N).pullback hs p hp)
      (μ (colourPullback p) M.obj N.obj) := fun σ => by
  have h₁ := restrictArrow_μ (hp σ) M.obj N.obj
  have h₂ := restrictArrow_μ (rfl : p ≫ t σ = _) M.obj N.obj
  have e {X : sheafColours P} : (colourPullback p).obj ((colourPullback (t σ)).obj X) =
      (colourPullback (s σ)).obj ((colourPullback p).obj X) := colourPullback_obj_eq (hp σ).symm X
  simp only [restrictArrow] at h₁ h₂
  change ((((colourPullback p).map (M.move σ).hom ≫ eqToHom e) ⊗ₘ
      ((colourPullback p).map (N.move σ).hom ≫ eqToHom e)) ≫ μ (colourPullback (s σ)) _ _) ≫
      (colourPullback (s σ)).map (μ (colourPullback p) M.obj N.obj) =
    μ (colourPullback p) M.obj N.obj ≫ (colourPullback p).map (((M.move σ).hom ⊗ₘ (N.move σ).hom) ≫
      μ (colourPullback (t σ)) M.obj N.obj) ≫ eqToHom e
  refine (cancel_mono (eqToHom
    (Functor.congr_obj (colourPullback_of_comp (hp σ)) (M.obj ⊗ N.obj)))).1 ?_
  simp only [Category.assoc, Functor.map_comp, eqToHom_trans]
  rw [h₁, ← μ_natural_assoc, h₂, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, eqToHom_trans]

variable {hs p hp} {J C K : ActedSheaf hs}

/-- The inverse image of a product, when that of the second factor is a product. -/
def pullbackTensorIso (θ : (M.pullback hs p hp).obj ≅ J.obj)
    (φ : (N.pullback hs p hp).obj ≅ (C.tensor K).obj) :
    ((M.tensor N).pullback hs p hp).obj ≅ ((J.tensor C).tensor K).obj :=
  (Functor.Monoidal.μIso (colourPullback p) M.obj N.obj).symm ≪≫ (θ ⊗ᵢ φ) ≪≫
    (α_ J.obj C.obj K.obj).symm

theorem isEquivariant_pullbackTensorIso {θ : (M.pullback hs p hp).obj ≅ J.obj}
    (hθ : (M.pullback hs p hp).IsEquivariant J θ.hom)
    {φ : (N.pullback hs p hp).obj ≅ (C.tensor K).obj}
    (hφ : (N.pullback hs p hp).IsEquivariant (C.tensor K) φ.hom) :
    ((M.tensor N).pullback hs p hp).IsEquivariant ((J.tensor C).tensor K)
      (pullbackTensorIso θ φ).hom := by
  have h₁ : ((M.tensor N).pullback hs p hp).IsEquivariant
      ((M.pullback hs p hp).tensor (N.pullback hs p hp))
        (Functor.Monoidal.μIso (colourPullback p) M.obj N.obj).inv :=
    ActedObject.IsEquivariant.inv (c := (M.pullback hs p hp).tensor (N.pullback hs p hp))
      (c' := (M.tensor N).pullback hs p hp)
      (θ := Functor.Monoidal.μIso (colourPullback p) M.obj N.obj) (isEquivariant_μ hs p hp M N)
  have h₂ : (J.tensor (C.tensor K)).IsEquivariant ((J.tensor C).tensor K)
      (α_ J.obj C.obj K.obj).inv :=
    ActedObject.IsEquivariant.inv (c := (J.tensor C).tensor K) (c' := J.tensor (C.tensor K))
      (θ := α_ J.obj C.obj K.obj) (isEquivariant_associator J C K)
  exact h₁.comp ((isEquivariant_tensorHom hθ hφ).comp h₂)

/-- Inverse images of sheaves from a base. -/
theorem isEquivariant_eqToHom_ofBase {r : P ⟶ P'} (hr : ∀ σ, t σ ≫ r = r) {Q' : Prestack k}
    {r' : Q ⟶ Q'} (hr' : ∀ σ, s σ ≫ r' = r') {G : sheafColours P'} {G' : sheafColours Q'}
    (e : (colourPullback p).obj ((colourPullback r).obj G) = (colourPullback r').obj G') :
    ((ofBase (ht := ht) hr G).pullback hs p hp).IsEquivariant (ofBase (ht := hs) hr' G')
      (eqToHom e) :=
  ActedObject.isEquivariant_eqToHom_ofFixed (fun σ => colourPullback_of_comp (hr σ)) _ _
    (fun σ => colourPullback_of_comp (hr' σ)) e

end Pullback

variable {r : P ⟶ P'} (hr : ∀ σ, t σ ≫ r = r)

/-- Units of inverse images along maps that compose. -/
theorem restrictArrow_ε {A B C : Prestack k} {σ : A ⟶ B} {s : B ⟶ C} {j : A ⟶ C} (h : σ ≫ s = j) :
    ε (colourPullback σ) ≫ restrictArrow (colourPullback σ) (colourPullback_of_comp h)
      (ε (colourPullback s)) = ε (colourPullback j) := by
  subst h
  obtain ⟨e, he, he'⟩ := SatakeTheory.CoarseFunctor.exists_colourPullback_comp σ s
  have := NatTrans.IsMonoidal.unit (τ := e.hom)
  rw [(he' _).choose_spec, Functor.LaxMonoidal.comp_ε] at this
  exact (Category.assoc _ _ _).symm.trans this

/-- Products with the unit of the base. -/
theorem isEquivariant_unit (M : ActedSheaf ht) :
    M.IsEquivariant (M.tensor (ofBase hr (𝟙_ (sheafColours P'))))
      ((ρ_ M.obj).inv ≫ M.obj ◁ ε (colourPullback r)) := fun σ => by
  have h := restrictArrow_ε (hr σ)
  have e : (colourPullback (t σ)).obj ((colourPullback r).obj (𝟙_ _)) =
    (colourPullback r).obj (𝟙_ _) := Functor.congr_obj (colourPullback_of_comp (hr σ)) _
  simp only [restrictArrow] at h
  change (M.move σ).hom ≫ (colourPullback (t σ)).map ((ρ_ M.obj).inv ≫
      M.obj ◁ ε (colourPullback r)) = ((ρ_ M.obj).inv ≫ M.obj ◁ ε (colourPullback r)) ≫
    ((M.move σ).hom ⊗ₘ eqToHom e.symm) ≫ μ (colourPullback (t σ)) _ _
  have h' : ε (colourPullback r) ≫ eqToHom e.symm =
      ε (colourPullback (t σ)) ≫ (colourPullback (t σ)).map (ε (colourPullback r)) := by
    rw [← cancel_mono (eqToHom e), Category.assoc, Category.assoc, h, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  rw [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, h',
    Functor.map_comp, ← Functor.LaxMonoidal.right_unitality_inv, id_tensorHom]
  simp only [Category.assoc]
  rw [← μ_natural_right, rightUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def]
  simp

/-- The action on the product of an arrow with a sheaf from the base on the right. -/
theorem act_whiskerRight (K : ActedSheaf ht) (G : sheafColours P') (σ : H) {X : sheafColours P'}
    (x : K.obj ⟶ (colourPullback r).obj X) :
    ((K.tensor (ofBase hr G)).toBase hr).act σ
        (x ▷ (colourPullback r).obj G ≫ μ (colourPullback r) X G) =
      (K.toBase hr).act σ x ▷ (colourPullback r).obj G ≫ μ (colourPullback r) X G := by
  have h := restrictArrow_μ (hr σ) X G
  have h' := μ_natural_left (colourPullback (t σ)) x ((colourPullback r).obj G)
  have e := Functor.congr_obj (colourPullback_of_comp (hr σ)) G
  simp only [restrictArrow] at h
  change (((K.move σ).hom ⊗ₘ eqToHom e.symm) ≫ μ (colourPullback (t σ)) _ _) ≫
    (colourPullback (t σ)).map (x ▷ _ ≫ _) ≫ eqToHom _ =
      ((K.move σ).hom ≫ (colourPullback (t σ)).map x ≫ eqToHom _) ▷ _ ≫ _
  rw [Functor.map_comp, Category.assoc, Category.assoc, ← reassoc_of% h', h]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, eqToHom_trans,
    eqToHom_refl]

end SatakeTheory.MainEquivalence.ActedSheaf

end
