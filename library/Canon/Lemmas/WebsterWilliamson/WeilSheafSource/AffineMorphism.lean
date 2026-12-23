import Canon.Lemmas.EtaleDuality.AffineComparison

/-!
# Maps to direct images along affine morphisms

Let `g : Y ⟶ X` be an affine morphism of schemes. A map from an étale sheaf on `X` to the direct
image of an étale sheaf on `Y` is given by its values on affine étale schemes.

## Main results

* `EtaleDuality.EtaleSheaf.exists_hom_push`
* `EtaleDuality.EtaleSheaf.hom_push_ext`
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality.EtaleSheaf

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}} (g : Y ⟶ X)

/-- The base change of an affine étale scheme along an affine morphism is an affine étale scheme. -/
theorem exists_iso_etaleBaseChange [IsAffineHom g] (d : X.AffineEtale) : ∃ c : Y.AffineEtale,
    Nonempty ((AffineEtale.Spec Y).obj c ≅ g.etaleBaseChange.obj ((AffineEtale.Spec X).obj d)) := by
  let T := g.etaleBaseChange.obj ((AffineEtale.Spec X).obj d)
  let h : Spec (AffineEtale.ring d) ⟶ X := d.hom
  have : IsAffineHom (pullback.fst h g) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffine (pullback h g) := isAffine_of_isAffineHom (pullback.fst h g)
  have : IsAffine T.left := this
  have : AlgebraicGeometry.Etale T.hom := T.prop
  exact ⟨.mk (T.left.isoSpec.inv ≫ T.hom), ⟨MorphismProperty.Over.isoMk T.left.isoSpec.symm rfl⟩⟩

variable {g} {G : Sheaf (AffineEtale.topology X) (ModuleCat.{u} κ)} {H : EtaleSheaf κ Y}

/-- Maps from the sections of a sheaf `G` on `X` over affine étale schemes to the sections of a
sheaf `H` on `Y` give a map from `G` to the direct image of `H`. -/
theorem exists_hom_push [IsAffineHom g]
    (φ : (Comma.snd (AffineEtale.Spec Y) (AffineEtale.Spec X ⋙ g.etaleBaseChange)).op ⋙ G.obj ⟶
      (Comma.fst _ _ ⋙ AffineEtale.Spec Y).op ⋙ H.obj) :
    ∃ u : (AffineEtale.sheafEquiv X _).functor.obj G ⟶ (push κ g).obj H,
      ∀ b (s : G.obj.obj (op b.right)),
        H.obj.map b.hom.op (u.hom.app _ ((affineSection G b.right).hom s)) = φ.app (op b) s := by
  obtain ⟨θ₀, h₁⟩ : ∃ θ₀ : ∀ d : X.AffineEtale, G.obj.obj (op d) ⟶
      H.obj.obj (op (g.etaleBaseChange.obj ((AffineEtale.Spec X).obj d))),
        ∀ b : Comma (AffineEtale.Spec Y) (AffineEtale.Spec X ⋙ g.etaleBaseChange),
          θ₀ b.right ≫ H.obj.map b.hom.op = φ.app (op b) := by
    choose c i using exists_iso_etaleBaseChange g
    let B (d : X.AffineEtale) :
        Comma (AffineEtale.Spec Y) (AffineEtale.Spec X ⋙ g.etaleBaseChange) :=
      ⟨c d, d, (i d).some.hom⟩
    refine ⟨fun d ↦ φ.app (op (B d)) ≫ H.obj.map (i d).some.inv.op, fun b ↦ ?_⟩
    obtain ⟨a, ha⟩ := (AffineEtale.Spec Y).map_surjective (b.hom ≫ (i b.right).some.inv)
    let f : b ⟶ B b.right := ⟨a, 𝟙 _, by simp [B, ha]⟩
    have h : G.obj.map (𝟙 b.right).op ≫ φ.app (op b) =
      φ.app (op (B b.right)) ≫ H.obj.map ((AffineEtale.Spec Y).map a).op := φ.naturality f.op
    rw [ha, op_comp, H.obj.map_comp, op_id, G.obj.map_id, Category.id_comp] at h
    exact (Category.assoc _ _ _).trans h.symm
  have h₂ {d d' : X.AffineEtale} (e : d' ⟶ d) : G.obj.map e.op ≫ θ₀ d' =
      θ₀ d ≫ H.obj.map (g.etaleBaseChange.map ((AffineEtale.Spec X).map e)).op := by
    obtain ⟨c, ⟨i⟩⟩ := exists_iso_etaleBaseChange g d'
    let b' : Comma (AffineEtale.Spec Y) (AffineEtale.Spec X ⋙ g.etaleBaseChange) :=
      ⟨c, d', i.hom⟩
    let b : Comma (AffineEtale.Spec Y) (AffineEtale.Spec X ⋙ g.etaleBaseChange) :=
      ⟨c, d, i.hom ≫ g.etaleBaseChange.map ((AffineEtale.Spec X).map e)⟩
    let f : b' ⟶ b := ⟨𝟙 _, e, by simp [b, b']⟩
    have h₀ : H.obj.map ((AffineEtale.Spec Y).map (𝟙 c)).op = 𝟙 _ := by
      rw [CategoryTheory.Functor.map_id, op_id, H.obj.map_id]
    have h : G.obj.map e.op ≫ φ.app (op b') = φ.app (op b) :=
      (φ.naturality f.op).trans ((congrArg (φ.app (op b) ≫ ·) h₀).trans (Category.comp_id _))
    have e₁ : θ₀ d' ≫ H.obj.map i.hom.op = φ.app (op b') := h₁ b'
    have e₂ : θ₀ d ≫ H.obj.map (i.hom ≫ g.etaleBaseChange.map ((AffineEtale.Spec X).map e)).op =
      φ.app (op b) := h₁ b
    rw [← cancel_mono (H.obj.map i.hom.op), Category.assoc, e₁, h, ← e₂, op_comp, H.obj.map_comp,
      Category.assoc]
  let θ : G.obj ⟶ (AffineEtale.Spec X).op ⋙ ((push κ g).obj H).obj :=
    { app d := θ₀ d.unop
      naturality _ _ e := h₂ e.unop }
  let E := (AffineEtale.sheafEquiv X (ModuleCat.{u} κ)).toAdjunction
  let u := (E.homEquiv G ((push κ g).obj H)).symm ⟨θ⟩
  have h₃ : E.unit.app G ≫ (AffineEtale.sheafEquiv X _).inverse.map u = ⟨θ⟩ :=
    (E.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  refine ⟨u, fun b s ↦ ?_⟩
  have h₄ : u.hom.app _ ((affineSection G b.right).hom s) = θ₀ b.right s :=
    congr(($h₃).hom.app (op b.right) s)
  rw [h₄]
  exact congr($(h₁ b) s)

/-- A map to the direct image of a sheaf `H` on `Y` is determined by its values on affine étale
schemes. -/
theorem hom_push_ext [IsAffineHom g]
    {u v : (AffineEtale.sheafEquiv X _).functor.obj G ⟶ (push κ g).obj H}
    (h : ∀ {c : Y.AffineEtale} {d : X.AffineEtale}
      (b : (AffineEtale.Spec Y).obj c ⟶ g.etaleBaseChange.obj ((AffineEtale.Spec X).obj d))
      (s : G.obj.obj (op d)), H.obj.map b.op (u.hom.app _ ((affineSection G d).hom s)) =
        H.obj.map b.op (v.hom.app _ ((affineSection G d).hom s))) : u = v := by
  let E := (AffineEtale.sheafEquiv X (ModuleCat.{u} κ)).toAdjunction
  refine (E.homEquiv _ _).injective (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun d ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))))
  obtain ⟨c, ⟨i⟩⟩ := exists_iso_etaleBaseChange g d.unop
  rw [E.homEquiv_unit, E.homEquiv_unit]
  exact (ConcreteCategory.bijective_of_isIso (H.obj.map i.hom.op)).1 (h i.hom s)

end EtaleDuality.EtaleSheaf
