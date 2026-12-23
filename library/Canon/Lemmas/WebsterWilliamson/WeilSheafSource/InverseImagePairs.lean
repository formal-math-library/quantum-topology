import Canon.Lemmas.EtaleDuality.SheafBaseChange

/-!
# Inverse images of étale sheaves and Frobenius morphisms

Let `X₀` be a scheme with an endomorphism `f₀` whose direct image functor on étale sheaves is the
identity, such as the absolute Frobenius morphism. Let `π : X ⟶ X₀` be a morphism of schemes and let
`f` be an endomorphism of `X` over `f₀`. Then the inverse image `π^* M` of a sheaf on `X₀` has a
canonical isomorphism `f^* π^* M ≅ π^* M`.

## Main definitions

* `EtaleDuality.EtaleSheaf.pullEndIso`: the isomorphism `f^* π^* M ≅ π^* M`.

## Main results

* `EtaleDuality.EtaleSheaf.unit_pullEndIso`: the adjoint of `f^* π^* M ≅ π^* M`.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] {L K : C ⥤ D} {R P : D ⥤ C} {L' R' : D ⥤ D}
  {L₀ R₀ : C ⥤ C} (A : L ⊣ R) (B : L' ⊣ R') (B₀ : L₀ ⊣ R₀) (E : K ⊣ P) (p : R' ⋙ R ≅ P)
  (q : R ⋙ R₀ ≅ P) (e : 𝟭 C ≅ R₀) (M : C)

/-- A left adjoint of a functor that is isomorphic to the identity is the identity. -/
def isoId : L₀ ≅ 𝟭 C :=
  B₀.leftAdjointUniq (Adjunction.id.ofNatIsoRight e)

theorem unit_isoId : B₀.unit.app M ≫ R₀.map ((B₀.isoId e).hom.app M) = e.hom.app M :=
  (unit_leftAdjointUniq_hom_app _ _ M).trans (by simp [ofNatIsoRight])

/-- The left adjoints of a square of functors, one of them isomorphic to the identity. -/
def squareIso : L ⋙ L' ≅ L :=
  ((conjugateIsoEquiv (A.comp B) E).symm p).symm ≪≫ (conjugateIsoEquiv (B₀.comp A) E).symm q ≪≫
    Functor.isoWhiskerRight (B₀.isoId e) L ≪≫ L.leftUnitor

theorem unit_squareIso :
    A.unit.app M ≫ R.map (B.unit.app (L.obj M) ≫ R'.map ((squareIso A B B₀ E p q e).hom.app M)) =
      e.hom.app M ≫ R₀.map (A.unit.app M) ≫ q.hom.app (L.obj M) ≫ p.inv.app (L.obj M) := by
  have h₁ : E.unit.app M ≫ p.inv.app (K.obj M) = A.unit.app M ≫ R.map (B.unit.app (L.obj M)) ≫
      R.map (R'.map (((conjugateIsoEquiv (A.comp B) E).symm p).inv.app M)) :=
    (unit_conjugateEquiv_symm E (A.comp B) p.inv M).trans (by
      rw [comp_unit_app, Category.assoc]
      rfl)
  have h₂ : B₀.unit.app M ≫ R₀.map (A.unit.app (L₀.obj M)) ≫ q.hom.app (L.obj (L₀.obj M)) =
      E.unit.app M ≫ P.map (((conjugateIsoEquiv (B₀.comp A) E).symm q).hom.app M) :=
    Eq.trans (by
      rw [comp_unit_app, Category.assoc]
      rfl) (unit_conjugateEquiv_symm (B₀.comp A) E q.hom M)
  have h₃ {N N' : D} (f : N ⟶ N') : p.inv.app N ≫ R.map (R'.map f) = P.map f ≫ p.inv.app N' :=
    (p.inv.naturality f).symm
  have h₄ {N N' : D} (f : N ⟶ N') : q.hom.app N ≫ P.map f = R₀.map (R.map f) ≫ q.hom.app N' :=
    (q.hom.naturality f).symm
  have h₅ : (squareIso A B B₀ E p q e).hom.app M =
      ((conjugateIsoEquiv (A.comp B) E).symm p).inv.app M ≫
        ((conjugateIsoEquiv (B₀.comp A) E).symm q).hom.app M ≫
          L.map ((B₀.isoId e).hom.app M) := by
    rw [squareIso, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
      NatTrans.comp_app, NatTrans.comp_app, Functor.leftUnitor_hom_app]
    exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _)
  simp only [h₅, Functor.map_comp, ← reassoc_of% h₁, reassoc_of% h₃, h₃, ← reassoc_of% h₂,
    reassoc_of% h₄, ← unit_isoId B₀ e, Category.assoc]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, unit_naturality]
  rfl

end CategoryTheory.Adjunction

namespace EtaleDuality.EtaleSheaf

variable {κ : Type u} [CommRing κ] {X X₀ : Scheme.{u}} {π : X ⟶ X₀} {f : X ⟶ X} {f₀ : X₀ ⟶ X₀}
  (w : f ≫ π = π ≫ f₀) (e : 𝟭 _ ≅ push κ f₀) (M : EtaleSheaf κ X₀)

/-- If the direct image along `f₀` is the identity, then `f^* π^* M` is isomorphic to `π^* M`: it is
the inverse image of `f₀^* M`, which is isomorphic to `M`. -/
def pullEndIso : pull κ π ⋙ pull κ f ≅ pull κ π :=
  (pullPushAdj κ π).squareIso (pullPushAdj κ f) (pullPushAdj κ f₀) (pullPushAdj κ (f ≫ π))
    (pushComp rfl) (pushComp w.symm) e

/-- The adjoint of the isomorphism between `f^* π^* M` and `π^* M`. -/
theorem unit_pullEndIso :
    (pullPushAdj κ π).unit.app M ≫ (push κ π).map ((pullPushAdj κ f).unit.app _ ≫
      (push κ f).map ((pullEndIso w e).hom.app M)) =
      e.hom.app M ≫ (push κ f₀).map ((pullPushAdj κ π).unit.app M) ≫
        (pushSquareIso w.symm).hom.app ((pull κ π).obj M) :=
  (pullPushAdj κ π).unit_squareIso (pullPushAdj κ f) (pullPushAdj κ f₀) (pullPushAdj κ (f ≫ π))
    (pushComp rfl) (pushComp w.symm) e M

end EtaleDuality.EtaleSheaf
