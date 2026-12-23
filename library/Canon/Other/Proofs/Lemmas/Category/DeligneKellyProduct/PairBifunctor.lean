import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Family
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso

/-!
# Bifunctors out of two Deligne–Kelly products

A functor of two pairs, cocontinuous and linear in each of the four variables, extends to a
bifunctor on the two products which is cocontinuous and linear in each variable. Tensor products
and actions on products are obtained in this way from componentwise ones.
-/

open CategoryTheory Limits

namespace Canon

universe w v u₁ u₂ u₃ u₄ u

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {C' : Type u₃} [Category.{v} C'] [Preadditive C'] [Linear k C']
  {D' : Type u₄} [Category.{v} D'] [Preadditive D'] [Linear k D']
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  {box : C × D ⥤ P} {box' : C' × D' ⥤ Q}

/-- Composition of a functor on pairs cocontinuous in each variable with a pair of cocontinuous
linear functors is cocontinuous in each variable. -/
theorem IsCocontinuousBilinear.prod_comp (hb : IsCocontinuousBilinear k (Functor.curry.obj box))
    {G₁ : C' ⥤ C} {G₂ : D' ⥤ D} (h₁ : IsCocontinuousLinear k G₁)
    (h₂ : IsCocontinuousLinear k G₂) :
    IsCocontinuousBilinear k (Functor.curry.obj (G₁.prod G₂ ⋙ box)) where
  cocontinuousLinear_left c := (h₂.comp (hb.cocontinuousLinear_left (G₁.obj c))).of_iso
    (NatIso.ofComponents (fun d ↦ Iso.refl (box.obj (G₁.obj c, G₂.obj d))) fun g ↦ by simp)
  cocontinuousLinear_right d := (h₁.comp (hb.cocontinuousLinear_right (G₂.obj d))).of_iso
    (NatIso.ofComponents (fun c ↦ Iso.refl (box.obj (G₁.obj c, G₂.obj d))) fun g ↦ by simp)

/-- A functor of two pairs cocontinuous in each of the four variables extends to a bifunctor on
the products cocontinuous in each variable. -/
theorem IsDeligneKellyProduct.exists_bifunctor (h : IsDeligneKellyProduct k (Functor.curry.obj box))
    (h' : IsDeligneKellyProduct k (Functor.curry.obj box')) (F : C × D ⥤ C' × D' ⥤ L)
    (hF : ∀ x, IsCocontinuousBilinear k (Functor.curry.obj (F.obj x)))
    (hF' : ∀ y, IsCocontinuousBilinear k (Functor.curry.obj (F.flip.obj y))) :
    ∃ T : P ⥤ Q ⥤ L, (∀ p, IsCocontinuousLinear k (T.obj p)) ∧
      (∀ q, IsCocontinuousLinear k (T.flip.obj q)) ∧
      ∃ e : ∀ x y, (T.obj (box.obj x)).obj (box'.obj y) ≅ (F.obj x).obj y,
        (∀ {x x'} (f : x ⟶ x') y,
          (T.map (box.map f)).app (box'.obj y) ≫ (e x' y).hom =
            (e x y).hom ≫ (F.map f).app y) ∧
        ∀ x {y y'} (g : y ⟶ y'),
          (T.obj (box.obj x)).map (box'.map g) ≫ (e x y').hom =
            (e x y).hom ≫ (F.obj x).map g := by
  -- the second variable
  obtain ⟨S, hS, ⟨eS⟩⟩ := h'.exists_family F hF
  let eS' : ∀ y, S.flip.obj (box'.obj y) ≅ F.flip.obj y := fun y ↦
    NatIso.ofComponents (fun x ↦ (eS.app x).app y) fun f ↦ congr_app (eS.hom.naturality f) y
  have hS' : ∀ q, IsCocontinuousBilinear k (Functor.curry.obj (S.flip.obj q)) := fun q ↦
    ⟨fun c ↦ h'.isCocontinuousLinear_flip (T := Prod.sectR c D ⋙ S) (fun _ ↦ hS _)
        (fun y ↦ ((hF' y).cocontinuousLinear_left c).of_iso
          (Functor.isoWhiskerLeft (Prod.sectR c D) (eS' y).symm)) q,
      fun d ↦ h'.isCocontinuousLinear_flip (T := Prod.sectL C d ⋙ S) (fun _ ↦ hS _)
        (fun y ↦ ((hF' y).cocontinuousLinear_right d).of_iso
          (Functor.isoWhiskerLeft (Prod.sectL C d) (eS' y).symm)) q⟩
  -- the first variable
  obtain ⟨T, hT, ⟨eT⟩⟩ := h.exists_family S.flip hS'
  let eT' : ∀ x, T.flip.obj (box.obj x) ≅ S.obj x := fun x ↦
    NatIso.ofComponents (fun q ↦ (eT.app q).app x) fun u ↦ congr_app (eT.hom.naturality u) x
  refine ⟨T.flip, h.isCocontinuousLinear_flip hT fun x ↦ (hS x).of_iso (eT' x).symm, hT,
    fun x y ↦ (eT.app (box'.obj y)).app x ≪≫ (eS.app x).app y, fun {x x'} f y ↦ ?_,
    fun x {y y'} g ↦ ?_⟩
  · have h₁ : (T.obj (box'.obj y)).map (box.map f) ≫ (eT.hom.app (box'.obj y)).app x' =
        (eT.hom.app (box'.obj y)).app x ≫ (S.map f).app (box'.obj y) :=
      (eT.hom.app (box'.obj y)).naturality f
    have h₂ : (S.map f).app (box'.obj y) ≫ (eS.hom.app x').app y =
        (eS.hom.app x).app y ≫ (F.map f).app y := congr_app (eS.hom.naturality f) y
    exact ((reassoc_of% h₁) _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)
  · have h₁ : (T.map (box'.map g)).app (box.obj x) ≫ (eT.hom.app (box'.obj y')).app x =
        (eT.hom.app (box'.obj y)).app x ≫ (S.obj x).map (box'.map g) :=
      congr_app (eT.hom.naturality (box'.map g)) x
    have h₂ : (S.obj x).map (box'.map g) ≫ (eS.hom.app x).app y' =
        (eS.hom.app x).app y ≫ (F.obj x).map g := (eS.hom.app x).naturality g
    exact ((reassoc_of% h₁) _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

end Canon
