import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.ActionAlongBases
import Canon.Other.Proofs.Lemmas.Category.Action.Prod
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.MiddleExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.PairExtension

/-!
# Products of bimodule categories exist

Over given Deligne products of the tensor categories on the two sides, any two finite bimodule
categories have a Deligne product: the componentwise actions on pairs extend to the Deligne
product of the underlying categories.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w

variable {k : Type w} [Field k]

section ProdComp

variable {A B A' B' X : Type*} [Category A] [Abelian A] [Linear k A]
  [Category B] [Abelian B] [Linear k B] [Category A'] [Abelian A'] [Linear k A']
  [Category B'] [Abelian B'] [Linear k B'] [Category X] [Abelian X] [Linear k X]

/-- Composed componentwise with right exact linear functors, a bilinear right exact functor of
pairs remains one. -/
theorem isRightExactBilinear_prod_comp {F : A ⥤ A'} {F' : B ⥤ B'}
    (hF : IsRightExactLinear k F) (hF' : IsRightExactLinear k F') {p : A' × B' ⥤ X}
    (hp : IsRightExactBilinear k (Functor.curry.obj p)) :
    IsRightExactBilinear k (Functor.curry.obj (F.prod F' ⋙ p)) where
  rightExactLinear_left a := (hF'.comp (hp.rightExactLinear_left (F.obj a))).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp) :
      F' ⋙ (Functor.curry.obj p).obj (F.obj a) ≅ (Functor.curry.obj (F.prod F' ⋙ p)).obj a)
  rightExactLinear_right b := (hF.comp (hp.rightExactLinear_right (F'.obj b))).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp) :
      F ⋙ (Functor.curry.obj p).flip.obj (F'.obj b) ≅
        (Functor.curry.obj (F.prod F' ⋙ p)).flip.obj b)

end ProdComp

section Prod

variable {A B A' B' X : Type (w + 1)} [Category.{w} A] [Abelian A] [Linear k A]
  [Category.{w} B] [Abelian B] [Linear k B] [Category.{w} A'] [Abelian A'] [Linear k A']
  [Category.{w} B'] [Abelian B'] [Linear k B'] [Category.{w} X] [Abelian X] [Linear k X]

/-- A functor of pairs which is componentwise right exact linear extends along a Deligne product,
after composition with the pairs of another one. -/
theorem IsDeligneProduct.exists_extension_prod {q : A × B ⥤ X}
    (hq : IsDeligneProduct k (Functor.curry.obj q)) {Y : Type (w + 1)} [Category.{w} Y] [Abelian Y]
    [Linear k Y] {p : A' × B' ⥤ Y} (hp : IsRightExactBilinear k (Functor.curry.obj p))
    {F : A ⥤ A'} {F' : B ⥤ B'} (hF : IsRightExactLinear k F) (hF' : IsRightExactLinear k F')
    (G : A × B ⥤ A' × B') (e : F.prod F' ≅ G) :
    ∃ H : X ⥤ Y, IsRightExactLinear k H ∧ Nonempty (q ⋙ H ≅ G ⋙ p) := by
  obtain ⟨H, hH, ⟨i⟩⟩ := hq.exists_extension_pair (isRightExactBilinear_prod_comp hF hF' hp)
  exact ⟨H, hH, ⟨i ≪≫ Functor.isoWhiskerRight e p⟩⟩

end Prod

variable {C C' P D D' Q : FiniteTensorCat.{w, w, w + 1} k}

attribute [local instance] prodLeftAction prodRightAction

/-- Two finite bimodule categories have a Deligne product over given products of the tensor
categories acting on them. -/
theorem FiniteBimoduleCat.exists_externalProduct (eC : FiniteTensorCat.ExternalProduct C C' P)
    (eD : FiniteTensorCat.ExternalProduct D D' Q)
    (M : FiniteBimoduleCat.{w, w, w + 1} k C.carrier D.carrier)
    (M' : FiniteBimoduleCat.{w, w, w + 1} k C'.carrier D'.carrier) :
    ∃ R : FiniteBimoduleCat.{w, w, w + 1} k P.carrier Q.carrier,
      Nonempty (FiniteBimoduleCat.ExternalProduct eC eD M M' R) := by
  obtain ⟨X, _, _, _, _, p, hp, -⟩ := exists_isDeligneProduct_pair k M.carrier M'.carrier
  have hC := eC.isDeligneProduct.isExtensionBase_pair
  have hD := eD.isDeligneProduct.isExtensionBase_pair
  have hpb := hp.isExtensionBase_pair
  have hlin := hp.isRightExactBilinear
  obtain ⟨L, hL₁, hL₂, l, hl, hlα, hlu⟩ :=
    exists_leftAction_along (X := X) (T := M.carrier × M'.carrier) hC hpb
      FiniteTensorCat.isRightExactLinear_tensorLeft FiniteTensorCat.isRightExactLinear_tensorRight
      (fun c => hp.exists_extension_prod hlin
        (BimoduleCategory.left_actionLeft (k := k) (D := D.carrier) (M := M.carrier) c.1)
        (BimoduleCategory.left_actionLeft (k := k) (D := D'.carrier) (M := M'.carrier) c.2)
        _ (NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun m => eC.isDeligneProduct.exists_extension_prod hlin
        (BimoduleCategory.left_actionRight (k := k) (D := D.carrier) m.1)
        (BimoduleCategory.left_actionRight (k := k) (D := D'.carrier) m.2)
        _ (NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨R, hR₁, hR₂, r, hr, hrα, hru⟩ :=
    exists_rightAction_along (X := X) (T' := M.carrier × M'.carrier) hD hpb
      FiniteTensorCat.isRightExactLinear_tensorLeft FiniteTensorCat.isRightExactLinear_tensorRight
      (fun d => hp.exists_extension_prod hlin
        (BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := M.carrier) d.1)
        (BimoduleCategory.right_actionRight (k := k) (C := C'.carrier) (M := M'.carrier) d.2)
        _ (NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
      (fun m => eD.isDeligneProduct.exists_extension_prod hlin
        (BimoduleCategory.right_actionLeft (k := k) (C := C.carrier) m.1)
        (BimoduleCategory.right_actionLeft (k := k) (C := C'.carrier) m.2)
        _ (NatIso.ofComponents (fun _ => Iso.refl _)
          fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
  let := L
  let := R
  obtain ⟨Bi, hBi⟩ := exists_bimodule_along hC hpb hD hL₁ hL₂ hR₁ hR₂
    FiniteTensorCat.isRightExactLinear_tensorLeft FiniteTensorCat.isRightExactLinear_tensorRight
    FiniteTensorCat.isRightExactLinear_tensorLeft FiniteTensorCat.isRightExactLinear_tensorRight
    l hl hlα hlu r hr hrα hru
    (fun c m d => Iso.prod (BimoduleCategory.middle k c.1 m.1 d.1)
      (BimoduleCategory.middle k c.2 m.2 d.2))
    (fun f m d => Prod.ext (BimoduleCategory.middle_naturality_left f.1 m.1 d.1)
      (BimoduleCategory.middle_naturality_left f.2 m.2 d.2))
    (fun c _ _ g d => Prod.ext (BimoduleCategory.middle_naturality c.1 g.1 d.1)
      (BimoduleCategory.middle_naturality c.2 g.2 d.2))
    (fun c m _ _ h => Prod.ext (BimoduleCategory.middle_naturality_right c.1 m.1 h.1)
      (BimoduleCategory.middle_naturality_right c.2 m.2 h.2))
    (fun c c' m d => Prod.ext (BimoduleCategory.pentagon_left c.1 c'.1 m.1 d.1)
      (BimoduleCategory.pentagon_left c.2 c'.2 m.2 d.2))
    (fun c m d d' => Prod.ext (BimoduleCategory.pentagon_right c.1 m.1 d.1 d'.1)
      (BimoduleCategory.pentagon_right c.2 m.2 d.2 d'.2))
    (fun m d => Prod.ext (BimoduleCategory.triangle_left m.1 d.1)
      (BimoduleCategory.triangle_left m.2 d.2))
    (fun c m => Prod.ext (BimoduleCategory.triangle_right c.1 m.1)
      (BimoduleCategory.triangle_right c.2 m.2))
  let := Bi
  exact ⟨{ carrier := X, leftAction := L, rightAction := R, bimodule := Bi },
    ⟨{ box := p
       isDeligneProduct := hp
       leftIso := l
       leftIso_naturality := hl
       leftIso_assoc := hlα
       leftIso_unit := hlu
       rightIso := r
       rightIso_naturality := hr
       rightIso_assoc := hrα
       rightIso_unit := hru
       middle := hBi }⟩⟩

end Canon
