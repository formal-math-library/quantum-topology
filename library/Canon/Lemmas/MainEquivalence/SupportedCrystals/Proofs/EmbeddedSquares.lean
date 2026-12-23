import Canon.Lemmas.MainEquivalence.Isogeny.MappedSquares
import Canon.Lemmas.MainEquivalence.MovingDivisors.BaseChangedPairs
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedParts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.GraphPoints

/-!
# Embedded parts and maps of fibre products

In a 2-fibre product of prestacks in groupoids an embedded part of the base from one side gives an
embedded part of the other side.  So a map of fibre products `X ×_Z Y ⟶ X ×_Z' Y'` is an embedded
part if `Y` is one of `Z ×_Z' Y'`.

## Main results

* `MainEquivalence.IsEmbeddedPart.of_square`: base changes.
* `MainEquivalence.IsEmbeddedPart.congr`, `MainEquivalence.IsEmbeddedPart.of_comp`: isomorphic
  morphisms and factors.
* `MainEquivalence.isEmbeddedPart_mapFiberProduct`: maps of fibre products.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.HeckeKernel
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd
  FiberProductPoint)
open LanglandsTheory.Hecke (pairTransformation)
open SatakeTheory.CoarseFunctor (isIso_transformation_app pairLiftMap)

namespace MainEquivalence

section Maps

variable {k : Type u} [CommRing k] {X Y Z Y' Z' : ClassicalPrestack k}
  {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
  {p' : X.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {q' : Y'.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
  {b : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory} {c : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
  (α : p.comp c ⟶ (BasedFunctor.id _).comp p') (β : q.comp c ⟶ b.comp q')

/-- The square of a map of fibre products of `X` that is given by maps of the other factors. -/
def mappedSquare : (mapFiberProduct α β).comp (pairLift (q := q') ((fiberProductFst p' q').comp p)
    (fiberProductSnd p' q') (BasedCategory.whiskerLeft (fiberProductFst p' q') α ≫
      pairTransformation p' q')) ⟶ (fiberProductSnd p q).comp (pairLift q b β) :=
  pairLiftMap (I := fiberProductSnd p q) (A := q) (B := b) (θ := β)
    (A' := (fiberProductFst p q).comp p) (B' := (fiberProductSnd p q).comp b)
    (θ' := BasedCategory.whiskerLeft (mapFiberProduct α β)
      (BasedCategory.whiskerLeft (fiberProductFst p' q') α ≫ pairTransformation p' q'))
    (pairTransformation p q) (𝟙 _) fun w => (comp_mapFiberProductHom α β w).symm.trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (q'.map_id _).symm))

/-- **This square is a fibre product.** -/
theorem isPointEquivalence_mappedSquare : IsPointEquivalence
    (pairLift (mapFiberProduct α β) (fiberProductSnd p q) (mappedSquare α β)) where
  bijective_map P Q := by
    refine ⟨fun m n e => FiberProductPoint.Hom.ext (congrArg (fun z => z.fst.fst) e :)
      (congrArg FiberProductPoint.Hom.snd e :), fun φ => ?_⟩
    let m : P.fst ⟶ Q.fst := φ.fst.fst
    let m' : b.obj P.snd ⟶ b.obj Q.snd := φ.fst.snd
    let n : P.snd ⟶ Q.snd := φ.snd
    have h₁ : p.map m ≫ Q.iso.hom = P.iso.hom ≫ q.map n := congrArg FiberProductPoint.Hom.fst φ.w
    have h₂ : m' ≫ 𝟙 _ = 𝟙 _ ≫ b.map n := congrArg FiberProductPoint.Hom.snd φ.w
    exact ⟨⟨m, n, h₁⟩, FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext rfl
      ((Category.id_comp _).symm.trans (h₂.symm.trans (Category.comp_id _)))) rfl⟩
  reachesPoints w := by
    obtain ⟨⟨x, y', j, hj⟩, y, κ, hκ⟩ := w
    let κ₁ : p.obj x ≅ q.obj y := ⟨κ.hom.fst, κ.inv.fst,
      congrArg FiberProductPoint.Hom.fst κ.hom_inv_id,
      congrArg FiberProductPoint.Hom.fst κ.inv_hom_id⟩
    let κ₂ : y' ≅ b.obj y := ⟨κ.hom.snd, κ.inv.snd,
      congrArg FiberProductPoint.Hom.snd κ.hom_inv_id,
      congrArg FiberProductPoint.Hom.snd κ.inv_hom_id⟩
    let P : (fiberProduct p q).obj :=
      ⟨x, y, κ₁, (isHomLift_fiberProduct_hom (R := X.p.obj x) κ.hom hκ).1⟩
    let a : c.obj (p.obj x) ⟶ p'.obj x := α.toNatTrans.app x
    have ha : IsIso a := isIso_transformation_app α x
    have hw : c.map κ₁.hom ≫ β.toNatTrans.app y = (a ≫ j.hom) ≫ q'.map κ₂.hom := κ.hom.w
    have h : (mapFiberProductHom α β).toNatTrans.app P = j.hom ≫ q'.map κ₂.hom :=
      (cancel_epi a).1 ((comp_mapFiberProductHom α β P).trans (hw.trans (Category.assoc _ _ _)))
    refine ⟨P, ⟨⟨𝟙 x, κ₂.inv, ?_⟩, 𝟙 y, ?_⟩, ?_⟩
    · refine Eq.trans ?_ (congrArg (· ≫ q'.map κ₂.inv) h).symm
      have e : q'.map κ₂.hom ≫ q'.map κ₂.inv = 𝟙 _ :=
        (q'.map_comp _ _).symm.trans ((congrArg q'.map κ₂.hom_inv_id).trans (q'.map_id _))
      exact ((congrArg (· ≫ j.hom) (p'.map_id x)).trans (Category.id_comp _)).trans
        ((Category.comp_id _).symm.trans ((congrArg (j.hom ≫ ·) e.symm).trans
          (Category.assoc _ _ _).symm))
    · exact FiberProductPoint.Hom.ext
        (((congrArg (· ≫ κ₁.hom) (p.map_id x)).trans (Category.id_comp _)).trans
          ((Category.comp_id _).symm.trans (congrArg (κ₁.hom ≫ ·) (q.map_id y).symm)))
        (κ₂.inv_hom_id.trans ((Category.comp_id _).symm.trans
          (congrArg (𝟙 _ ≫ ·) (b.map_id y).symm)))
    · exact IsHomLift.of_fac' _ _ _ rfl rfl ((X.p.map_id x).trans (Category.id_comp _).symm)

variable {α β}

/-- A pair before a map of fibre products. -/
def pairLiftMapped {V : ClassicalPrestack k} {A : V.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {t : V.toBasedCategory ⥤ᵇ Y.toBasedCategory} {r : V.toBasedCategory ⥤ᵇ Y'.toBasedCategory}
    {γ : A.comp p ⟶ t.comp q} {γ' : A.comp p' ⟶ r.comp q'} (δ : r ⟶ t.comp b)
    (h : ∀ v, α.toNatTrans.app (A.obj v) ≫ γ'.toNatTrans.app v ≫ q'.map (δ.toNatTrans.app v) =
      c.map (γ.toNatTrans.app v) ≫ β.toNatTrans.app (t.obj v)) :
    pairLift A r γ' ⟶ (pairLift A t γ).comp (mapFiberProduct α β) :=
  pairLiftMap (pairLift A t γ) (A := (fiberProductFst p q).comp (BasedFunctor.id _))
    (B := (fiberProductSnd p q).comp b) (θ := mapFiberProductHom α β) (𝟙 A) δ fun v => by
      let a : c.obj (p.obj (A.obj v)) ⟶ p'.obj (A.obj v) := α.toNatTrans.app (A.obj v)
      have ha : IsIso a := isIso_transformation_app α (A.obj v)
      exact (congrArg (· ≫ _) (p'.map_id _)).trans ((Category.id_comp _).trans ((cancel_epi a).1
        ((comp_mapFiberProductHom α β ((pairLift A t γ).obj v)).trans (h v).symm)))

end Maps

variable {k : Type u} [Field k] [CharZero k]

namespace IsEmbeddedPart

/-- **Base changes of embedded parts** are embedded parts. -/
theorem of_square {W V P Y : ClassicalPrestack k} {b : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {c : P.toBasedCategory ⥤ᵇ W.toBasedCategory} {y : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {p : P.toBasedCategory ⥤ᵇ Y.toBasedCategory} {θ : c.comp b ⟶ p.comp y} (hy : IsEmbeddedPart y)
    (hθ : IsPointEquivalence (pairLift c p θ)) : IsEmbeddedPart c where
  bijective_map a a' h := by
    let s (v : P.obj) : b.obj (c.obj v) ⟶ y.obj (p.obj v) := θ.toNatTrans.app v
    have hs (v : P.obj) : IsIso (s v) := isIso_transformation_app θ v
    have hn (m : a ⟶ a') : b.map (c.map m) ≫ s a' = s a ≫ y.map (p.map m) :=
      θ.toNatTrans.naturality m
    have hy := hy.1 (p.obj a) (p.obj a') ((p.w_obj a').symm ▸ h)
    refine ⟨fun m m' e => (hθ.1 a a').1 (FiberProductPoint.Hom.ext e (hy.1 ?_)), fun n => ?_⟩
    · exact (cancel_epi (s a)).1 ((hn m).symm.trans ((congrArg (b.map · ≫ s a') e).trans (hn m')))
    · obtain ⟨n', hn'⟩ := hy.2 (inv (s a) ≫ b.map n ≫ s a')
      obtain ⟨m, hm⟩ := (hθ.1 a a').2 ⟨n, n', by
        change b.map n ≫ s a' = s a ≫ y.map n'
        rw [hn', IsIso.hom_inv_id_assoc]⟩
      exact ⟨m, congrArg FiberProductPoint.Hom.fst hm⟩
  isUniversallyLeftAdjointable :=
    isUniversallyLeftAdjointable_of_isPointEquivalence (isPointEquivalence_pairLift_swap hθ) hy.2

variable {E Z P : ClassicalPrestack k}

/-- Morphisms isomorphic to embedded parts are embedded parts. -/
theorem congr {Φ Φ' : E.toBasedCategory ⥤ᵇ P.toBasedCategory} (h : IsEmbeddedPart Φ) (α : Φ ⟶ Φ') :
    IsEmbeddedPart Φ' :=
  h.of_square (b := BasedFunctor.id _) (isPointEquivalence_pairLift_swap
    ((isPointEquivalence_pairLift_id Φ).pairLift_of_hom α))

/-- The first of two morphisms is an embedded part if the second one and the composite are. -/
theorem of_comp {κ : E.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {j : Z.toBasedCategory ⥤ᵇ P.toBasedCategory} (hj : IsEmbeddedPart j)
    (h : IsEmbeddedPart (κ.comp j)) : IsEmbeddedPart κ where
  bijective_map a b hb := (Function.Bijective.of_comp_iff' (hj.1 _ _ ((κ.w_obj b).symm ▸ hb)) _).1
    (h.1 a b hb)
  isUniversallyLeftAdjointable := isUniversallyLeftAdjointable_of_comp hj.1 h.2

end IsEmbeddedPart

/-- **A map of fibre products** `X ×_Z Y ⟶ X ×_Z' Y'` is an embedded part if the map of `Y` to
`Z ×_Z' Y'` is one. -/
theorem isEmbeddedPart_mapFiberProduct {X Y Z Y' Z' : ClassicalPrestack k}
    {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory} {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {p' : X.toBasedCategory ⥤ᵇ Z'.toBasedCategory} {q' : Y'.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
    {b : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory} {c : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory}
    {α : p.comp c ⟶ (BasedFunctor.id _).comp p'} {β : q.comp c ⟶ b.comp q'}
    (h : IsEmbeddedPart (pairLift q b β)) : IsEmbeddedPart (mapFiberProduct α β) :=
  h.of_square (isPointEquivalence_mappedSquare α β)

end MainEquivalence
