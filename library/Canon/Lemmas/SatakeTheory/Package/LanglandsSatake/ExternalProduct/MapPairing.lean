import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.SheafTmul

/-!
# External products of maps on sections

The external product of two maps of D-modules carries `m ⊠ n` to the product of the images of `m`
and `n`.

## Main results

* `LanglandsSatake.externalProduct_map_externalPairing`
* `LanglandsSatake.externalPairing_app_heq`: the values of the pairing as those of the pairing of
  the units.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra

/-- A curried functor on a product of functors, applied to a pair of maps. -/
theorem map_app_comp_obj_map {A B C D E : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] [Category* E] (F : A ⥤ C) (G : B ⥤ D) (T : C × D ⥤ E) {M M' : A} {N N' : B}
    (a : M ⟶ M') (b : N ⟶ N') :
    ((Functor.curry.obj (F.prod G ⋙ T)).map a).app N ≫
        ((Functor.curry.obj (F.prod G ⋙ T)).obj M').map b =
      T.map ((F.map a, G.map b) : (F.obj M, G.obj N) ⟶ (F.obj M', G.obj N')) := by
  simp [← Functor.map_comp]

/-- Maps of values on sections, at a curried functor on a product of functors. The objects and maps
are variables, so that users choose their spellings. -/
theorem app_map_app_comp_obj_map {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}
    {A B : Type*} [Category* A] [Category* B]
    (F : A ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z))
    (G : B ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z))
    (T : SheafOfModules.{u} (differentialOperatorSheaf Z) ×
      SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z))
    {H : A ⥤ B ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hH : H = Functor.curry.obj (F.prod G ⋙ T)) {W : Z.left.Opens} {M M' : A} {N N' : B}
    (a : M ⟶ M') (b : N ⟶ N') {P P' Q Q' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hP : P = F.obj M) (hP' : P' = F.obj M') (hQ : Q = G.obj N) (hQ' : Q' = G.obj N')
    {φ : P ⟶ P'} (hφ : HEq φ (F.map a)) {ψ : Q ⟶ Q'} (hψ : HEq ψ (G.map b))
    {x : DSections ((H.obj M).obj N) W} {y : DSections (T.obj (P, Q)) W} (hx : HEq x y)
    {x' : DSections ((H.obj M').obj N') W} {y' : DSections (T.obj (P', Q')) W} (hx' : HEq x' y')
    (h : (T.map ((φ, ψ) : (P, Q) ⟶ (P', Q'))).val.app (op W) y = y') :
    ((H.map a).app N ≫ (H.obj M').map b).val.app (op W) x = x' := by
  subst hH hP hP' hQ hQ'
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq hψ
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hx'
  rw [map_app_comp_obj_map]
  exact h

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

variable [CharZero k] [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- Heterogeneously equal pairings have heterogeneously equal values. -/
theorem pairing_app_heq {Z : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y}
    {E E' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {π : DModulePairing p q M N E}
    {π' : DModulePairing p q M N E'} (hE : E = E') (h : HEq π π') (U : X.left.Opens)
    (V : Y.left.Opens) (m : DSections M U) (n : DSections N V) :
    HEq (π.app U V m n) (π'.app U V m n) := by
  subst hE
  obtain rfl := eq_of_heq h
  rfl

/-- The section `m ⊠ n` is `(1 ⊗ m) ⊗ (1 ⊗ n)`. -/
theorem externalPairing_app_heq (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U)
    (n : DSections N V) :
    HEq ((externalPairing X Y M N).app U V m n)
      ((pairingOfMaps (transferUnit (prod.fst : X ⨯ Y ⟶ X) M)
        (transferUnit (prod.snd : X ⨯ Y ⟶ Y) N)).app U V m n) :=
  pairing_app_heq (externalProduct_obj_obj_eq M N) (externalPairing_heq M N) U V m n

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- Maps that commute with two module maps, tensored, commute with their pairings. -/
theorem tensorModules_map_pairingOfMaps
    {P P' Q Q' : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))} {φ : P ⟶ P'} {ψ : Q ⟶ Q'}
    {p : DModuleMap (prod.fst : X ⨯ Y ⟶ X) M P} {q : DModuleMap (prod.snd : X ⨯ Y ⟶ Y) N Q}
    {p' : DModuleMap (prod.fst : X ⨯ Y ⟶ X) M' P'} {q' : DModuleMap (prod.snd : X ⨯ Y ⟶ Y) N' Q'}
    {a : M ⟶ M'} {b : N ⟶ N'}
    (hp : ∀ (U : X.left.Opens) (m : DSections M U),
      φ.val.app (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U)) (p.app U m) = p'.app U
          (a.val.app (op U) m))
    (hq : ∀ (V : Y.left.Opens) (n : DSections N V),
      ψ.val.app (op ((prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V)) (q.app V n) = q'.app V
          (b.val.app (op V) n))
    (U : X.left.Opens) (V : Y.left.Opens) (m : DSections M U) (n : DSections N V) :
    ((tensorModules (X ⨯ Y)).map ((φ, ψ) : (P, Q) ⟶ (P', Q'))).val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
        ((pairingOfMaps p q).app U V m n) =
      (pairingOfMaps p' q').app U V (a.val.app (op U) m) (b.val.app (op V) n) := by
  refine (tensorModules_map_sectionTensor _ _ _ _).trans ?_
  exact congrArg₂ (fun s t => sectionTensor _ _ _ s t)
    ((PresheafOfModules.naturality_apply _ (homOfLE inf_le_left).op _).trans (congrArg _ (hp U m)))
    ((PresheafOfModules.naturality_apply _ (homOfLE inf_le_right).op _).trans (congrArg _ (hq V n)))

/-- **The external product of two maps carries `m ⊠ n` to the product of the images.** -/
theorem externalProduct_map_externalPairing (a : M ⟶ M') (b : N ⟶ N') (U : X.left.Opens)
    (V : Y.left.Opens) (m : DSections M U) (n : DSections N V) :
    (((externalProduct X Y).map a).app N ≫ ((externalProduct X Y).obj M').map b).val.app
        (op ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U ⊓ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ V))
        ((externalPairing X Y M N).app U V m n) =
      (externalPairing X Y M' N').app U V (a.val.app (op U) m) (b.val.app (op V) n) :=
  app_map_app_comp_obj_map (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves
    (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves (tensorModules (X ⨯ Y))
    externalProduct_eq a b (P := transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
    (P' := transferPullback (prod.fst : X ⨯ Y ⟶ X) M')
    (Q := transferPullback (prod.snd : X ⨯ Y ⟶ Y) N)
    (Q' := transferPullback (prod.snd : X ⨯ Y ⟶ Y) N') rfl rfl rfl rfl
    (φ := (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.map a) HEq.rfl
    (ψ := (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.map b) HEq.rfl
    (externalPairing_app_heq U V m n)
    (externalPairing_app_heq U V (a.val.app (op U) m) (b.val.app (op V) n))
    (tensorModules_map_pairingOfMaps (P := transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
      (P' := transferPullback (prod.fst : X ⨯ Y ⟶ X) M')
      (Q := transferPullback (prod.snd : X ⨯ Y ⟶ Y) N)
      (Q' := transferPullback (prod.snd : X ⨯ Y ⟶ Y) N')
      (φ := (transferBimodule (prod.fst : X ⨯ Y ⟶ X)).sheafTensorOnSheaves.map a)
      (ψ := (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)).sheafTensorOnSheaves.map b)
      (p := transferUnit (prod.fst : X ⨯ Y ⟶ X) M) (p' := transferUnit (prod.fst : X ⨯ Y ⟶ X) M')
      (q := transferUnit (prod.snd : X ⨯ Y ⟶ Y) N) (q' := transferUnit (prod.snd : X ⨯ Y ⟶ Y) N')
      (a := a) (b := b)
      (fun U m => sheafTensor_map_sheafTmul (transferBimodule (prod.fst : X ⨯ Y ⟶ X)) ⟨U, le_rfl⟩
        a.val (pullbackOperator _ _) m)
      (fun V n => sheafTensor_map_sheafTmul (transferBimodule (prod.snd : X ⨯ Y ⟶ Y)) ⟨V, le_rfl⟩
        b.val (pullbackOperator _ _) n) U V m n)

end SatakePackage.LanglandsSatake

end
