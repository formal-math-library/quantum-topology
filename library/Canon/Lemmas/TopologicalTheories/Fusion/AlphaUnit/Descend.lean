/-
Descent of module transformations with the image it has after whiskering.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Descent

/-!
# The descended transformation lies over the given one

A module transformation over the image of `t` along a locally fully faithful module 2-functor `G`
descends to one over `t` whose whiskering with `G` is isomorphic to it by the given modification.

* `FarTopology.Fusion.descend`: the transformation over `t`.
* `FarTopology.Fusion.descendIso`: its comparison with the given one.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.ModuleTwoFunctor ModuleTwoFunctorData ActionData

/-- An image pasted with a square, read backwards. -/
theorem core_image_symm {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {a a' b c d o : Q} (χ : a ⟶ b)
    {x : b ⟶ d} {f₁ f₂ : b ⟶ o} {y : d ⟶ o} {u : a ⟶ a'} {χ' : a' ⟶ c} {z : c ⟶ o} {w : b ⟶ c}
    (n : u ≫ χ' ≅ χ ≫ w) (p : f₁ ≅ x ≫ y) (f : f₁ ≅ f₂) (q : f₂ ≅ w ≫ z) :
    α_ χ x y ≪≫ whiskerLeftIso χ (p.symm ≪≫ f ≪≫ q) ≪≫ (α_ χ w z).symm ≪≫
        whiskerRightIso n.symm z ≪≫ α_ u χ' z =
      (pasteNat n (q.symm ≪≫ f.symm ≪≫ p)).symm := by
  ext
  simp [pasteNat]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {F F' : ModuleTwoFunctor A B} (G : ModuleTwoFunctor B D)
  [∀ n n' : N, (G.mapFunctor n n').Full] [∀ n n' : N, (G.mapFunctor n n').Faithful]
  (t : F.toPseudofunctor ⟶ F'.toPseudofunctor) (T : F.comp G ⟶ F'.comp G)
  (e : T.trans ≅ Pseudofunctor.StrongTrans.postWhisker t G.toPseudofunctor)

/-- The comparison whose image is that of the given transformation. -/
def descendComparison (c : C) (m : M) :
    F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ F'.χApp c m :=
  (exists_preimage_comparison G t c m ((T.transport e).comparison c m)).choose

/-- Its image. -/
theorem descendComparison_spec (c : C) (m : M) :
    ((T.transport e).comparison c m).symm =
      pasteNat (G.χNat (𝟙 c) (t.app m))
        (G.toPseudofunctor.mapSquare (descendComparison G t T e c m).symm) :=
  (exists_preimage_comparison G t c m ((T.transport e).comparison c m)).choose_spec

/-- It is a modification. -/
theorem descendComparison_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (pasteNat (F.χNat f x) (t.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (t.naturality x)) (F'.χNat f x))
      (descendComparison G t T e c m).hom (descendComparison G t T e c' m').hom :=
  comparison_naturality_of_preimage G t (descendComparison_spec G t T e) f x
    ((T.transport e).comparison_naturality f x)

/-- It satisfies the associativity equation. -/
theorem descendComparison_assoc (a b : C) (m : M) :
    F.χApp (MC.tensorObj a b) m ◁ (t.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ t.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
        (descendComparison G t T e a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (descendComparison G t T e b m)).hom ▷
          F'.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (descendComparison G t T e (MC.tensorObj a b) m).hom ▷ F'.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (t.app m) ◁ (F'.ω a b m).hom ⊗≫
      (B.assocIdNat a b (t.app m)).hom ▷
        (B.actHom (𝟙 a) (F'.χApp b m) ≫ F'.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ :=
  assocPrism_of_isoNat (F.ω a b m) (F'.ω a b m)
    (t.naturality (A.assocApp a b m)) (descendComparison G t T e (MC.tensorObj a b) m)
    (descendComparison G t T e a (A.actObj b m))
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (descendComparison G t T e b m))
    (B.assocIdNat a b (t.app m))
    (comparison_assoc_of_preimage G t (descendComparison_spec G t T e) a b m
      (isoNat_of_assocPrism (compω F G a b m) (compω F' G a b m)
        ((T.transport e).trans.naturality (A.assocApp a b m))
        ((T.transport e).comparison (MC.tensorObj a b) m)
        ((T.transport e).comparison a (A.actObj b m))
        (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) ((T.transport e).comparison b m))
        (D.assocIdNat a b ((T.transport e).trans.app m)) ((T.transport e).assoc_axiom a b m)))

/-- **The descended transformation.** -/
def descend : F ⟶ F' where
  trans := t
  comparison := descendComparison G t T e
  comparison_naturality f x := descendComparison_naturality G t T e f x
  assoc_axiom := descendComparison_assoc G t T e
  unit_axiom m := F.unit_axiom_of_assoc_axiom m (G := F') t (descendComparison G t T e)
    (fun f x => descendComparison_naturality G t T e f x) (descendComparison_assoc G t T e)

/-- **The descended transformation whiskered with `G` is the given one.** -/
def descendIso : T ≅ (Transformation.postWhisker (descend G t T e) G : F.comp G ⟶ F'.comp G) :=
  ModuleTwoFunctor.isoMk e fun c m => by
    have h : postComparison (descend G t T e) G c m = (T.transport e).comparison c m := by
      rw [← Iso.symm_symm_eq ((T.transport e).comparison c m), descendComparison_spec]
      exact core_image_symm (G.χApp c (F.obj m)) (G.χNat (𝟙 c) (t.app m))
        (G.mapComp (F.χApp c m) (t.app (A.actObj c m)))
        (G.map₂Iso (descendComparison G t T e c m))
        (G.mapComp (B.actHom (𝟙 c) (t.app m)) (F'.χApp c m))
    change _ ≫ (postComparison (descend G t T e) G c m).hom = _
    rw [h]
    simp [Transformation.transport, transportComparison, Reduction.modAppIso, actHomIso]
    exact (whiskerLeftIso ((F.comp G).χApp c m)
      (Reduction.modAppIso e (A.actObj c m))).hom_inv_id_assoc _

end FarTopology.Fusion

end
