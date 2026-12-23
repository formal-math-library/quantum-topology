/-
Passing a 1-morphism of the acting bicategory through a module 2-functor.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Comparison

/-!
# Passing a 1-morphism through a module 2-functor

For a module 2-functor `F` the naturality of the comparisons at `f : x ⟶ x'` and an identity is a
modification between passing `x` and passing `x'`, and it carries the cell of passing `x` to that
of passing `x'`.

## Main definitions

* `FarTopology.Fusion.passModification`: the modification.

## Main results

* `FarTopology.Fusion.passSquare_naturality₃`: passing is natural in all three variables.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- **Passing is natural** in the passed object, the passing one and the point. -/
theorem passSquare_naturality₃ (β : Braiding MC.toTensorAssociator) {x x' c c' : C} {m m' : M}
    (h : x ⟶ x') (f : c ⟶ c') (y : m ⟶ m') :
    SquareComm
      (pasteNat (Twist.twistNat B β f h (F.map y))
        (pasteNat (B.actNat (idNat h) (F.χNat f y)) (F.χNat h (A.actHom f y))))
      (pasteNat (pasteNat (B.actNat (idNat f) (F.χNat h y))
          (F.χNat f (A.actHom h y)))
        (F.toPseudofunctor.mapSquare (Twist.twistNat A β f h y)))
      (passSquare F β x c m).hom (passSquare F β x' c' m').hom :=
  compOver_squareComm F (liftCell_naturality F f h y)
    (compOver_squareComm F (passNat_squareComm F (β.bNat f h) y)
      (SquareComm.inv (F.ω x c m) (F.ω x' c' m') (F.ω_naturality h f y)))

/-- The transformation `f ▷ F -` followed by passing `x'` is passing `x` followed by the image
of `f ▷ -`. -/
def passModification {x x' : C} (f : x ⟶ x') :
    preHom F.toPseudofunctor (actTrans B f) ≫ passTrans F x' ≅
      passTrans F x ≫ postHom (actTrans A f) F.toPseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk (fun m => passNat F f m) fun {m m'} y => by
    have h := passNat_squareComm F (idNat f).symm y
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    rw [show (preHom F.toPseudofunctor (actTrans B f)).naturality y =
        B.actNat (idNat f).symm (idNat (F.map y)) from actTrans_naturality B f (F.map y),
      show (postHom (actTrans A f) F.toPseudofunctor).naturality y =
        F.toPseudofunctor.mapSquare (A.actNat (idNat f).symm (idNat y)) from
        (congrArg (fun n => F.toPseudofunctor.mapSquare n) (actTrans_naturality A f y))]
    exact h

/-- The unit constraint of the naturality of `χ`, as commuting 2-cells between legs. -/
theorem chiNat_id_legsComm (c : C) (m : M) :
    LegsComm (F.χNat (𝟙 c) (𝟙 m)) (idNat (F.χApp c m)).symm
      (B.act.map₂ (f := 𝟙 c ×ₘ F.map (𝟙 m)) (g := 𝟙 c ×ₘ 𝟙 (F.obj m))
        (𝟙 (𝟙 c) ×ₘ (F.mapId m).hom) ≫ (B.actIdIso c (F.obj m)).hom)
      (F.map₂ (A.actIdIso c m).hom ≫ (F.mapId (A.actObj c m)).hom) := by
  have h := F.χ.naturality_id (c, m)
  have e₁ : (((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act).mapId (c, m) =
      B.act.map₂Iso (Iso.prod (Iso.refl (𝟙 c)) (F.mapId m)) ≪≫ B.act.mapId (c, F.obj m) := rfl
  unfold LegsComm
  simp only [idNat, Iso.symm_hom]
  exact h.symm

/-- The commutation at an identity, as commuting 2-cells between legs with the comparison. -/
theorem twistNat_id_legsComm (β : Braiding MC.toTensorAssociator) {x x' : C} (f : x ⟶ x')
    (c : C) {m : N} {z : m ⟶ m} (e : z ≅ 𝟙 m) :
    LegsComm (Twist.twistNat B β (𝟙 c) f z) (Twist.comparisonCell B β f c m).symm
      (B.actHomIso (Iso.refl (𝟙 c)) (B.actHomIso (Iso.refl f) e)).hom
      (B.actHomIso (Iso.refl f)
        (B.actHomIso (Iso.refl (𝟙 c)) e ≪≫ B.actIdIso c m)).hom := by
  have h := Twist.twistNat_legsComm B β (𝟙 (𝟙 c)) (𝟙 f) e.hom
  unfold LegsComm at h ⊢
  simp only [Twist.comparisonCell, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂Iso_inv, Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv,
    Iso.trans_hom]
  rw [← Category.assoc, h, Category.assoc, ← Bicategory.whiskerLeft_comp,
    ← PrelaxFunctor.map₂_comp, prod_comp, Category.id_comp]

/-- Passing at an identity, as commuting 2-cells between legs with the naturality of `χ`. -/
theorem chiNat_pass_legsComm {c c' : C} (f : c ⟶ c') {m : M} {z : m ⟶ m} (e : z ≅ 𝟙 m) :
    LegsComm (F.χNat f z) (passNat F f m)
      (B.actHomIso (Iso.refl f)
        (F.toPseudofunctor.map₂Iso e ≪≫ F.toPseudofunctor.mapId m)).hom
      (F.toPseudofunctor.map₂Iso (A.actHomIso (Iso.refl f) e)).hom := by
  have h : LegsComm (F.χNat f z) (F.χNat f (𝟙 m))
      (B.actHomIso (Iso.refl f) (F.toPseudofunctor.map₂Iso e)).hom
      (F.toPseudofunctor.map₂Iso (A.actHomIso (Iso.refl f) e)).hom :=
    F.χ.naturality_naturality (a := (c, m)) (b := (c', m)) (f := f ×ₘ z) (g := f ×ₘ 𝟙 m)
      (𝟙 f ×ₘ e.hom)
  have h' : LegsComm (F.χNat f (𝟙 m)) (passNat F f m)
      (B.actHomIso (Iso.refl f) (F.toPseudofunctor.mapId m)).hom (𝟙 _) := by
    simp [LegsComm, passNat]
  have h'' := h.comp h'
  simp only [Category.comp_id, ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    Iso.refl_hom, Iso.trans_hom, ← PrelaxFunctor.map₂_comp] at h'' ⊢
  rw [show ((𝟙 f ×ₘ F.map₂ e.hom) : (f ×ₘ F.map z : (c, F.obj m) ⟶ (c', F.obj m)) ⟶
        (f ×ₘ F.map (𝟙 m))) ≫ (𝟙 f ×ₘ (F.mapId m).hom) =
      (𝟙 f ×ₘ (F.map₂ e.hom ≫ (F.mapId m).hom)) from Prod.ext (Category.comp_id _) rfl] at h''
  exact h''

/-- The action of a fixed square on commuting 2-cells between legs. -/
theorem actNat_legsComm₂ {a b a' b' : C} {p : a ⟶ a'} {p' : b ⟶ b'} {g : a ⟶ b} {g' : a' ⟶ b'}
    {y z y' z' : N} {q q₂ : y ⟶ y'} {r r₂ : z ⟶ z'} {v : y ⟶ z} {v' : y' ⟶ z'}
    (σ : p ≫ g' ≅ g ≫ p') {n : q ≫ v' ≅ v ≫ r} {n₂ : q₂ ≫ v' ≅ v ≫ r₂} (i : q ≅ q₂) (j : r ≅ r₂)
    (h : LegsComm n n₂ i.hom j.hom) :
    LegsComm (B.actNat σ n) (B.actNat σ n₂) (B.actHomIso (Iso.refl p) i).hom
      (B.actHomIso (Iso.refl p') j).hom := by
  let u₁ : (a, y) ⟶ (a', y') := p ×ₘ q
  let u₂ : (a, y) ⟶ (a', y') := p ×ₘ q₂
  let w₁ : (b, z) ⟶ (b', z') := p' ×ₘ r
  let w₂ : (b, z) ⟶ (b', z') := p' ×ₘ r₂
  let x₀ : (a, y) ⟶ (b, z) := g ×ₘ v
  let x₁ : (a', y') ⟶ (b', z') := g' ×ₘ v'
  let n' : u₁ ≫ x₁ ≅ x₀ ≫ w₁ := Iso.prod σ n
  let n₂' : u₂ ≫ x₁ ≅ x₀ ≫ w₂ := Iso.prod σ n₂
  let s₀ : u₁ ⟶ u₂ := 𝟙 p ×ₘ i.hom
  let t₀ : w₁ ⟶ w₂ := 𝟙 p' ×ₘ j.hom
  have hp : LegsComm n' n₂' s₀ t₀ := Prod.ext (LegsComm.refl σ) h
  exact B.act.mapSquare_legsComm hp

/-- The passing cells at identities, with the squares of the 1-morphism. -/
theorem passSquare_squareComm (β : Braiding MC.toTensorAssociator) {x x' : C} (f : x ⟶ x')
    (c : C) (m : M) :
    SquareComm
      (pasteNat (Twist.comparisonCell B β f c (F.obj m)).symm
        (pasteNat (B.actNat (idNat f) (idNat (F.χApp c m)).symm) (passNat F f (A.actObj c m))))
      (pasteNat (pasteNat (B.actNat (idNat (𝟙 c)) (passNat F f m))
          (F.χNat (𝟙 c) (A.actHom f (𝟙 m))))
        (F.toPseudofunctor.mapSquare (Twist.comparisonCell A β f c m).symm))
      (passSquare F β x c m).hom (passSquare F β x' c m).hom := by
  let e := F.toPseudofunctor.mapId m
  let e' := F.toPseudofunctor.map₂Iso (A.actIdIso c m) ≪≫
    F.toPseudofunctor.mapId (A.actObj c m)
  let s := B.actHomIso (Iso.refl (𝟙 c)) (B.actHomIso (Iso.refl f) e)
  let t₃ := F.toPseudofunctor.map₂Iso (A.actHomIso (Iso.refl f) (A.actIdIso c m))
  have h₂ := actNat_legsComm₂ (B := B) (idNat f)
    (B.actHomIso (Iso.refl (𝟙 c)) e ≪≫ B.actIdIso c (F.obj m)) e' (chiNat_id_legsComm F c m)
  have hn : LegsComm (F.χNat f (𝟙 m)) (passNat F f m)
      (B.actHomIso (Iso.refl f) e).hom
      (Iso.refl (F.map (A.actHom f (𝟙 m)))).hom := by
    simp [LegsComm, passNat, e]
  have h₄ := actNat_legsComm₂ (B := B) (idNat (𝟙 c)) _ _ hn
  have h₆ : LegsComm (F.toPseudofunctor.mapSquare (Twist.twistNat A β (𝟙 c) f (𝟙 m)))
      (F.toPseudofunctor.mapSquare (Twist.comparisonCell A β f c m).symm) (𝟙 _) t₃.hom := by
    have h := F.toPseudofunctor.mapSquare_legsComm
      (twistNat_id_legsComm (B := A) β f c (Iso.refl (𝟙 m)))
    have e₁ : (F.toPseudofunctor.map₂Iso
        (A.actHomIso (Iso.refl (𝟙 c)) (A.actHomIso (Iso.refl f) (Iso.refl (𝟙 m))))).hom = 𝟙 _ := by
      simp only [ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
      erw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    have e₂ : A.actHomIso (Iso.refl (𝟙 c)) (Iso.refl (𝟙 m)) ≪≫ A.actIdIso c m =
        A.actIdIso c m := by
      ext
      simp only [ActionData.actHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
        Iso.refl_hom]
      erw [PrelaxFunctor.map₂_id, Category.id_comp]
    rw [e₂] at h
    exact e₁ ▸ h
  have h₅ : LegsComm (F.χNat (𝟙 c) (A.actHom f (𝟙 m))) (F.χNat (𝟙 c) (A.actHom f (𝟙 m)))
      (B.actHomIso (Iso.refl (𝟙 c)) (Iso.refl (F.map (A.actHom f (𝟙 m))))).hom (𝟙 _) := by
    simp only [LegsComm, ActionData.actHomIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
      Iso.refl_hom, Bicategory.whiskerLeft_id, Category.comp_id]
    erw [PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp]
  exact (passSquare_naturality₃ F β f (𝟙 c) (𝟙 m)).of_legsComm_iso s t₃
    ((twistNat_id_legsComm β f c e).pasteNat
      (h₂.pasteNat (chiNat_pass_legsComm F f (A.actIdIso c m))))
    ((h₄.pasteNat h₅).pasteNat h₆)

end FarTopology.Fusion

end
