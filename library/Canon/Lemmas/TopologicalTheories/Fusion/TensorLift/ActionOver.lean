/-
The action on cells lying over cells along a module 2-functor.
-/
import Canon.Lemmas.Bicategory.OverPasting
import Canon.Lemmas.Bicategory.SquarePaste
import Canon.HigherFusion.FusionTwo.ModuleFunctor

/-!
# The action on cells over cells

For a module 2-functor `F` an end `e : z ⟶ F X` gives the end `(1 ▷ e) ≫ χ` of `c ▷ z`, and a
square over `F` gives one after an action by a 1-morphism. The action of 2-morphisms and the
comparisons of the action keep cells over cells.

* `FarTopology.Fusion.actEnd`, `FarTopology.Fusion.actSquare`: acted ends and squares.
* `FarTopology.Fusion.overCell_actMap₂`, `FarTopology.Fusion.overCell_actComp`,
  `FarTopology.Fusion.overCell_actId`: the laws.
* `FarTopology.Fusion.overCell_chiId`: the unit law at plain ends.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

section Pastings

/-- Identity squares paste to the identity square. -/
theorem idNat_sqVPaste {B : Type u₁} [Bicategory.{w₁, v₁} B] {x y z : B} (f : x ⟶ y) (g : y ⟶ z) :
    sqVPaste (idNat f) (idNat g) = idNat (f ≫ g) := by
  ext
  simp only [sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  bicategory

end Pastings

open HigherFusion

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)
  {z z' z'' : N} {X X' X'' : M} {e : z ⟶ F.obj X} {e' : z' ⟶ F.obj X'} {e'' : z'' ⟶ F.obj X''}

/-- The end `c ▷ z ⟶ c ▷ F X ⟶ F (c ▷ X)`. -/
def actEnd (c : C) {z : N} {X : M} (e : z ⟶ F.obj X) : B.actObj c z ⟶ F.obj (A.actObj c X) :=
  B.actHom (𝟙 c) e ≫ F.χApp c X

/-- A square over `F` acted on by a 1-morphism. -/
def actSquare {c c' : C} (f : c ⟶ c') {u : z ⟶ z'} {p : X ⟶ X'}
    (n : u ≫ e' ≅ e ≫ F.map p) :
    B.actHom f u ≫ actEnd F c' e' ≅ actEnd F c e ≫ F.map (A.actHom f p) :=
  pasteNat (B.actNat (idNat f) n) (F.χNat f p)

section Act

variable {c c' c'' : C} {f f' : c ⟶ c'} {u u' : z ⟶ z'} {p p' : X ⟶ X'}
  {n : u ≫ e' ≅ e ≫ F.map p} {n' : u' ≫ e' ≅ e ≫ F.map p'}

/-- A pair of 2-morphisms acts on cells over cells. -/
theorem overCell_actMap₂ (θ : f ⟶ f') {t : u ⟶ u'} {s : p ⟶ p'}
    (h : F.toPseudofunctor.OverCell n n' t s) :
    F.toPseudofunctor.OverCell (actSquare F f n) (actSquare F f' n')
      (B.act.map₂ (θ ×ₘ t)) (A.act.map₂ (θ ×ₘ s)) := by
  have hB : LegsComm (B.actNat (idNat f) n) (B.actNat (idNat f') n')
      (B.act.map₂ (θ ×ₘ t)) (B.act.map₂ (θ ×ₘ F.map₂ s)) :=
    B.act.mapSq_legs (u₀ := f ×ₘ u) (u₁ := f' ×ₘ u') (u₀' := f ×ₘ F.map p) (u₁' := f' ×ₘ F.map p')
      (x := 𝟙 c ×ₘ e) (y := 𝟙 c' ×ₘ e')
      (σ := Iso.prod (idNat f) n) (σ' := Iso.prod (idNat f') n')
      (μ := θ ×ₘ t) (μ' := θ ×ₘ F.map₂ s) (Prod.ext (LegsComm.idNat θ) h)
  exact hB.pasteNat (F.χ.naturality_naturality (f := f ×ₘ p) (g := f' ×ₘ p') (θ ×ₘ s))

/-- Isomorphisms act on cells over cells. -/
theorem overCell_actHomIso (θ : f ≅ f') {t : u ≅ u'} {s : p ≅ p'}
    (h : F.toPseudofunctor.OverCell n n' t.hom s.hom) :
    F.toPseudofunctor.OverCell (actSquare F f n) (actSquare F f' n')
      (B.actHomIso θ t).hom (A.actHomIso θ s).hom :=
  overCell_actMap₂ F θ.hom h

/-- The composition comparisons of the action lie over one another. -/
theorem overCell_actComp (f : c ⟶ c') (g : c' ⟶ c'') {v : z' ⟶ z''} {q : X' ⟶ X''}
    (n : u ≫ e' ≅ e ≫ F.map p) (m : v ≫ e'' ≅ e' ≫ F.map q) :
    F.toPseudofunctor.OverCell
      (F.toPseudofunctor.compOver (actSquare F f n) (actSquare F g m))
      (actSquare F (f ≫ g) (F.toPseudofunctor.compOver n m))
      (B.actComp f g u v).hom (A.actComp f g p q).hom := by
  have hT : LegsComm (sqVPaste (B.actNat (idNat f) n) (B.actNat (idNat g) m))
      (B.actNat (idNat (f ≫ g)) (sqVPaste n m))
      (B.actComp f g u v).hom (B.actComp f g (F.map p) (F.map q)).hom := by
    rw [← idNat_sqVPaste]
    exact B.act.mapSq_sqVPaste (u := f ×ₘ u) (u' := f ×ₘ F.map p) (v := g ×ₘ v)
      (v' := g ×ₘ F.map q) (x := 𝟙 c ×ₘ e) (y := 𝟙 c' ×ₘ e') (z := 𝟙 c'' ×ₘ e'')
      (Iso.prod (idNat f) n) (Iso.prod (idNat g) m)
  have hC : LegsComm (B.actNat (idNat (f ≫ g)) (sqVPaste n m))
      (B.actNat (idNat (f ≫ g)) (F.toPseudofunctor.compOver n m))
      (B.act.map₂ (𝟙 (f ≫ g) ×ₘ 𝟙 (u ≫ v)))
      (B.act.map₂ (𝟙 (f ≫ g) ×ₘ (F.mapComp p q).inv)) :=
    B.act.mapSq_legs (u₀ := (f ≫ g) ×ₘ (u ≫ v)) (u₁ := (f ≫ g) ×ₘ (u ≫ v))
      (u₀' := (f ≫ g) ×ₘ (F.map p ≫ F.map q)) (u₁' := (f ≫ g) ×ₘ F.map (p ≫ q))
      (x := 𝟙 c ×ₘ e) (y := 𝟙 c'' ×ₘ e'')
      (σ := Iso.prod (idNat (f ≫ g)) (sqVPaste n m))
      (σ' := Iso.prod (idNat (f ≫ g)) (F.toPseudofunctor.compOver n m))
      (μ := 𝟙 (f ≫ g) ×ₘ 𝟙 (u ≫ v)) (μ' := 𝟙 (f ≫ g) ×ₘ (F.mapComp p q).inv)
      (Prod.ext (LegsComm.idNat (𝟙 (f ≫ g))) (Pseudofunctor.OverCell.compOver_legsComm n m))
  have hχ : LegsComm (sqVPaste (F.χNat f p) (F.χNat g q)) (F.χNat (f ≫ g) (p ≫ q))
      ((B.actComp f g (F.map p) (F.map q)).hom ≫
        B.act.map₂ (𝟙 (f ≫ g) ×ₘ (F.mapComp p q).inv))
      ((F.mapComp (A.actHom f p) (A.actHom g q)).inv ≫ F.map₂ (A.actComp f g p q).hom) :=
    F.χ.naturality_sqVPaste (f ×ₘ p : (c, X) ⟶ (c', X')) (g ×ₘ q : (c', X') ⟶ (c'', X''))
  have hK := (hT.comp hC).pasteNat hχ
  rw [pasteNat_sqVPaste] at hK
  refine LegsComm.of_eq ((LegsComm.inv (Iso.refl _) (F.mapComp _ _).symm
    (Pseudofunctor.OverCell.compOver_legsComm (actSquare F f n) (actSquare F g m))).comp hK) ?_ ?_
  · erw [B.act.map₂_id]
    simp
  · simp

/-- The unit comparisons of the action lie over one another. -/
theorem overCell_actId (c : C) (e : z ⟶ F.obj X) :
    F.toPseudofunctor.OverCell (actSquare F (𝟙 c) (F.toPseudofunctor.idOver e))
      (F.toPseudofunctor.idOver (actEnd F c e)) (B.actIdIso c z).hom (A.actIdIso c X).hom := by
  have hC : LegsComm (B.actNat (idNat (𝟙 c)) (unitSquare e))
      (B.actNat (idNat (𝟙 c)) (F.toPseudofunctor.idOver e))
      (B.act.map₂ (𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 z))) (B.act.map₂ (𝟙 (𝟙 c) ×ₘ (F.mapId X).inv)) :=
    B.act.mapSq_legs (u₀ := 𝟙 c ×ₘ 𝟙 z) (u₁ := 𝟙 c ×ₘ 𝟙 z)
      (u₀' := 𝟙 c ×ₘ 𝟙 (F.obj X)) (u₁' := 𝟙 c ×ₘ F.map (𝟙 X))
      (x := 𝟙 c ×ₘ e) (y := 𝟙 c ×ₘ e)
      (σ := Iso.prod (idNat (𝟙 c)) (unitSquare e))
      (σ' := Iso.prod (idNat (𝟙 c)) (F.toPseudofunctor.idOver e))
      (μ := 𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 z)) (μ' := 𝟙 (𝟙 c) ×ₘ (F.mapId X).inv)
      (Prod.ext (LegsComm.idNat (𝟙 (𝟙 c))) (Pseudofunctor.OverCell.idOver_legsComm e))
  have hT : LegsComm (B.actNat (idNat (𝟙 c)) (unitSquare e)) (unitSquare (B.actHom (𝟙 c) e))
      (B.actIdIso c z).hom (B.actIdIso c (F.obj X)).hom := by
    have h := mapSquare_unitSquare B.act (𝟙 c ×ₘ e : (c, z) ⟶ (c, F.obj X))
    have he : unitSquare (𝟙 c) = idNat (𝟙 c) := Iso.ext (by simp [unitSquare, idNat])
    rw [← he]
    exact h
  have hχ : LegsComm (F.χNat (𝟙 c) (𝟙 X)) (unitSquare (F.χApp c X))
      (B.actHomIso (Iso.refl (𝟙 c)) (F.mapId X) ≪≫ B.actIdIso c (F.obj X)).hom
      (F.map₂Iso (A.actIdIso c X) ≪≫ F.mapId _).hom := by
    unfold LegsComm
    simp only [unitSquare, Iso.trans_hom, Iso.symm_hom]
    exact (F.χ.naturality_id (c, X)).symm
  have hK := LegsComm.pasteNat
    (LegsComm.comp (LegsComm.inv (Iso.refl _)
      (B.actHomIso (Iso.refl (𝟙 c)) (F.mapId X).symm) (LegsComm.of_eq hC (B.act.map₂_id _) rfl))
      hT)
    (LegsComm.of_eq hχ rfl rfl)
  rw [pasteNat_unitSquare] at hK
  refine LegsComm.of_eq (LegsComm.comp hK
    (Pseudofunctor.OverCell.idOver_legsComm (actEnd F c e))) ?_ ?_
  · simp
  · simp

end Act

section Chi

variable {c c' c'' : C} {m m' m'' : M}

/-- The unit comparisons at plain ends. -/
theorem overCell_chiId (c : C) (m : M) :
    F.toPseudofunctor.OverCell (F.χNat (𝟙 c) (𝟙 m)) (F.toPseudofunctor.idOver (F.χApp c m))
      (B.actHomIso (Iso.refl (𝟙 c)) (F.mapId m) ≪≫ B.actIdIso c (F.obj m)).hom
      (A.actIdIso c m).hom := by
  have hχ : LegsComm (F.χNat (𝟙 c) (𝟙 m)) (unitSquare (F.χApp c m))
      (B.actHomIso (Iso.refl (𝟙 c)) (F.mapId m) ≪≫ B.actIdIso c (F.obj m)).hom
      (F.map₂Iso (A.actIdIso c m) ≪≫ F.mapId _).hom := by
    unfold LegsComm
    simp only [unitSquare, Iso.trans_hom, Iso.symm_hom]
    exact (F.χ.naturality_id (c, m)).symm
  refine LegsComm.of_eq (LegsComm.comp hχ
    (Pseudofunctor.OverCell.idOver_legsComm (F.χApp c m))) ?_ ?_
  · simp
  · simp

end Chi

end FarTopology.Fusion

end
