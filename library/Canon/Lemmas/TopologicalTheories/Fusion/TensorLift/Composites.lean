/-
Lift cells of composite module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.HigherFusion.FusionTwo.ModuleWhiskering
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.LiftCell

/-!
# Lift cells of composites

The lift cell of a composite is the lift cell of the second 2-functor pasted with the image of
that of the first.

* `FarTopology.Fusion.compMerge`: the comparison of the two iterated commutations.
* `FarTopology.Fusion.liftCell_comp`: the law.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.ModuleTwoFunctor
open HigherFusion.Reduction (modAppIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D)

/-- Commuting twice with `G` and the image of commuting twice with `F`, read as commuting twice
with the composite. -/
def compMerge (a b : C) (m : M) :
    (D.actHom (𝟙 a) (G.χApp b (F.obj m)) ≫ G.χApp a (B.actObj b (F.obj m))) ≫
        G.map (B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)) ≅
      D.actHom (𝟙 a) (compχApp F G b m) ≫ compχApp F G a (A.actObj b m) :=
  whiskerLeftIso _ (G.mapComp _ _) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (D.actHom (𝟙 a) (G.χApp b (F.obj m)))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (G.χNat (𝟙 a) (F.χApp b m)).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (D.actComp (𝟙 a) (𝟙 a) (G.χApp b (F.obj m)) (G.map (F.χApp b m)) ≪≫
      D.actHomIso (λ_ (𝟙 a)) (Iso.refl _)) (compχApp F G a (A.actObj b m))

/-- The cells of a composite and their pasting, over plain cells. -/
theorem core_compCell {Q : Type*} [Bicategory Q] {O X₀ Y₀ A₁ B₁ U T : Q} {la : O ⟶ A₁}
    {h1 : A₁ ⟶ B₁} {h2 : B₁ ⟶ U} {x : O ⟶ X₀} {Gl : X₀ ⟶ U} {Gg : X₀ ⟶ Y₀} {Gf : Y₀ ⟶ T}
    {GH : U ⟶ T} {V : Q} {p : U ⟶ V} {q : V ⟶ T} {B₂ : Q} {r : B₁ ⟶ B₂} {h2' : B₂ ⟶ V}
    {t : A₁ ⟶ B₂} (W : Gg ≫ Gf ≅ Gl ≫ GH) (Kc : GH ≅ p ≫ q) (w : x ≫ Gl ≅ la ≫ h1 ≫ h2)
    (N : r ≫ h2' ≅ h2 ≫ p) (Mg : h1 ≫ r ≅ t) :
    SquareComm (pasteNat w.symm W.symm)
      (α_ x Gg Gf ≪≫ whiskerLeftIso x (W ≪≫ whiskerLeftIso Gl Kc) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso w (p ≫ q) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso la (α_ _ _ _ ≪≫
          whiskerLeftIso h1 ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm q ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso Mg (h2' ≫ q))).symm
      (Iso.refl (x ≫ Gg)).hom
      (whiskerLeftIso (h1 ≫ h2) Kc ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso h1 ((α_ _ _ _).symm ≪≫ whiskerRightIso N.symm q ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso Mg (h2' ≫ q)).hom := by
  unfold SquareComm
  rw [Iso.refl_hom, id_whiskerRight, Category.comp_id, Iso.symm_hom, Iso.comp_inv_eq]
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ la ◁ (h1 ≫ h2) ◁ Kc.hom ⊗≫ la ◁ h1 ◁ (N.inv ▷ q) ⊗≫
          la ◁ (Mg.hom ▷ (h2' ≫ q)) := by bicategory
    _ = 𝟙 _ ⊗≫ (w.inv ≫ w.hom) ▷ GH ⊗≫ la ◁ (h1 ≫ h2) ◁ Kc.hom ⊗≫
          la ◁ h1 ◁ (N.inv ▷ q) ⊗≫ la ◁ (Mg.hom ▷ (h2' ≫ q)) := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ w.inv ▷ GH ⊗≫ x ◁ (W.inv ≫ W.hom) ⊗≫ (w.hom ▷ GH ≫
          (la ≫ h1 ≫ h2) ◁ Kc.hom) ⊗≫
          la ◁ h1 ◁ (N.inv ▷ q) ⊗≫ la ◁ (Mg.hom ▷ (h2' ≫ q)) := by
      rw [Iso.inv_hom_id W]; bicategory
    _ = _ := by
      rw [← whisker_exchange]; bicategory

/-- The associativity cell of a composite as a pasting of those of its factors. -/
theorem squareComm_compω (a b : C) (m : M) :
    SquareComm (pasteNat (G.ω a b (F.obj m)).symm (G.toPseudofunctor.mapSquare (F.ω a b m).symm))
      (compω F G a b m).symm (Iso.refl _).hom (compMerge F G a b m).hom := by
  have e : G.toPseudofunctor.mapSquare (F.ω a b m).symm =
      ((G.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω a b m) ≪≫ G.mapComp _ _).symm := by
    refine Iso.ext ?_
    simp [Pseudofunctor.mapSquare]
    rfl
  rw [e]
  have h : compω F G a b m = α_ _ _ _ ≪≫
      whiskerLeftIso _ (((G.mapComp _ _).symm ≪≫ G.map₂Iso (F.ω a b m) ≪≫ G.mapComp _ _) ≪≫
        whiskerLeftIso _ (G.mapComp _ _)) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (G.ω a b (F.obj m)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (G.χNat (𝟙 a) (F.χApp b m)).symm _ ≪≫ α_ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫
        whiskerRightIso (D.actComp (𝟙 a) (𝟙 a) (G.χApp b (F.obj m)) (G.map (F.χApp b m)) ≪≫
          D.actHomIso (λ_ (𝟙 a)) (Iso.refl _)) (compχApp F G a (A.actObj b m))) := by
    simp only [compω, Pseudofunctor.mapComp₃, Iso.trans_assoc]
    rfl
  rw [h]
  exact core_compCell _ _ _ _ _

/-- **The lift cell of a composite.** -/
theorem liftCell_comp (a b : C) (m : M) :
    SquareComm
      (pasteNat (liftCell G a b (F.obj m)) (G.toPseudofunctor.mapSquare (liftCell F a b m)))
      (liftCell (F.comp G) a b m) (compMerge F G a b m).hom (Iso.refl _).hom := by
  have h := SquareComm.pasteNat_mateSquare
    (l₁ := D.assocApp a b (G.obj (F.obj m)))
    (G.toPseudofunctor.mapUnitIso (modAppIso B.assoc.unit ((a, b), F.obj m)))
    (G.toPseudofunctor.mapCounitIso (modAppIso B.assoc.counit ((a, b), F.obj m)))
    (Pseudofunctor.mapAdjunction G.toPseudofunctor
      (B.assoc.appAdjunction ((a, b), F.obj m))).left_triangle
    (Pseudofunctor.mapUnitIso_comp F.toPseudofunctor G.toPseudofunctor
      (modAppIso A.assoc.unit ((a, b), m))).symm
    (modAppIso D.assoc.counit ((a, b), G.obj (F.obj m))) (squareComm_compω F G a b m)
  have e : G.toPseudofunctor.mapSquare (liftCell F a b m) =
      mateSquare (G.toPseudofunctor.mapUnitIso (F.toPseudofunctor.mapUnitIso
          (modAppIso A.assoc.unit ((a, b), m))))
        (G.toPseudofunctor.mapCounitIso (modAppIso B.assoc.counit ((a, b), F.obj m)))
        (G.toPseudofunctor.mapSquare (F.ω a b m).symm) :=
    Pseudofunctor.mapSquare_mateSquare _ _ _ _
  exact h.trans (congrArg (fun z => (pasteNat (liftCell G a b (F.obj m)) z).hom ≫ _) e.symm)

end FarTopology.Fusion

end
