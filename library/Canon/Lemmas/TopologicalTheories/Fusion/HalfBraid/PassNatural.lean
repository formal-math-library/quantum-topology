/-
Passing an object commutes with module transformations.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CellLaw
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassTransformation
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Transformation
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Transformations

/-!
# Passing an object and module transformations

A module transformation carries the square of passing `x` through its source to that of passing
`x` through its target. So its comparisons at `x` form an invertible module modification.

* `FarTopology.Fusion.passSquare_transformation`: the law of the squares.
* `FarTopology.Fusion.passTransformationIso`: the invertible module modification.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

section Plain

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {F G : M ⥤ᵖ N} (θ : F ⟶ G)

/-- Three squares pasted side by side, read backwards. -/
theorem symm_sqVPaste₃ {D : Type u} [Bicategory.{w, v} D] {a a' b b' c c' d d' : D}
    {u : a ⟶ a'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : b ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}
    {z : c ⟶ c'} {r : c ⟶ d} {r' : c' ⟶ d'} {t : d ⟶ d'} (n : u ≫ x' ≅ x ≫ v)
    (σ : y ≫ z ≅ v ≫ y') (m : z ≫ r' ≅ r ≫ t) :
    (sqVPaste n.symm (sqVPaste σ m.symm)).symm = pasteNat n (pasteNat σ.symm m) := by
  ext
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

/-- A transformation commutes with the composition constraints. -/
theorem squareComm_mapComp_transSq {X Y Z : M} (p : X ⟶ Y) (q : Y ⟶ Z) :
    SquareComm (transSq θ (p ≫ q)) (pasteNat (transSq θ p) (transSq θ q))
      (F.mapComp p q).hom (G.mapComp p q).hom := by
  have h := SquareComm.of_legsComm
    (LegsComm.inv (F.mapComp p q).symm (G.mapComp p q).symm (θ.naturality_sqVPaste p q))
  rw [sqVPaste_symm] at h
  exact h

/-- Composites of cells over two functors that commute with a transformation commute with it. -/
theorem compOver_transformation {X Y Z : M} {z w t z' w' t' : N} {e : z ⟶ F.obj X}
    {e₁ : w ⟶ F.obj Y} {e₂ : t ⟶ F.obj Z} {e' : z' ⟶ G.obj X} {e₁' : w' ⟶ G.obj Y}
    {e₂' : t' ⟶ G.obj Z} {u : z ⟶ w} {v : w ⟶ t} {u' : z' ⟶ w'} {v' : w' ⟶ t'} {p : X ⟶ Y}
    {q : Y ⟶ Z} {s : z ⟶ z'} {s₁ : w ⟶ w'} {s₂ : t ⟶ t'}
    {n : u ≫ e₁ ≅ e ≫ F.map p} {m : v ≫ e₂ ≅ e₁ ≫ F.map q}
    {n' : u' ≫ e₁' ≅ e' ≫ G.map p} {m' : v' ≫ e₂' ≅ e₁' ≫ G.map q}
    {Nu : s ≫ u' ≅ u ≫ s₁} {Nv : s₁ ≫ v' ≅ v ≫ s₂} {E : s ≫ e' ≅ e ≫ θ.app X}
    {E₁ : s₁ ≫ e₁' ≅ e₁ ≫ θ.app Y} {E₂ : s₂ ≫ e₂' ≅ e₂ ≫ θ.app Z}
    (hn : SquareComm (pasteNat Nu E₁) (pasteNat E (transSq θ p)) n.hom n'.hom)
    (hm : SquareComm (pasteNat Nv E₂) (pasteNat E₁ (transSq θ q)) m.hom m'.hom) :
    SquareComm (pasteNat (pasteNat Nu Nv) E₂) (pasteNat E (transSq θ (p ≫ q)))
      (F.compOver n m).hom (G.compOver n' m').hom := by
  simp only [Pseudofunctor.compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  exact (SquareComm.associator_hom _ _ _).comp <| (hm.whiskerLeft _).comp <|
    (SquareComm.associator_inv _ _ _).comp <| (hn.whiskerRight _).comp <|
    (SquareComm.associator_hom _ _ _).comp <|
    (SquareComm.inv _ _ (squareComm_mapComp_transSq θ p q)).whiskerLeft _

end Plain

section Square

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}

/-- **A module transformation carries the squares of passing to one another.** -/
theorem passSquare_transformation (θ : F ⟶ G) (β : Braiding MC.toTensorAssociator) (x c : C)
    (m : M) :
    SquareComm (pasteNat (moduleActNat B β x (𝟙 c) (θ.trans.app m)) (cmpSq₂ θ x c m))
      (pasteNat (cmpSq₂ θ c x m) (transSq θ.trans (moduleActApp A β x c m)))
      (passSquare F β x c m).hom (passSquare G β x c m).hom := by
  have hP : SquareComm
      (pasteNat (B.actNat (idNat (β.bApp c x)) (idNat (θ.trans.app m)).symm).symm
        (cmpSq θ (MC.tensorObj x c) m))
      (pasteNat (cmpSq θ (MC.tensorObj c x) m)
        (transSq θ.trans (A.actHom (β.bApp c x) (𝟙 m))))
      (passNat F (β.bApp c x) m).hom (passNat G (β.bApp c x) m).hom := by
    have h := passNat_transformation θ (β.bApp c x) m
    rw [actTrans_naturality] at h
    rw [B.actNat_symm, Iso.symm_symm_eq]
    exact h
  have hN : moduleActNat B β x (𝟙 c) (θ.trans.app m) =
      pasteNat (assocInvIdNat B c x (θ.trans.app m))
        (pasteNat (B.actNat (idNat (β.bApp c x)) (idNat (θ.trans.app m)).symm).symm
          (B.assocIdNat x c (θ.trans.app m))) := by
    refine ((Iso.symm_symm_eq _).symm.trans
      (congrArg Iso.symm (moduleActNat_symm_eq B β c x (θ.trans.app m)))).trans ?_
    exact symm_sqVPaste₃ _ _ _
  rw [hN]
  exact compOver_transformation θ.trans (liftCell_transformation θ c x m)
    (compOver_transformation θ.trans hP
      (SquareComm.inv (F.ω x c m) (G.ω x c m) (squareComm_assocCell θ x c m)))

end Square

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}
  {F G : ModuleTwoFunctor A A}

/-- Passing `x` followed by a transformation is its image followed by passing `x`. -/
def passTransModification (θ : F ⟶ G) (x : C) :
    postHom θ.trans (A.actBy x) ≫ passTrans G x ≅
      passTrans F x ≫ preHom (A.actBy x) θ.trans :=
  Pseudofunctor.StrongTrans.isoMk (fun m => cmpSq θ x m) fun {m m'} y => by
    have h : SquareComm
        (pasteNat (F.χNat (𝟙 x) y) (θ.trans.naturality (A.actHom (𝟙 x) y)))
        (pasteNat (A.actNat (idNat (𝟙 x)) (θ.trans.naturality y)) (G.χNat (𝟙 x) y))
        (θ.comparison x m).hom (θ.comparison x m').hom :=
      θ.comparison_naturality (𝟙 x) y
    have h' := SquareComm.inv _ _ h
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
    rw [show (postHom θ.trans (A.actBy x)).naturality y =
        A.actNat (idNat (𝟙 x)) (θ.trans.naturality y) from
        A.actBy_mapSquare x (θ.trans.naturality y)]
    exact h'

/-- The law of the modification, over plain cells. -/
theorem passTransModification_law (θ : F ⟶ G) (β : Braiding MC.toTensorAssociator) (x c : C)
    (m : M) :
    let tw := moduleActApp A β x c (F.obj m)
    let a := A.actHom (𝟙 x) (F.χApp c m)
    let p := F.χApp x (A.actObj c m)
    let tw' := moduleActApp A β x c (G.obj m)
    let a' := A.actHom (𝟙 x) (G.χApp c m)
    let p' := G.χApp x (A.actObj c m)
    let T := F.map (moduleActApp A β x c m)
    let T' := G.map (moduleActApp A β x c m)
    let q := A.actHom (𝟙 c) (F.χApp x m)
    let r := F.χApp c (A.actObj x m)
    let r' := G.χApp c (A.actObj x m)
    let u := A.actHom (𝟙 c) (A.actHom (𝟙 x) (θ.trans.app m))
    let v := A.actHom (𝟙 c) (θ.trans.app (A.actObj x m))
    let W := θ.trans.app (A.actObj x (A.actObj c m))
    let w₂ := A.actHom (𝟙 x) (θ.trans.app (A.actObj c m))
    let k : tw ≫ A.actHom (𝟙 x) (A.actHom (𝟙 c) (θ.trans.app m)) ≅ u ≫ tw' :=
      (moduleActNat A β x (𝟙 c) (θ.trans.app m)).symm
    let S : a ≫ w₂ ≅ A.actHom (𝟙 x) (A.actHom (𝟙 c) (θ.trans.app m)) ≫ a' :=
      (A.actBy x).mapSquare (θ.comparison c m)
    let P : w₂ ≫ p' ≅ p ≫ W := cmpSq θ x (A.actObj c m)
    let N : v ≫ r' ≅ r ≫ θ.trans.app (A.actObj c (A.actObj x m)) :=
      cmpSq θ c (A.actObj x m)
    let U : T ≫ W ≅ θ.trans.app (A.actObj c (A.actObj x m)) ≫ T' :=
      θ.trans.naturality (moduleActApp A β x c m)
    (tw ≫ a) ◁ P.hom ≫
      ((α_ _ p W).inv ≫ (passComparison F β x c m).hom ▷ W ≫ (α_ _ _ _).hom ≫
        q ◁ (α_ r T W ≪≫ r ◁ᵢ U ≪≫ (α_ r _ T').symm ≪≫ N.symm ▷ᵢ T' ≪≫ α_ v r' T').hom ≫
          (α_ _ _ _).inv) ≫ (A.mergeRight c _ _).hom ▷ (r' ≫ T') =
    (((α_ _ w₂ p').inv ≫
      (α_ tw a w₂ ≪≫ tw ◁ᵢ S ≪≫ (α_ tw _ a').symm ≪≫ k ▷ᵢ a' ≪≫ α_ u tw' a').hom ▷ p' ≫
        (α_ _ _ _).hom ≫ u ◁ (passComparison G β x c m).hom ≫ (α_ _ _ _).inv) ≫
      (A.mergeRight c _ _).hom ▷ (r' ≫ T')) ≫
        A.act.map₂ (f := 𝟙 c ×ₘ (A.actHom (𝟙 x) (θ.trans.app m) ≫ G.χApp x m))
          (g := 𝟙 c ×ₘ (F.χApp x m ≫ θ.trans.app (A.actObj x m)))
          (𝟙 (𝟙 c) ×ₘ (cmpSq θ x m).hom) ▷ (r' ≫ T') := by
  intro tw a p tw' a' p' T T' q r r' u v W w₂ k S P N U
  refine core_cellLaw k S P (passSquare F β x c m) (passSquare G β x c m) N U
    (A.mergeRight c _ _) (A.mergeRight c _ _) _
    (A.actNat (idNat (𝟙 c)) (cmpSq θ x m)) ?_ ?_
  · simp only [idNat_id_eq_refl, ActionData.actNat, ActionData.mergeRight, ActionData.actComp,
      ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, PrelaxFunctor.map₂Iso_hom,
      Category.assoc, ← PrelaxFunctor.map₂_comp]
    rw [Iso.hom_inv_id_assoc, ← PrelaxFunctor.map₂_comp]
    congr 2
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  · have hs := passSquare_transformation θ β x c m
    have e₁ : (Iso.refl (𝟙 c ≫ 𝟙 c)).symm = idNat (𝟙 c) := (idNat_id_eq_refl c).symm
    rw [show S = A.actNat (idNat (𝟙 x)) (θ.comparison c m) from
      A.actBy_mapSquare x (θ.comparison c m), idNat_id_eq_refl, idNat_id_eq_refl,
      ActionData.actNat_symm]
    exact hs

section Alg

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {t : e ⟶ e}
  {μ : t ≫ t ⟶ t} {η : 𝟙 e ⟶ t} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  {X Y : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)} (θ : X ⟶ Y) (x : B)

/-- **Passing `x` commutes with a module transformation**, by its comparisons at `x`. -/
def passTransformationIso :
    postTransformation θ (algActFunctor H x) ≫ passTransformation H hsh Y x ≅
      passTransformation H hsh X x ≫ preTransformation (algActFunctor H x) θ :=
  ModuleTwoFunctor.isoMk (passTransModification θ x) fun c m => by
    rw [comp_comparison_hom, comp_comparison_hom]
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      passTransformation_comparison]
    simp only [preTransformation, postTransformation, Transformation.preWhisker,
      Transformation.postWhisker, preComparison, postComparison]
    exact passTransModification_law θ β x c m

end Alg

end FarTopology.Fusion

end
