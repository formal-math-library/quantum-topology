/-
Passing an object as a module transformation.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.AlphaOver
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Core
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationComp
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation

/-!
# Passing an object as a module transformation

For an endofunctor `F` of augmented objects the comparisons `x ⊗ F m ⟶ F (x ⊗ m)`, with the cells
of passing `x`, form a module transformation between the two composites of `F` with alpha
induction at `x`.

* `FarTopology.Fusion.passTransformation_assoc`: the associativity equation.
* `FarTopology.Fusion.passTransformation`: the module transformation.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor

/-- The image of a square with both sides bracketed again. -/
theorem core_mapSquare_reassoc {R : Type u₂} [Bicategory.{w₂, v₂} R] {D : Type u₁}
    [Bicategory.{w₁, v₁} D] (G : R ⥤ᵖ D) {a b c d b' c' : R} {f : a ⟶ b} {g : b ⟶ c}
    {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
    (n : f ≫ g ≫ h ≅ (f' ≫ g') ≫ h') :
    (G.mapSquare (α_ f g h ≪≫ n ≪≫ α_ f' g' h')).hom =
      (G.mapComp f g).hom ▷ G.map h ⊗≫ G.map f ◁ (G.mapComp g h).inv ⊗≫ (G.mapSquare n).hom ⊗≫
        (G.mapComp f' g').hom ▷ G.map h' ⊗≫ G.map f' ◁ (G.mapComp g' h').inv := by
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
    PrelaxFunctor.map₂_comp, G.map₂_associator, Category.assoc, Iso.inv_hom_id_assoc]
  simp [bicategoricalComp]

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {t : e ⟶ e}
  {μ : t ≫ t ⟶ t} {η : 𝟙 e ⟶ t} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (hsh : H.ShuffleThreeOne MB.pentagonator)
  (F : ModuleTwoFunctor (algModule MB μ η) (algModule MB μ η)) (x : B)

/-- Passing `x`, between the two composites with alpha induction. -/
abbrev passTrans' : (F.comp (algActFunctor H x)).toPseudofunctor ⟶
    ((algActFunctor H x).comp F).toPseudofunctor :=
  passTrans F x

/-- The cell of passing `x`, between the two composites with alpha induction. -/
abbrev passCmp (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (F.comp (algActFunctor H x)).χApp c m ≫
        (passTrans' H F x).app ((algModule MB μ η).actObj c m) ≅
      (algModule MB μ η).actHom (𝟙 c) ((passTrans' H F x).app m) ≫
        ((algActFunctor H x).comp F).χApp c m :=
  passComparison F β x c m

set_option backward.isDefEq.respectTransparency false in
include hsh in
-- The two composites are unfolded to their cells.
set_option maxHeartbeats 1000000 in
/-- The associativity equation of passing `x`. -/
theorem passTransformation_assoc (a b : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let S := F.comp (algActFunctor H x)
    let T := (algActFunctor H x).comp F
    S.χApp (MB.tensorObj a b) m ◁
        ((passTrans' H F x).naturality (A.assocApp a b m)).inv ⊗≫
      (S.ω a b m).hom ▷ (passTrans' H F x).app (A.actObj a (A.actObj b m)) ⊗≫
      (A.assocApp a b (S.obj m) ≫ A.actHom (𝟙 a) (S.χApp b m)) ◁
        (passCmp H F x a (A.actObj b m)).hom ⊗≫
      A.assocApp a b (S.obj m) ◁
        (A.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (passCmp H F x b m)).hom ▷
          T.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫ (passCmp H F x (MB.tensorObj a b) m).hom ▷ T.map (A.assocApp a b m) ⊗≫
      A.actHom (𝟙 (MB.tensorObj a b)) ((passTrans' H F x).app m) ◁ (T.ω a b m).hom ⊗≫
      (A.assocIdNat a b ((passTrans' H F x).app m)).hom ▷
        (A.actHom (𝟙 a) (T.χApp b m) ≫ T.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ := by
  intro A S T
  have h := overCell_algActω H hsh F x a b m
  rw [passAt_eq] at h
  let act := A.actBy a
  let μ₀ := (A.actBy x).mapComp (A.actHom (𝟙 a) (F.χApp b m)) (F.χApp a (A.actObj b m))
  refine core_passAssoc' F.toPseudofunctor (passSquare F β x (MB.tensorObj a b) m)
    (F.χNat (𝟙 x) (A.assocApp a b m)) ((A.actBy x).mapSquare (F.ω a b m)) μ₀
    ((algActFunctor H x).ω a b (F.obj m)) (moduleActNat A β x (𝟙 a) (F.χApp b m))
    (act.mapComp (moduleActApp A β x b (F.obj m)) (A.actHom (𝟙 x) (F.χApp b m))).symm
    (passSquare F β x a (A.actObj b m))
    (act.mapComp (A.actHom (𝟙 x) (F.χApp b m)) (F.χApp x (A.actObj b m)))
    (act.mapSquare (passSquare F β x b m)) (F.χNat (𝟙 a) (moduleActApp A β x b m))
    (act.mapComp (A.actHom (𝟙 b) (F.χApp x m)) (F.χApp b (A.actObj x m)))
    (act.mapComp (F.χApp b (A.actObj x m)) (F.map (moduleActApp A β x b m))).symm
    (A.assocIdNat a b (F.χApp x m)) (F.ω a b (A.actObj x m))
    ((algActFunctor H x).ω a b m)
    (A.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (passCmp H F x b m))
    (by
      rw [← idNat_id_eq_refl, ← A.actBy_mapSquare]
      exact core_mapSquare_reassoc act (passSquare F β x b m)) ?_ rfl rfl rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (by
      rw [A.actBy_mapComp]
      dsimp only [S, ModuleTwoFunctor.comp, compω, algActFunctor]
      simp only [Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃, Iso.trans_assoc]
      rfl)) (heq_of_eq (by rw [A.actBy_mapComp]; rfl))
  unfold actSquare at h
  rw [← A.actBy_mapSquare, ← A.actBy_mapSquare, Pseudofunctor.mapSquare_symm] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The cell of passing `x` is a modification. -/
theorem passTransformation_comparison_naturality {c c' : B}
    {m m' : (endMonad MB.toTensorAssociator μ η).Alg} (f : c ⟶ c') (y : m ⟶ m') :
    SquareComm
      (pasteNat ((F.comp (algActFunctor H x)).χNat f y)
        ((passTrans' H F x).naturality ((algModule MB μ η).actHom f y)))
      (pasteNat ((algModule MB μ η).actNat (idNat f) ((passTrans' H F x).naturality y))
        (((algActFunctor H x).comp F).χNat f y))
      (passCmp H F x c m).hom (passCmp H F x c' m').hom := by
  have h := passComparison_naturality F β x f y
  rw [← (algModule MB μ η).actBy_mapSquare] at h
  exact h

/-- **Passing `x` as a module transformation** between the composites with alpha induction. -/
def passTransformation :
    F.comp (algActFunctor H x) ⟶ (algActFunctor H x).comp F where
  trans := passTrans' H F x
  comparison := passCmp H F x
  comparison_naturality f y := passTransformation_comparison_naturality H F x f y
  assoc_axiom := passTransformation_assoc H hsh F x
  unit_axiom m := (F.comp (algActFunctor H x)).unit_axiom_of_assoc_axiom m
    (G := (algActFunctor H x).comp F) (passTrans' H F x) (passCmp H F x)
    (fun f y => passTransformation_comparison_naturality H F x f y)
    (passTransformation_assoc H hsh F x)

/-- The comparison of passing `x` is the cell of passing `x`. -/
theorem passTransformation_comparison (c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (passTransformation H hsh F x).comparison c m = passComparison F β x c m := rfl

end FarTopology.Fusion

end
