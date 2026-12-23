import Canon.Lemmas.CobordismProgram.LoopLevelStages
import Canon.Lemmas.HigherCat.EquivariantCurry
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.ContractibleSquare

/-!
# The superspace of loops at a fixed point

The loops of a superspace `W` at a point that `Bℤ/2` fixes form a superspace, on which `Bℤ/2` acts
through the values.  The maps to it are the loops of maps to `W` at the constant map.

## Main definitions

* `StatementNotions.loopSuperspace`: the superspace of loops.
* `StatementNotions.toMapLoops`: a map to the loops as a loop of maps.

## Main results

* `StatementNotions.isIso_toMapLoops`: this is an isomorphism of spaces of maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion
open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval
  whiskerLeft_boundary_loopEval)

noncomputable section

namespace StatementNotions

section Loops

variable {W : Superspace.{1}} (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ W)

instance (n : SimplexCategoryᵒᵖ) :
    Unique ((Superspace.lift.obj (classifyingSuperspace .point)).X.obj n) where
  default := ⟨(Functor.const _).obj (SingleObj.star _)⟩
  uniq _ := Subsingleton.elim _ _

/-- The vertex of a fixed point. -/
def fixedVertex : 𝟙_ SSet.{1} ⟶ W.X where
  app n := ↾fun _ => o.hom.app n default
  naturality n m θ := by
    ext
    exact (congrArg (o.hom.app m) (Subsingleton.elim _ _)).trans
      (NatTrans.naturality_apply o.hom θ default)

theorem smulApp_fixedVertex {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n)
    (x : (𝟙_ SSet.{1}).obj n) :
    smulApp BZTwo.X W.X z ((fixedVertex o).app n x) = (fixedVertex o).app n x :=
  ((isModHom_iff_smulApp _ _ _ o.hom).1 inferInstance n z default).symm.trans
    (congrArg (o.hom.app n) (Subsingleton.elim _ _))

/-- The loops at a fixed point. -/
abbrev loopSpace : SSet.{1} :=
  SSet.SymmetricSpectrum.loopLevel W.X (fixedVertex o)

/-- The value of a loop. -/
def loopValue {n : SimplexCategoryᵒᵖ} (ω : (loopSpace o).obj n) (t : (Δ[1] : SSet.{1}).obj n) :
    W.X.obj n :=
  (loopEval (ℓ := fixedVertex o)).app n (ω, t)

theorem map_loopValue {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (ω : (loopSpace o).obj n)
    (t : (Δ[1] : SSet.{1}).obj n) :
    loopValue o ((loopSpace o).map θ ω) ((Δ[1] : SSet.{1}).map θ t) =
      W.X.map θ (loopValue o ω t) :=
  congrArg (fun m => m (ω, t)) ((loopEval (ℓ := fixedVertex o)).naturality θ)

theorem loopValue_boundary {n : SimplexCategoryᵒᵖ} (ω : (loopSpace o).obj n)
    (t : ((∂Δ[1] : (Δ[1] : SSet.{1}).Subcomplex) : SSet.{1}).obj n) :
    loopValue o ω t.1 = (fixedVertex o).app n PUnit.unit :=
  congrArg (fun φ => φ.app n (ω, t)) (whiskerLeft_boundary_loopEval (ℓ := fixedVertex o))

variable {Y : SSet.{1}}

/-- A map to the loops is given by the values. -/
theorem loopSpace_hom_ext {f g : Y ⟶ loopSpace o}
    (h : ∀ n (y : Y.obj n) t, loopValue o (f.app n y) t = loopValue o (g.app n y) t) : f = g :=
  loopLevel_hom_ext (by
    ext n ⟨y, t⟩
    exact h n y t)

theorem loopValue_loopLift {G : Y ⊗ Δ[1] ⟶ W.X}
    (hG : Y ◁ (∂Δ[1]).ι ≫ G = toUnit _ ≫ fixedVertex o) {n : SimplexCategoryᵒᵖ} (y : Y.obj n)
    (t : (Δ[1] : SSet.{1}).obj n) : loopValue o ((loopLift G hG).app n y) t = G.app n (y, t) :=
  congrArg (fun φ => φ.app n (y, t)) (whiskerRight_loopLift_loopEval G hG)

/-- The action on the values of loops. -/
def actOnValues : (BZTwo.{1}.X ⊗ loopSpace o) ⊗ Δ[1] ⟶ W.X where
  app n := ↾fun x => smulApp BZTwo.X W.X x.1.1 (loopValue o x.1.2 x.2)
  naturality n m θ := by
    ext x
    exact (congrArg (smulApp BZTwo.X W.X _) (map_loopValue o θ x.1.2 x.2)).trans
      (map_smulApp BZTwo.X W.X θ x.1.1 _).symm

theorem actOnValues_boundary :
    ((BZTwo.{1}.X ⊗ loopSpace o) ◁ (∂Δ[1]).ι) ≫ actOnValues o = toUnit _ ≫ fixedVertex o := by
  ext n ⟨⟨z, ω⟩, t⟩
  exact (congrArg (smulApp BZTwo.X W.X z) (loopValue_boundary o ω t)).trans
    (smulApp_fixedVertex o z _)

/-- The superspace of loops at a fixed point: `Bℤ/2` acts on the values of a loop. -/
def loopSuperspace : Superspace.{1} where
  X := loopSpace o
  mod :=
    { smul := loopLift (actOnValues o) (actOnValues_boundary o)
      one_smul := loopSpace_hom_ext o fun _ _ t =>
        (loopValue_loopLift o (actOnValues_boundary o) _ t).trans (oneApp_smulApp BZTwo.X W.X _)
      mul_smul := loopSpace_hom_ext o fun n x t => by
        have h := loopValue_loopLift o (actOnValues_boundary o) (n := n)
        refine (h _ t).trans ((mulApp_smulApp BZTwo.X W.X _ _ _).trans ?_)
        exact ((h (_, _) t).trans
          (congrArg (smulApp BZTwo.X W.X x.1.1) (h (x.1.2, x.2) t))).symm }

theorem loopValue_smulApp {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n)
    (ω : (loopSuperspace o).X.obj n) (t : (Δ[1] : SSet.{1}).obj n) :
    loopValue o (smulApp BZTwo.X (loopSuperspace o).X z ω) t =
      smulApp BZTwo.X W.X z (loopValue o ω t) :=
  loopValue_loopLift o (actOnValues_boundary o) _ t

instance [SSet.KanComplex W.X] : SSet.KanComplex (loopSuperspace o).X :=
  CobordismProgram.LoopLevel.kanComplex (fixedVertex o)

end Loops

section Curry

variable {X Y : Superspace.{1}} [SSet.KanComplex Y.X] {T : SSet.{1}}

/-- The maps to a space of maps of superspaces are the pairings that are equivariant in the second
argument. -/
def mapSpaceCurry :
    {p : T ⊗ (homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X) ⟶ Y.X //
      letI := tensorModObj BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X) X.X
      IsEquivariantPairing BZTwo.{1}.X p} ≃ (T ⟶ Superspace.mapSpace X Y) :=
  letI := tensorModObj BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X) X.X
  equivariantHom.curryEquiv BZTwo.{1}.X

theorem mapSpaceCurry_value
    (p : {p : T ⊗ (homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X) ⟶ Y.X //
      letI := tensorModObj BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X) X.X
      IsEquivariantPairing BZTwo.{1}.X p}) {n : SimplexCategoryᵒᵖ} (a : T.obj n) (x) :
    ((mapSpaceCurry p).app n a).1.app n (𝟙 n) x = p.1.app n (a, x) :=
  congrArg (fun q => q.1.app n (a, x)) (mapSpaceCurry.symm_apply_apply p)

/-- Maps to a space of maps of superspaces are given by the values. -/
theorem mapSpace_hom_ext {f g : T ⟶ Superspace.mapSpace X Y}
    (h : ∀ n (a : T.obj n) x, (f.app n a).1.app n (𝟙 n) x = (g.app n a).1.app n (𝟙 n) x) :
    f = g := by
  refine mapSpaceCurry.symm.injective (Subtype.ext ?_)
  ext n ⟨a, x⟩
  exact h n a x

end Curry

variable {W : Superspace.{1}} [SSet.KanComplex W.X]
  (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ W) (X : Superspace.{1})

/-- The constant map to a fixed point, as a vertex of the space of maps. -/
def mapVertex : 𝟙_ SSet.{1} ⟶ Superspace.mapSpace X W :=
  mapSpaceCurry ⟨toUnit _ ≫ fixedVertex o, fun _ _ z _ =>
    (smulApp_fixedVertex o z PUnit.unit).symm⟩

/-- The values of a map to the loops, at a time and a point. -/
def mapEvalPairing : (Superspace.mapSpace X (loopSuperspace o) ⊗ Δ[1]) ⊗
    (homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X) ⟶ W.X :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
    (mapSpaceCurry.symm (𝟙 _)).1) (fst _ _ ≫ snd _ _) ≫ loopEval (ℓ := fixedVertex o)

theorem mapEvalPairing_smulApp (n : SimplexCategoryᵒᵖ)
    (p : (Superspace.mapSpace X (loopSuperspace o) ⊗ Δ[1]).obj n) (z : BZTwo.{1}.X.obj n)
    (x : (homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X).obj n) :
    letI := tensorModObj BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X) X.X
    (mapEvalPairing o X).app n (p, smulApp BZTwo.X _ z x) =
      smulApp BZTwo.X W.X z ((mapEvalPairing o X).app n (p, x)) :=
  (congrArg (fun y => loopValue o y p.2)
    ((mapSpaceCurry.symm (𝟙 (Superspace.mapSpace X (loopSuperspace o)))).2 n p.1 z x)).trans
      (loopValue_smulApp o z _ p.2)

/-- A map to the loops at a time, as a map to `W`. -/
def mapEval : Superspace.mapSpace X (loopSuperspace o) ⊗ Δ[1] ⟶ Superspace.mapSpace X W :=
  mapSpaceCurry ⟨mapEvalPairing o X, mapEvalPairing_smulApp o X⟩

theorem mapEval_value {n : SimplexCategoryᵒᵖ}
    (a : (Superspace.mapSpace X (loopSuperspace o)).obj n) (t : (Δ[1] : SSet.{1}).obj n) (x) :
    ((mapEval o X).app n (a, t)).1.app n (𝟙 n) x = loopValue o (a.1.app n (𝟙 n) x) t :=
  mapSpaceCurry_value ⟨mapEvalPairing o X, mapEvalPairing_smulApp o X⟩ (a, t) x

theorem mapEval_boundary :
    (Superspace.mapSpace X (loopSuperspace o) ◁ (∂Δ[1]).ι) ≫ mapEval o X =
      toUnit _ ≫ mapVertex o X :=
  mapSpace_hom_ext fun _ ⟨a, t⟩ x =>
    (mapEval_value o X a t.1 x).trans (loopValue_boundary o _ t)

/-- Maps to the loops as loops of maps. -/
def toMapLoops : Superspace.mapSpace X (loopSuperspace o) ⟶
    SSet.SymmetricSpectrum.loopLevel (Superspace.mapSpace X W) (mapVertex o X) :=
  loopLift (mapEval o X) (mapEval_boundary o X)

/-- The values of a loop of maps, at a point and a time. -/
def loopsEval : (SSet.SymmetricSpectrum.loopLevel (Superspace.mapSpace X W) (mapVertex o X) ⊗
    (homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X)) ⊗ Δ[1] ⟶ W.X :=
  CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
    loopEval) (fst _ _ ≫ snd _ _) ≫ (mapSpaceCurry.symm (𝟙 _)).1

theorem loopsEval_boundary : (_ ◁ (∂Δ[1]).ι) ≫ loopsEval o X = toUnit _ ≫ fixedVertex o := by
  ext n ⟨⟨a, x⟩, t⟩
  exact congrArg (fun φ => (φ.app n (a, t)).1.app n (𝟙 n) x)
    (whiskerLeft_boundary_loopEval (ℓ := mapVertex o X))

theorem loopLift_loopsEval_smulApp (n : SimplexCategoryᵒᵖ)
    (a : (SSet.SymmetricSpectrum.loopLevel (Superspace.mapSpace X W) (mapVertex o X)).obj n)
    (z : BZTwo.{1}.X.obj n) (x : (homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X).obj n) :
    letI := tensorModObj BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X) X.X
    (loopLift (loopsEval o X) (loopsEval_boundary o X)).app n (a, smulApp BZTwo.X _ z x) =
      smulApp BZTwo.X (loopSuperspace o).X z
        ((loopLift (loopsEval o X) (loopsEval_boundary o X)).app n (a, x)) := by
  let _ := tensorModObj BZTwo.{1}.X (homotopyFixedPoints.universalSpace BZTwo.{1}.X) X.X
  let φ := loopLift (loopsEval o X) (loopsEval_boundary o X)
  have h : (_ ◁ (ModObj.smul (M := BZTwo.{1}.X)
        (X := homotopyFixedPoints.universalSpace BZTwo.{1}.X ⊗ X.X) : BZTwo.{1}.X ⊗ _ ⟶ _)) ≫ φ =
      CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
        (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ φ) ≫
          (ModObj.smul (M := BZTwo.{1}.X) (X := (loopSuperspace o).X) : BZTwo.{1}.X ⊗ _ ⟶ _) := by
    refine loopSpace_hom_ext o fun m ⟨b, g, y⟩ t => ?_
    refine (loopValue_loopLift o (loopsEval_boundary o X) _ t).trans (.trans ?_
      ((loopValue_smulApp o g _ t).trans (congrArg (smulApp BZTwo.X W.X g)
        (loopValue_loopLift o (loopsEval_boundary o X) (b, y) t))).symm)
    exact ((loopEval (ℓ := mapVertex o X)).app m (b, t)).2 m (𝟙 m) g y
  exact congrArg (fun ψ => ψ.app n (a, z, x)) h

/-- Loops of maps as maps to the loops. -/
def ofMapLoops : SSet.SymmetricSpectrum.loopLevel (Superspace.mapSpace X W) (mapVertex o X) ⟶
    Superspace.mapSpace X (loopSuperspace o) :=
  mapSpaceCurry
    ⟨loopLift (loopsEval o X) (loopsEval_boundary o X), loopLift_loopsEval_smulApp o X⟩

theorem ofMapLoops_value {n : SimplexCategoryᵒᵖ}
    (a : (SSet.SymmetricSpectrum.loopLevel (Superspace.mapSpace X W) (mapVertex o X)).obj n)
    (x) (t : (Δ[1] : SSet.{1}).obj n) :
    loopValue o (((ofMapLoops o X).app n a).1.app n (𝟙 n) x) t =
      ((loopEval (ℓ := mapVertex o X)).app n (a, t)).1.app n (𝟙 n) x :=
  (congrArg (fun y => loopValue o y t) (mapSpaceCurry_value (Y := loopSuperspace o) _ a x)).trans
    (loopValue_loopLift o (loopsEval_boundary o X) (a, x) t)

/-- **Maps to the loops are loops of maps.** -/
theorem isIso_toMapLoops : IsIso (toMapLoops o X) := by
  have h := whiskerRight_loopLift_loopEval (mapEval o X) (mapEval_boundary o X)
  refine ⟨ofMapLoops o X, mapSpaceCurry.symm.injective (Subtype.ext
    (loopSpace_hom_ext o fun n ⟨a, x⟩ t => ?_)), loopLevel_hom_ext
      (mapSpace_hom_ext fun n ⟨a, t⟩ x => ?_)⟩
  · exact (ofMapLoops_value o X _ x t).trans ((congrArg (fun φ => (φ.app n (a, t)).1.app n (𝟙 n) x)
      h).trans (mapEval_value o X a t x))
  · exact (congrArg (fun φ => (φ.app n ((ofMapLoops o X).app n a, t)).1.app n (𝟙 n) x) h).trans
      ((mapEval_value o X _ t x).trans (ofMapLoops_value o X a x t))

end StatementNotions
