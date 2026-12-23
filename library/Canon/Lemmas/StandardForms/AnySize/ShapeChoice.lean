import Canon.Lemmas.CobordismLow.PairingHomotopy
import Canon.Lemmas.FurtherTheory.ShapeChoice
import Canon.StandardForms.AnySize.LinearGroup

/-!
# The lifted comparison map does not depend on the chosen points

The comparison map `StandardForms.AnySize.liftedEvalShape` reads the structures over a chain of
cartesian spaces at a singular simplex of its first space, chosen for all chains compatibly with the
simplicial operators. Every other choice gives a homotopic map, for targets in every universe.

## Main definitions

* `StandardForms.AnySize.choicePairing E v`: the pairing of the lifted framed bordisms with the
  lifted shape that reads the structures at the points of a choice `v`.
* `StandardForms.AnySize.choiceEval E v C`: the comparison map of that pairing.

## Main results

* `StandardForms.AnySize.mk_choiceEval`: it is homotopic to the given one.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Bundle
open HigherCat HigherBord CobordismLurie FurtherTheory

namespace StandardForms.AnySize

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] {S : SSet.{0}}

variable (E) in
/-- The pairing of the lifted framed bordisms with the lifted shape of the structures, read at the
points of `v`. -/
noncomputable def choicePairing (v : ChainPoint S) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K ⊗
        (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf
          extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X ⊗
            liftSSet.{w} S) ⟶
      ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).obj K :=
  _ ◁ liftSSet.pairing (𝟙 _) ≫ liftSSet.pairing (v.pairing E m K)

variable (v : ChainPoint S)

/-- The pairing commutes with the simplicial structure maps. -/
theorem choicePairing_map (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K') :
    ((liftGamma.{w} (PBordFrGamma n n)).obj m).map g ▷ _ ≫ choicePairing E v m K' =
      choicePairing E v m K ≫
        ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).obj m).map g := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f => f.app c (p.1.down, (p.2.1.down, p.2.2.down)))
    (v.pairing_map (E := E) m g))

/-- The pairing commutes with the maps induced by pointed maps. -/
theorem choicePairing_app (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    ((liftGamma.{w} (PBordFrGamma n n)).map f).app K ▷ _ ≫ choicePairing E v m' K =
      choicePairing E v m K ≫
        ((liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)).map f).app K := by
  ext c p
  exact congrArg ULift.up (congrArg (fun f => f.app c (p.1.down, (p.2.1.down, p.2.2.down)))
    (v.pairing_app (E := E) f K))

/-- The pairing does not change when the general linear group acts on the framed bordisms and on
the shape. -/
theorem choicePairing_smulApp (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (c : SimplexCategoryᵒᵖ)
    (g : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c)
    (x : (((liftGamma.{w} (PBordFrGamma n n)).obj m).obj K).obj c)
    (z : (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X).obj c) (s : (liftSSet.{w} S).obj c) :
    (choicePairing E v m K).app c (smulApp _ _ g x, (smulApp _ _ g z, s)) =
      (choicePairing E v m K).app c (x, (z, s)) :=
  congrArg ULift.up (v.pairing_smulApp m K c g.down x.down z.down s.down)

variable (E) in
/-- The restriction of lifted theories along the structures of the shape, read at the points of
`v`. -/
noncomputable def choiceRestriction (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    ((symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⊗
        liftSSet.{w} S) ⊗
      liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf
        extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X ⟶
      (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core :=
  lift (fst _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _)) ≫
    symmMonoidalFun.pair (choicePairing E v) (choicePairing_map v) (choicePairing_app v) C

/-- The restriction is equivariant. -/
theorem choiceRestriction_smulApp (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (c : SimplexCategoryᵒᵖ)
    (T : ((symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⊗
        liftSSet.{w} S).obj c)
    (g : (liftSSet.{w}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj c)
    (z : (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj
          (structurePresheaf n E)).X).obj c) :
    (choiceRestriction E v C).app c (T, smulApp _ _ g z) =
      smulApp _ _ g ((choiceRestriction E v C).app c (T, z)) := by
  let G := liftSSet.{w}
    (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))
  let P := liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X
  let _ : ModObj G (P ⊗ liftSSet.{w} S) := tensorLeftModObj G P (liftSSet.{w} S)
  exact symmMonoidalFun.pair_smulApp G (choicePairing E v) (choicePairing_map v)
    (choicePairing_app v) (fun m K c g x s => choicePairing_smulApp v m K c g x s.1 s.2) C c T.1 g
      (z, T.2)

variable (E) in
/-- The comparison map that reads the structures at the points of `v`. -/
noncomputable def choiceEval (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core ⊗
        liftSSet.{w} S ⟶
      (equivariantHom
        (liftSSet.{w}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ)))
        (liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ _).obj (structurePresheaf n E)).X)
        (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core).toSSet :=
  equivariantHom.curry _ (choiceRestriction E v C) (choiceRestriction_smulApp v C)

/-- Two choices that agree at two vertices of their parameter spaces give there equal comparison
maps. -/
theorem lift_const_choiceEval {S' : SSet.{0}} (v' : ChainPoint S') (s : S _⦋0⦌) (s' : S' _⦋0⦌)
    (h : ∀ (k : SimplexCategoryᵒᵖ) (c : (nerve CartesianSpaceᵒᵖ).obj k),
      v.point c (S.map (k.unop.const ⦋0⦌ 0).op s) = v'.point c (S'.map (k.unop.const ⦋0⦌ 0).op s'))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    lift (𝟙 _) (SSet.const (Y := liftSSet.{w} S) (ULift.up s)) ≫ choiceEval E v C =
      lift (𝟙 _) (SSet.const (Y := liftSSet.{w} S') (ULift.up s')) ≫ choiceEval E v' C := by
  refine NatTrans.ext (funext fun k => ?_)
  refine ConcreteCategory.hom_ext _ _ fun T => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  let P := liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X
  let T' := (symmMonoidalFun
    (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.map θ T
  refine Eq.trans (congrArg (fun t => (symmMonoidalFun.pair (choicePairing E v)
    (choicePairing_map v) (choicePairing_app v) C).app c (T', (z, t)))
      (NatTrans.naturality_apply (SSet.const (Y := liftSSet.{w} S) (ULift.up s)) θ T).symm)
    (Eq.trans ?_ (congrArg (fun t => (symmMonoidalFun.pair (choicePairing E v')
      (choicePairing_map v') (choicePairing_app v') C).app c (T', (z, t)))
        (NatTrans.naturality_apply (SSet.const (Y := liftSSet.{w} S') (ULift.up s')) θ T)))
  exact symmMonoidalFun.pair_app_eq (choicePairing E v) (choicePairing_map v) (choicePairing_app v)
    (choicePairing E v') (choicePairing_map v') (choicePairing_app v')
    (lift (𝟙 P) (SSet.const (Y := liftSSet.{w} S) (ULift.up s)))
    (lift (𝟙 P) (SSet.const (Y := liftSSet.{w} S') (ULift.up s')))
    (fun m K d x r => congrArg ULift.up (StableStrTuple.postcomp_congr
      (congrArg (structureTotal _) (congrArg DFunLike.coe (h d _)))
      (v.isFibrewiseIso_total _ _) (v'.isFibrewiseIso_total _ _) x.down)) C T' z

/-- The comparison map reads the structures at the chosen simplices. -/
theorem lift_const_chosen_choiceEval (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    lift (𝟙 _) (SSet.const (Y := liftSSet.{w} (𝟙_ SSet.{0})) (ULift.up PUnit.unit)) ≫
      choiceEval E ChainPoint.chosen C = liftedEvalShape n E C := by
  refine NatTrans.ext (funext fun k => ?_)
  refine ConcreteCategory.hom_ext _ _ fun T => ?_
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun θ => ?_))
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  let P := liftSSet.{w} ((borelHomotopyColimit CartesianSpaceᵒᵖ (ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.GeneralLinearGroup (Fin n) ℝ))).obj (structurePresheaf n E)).X
  exact symmMonoidalFun.pair_app_eq (choicePairing E ChainPoint.chosen)
    (choicePairing_map ChainPoint.chosen) (choicePairing_app ChainPoint.chosen)
    (liftedShapePairing n E) (liftedShapePairing_map n E) (liftedShapePairing_app n E)
    (lift (𝟙 P) (SSet.const (Y := liftSSet.{w} (𝟙_ SSet.{0})) (ULift.up PUnit.unit))) (𝟙 P)
    (fun _ _ _ _ _ => rfl) C ((symmMonoidalFun
      (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n)) C).core.map θ T) z

/-- **The choice of points is harmless**: the comparison map that reads the structures at any other
compatible choice of simplices is homotopic to the comparison map. -/
theorem mk_choiceEval (v : ChainPoint (𝟙_ SSet.{0})) (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
    HomotopyClass.mk (lift (𝟙 _)
        (SSet.const (Y := liftSSet.{w} (𝟙_ SSet.{0})) (ULift.up PUnit.unit)) ≫ choiceEval E v C) =
      HomotopyClass.mk (liftedEvalShape n E C) := by
  obtain ⟨H, h⟩ := v.exists_homotopy
  obtain ⟨ε, h₀, h₁⟩ := (extSing.exists_edge_iff_joined (0 : ℝ) 1).2
    (PathConnectedSpace.joined 0 1)
  have e : SSet.Edge (X := liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop ℝ))
      (ULift.up (ContinuousMap.const _ 0)) (ULift.up (ContinuousMap.const _ 1)) :=
    SSet.Edge.mk (ULift.up ε)
      (congrArg ULift.up ((extSing_δ_one_edge ε).trans (congrArg (ContinuousMap.const _) h₀)))
      (congrArg ULift.up ((extSing_δ_zero_edge ε).trans (congrArg (ContinuousMap.const _) h₁)))
  have key := HomotopyClass.mk_comp_congr_left (CobordismLow.mk_lift_const_eq_of_edge e)
    (choiceEval E H C)
  have h₀ := lift_const_choiceEval (E := E) H ChainPoint.chosen
    (ContinuousMap.const _ 0 : C(ExtSimplex 0, ℝ)) PUnit.unit (fun k c => (h k c).1) C
  have h₁ := lift_const_choiceEval (E := E) H v
    (ContinuousMap.const _ 1 : C(ExtSimplex 0, ℝ)) PUnit.unit (fun k c => (h k c).2) C
  exact ((congrArg HomotopyClass.mk h₁).symm.trans key.symm).trans
    (congrArg HomotopyClass.mk (h₀.trans (lift_const_chosen_choiceEval C)))

end StandardForms.AnySize
