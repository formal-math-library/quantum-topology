import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedTriangulated
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Target
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Constant
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.Dual
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear

/-!
# The cohomology sheaves of the dual complex

The sheaves `Ext^j(K, L)` of complexes of projective systems of Weil sheaves are additive and linear
in `K`, exact on distinguished triangles, and compatible with shifts. They can be computed on the
charts.

## Main results

* `WebsterWilliamson.Weil.nonempty_shift_dualHomology_iso`: the dual of a shift.
* `WebsterWilliamson.Weil.nonempty_toSystem_dualHomology_iso`: the dual of a complex on the charts.
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section

variable {D D' B B' : Type*} [Category* D] [Category* D'] [Category* B] [Category* B'] (T : D' ⥤ D)
  (H : Dᵒᵖ ⥤ B) (G : B ⥤ B')

/-- A functor that commutes with shifts, before a contravariant functor. -/
def compShiftIso [HasShift D ℤ] [HasShift D' ℤ] [T.CommShift ℤ] {H' : Dᵒᵖ ⥤ B} {a : ℤ}
    (i : (shiftFunctor D a).op ⋙ H ≅ H') : (shiftFunctor D' a).op ⋙ T.op ⋙ H ≅ T.op ⋙ H' :=
  Functor.isoWhiskerRight (NatIso.op (T.commShiftIso a)).symm H ≪≫ Functor.isoWhiskerLeft T.op i

variable [Preadditive D] [Preadditive D']

theorem isHomological_op_comp [HasZeroObject D] [HasZeroObject D'] [HasShift D ℤ] [HasShift D' ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
    [Pretriangulated D] [Pretriangulated D'] [T.CommShift ℤ] [T.IsTriangulated] [Abelian B]
    [Abelian B'] [H.rightOp.IsHomological] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [G.Additive] : (T.op ⋙ H ⋙ G).rightOp.IsHomological where
  toPreservesZeroMorphisms := inferInstanceAs (T ⋙ H.rightOp ⋙ G.op).PreservesZeroMorphisms
  exact A hA := (((T ⋙ H.rightOp).map_distinguished_exact A hA).unop.map G).op

end

namespace Weil

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {L : Plus (WeilSystem S F R)} {j : ℤ}

attribute [local instance] Functor.rightDerivedPlusCommShift

instance : ((extSystem S F R j).flip.obj L).rightOp.IsHomological :=
  let T := (toSystem S F R).inv.rightDerivedFunctorPlus
  have : T.IsTriangulated := Functor.isTriangulated_rightDerivedFunctorPlus _
  isHomological_op_comp T ((sheafMaps _ R).obj _) (toSystem S F R)

instance : ((extSystem S F R j).flip.obj L).Additive where
  map_add {_ _ f g} := congrArg Quiver.Hom.unop
    (((extSystem S F R j).flip.obj L).rightOp.map_add (f := f.unop) (g := g.unop))

theorem extSystem_map_smul {K K' : Plus (WeilSystem S F R)} (r : R) (f : K ⟶ K') :
    ((extSystem S F R j).flip.obj L).map (r • f).op =
      r • ((extSystem S F R j).flip.obj L).map f.op := by
  let T := (toSystem S F R).inv.rightDerivedFunctorPlus
  have h : (toSystem S F R).asEquivalence.functor.Linear R := ⟨fun _ _ ↦ rfl⟩
  have : (toSystem S F R).inv.Linear R :=
    inferInstanceAs ((toSystem S F R).asEquivalence.inverse.Linear R)
  exact (congrArg (fun f ↦ (toSystem S F R).map (((sheafMaps _ R).obj _).map (Quiver.Hom.op f)))
    (T.map_smul r f)).trans (congrArg (toSystem S F R).map (sheafMaps_map_smul _ R _ r (T.map f)))

/-- The sheaves `Ext^j(K, L)` for a shift of `K`. -/
theorem nonempty_shift_extSystem_iso {a b : ℤ} (h : b + a = j) :
    Nonempty ((shiftFunctor _ a).op ⋙ (extSystem S F R j).flip.obj L ≅
      (extSystem S F R b).flip.obj L) :=
  let T := (toSystem S F R).inv.rightDerivedFunctorPlus
  ⟨compShiftIso T ((sheafMaps _ R).obj ((T.obj L)⟦j⟧) ⋙ toSystem S F R) (Functor.isoWhiskerRight
    (sheafMapsShift _ R _ (add_neg_cancel a) ≪≫ (sheafMaps _ R).mapIso
      ((shiftFunctorAdd' _ j (-a) b (by lia)).symm.app _)) (toSystem S F R))⟩

variable (S F R) in
/-- The derived inverse of the equivalence between sheaves on the charts and projective systems. -/
def derivedInverseIso :
    (toSystem S F R).mapDerivedPlus ⋙ (toSystem S F R).inv.rightDerivedFunctorPlus ≅ 𝟭 _ :=
  let T := toSystem S F R
  have : PreservesFiniteLimits (T ⋙ T.inv) := inferInstance
  have : PreservesFiniteColimits (T ⋙ T.inv) := inferInstance
  Functor.isoWhiskerLeft T.mapDerivedPlus (rightDerivedExactIso T.inv) ≪≫
    (T.mapDerivedPlusComp T.inv).symm ≪≫ NatIso.mapDerivedPlus T.asEquivalence.unitIso.symm ≪≫
      Functor.mapDerivedPlusId _

/-- The sheaves `Ext^j(K, L)` for complexes on the charts. -/
theorem nonempty_toSystem_extSystem_iso {L' : Plus (Charts.WeilSheaf S F R)}
    (e : (toSystem S F R).mapDerivedPlus.obj L' ≅ L) :
    Nonempty ((toSystem S F R).mapDerivedPlus.op ⋙ (extSystem S F R j).flip.obj L ≅
      (extSheaf _ R j).flip.obj L' ⋙ toSystem S F R) :=
  ⟨Functor.isoWhiskerRight (NatIso.op (derivedInverseIso S F R)).symm
      ((sheafMaps _ R).obj _ ⋙ toSystem S F R) ≪≫
    Functor.isoWhiskerRight ((shiftFunctor _ j ⋙ sheafMaps _ R).mapIso
      ((toSystem S F R).inv.rightDerivedFunctorPlus.mapIso e.symm ≪≫
        (derivedInverseIso S F R).app L')) (toSystem S F R)⟩

variable {ℓ : ℕ}

instance : (dualHomology S F R ℓ j).rightOp.IsHomological :=
  inferInstanceAs ((extSystem S F R j).flip.obj _).rightOp.IsHomological

instance : (dualHomology S F R ℓ j).Additive :=
  inferInstanceAs ((extSystem S F R j).flip.obj _).Additive

theorem dualHomology_map_smul {K K' : Plus (WeilSystem S F R)} (r : R) (f : K ⟶ K') :
    (dualHomology S F R ℓ j).map (r • f).op = r • (dualHomology S F R ℓ j).map f.op :=
  extSystem_map_smul r f

/-- The cohomology sheaves of the dual of a shift. -/
theorem nonempty_shift_dualHomology_iso {a b : ℤ} (h : b + a = j) :
    Nonempty ((shiftFunctor _ a).op ⋙ dualHomology S F R ℓ j ≅ dualHomology S F R ℓ b) :=
  nonempty_shift_extSystem_iso h

/-- The cohomology sheaves of the dual of a complex on the charts. -/
theorem nonempty_toSystem_dualHomology_iso :
    Nonempty ((toSystem S F R).mapDerivedPlus.op ⋙ dualHomology S F R ℓ j ≅
      (sheafMaps _ R).obj (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅))⟦j⟧) ⋙ toSystem S F R) :=
  nonempty_toSystem_extSystem_iso ((singlePlusIso (toSystem S F R)).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso (toSystemConstantIso 1))

end Weil

end WebsterWilliamson
