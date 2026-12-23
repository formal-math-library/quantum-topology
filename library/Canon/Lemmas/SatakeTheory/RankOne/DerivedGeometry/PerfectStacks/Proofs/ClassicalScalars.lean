import Canon.Lemmas.DerivedGeometry.PerfectStacks.UnitPowers
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ChartSheaf
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.ClassicalValues

/-!
# The functions at a classical point as endomorphisms of the unit

The endomorphisms of the unit among the modules at a classical point are the functions there, and
on an affine open the value of the section of a function is its restriction times the value of
the unit.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_classicalScalar`: the scalars at a classical point.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks
open _root_.DerivedGeometry.Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X)) (hdiag : HasAffineDiagonal X.proj)

/-- **Scalars at a classical point**: the functions there are the endomorphisms of the unit, and
at a point of an affine open they read the sections of the structure sheaf of the open. -/
theorem exists_classicalScalar (y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌)
    {S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hS : (dgPoints.algebra X).app _ y.1 = algebraVertex S)
    [Preadditive (HomotopyQCoh X hY)] [MonoidalPreadditive (HomotopyQCoh X hY)]
    [HasBinaryBiproducts (HomotopyQCoh X hY)] :
    ∃ s : S.1.zeroHomology ≃* End (𝟙_ (Colours (isOperatorCategory_homotopyIndex
        (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1))))),
      ∀ {y₀ : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hy₀ : IsAffineOpenPoint X y₀.1.1)
        {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
        (hR : (dgPoints.algebra X).app _ y₀ = algebraVertex R) (φ : R.1 ⟶ S.1)
        (e : SSet.Edge y₀ y.1) (_ : (dgPoints.algebra X).app _ e.edge = (algebraEdge φ).edge),
        IsIso ((classicalColours hY ⋙ classicalEvaluation y).map
          η[chartSheaf hY hdiag hy₀]) ∧
        ∀ t, valueAt (classicalColours hY ⋙ classicalEvaluation y)
            (show 𝟙_ (HomotopyQCoh X hY) ⟶ chartSheaf hY hdiag hy₀ from
              chartSectionsEquiv hY hdiag hy₀ hR t) =
          s (CommDGAlgCat.zeroHomologyMap φ t) ≫
            valueAt (classicalColours hY ⋙ classicalEvaluation y)
              η[chartSheaf hY hdiag hy₀] := by
  have := quasicategory_dgAlgebra k
  have hst : IsStableCategory (moduleCategory S) := isStableCategory_moduleCategory S
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory S)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨K, hK, ⟨i⟩, ⟨u⟩⟩ := exists_pointFunctor_iso hY hS
  have := hK
  let G := classicalColours hY ⋙ classicalEvaluation y
  let j := classicalColoursCompIso hY y
  let one := 𝟙_ (Colours (isOperatorCategory_homotopyIndex
    (moduleTensorCategoryAt ((dgPoints.algebra X).app _ y.1))))
  -- scalars at the value of the unit
  let s₀ : S.1.zeroHomology →* End (K.obj one) :=
    { toFun := fun t => scalarEnd t _
      map_one' := congrArg (fun z : CatCenter _ => z.app (K.obj one)) (map_one (scalarCenter S))
      map_mul' := fun t t' => congrArg (fun z : CatCenter _ => z.app (K.obj one))
        (map_mul (scalarCenter S) t t') }
  have hs₀ : Function.Bijective s₀ := by
    have h := (Iso.homCongr u.symm u.symm).bijective.comp
      (bijective_scalarEnd_unitObject (R := S))
    refine (congrArg Function.Bijective (funext fun t => ?_)).mp h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.inv)
      (scalarEnd_naturality t u.hom)).trans (by simp; rfl))
  let s := (MulEquiv.ofBijective s₀ hs₀).trans
    ((Functor.FullyFaithful.ofFullyFaithful K).mulEquivEnd one).symm
  have hs : ∀ t, K.map (s t) = scalarEnd t (K.obj one) := fun t =>
    (Functor.FullyFaithful.ofFullyFaithful K).map_preimage _
  refine ⟨s, fun {y₀} hy₀ {R} hR φ e he => ?_⟩
  have hu := isIso_pointFunctor_map_chartUnit hY hdiag hy₀ hR hS φ e he
  refine ⟨?_, fun t => ?_⟩
  · have h₁ : IsIso (K.map ((evaluationColours hY y.1).map η[chartSheaf hY hdiag hy₀])) := by
      have h₂ := NatIso.naturality_2 i η[chartSheaf hY hdiag hy₀]
      rw [Functor.comp_map] at h₂
      rw [← h₂]
      infer_instance
    have : IsIso ((evaluationColours hY y.1).map η[chartSheaf hY hdiag hy₀]) :=
      (Functor.FullyFaithful.ofFullyFaithful K).isIso_of_isIso_map _
    rw [← NatIso.naturality_2 j]
    infer_instance
  apply K.map_injective
  have hP := pointFunctor_map_chartSectionsEquiv hY hdiag hy₀ hR hS φ e he t
  -- both values through the comparison with the module at the point
  have key : ∀ {M : HomotopyQCoh X hY} (x : 𝟙_ (HomotopyQCoh X hY) ⟶ M),
      K.map (valueAt G x) = (K.map (Functor.LaxMonoidal.ε G ≫ j.hom.app _) ≫ i.hom.app _) ≫
        (pointFunctor hY hS).map x ≫ i.inv.app M ≫ K.map (j.inv.app M) := fun {M} x => by
    have h₁ : G.map x = j.hom.app _ ≫ (evaluationColours hY y.1).map x ≫ j.inv.app M :=
      (NatIso.naturality_2 j x).symm
    have h₂ : K.map ((evaluationColours hY y.1).map x) =
        i.hom.app _ ≫ (pointFunctor hY hS).map x ≫ i.inv.app M :=
      (NatIso.naturality_2 i x).symm
    rw [valueAt, h₁, K.map_comp, K.map_comp, K.map_comp, h₂, K.map_comp]
    simp only [Category.assoc]
  let w := K.map (Functor.LaxMonoidal.ε G ≫ j.hom.app _) ≫ i.hom.app (𝟙_ (HomotopyQCoh X hY))
  have hn : w ≫ scalarEnd (CommDGAlgCat.zeroHomologyMap φ t) _ =
      scalarEnd (CommDGAlgCat.zeroHomologyMap φ t) _ ≫ w :=
    scalarEnd_naturality _ w
  refine (key _).trans (Eq.trans ?_ (K.map_comp _ _).symm)
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) (hs _).symm (key _).symm)
  rw [hP]
  simp only [w, Category.assoc] at hn ⊢
  rw [reassoc_of% hn]

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
