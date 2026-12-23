import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSign
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Central elements that act by scalars

An element of the centre of a prestack acts on every crystal. If it acts on a crystal by a scalar,
then pullback along the automorphism of a point that it gives is the identity on the chart of the
point, with this scalar on the restriction of the crystal.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open InfinityCat (edgeHoClass)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- An element of the centre acts on a crystal by a scalar. -/
def CentreActsBy (β : X.baseCenter) (F : StableHomotopy (isStableCategory_qcoh X.deRham)) (a : k) :
    Prop :=
  (edgeHoClass (InfinityCat.MonoidAction.actEdge X.centreAction X.lift_basePoint_centreAction β
    F.as.as) : F ⟶ F) = a • 𝟙 F

/-- On the chart of a point the scalar is the difference of the identity and of pullback along the
automorphism of the point. -/
theorem CentreActsBy.exists_chartPull_iso {β : X.baseCenter}
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} {a : k} (h : CentreActsBy β F a)
    (b : X.obj) :
    ∃ ν : 𝟭 (ChartCrystal b) ≅ chartPull (β.1.app b), ν.hom.app ((toChart b).obj F) =
      a • eqToHom (Functor.congr_obj (toChart_chartPull (β.1.app b)).symm F) := by
  obtain ⟨ν, hν⟩ := Joint.exists_chartPull_iso β b
  exact ⟨ν, (hν F.as.as).trans ((congrArg (· ≫ _) ((congrArg (toChart b).map h).trans
    ((Functor.map_smul _ _ _).trans (congrArg _ ((toChart b).map_id F))))).trans
      ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg _ (Category.id_comp _))))⟩

end SatakeTheory.CoarseFunctor.Joint
