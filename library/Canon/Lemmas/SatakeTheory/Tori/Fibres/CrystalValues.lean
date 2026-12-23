import Canon.DerivedGeometry.SupportedCoherent
import Canon.Lemmas.SatakeTheory.Tori.Fibres.CrystalColour

/-!
# The values of the crystals on a power of the curve

Over a colour with one cluster of labels a crystal on the power of the curve pulls back to every
space over the tuples.  Its value at a point there is its value at the tuple of the point.

## Main results

* `SatakeTheory.exists_ofSections_value`: the values of the objects given by sections along a space.
* `SatakeTheory.exists_crystalObjects_value`: the values of the pullbacks of a crystal.
-/

universe w u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace SatakeTheory

section

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {X : O} {r : Fin (π.obj X).card}
  {hr : ∀ s, s = r} {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {j : pullback (SSet.const (nerveEquiv.symm
    (Operation.identity X r)) : Δ[0] ⟶ nerve (Operation π)) ω ⟶ K}

/-- The value at a point of the object given by a section: the section at the image of the point. -/
theorem exists_ofSections_value {hj : j ≫ a = pullback.snd _ _ ≫ β}
    {x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) _⦋0⦌}
    {F : (correspondenceFamily ω β p) _⦋0⦌}
    (h : F = (correspondenceFamily.ofSections hr ω β p a j hj).app _ x)
    (w : (partPoints ω F.1) _⦋0⦌) :
    ∃ v, (pullback.snd (SSet.const (nerveEquiv.symm (Operation.identity X r))) ω).app _ v =
        (pullback.snd (nerveMap (SubOperation.toOperation F.1)) ω).app _ w ∧
      F.2.1.app _ w = (sectionsEvaluation p a).app _ (j.app _ v, x) := by
  subst h
  have e : partPoints.toIdentity hr ω 0 ≫ pullback.snd _ _ = pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  refine ⟨(partPoints.toIdentity hr ω 0).app _ w,
    ConcreteCategory.congr_hom (NatTrans.congr_app e _) w, ?_⟩
  refine congrArg (fun y => (sectionsEvaluation p a).app (op ⦋0⦌) (_, y)) ?_
  refine (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => (underlying _ : SSet.{w}).map f.op x)
    (Subsingleton.elim _ (𝟙 _))).trans ?_
  rw [op_id, Functor.map_id_apply]

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {n : ℕ} {b : Bool}
  {Z : SSet.{u + 1}} (t : Z ⟶ (operationTuples X).left)
  {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} {a : Z ⟶ animatedAlgebras k}
  (hω : t ≫ operationTuples.toOperation X = ω) (ha : t ≫ operationTuples.toAlgebras X = a)

/-- The point of the power of the curve under a point over the colour is its tuple. -/
theorem pulledTuples_oneColourTuples :
    pulledTuples X n b t hω ha ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫ oneColourTuples X n b =
      pullback.snd _ _ ≫ pullback.fst _ _ ≫ t := by
  have h : colourTuplePoints.toDGPoints X n b ≫ ((Prestack.dgPoints _).ι ≫ fst _ _) ≫
      oneColourTuples X n b = pullback.snd _ _ ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ oneColourTuples X n b)
      (dgPointFamily_points _ _ _)).trans (colourTuplePoints.toTuples_oneColourTuples X n b))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  rw [pullback.lift_snd_assoc, Category.assoc, dgPointsOverMap, pullback.lift_fst]

variable [CharZero k]

/-- **The value at a point of the pullback of a crystal on a power of the curve is its value at the
tuple of the point.** -/
theorem exists_crystalObjects_value
    (M : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌)
    (w : (partPoints (pullback.fst a (toAnimated k) ≫ ω)
      ((sheafFamily.pullback t hω ha).app _ ((crystalObjects X n b).app _ M)).1) _⦋0⦌) :
    ∃ y : (Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) _⦋0⦌,
      (oneColourTuples X n b).app _ (((Prestack.dgPoints _).ι ≫ fst _ _).app _ y) =
        (pullback.snd _ _ ≫ pullback.fst _ _ ≫ t).app _ w ∧
      ((sheafFamily.pullback t hω ha).app _ ((crystalObjects X n b).app _ M)).2.1.app _ w =
        Prestack.sectionValue _ M y := by
  have hj : pulledTuples X n b t hω ha ≫ Prestack.dgPoints.algebra _ =
      pullback.snd _ _ ≫ pullback.snd _ _ :=
    pulledPoints_base _ _ _ _ (colourTuplePoints.toDGPoints_algebra X n b) _
      (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (crystalObjects_pullback X n b t hω ha hj) (op ⦋0⦌)) M
  obtain ⟨v, hv, hw⟩ := exists_ofSections_value
    (F := (sheafFamily.pullback t hω ha).app _ ((crystalObjects X n b).app _ M)) h w
  refine ⟨_, ?_, hw⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pulledTuples_oneColourTuples t hω ha)
    (op ⦋0⦌)) v).trans ?_
  exact congrArg ((pullback.fst _ _ ≫ t).app _) hv

end SatakeTheory

end
