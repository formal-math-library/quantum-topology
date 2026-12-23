import Canon.Lemmas.InfinityCat.EquivalenceSliceVertices
import Canon.Lemmas.LanglandsTheory.LocalSystem.PointValue
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PointColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.FramedBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.PointFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.TupleDiagonals

/-!
# Framed bundles at a point near constant tuples

Let `x` be a point of a curve.  A map to `W` from the neighbourhood of `x` with a frame at `x` is a
map from the neighbourhood of every constant tuple, and these agree along the diagonals.  There is a
framed bundle.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.FramedFamily.constantSpread`: the map for one constant tuple, with
  `SatakeTheory.CoarseFunctor.FramedFamily.constantSpread_spreadDiagonal`.
* `SatakeTheory.CoarseFunctor.FramedFamily.nonempty_hom_framedBundles`: the framed bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry LanglandsStatement
  MonoidalCategory SatakeTheory.Tori
open DerivedGeometry.Prestack (algebraPoints)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {I J : Type u} [Finite I] [Nonempty I] [Finite J] [Nonempty J]

namespace FramedFamily

variable {x : (algebraPoints X).sections} {E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) (J)

/-- **Framed bundles at the point** as bundles near a constant tuple. -/
def constantSpread : (framedSpreads x e he).obj (𝟙_ (FramedFamily x)) ⟶ spreadPrestack X W J :=
  (framedSpreads x e he).map (constantTuple x J) ≫ forgetTuples J e he

theorem constantSpread_eq : constantSpread J e he =
    (forgetFrame _ (pointValue x W) e he).app (𝟙_ (FramedFamily x)) ≫
      (spreads X W).map (pointTuple x J) ≫ (tuplesSpreadIso X W J).hom := by
  have h₁ : (spreads X W).map (constantTuple x J).hom ≫ (spreads X W).map SubsetFamily.union.snd =
      (spreads X W).map (pointTuple x J) :=
    ((spreads X W).map_comp _ _).symm
  have h₂ : (framedSpreads x e he).map (constantTuple x J) ≫ forgetPoint x _ _ (.tuples X J) =
      (forgetFrame _ (pointValue x W) _ _).app (𝟙_ (FramedFamily x)) ≫
        (spreads X W).map (pointTuple x J) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (spreads X W).map SubsetFamily.union.snd)
      ((forgetFrame _ (pointValue x W) _ _).naturality (constantTuple x J))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))

variable {J}

/-- **Constant tuples agree along the diagonals.** -/
theorem constantSpread_spreadDiagonal (φ : J → I) :
    constantSpread (x := x) I e he ≫ spreadDiagonal X W φ = constantSpread J e he := by
  refine (congrArg (· ≫ _) (constantSpread_eq I e he)).trans
    (Eq.trans ?_ (constantSpread_eq J e he).symm)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (map_relabel_comp_tuplesSpreadIso φ).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))))
  exact ((spreads X W).map_comp _ _).symm

variable (J)

/-- The tuple is constant. -/
theorem constantSpread_spreadProj :
    constantSpread (x := x) J e he ≫ spreadProj X W J = Prestack.toPoint _ ≫ constantPoint J x := by
  have h : ((spreads X W).map (pointTuple x J) ≫ (tuplesSpreadIso X W J).hom) ≫ spreadProj X W J =
      Prestack.toPoint _ ≫ constantPoint J x :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isPullback_pointTuple x W J).w)
  exact (congrArg (· ≫ _) (constantSpread_eq J e he)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Prestack.toPoint_ext _ _)))))

/-- The value at an entry is that with the frame. -/
theorem constantSpread_entryValue (i : J) : constantSpread (x := x) J e he ≫ entryValue X W i =
    liftedPoint _ (pointValue x W) e he _ ≫ e := by
  refine (congrArg (· ≫ _) (constantSpread_eq J e he)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (tuplesSpreadIso_hom_entryValue X W J i)))).trans ?_))
  exact (congrArg (_ ≫ ·) (map_markValue (pointTuple x J) (markedEntry X J i)
    (markedEntry_mem X J i) fun _ _ => rfl)).trans (Prestack.strictPullback.condition _ _ _)

section Bundles

variable {B : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {η : classifyingPoints k H ⟶ B.obj}

variable (x) in
/-- **There is a framed bundle** at the point. -/
theorem nonempty_hom_framedBundles [CharZero k] [IsSeparated X.hom]
    (hη : IsClassifyingStack k H η) :
    Nonempty (Prestack.point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x))) := by
  obtain ⟨Z, f, g, i, hf, hg, hif, hig⟩ :=
    (LanglandsSpectral.isEquivalence_points_of_isPointwiseEquivalence
      (isPointwiseEquivalence_toPoint_bundles x hη)).exists_trivialFibrations
  obtain ⟨σ, hσ⟩ := SSet.exists_section_of_trivialFibrations hg
  let z := σ.app _ (LanglandsTheory.groundAnimated k)
  obtain ⟨e, -⟩ := exists_isInvertibleEdge_of_trivialFibrations hf (i.app _ (f.app _ z)) z
    (ConcreteCategory.congr_hom (NatTrans.congr_app hif _) (f.app _ z))
  obtain ⟨t, ht, -⟩ := LeftClass.exists_edge_from ((framedBundles x η).obj (point x)).property
    (ConcreteCategory.congr_hom (NatTrans.congr_app hig _) (f.app _ z)).symm
    ((e.map g).ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _))
  exact ⟨(LanglandsTheory.exists_hom_point t ht).choose⟩

end Bundles

end FramedFamily

end SatakeTheory.CoarseFunctor

end
