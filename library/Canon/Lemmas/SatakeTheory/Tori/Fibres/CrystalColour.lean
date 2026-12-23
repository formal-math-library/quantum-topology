import Canon.LanglandsStatement.SatakeFunctor.BaseColours
import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.SatakeTheory.TupleFibre.PulledSections
import Canon.Lemmas.SatakeTheory.Tori.Fibres.ColourTuples
import Canon.Lemmas.SatakeTheory.Tori.Fibres.DGPointFamilies

/-!
# Crystals on a power of the curve as a base colour

Over a colour of base kind with `n + 1` labels in one cluster the points of the spaces of
representations are tuples of `n + 1` points of the curve.  So crystals on the power of the curve
are representations over this colour; a Satake functor keeps them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.1.

## Main definitions and results

* `SatakeTheory.crystalTuples`: crystals as sheaves on tuples over the base colour.
* `SatakeTheory.crystalColour`: crystals as representations over the base colour.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DerivedGeometry InfinityCat AlgebraicGeometry SSet
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (n : ℕ)
  (b : Bool)

/-- The tuples over the identity of a colour with one cluster, with their dg algebras. -/
abbrev colourTuplePoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (oneOperation n b)) :
      Δ[0] ⟶ nerve FactorisationOperation.{u + 1})
    (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X)

namespace colourTuplePoints

/-- The dg algebra of such a tuple. -/
abbrev toDGAlgebra : colourTuplePoints X n b ⟶ DGAlgebra k :=
  pullback.snd _ _ ≫ pullback.snd _ _

/-- Such a tuple lies over the identity of the colour. -/
theorem hom_eq :
    (pullback.snd _ _ ≫ pullback.fst _ _ : colourTuplePoints X n b ⟶ _) ≫ (operationTuples X).hom =
      (toDGAlgebra X n b ≫ toAnimated k) ≫ atColourChains n b := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ ((SSet.comp_const _ _).symm.trans
      ((congrArg (_ ≫ ·) (lift_fst _ _).symm).trans (Category.assoc _ _ _).symm))
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      (pullback.condition.symm.trans (SSet.comp_const _ _))
  · refine Eq.trans ?_ ((Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (lift_snd _ _).symm).trans (Category.assoc _ _ _).symm))
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      ((congrArg (_ ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm)

/-- Such a tuple as a tuple of points of the curve. -/
def toTuples : colourTuplePoints X n b ⟶ (tuplesDeRham X (ULift.{u} (Fin (n + 1)))).points :=
  (isPullback_oneColourTuples X n b).lift _ _ (hom_eq X n b)

/-- It is the tuple. -/
theorem toTuples_oneColourTuples :
    toTuples X n b ≫ oneColourTuples X n b = pullback.snd _ _ ≫ pullback.fst _ _ :=
  (isPullback_oneColourTuples X n b).lift_fst _ _ _

/-- Such a tuple as a dg point of the tuples of points of the curve. -/
def toDGPoints :
    colourTuplePoints X n b ⟶ Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) :=
  dgPointFamily (toTuples X n b) (toDGAlgebra X n b)
    ((isPullback_oneColourTuples X n b).lift_snd _ _ _)

/-- It keeps the dg algebra. -/
theorem toDGPoints_algebra :
    toDGPoints X n b ≫ Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) =
      toDGAlgebra X n b :=
  dgPointFamily_algebra _ _ _

end colourTuplePoints

variable [CharZero k]

/-- **Crystals on a power of the curve as sheaves on the tuples over a colour.** -/
def crystalObjects : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
    sheafFamily (operationTuples.toOperation X) (operationTuples.toAlgebras X) :=
  correspondenceFamily.ofSections (π := FactorisationOperad.toFinPtd) (X := oneColour.{u} n b)
    (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) _ _ (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))))
    (colourTuplePoints.toDGPoints X n b) (colourTuplePoints.toDGPoints_algebra X n b)

/-- They lie over the colour. -/
theorem crystalObjects_proj :
    crystalObjects X n b ≫ sheafFamily.proj _ _ = SSet.const (nerveEquiv.symm (oneColour n b)) := by
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (fibre_ι_comp (sheafFamily.proj _ _) _)).trans
    (SSet.comp_const (correspondenceFamily.sectionsToFibre (π := FactorisationOperad.toFinPtd)
      (X := oneColour.{u} n b) (r := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫ operationTuples.toOperation X)
      (pullback.snd _ _) (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))))
      (colourTuplePoints.toDGPoints X n b) (colourTuplePoints.toDGPoints_algebra X n b)) _))
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ sheafFamily.proj _ _) (Subcomplex.lift_ι _ _)) |>.symm

/-- The tuples of the points over the identity of the colour of a space over the tuples. -/
abbrev pulledTuples {Z : SSet.{u + 1}} (t : Z ⟶ (operationTuples X).left)
    {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} {a : Z ⟶ animatedAlgebras k}
    (hω : t ≫ operationTuples.toOperation X = ω) (ha : t ≫ operationTuples.toAlgebras X = a) :
    pullback (SSet.const (nerveEquiv.symm (oneOperation n b)) :
        Δ[0] ⟶ nerve FactorisationOperation.{u + 1}) (pullback.fst a (toAnimated k) ≫ ω) ⟶
      Prestack.dgPoints (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ dgPointsOverMap t ha) (by
    rw [Category.assoc, dgPointsOverMap, pullback.lift_fst_assoc, Category.assoc, hω]
    exact pullback.condition) ≫ colourTuplePoints.toDGPoints X n b

/-- **Pulled back to a space over the tuples** they are the crystals at the tuples of its points. -/
theorem crystalObjects_pullback {Z : SSet.{u + 1}} (t : Z ⟶ (operationTuples X).left)
    {ω : Z ⟶ nerve FactorisationOperation.{u + 1}} {a : Z ⟶ animatedAlgebras k}
    (hω : t ≫ operationTuples.toOperation X = ω) (ha : t ≫ operationTuples.toAlgebras X = a)
    (h : pulledTuples X n b t hω ha ≫
      Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) =
        pullback.snd _ _ ≫ pullback.snd _ _) :
    crystalObjects X n b ≫ sheafFamily.pullback t hω ha =
      correspondenceFamily.ofSections (π := FactorisationOperad.toFinPtd)
        (X := oneColour.{u} n b) (r := (0 : Fin 1))
        (fun _ => Subsingleton.elim (α := Fin 1) _ _) (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (tuplesDeRham X (ULift.{u} (Fin (n + 1)))))
        (pulledTuples X n b t hω ha) h :=
  ofSections_pullback _ _ _ _ _ _ _ _ _ _ (pullback.lift_snd _ _ _)

/-- **Crystals on a power of the curve as sheaves on tuples over the base colour.** -/
def crystalTuples : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
    tupleSheaves X :=
  Subcomplex.lift (crystalObjects X n false) (range_le_fullSubcomplex _ fun _ _ => rfl)

/-- Among all sheaves on tuples. -/
theorem crystalTuples_ι : crystalTuples X n ≫ (tupleSheaves X).ι = crystalObjects X n false :=
  Subcomplex.lift_ι _ _

/-- **Crystals on a power of the curve as representations over the base colour.** -/
def crystalColour : (Prestack.QCoh (tuplesDeRham X (ULift.{u} (Fin (n + 1)))) : SSet.{u + 1}) ⟶
    fibre (representationFamily.proj X W) (nerveEquiv.symm (oneColour.{u} n false)) :=
  Subcomplex.lift (crystalTuples X n ≫ representationPullback X W) (range_le_fibre _ _ _
    ((Category.assoc _ _ _).trans ((congrArg (crystalTuples X n ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg ((tupleSheaves X).ι ≫ ·)
        (sheafFamily.pullback_proj (representationPoints X W).hom rfl rfl)))).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sheafFamily.proj _ _)
        (crystalTuples_ι X n)).trans (crystalObjects_proj X n false))))))

/-- They are pulled back along the tuples. -/
theorem crystalColour_ι :
    crystalColour X W n ≫ (fibre _ _).ι = crystalTuples X n ≫ representationPullback X W :=
  Subcomplex.lift_ι _ _

end SatakeTheory

end
