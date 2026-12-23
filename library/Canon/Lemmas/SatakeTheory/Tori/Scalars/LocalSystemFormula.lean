import Canon.LanglandsStatement.LocalSystemPoints.Restriction
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoCommas
import Canon.Lemmas.LanglandsTheory.SpectralFibration.SupportTriples
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationTriples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PointMoves
import Canon.Lemmas.SatakeTheory.Tori.Scalars.PushAdjunct

/-!
# The spectral spaces of the factorisation operad in those of Hecke actions, by triples

A point of the spectral spaces is a tuple with a map out of the triples over it.  Over an operation
of Hecke actions whose output is a colour of the factorisation operad, the triples for Hecke actions
are some of those for the factorisation operad, with the same arrow of algebras and the same point
of the curve, and the map of spaces restricts maps along them.

## Main results

* `SatakeTheory.eq_of_isMove_representationPoints`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet SSet.ArrowRetraction InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (W : Prestack k)
  {K M : SSet.{u + 1}} (σ : K ⟶ (colourTuples X).left) {q : K ⟶ (heckeTuples X).left}
  {r : K ⟶ (operationTuples X).left} (hq : σ ≫ colourTuples.toHecke X = q)
  (hr : σ ≫ colourTuples.toOperationTuples X = r)

/-- The triples over tuples at colours, from those of Hecke actions. -/
abbrev colourTriples :
    LanglandsTheory.SpectralFibration.Triples q ⟶ arrowTriples σ (colourSupport X).hom :=
  mappingFibration.triplesLift (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) σ q hq

/-- The triples of Hecke actions over tuples at colours, as triples of the factorisation operad. -/
def keptTriples : LanglandsTheory.SpectralFibration.Triples q ⟶ LanglandsSpectral.Triples r :=
  colourTriples σ hq ≫ alongTriples (colourTuples.toOperationTuples X)
    (colourSupportToOperationIncidence X) σ r hr

/-- They have the same point. -/
theorem keptTriples_point : keptTriples σ hq hr ≫ triplePoint r _ = triplePoint q _ := by
  simp only [keptTriples, alongTriples, triplesAlong, mappingFibration.triplesLift, triplePoint,
    Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]

/-- They have the same point of the curve. -/
theorem keptTriples_end :
    keptTriples σ hq hr ≫ tripleEnd r _ ≫ LanglandsSpectral.incidencePoints X =
      tripleEnd q _ ≫ LanglandsTheory.SpectralFibration.supportPoints X := by
  refine (Category.assoc _ _ _).trans ((congrArg (colourTriples σ hq ≫ ·) ?_).trans (?_ :
    colourTriples σ hq ≫ pullback.snd _ _ ≫ colourSupportPoints X = _))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (colourSupportToOperationIncidence_points X))
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans ?_)
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (heckeSupportToColourSupport_points X)).trans ?_)
    exact pullback.lift_fst_assoc _ _ _ _

/-- The arrows of tuples at colours. -/
abbrev colourArrow :
    LanglandsTheory.SpectralFibration.Triples q ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj
      (colourTuples X).left :=
  liftedArrow (colourTuples.isDiscreteLeftFibration_toHecke X) (heckeSupport X) σ q hq

/-- The arrows of tuples at colours lie over those of Hecke actions. -/
theorem toHomotopy_colourArrow_toHecke :
    toHomotopy (colourArrow σ hq) ≫ colourTuples.toHecke X =
      toHomotopy (tripleArrow q (heckeSupport X).hom) := by
  rw [← toHomotopy_comp_ihom_map]
  refine congrArg toHomotopy ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (colourTuples.isDiscreteLeftFibration_toHecke X).arrowsLift_map).trans ?_))
  exact pullback.lift_snd _ _ _

/-- Their images are the arrows of the triples of the factorisation operad. -/
theorem toHomotopy_keptTriples_arrow :
    toHomotopy (keptTriples σ hq hr ≫ tripleArrow r _) =
      toHomotopy (colourArrow σ hq) ≫ colourTuples.toOperationTuples X := by
  rw [← toHomotopy_comp_ihom_map]
  refine congrArg toHomotopy ?_
  simp only [keptTriples, alongTriples, triplesAlong, mappingFibration.triplesLift, tripleArrow,
    Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]

/-- They have the same arrow of algebras. -/
theorem keptTriples_algebras :
    toHomotopy (keptTriples σ hq hr ≫ tripleArrow r _) ≫ (operationTuples X).hom ≫ snd _ _ =
      LanglandsTheory.SpectralFibration.tripleAlgebras q := by
  rw [toHomotopy_keptTriples_arrow, LanglandsTheory.SpectralFibration.tripleAlgebras,
    ← toHomotopy_colourArrow_toHecke σ hq, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) ((colourTuples.toOperationTuples_toAlgebras X).trans
    (colourTuples.toHecke_toAlgebras X).symm)

/-- A homotopy over a constant one is constant when lifts from the first vertex are unique. -/
theorem eq_fst_comp_of_isDiscreteLeftFibration {S S' : SSet.{u}} {M : SSet.{u}} {s : S' ⟶ S}
    (hs : IsDiscreteLeftFibration s) (h : M ⊗ Δ[1] ⟶ S') (c : M ⟶ S) (hc : h ≫ s = fst _ _ ≫ c) :
    h = fst _ _ ≫ ι₀ ≫ h := by
  have e : toArrows h = (ι₀ ≫ h) ≫ ArrowRetraction.constArrow S' := by
    refine hs.arrows_hom_ext ?_ (toHomotopy_injective ?_)
    · exact (comp_source _).trans ((congrArg (ι₀ ≫ ·) (toHomotopy_toArrows h)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) constArrow_source).trans
          (Category.comp_id _))).symm)
    · rw [toHomotopy_comp_ihom_map, toHomotopy_toArrows, toHomotopy_comp_ihom_map,
        toHomotopy_comp_constArrow, Category.assoc, Category.assoc, hc, ι₀_fst_assoc]
  rw [← toHomotopy_comp_constArrow, ← e, toHomotopy_toArrows]

/-- Where the operation of Hecke actions does not change, that of the factorisation operad does not
either. -/
theorem keptTriples_constant (m : M ⟶ LanglandsTheory.SpectralFibration.Triples q)
    (c : M ⟶ nerve HeckeOperation.{u})
    (hc : toHomotopy (m ≫ tripleArrow q _) ≫ (heckeTuples X).hom ≫ fst _ _ = fst _ _ ≫ c) :
    toHomotopy ((m ≫ keptTriples σ hq hr) ≫ tripleArrow r _) ≫ (operationTuples X).hom ≫ fst _ _ =
      fst _ _ ≫ (m ≫ triplePoint q _) ≫ r ≫ (operationTuples X).hom ≫ fst _ _ := by
  have eW : ((colourTuples X).hom ≫ fst _ _) ≫ nerveMap (KeptOperation.toWhole _) =
      colourTuples.toHecke X ≫ (heckeTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _)
        (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _))))
  have eK : ((colourTuples X).hom ≫ fst _ _) ≫ nerveMap (KeptOperation.toKept _) =
      colourTuples.toOperationTuples X ≫ (operationTuples X).hom ≫ fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _)
        (pullback.lift_fst _ _ _)).symm.trans (Category.assoc _ _ _))))
  have h := eq_fst_comp_of_isDiscreteLeftFibration (isDiscreteLeftFibration_nerveMap_of_cosieve _
    ColourOperation.toWhole_injective.{u} ColourOperation.exists_toWhole_eq)
    ((m ▷ Δ[1] ≫ toHomotopy (colourArrow σ hq)) ≫ (colourTuples X).hom ≫ fst _ _) c (by
      rw [Category.assoc, eW, ← hc, toHomotopy_comp, ← toHomotopy_colourArrow_toHecke σ hq]
      simp only [Category.assoc])
  have key : toHomotopy ((m ≫ keptTriples σ hq hr) ≫ tripleArrow r _) ≫
      (operationTuples X).hom ≫ fst _ _ = fst _ _ ≫ ι₀ ≫
        toHomotopy ((m ≫ keptTriples σ hq hr) ≫ tripleArrow r _) ≫
          (operationTuples X).hom ≫ fst _ _ := by
    have e : toHomotopy ((m ≫ keptTriples σ hq hr) ≫ tripleArrow r _) ≫
        (operationTuples X).hom ≫ fst _ _ =
        ((m ▷ Δ[1] ≫ toHomotopy (colourArrow σ hq)) ≫ (colourTuples X).hom ≫ fst _ _) ≫
          nerveMap (KeptOperation.toKept _) := by
      rw [Category.assoc _ ((colourTuples X).hom ≫ _), eK, Category.assoc m, toHomotopy_comp,
        toHomotopy_keptTriples_arrow]
      simp only [Category.assoc]
    rw [e]
    exact (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine key.trans (congrArg (fst _ _ ≫ ·) ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((comp_source _).symm.trans
    ((Category.assoc _ _ _).trans ((congrArg ((m ≫ keptTriples σ hq hr) ≫ ·)
      (triplePoint_comp r _).symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r)
        ((Category.assoc _ _ _).trans (congrArg (m ≫ ·) (keptTriples_point σ hq hr))))))))).trans
          (Category.assoc _ _ _))

/-- After a map of triples that keeps the arrows of algebras they are still the given ones. -/
theorem IsTransfer.keptTriples_algebras {q₀ : K ⟶ (heckeTuples X).left}
    {G : LanglandsTheory.SpectralFibration.Triples q₀ ⟶ LanglandsTheory.SpectralFibration.Triples q}
    (hG : IsTransfer G) :
    toHomotopy ((G ≫ keptTriples σ hq hr) ≫ tripleArrow r _) ≫ (operationTuples X).hom ≫ snd _ _ =
      LanglandsTheory.SpectralFibration.tripleAlgebras q₀ := by
  have e := (congrArg toHomotopy (Category.assoc G (keptTriples σ hq hr) (tripleArrow r _))).trans
    (toHomotopy_comp G (keptTriples σ hq hr ≫ tripleArrow r _))
  refine (congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (G ▷ Δ[1] ≫ ·) (SatakeTheory.keptTriples_algebras σ hq hr)).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (toHomotopy_comp G (tripleArrow q _)).symm).trans hG.algebras

/-- Two maps of triples that keep the points, the arrows of algebras and the points of the curve and
forget the change of operation agree on triples of the factorisation operad. -/
theorem IsTransfer.comp_keptTriples {σ' : K ⟶ (colourTuples X).left}
    {q₀ q' : K ⟶ (heckeTuples X).left} (hq' : σ' ≫ colourTuples.toHecke X = q')
    (hr' : σ' ≫ colourTuples.toOperationTuples X = r)
    {G : LanglandsTheory.SpectralFibration.Triples q₀ ⟶ LanglandsTheory.SpectralFibration.Triples q}
    {G' : LanglandsTheory.SpectralFibration.Triples q₀ ⟶ LanglandsTheory.SpectralFibration.Triples q'}
    (hG : IsTransfer G) (hG' : IsTransfer G') :
    G ≫ keptTriples σ hq hr = G' ≫ keptTriples σ' hq' hr' := by
  have hp : (G ≫ keptTriples σ hq hr) ≫ triplePoint r _ =
      (G' ≫ keptTriples σ' hq' hr') ≫ triplePoint r _ := by
    rw [Category.assoc, Category.assoc, keptTriples_point, keptTriples_point, hG.point, hG'.point]
  refine LanglandsSpectral.triples_hom_ext hp (LanglandsSpectral.tupleArrow_ext ?_
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)) ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (triplePoint_comp r _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r) hp).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (triplePoint_comp r _)).trans (Category.assoc _ _ _).symm)))))
  · refine (Category.assoc _ _ _).trans ((keptTriples_constant σ hq hr G _ hG.operations).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (keptTriples_constant σ' hq' hr' G' _ hG'.operations)).symm))
    rw [hG.point, hG'.point]
  · exact (Category.assoc _ _ _).trans ((hG.keptTriples_algebras σ hq hr).trans
      ((Category.assoc _ _ _).trans (hG'.keptTriples_algebras σ' hq' hr')).symm)
  · rw [Category.assoc, Category.assoc, keptTriples_end, keptTriples_end, hG.ends, hG'.ends]

variable {W} {w : K ⟶ (localSystemPoints X W).left} {b : K ⟶ (representationPoints X W).left}
  (f : K ⟶ pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
    (representationPoints.toOperation X W))

/-- The map of a family of points of the factorisation operad on the triples over its tuples. -/
def representationValue (b : K ⟶ (representationPoints X W).left)
    (h : b ≫ (representationPoints X W).hom = r) : LanglandsSpectral.Triples r ⟶ W.points :=
  adjunctMap (T := Over.mk r) (N := operationIncidence X)
    (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj) (Over.homMk b h) ≫
      pullback.fst _ _

/-- **The map of spaces restricts maps along the triples.** -/
theorem pointValue_representationPoints (hσ : f ≫ keptPointTuple X W = σ)
    (hw : w ≫ (localSystemPoints X W).hom = q)
    (hfw : f ≫ representationPointsToLocalSystemPoints X W = w)
    (hb : b ≫ (representationPoints X W).hom = r) (hfb : f ≫ pullback.snd _ _ = b) :
    pointValue w hw = keptTriples σ hq hr ≫ representationValue b hb := by
  subst hq hr hσ
  let A : Over.mk (f ≫ keptPointTuple X W) ⟶
      (Over.pullback (colourTuples.toOperationTuples X)).obj (representationPoints X W) :=
    Over.homMk (f ≫ pullback.lift (pullback.snd _ _) (keptPointTuple X W)
      (keptPointTuple_toOperationTuples X W).symm)
      ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (pullback.lift_snd _ _ _)))
  let B := A ≫ comap (colourTuples.toOperationTuples X) (colourSupportToOperationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)
  have h₁ : Over.homMk w hw = (Over.map (colourTuples.toHecke X)).map B ≫
      pushBase (colourTuples.isDiscreteLeftFibration_toHecke X) (heckeSupportToColourSupport X)
        (colourTarget X W) := by
    refine Over.OverMorphism.ext (hfw.symm.trans ?_)
    rw [representationPointsToLocalSystemPoints_eq]
    exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm
  have h₂ : overOld (colourTuples.toOperationTuples X) A = Over.homMk b hb :=
    Over.OverMorphism.ext (((Category.assoc _ _ _).trans
      (congrArg (f ≫ ·) (pullback.lift_fst _ _ _))).trans hfb)
  have h₃ := adjunctMap_pushBase (colourTuples.isDiscreteLeftFibration_toHecke X)
    (heckeSupportToColourSupport X) (colourTarget X W) B
  have h₄ := adjunctMap_comap (colourTuples.toOperationTuples X)
    (colourSupportToOperationIncidence X) A
  refine (congrArg (· ≫ _) ((congrArg adjunctMap h₁).trans h₃)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (colourTriples _ rfl ≫ ·) ?_).trans (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
  refine (congrArg (· ≫ _) h₄).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact congrArg (fun t ↦ adjunctMap t ≫ _) h₂

/-- **Moved points are determined by the point of the factorisation operad and the new tuple.** -/
theorem eq_of_isMove_representationPoints {z z' : K ⟶ pullback (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) (representationPoints.toOperation X W)}
    (h : z ≫ pullback.snd _ _ = z' ≫ pullback.snd _ _) {v v' : K ⟶ (localSystemPoints X W).left}
    (hv : IsMove (z ≫ representationPointsToLocalSystemPoints X W) v)
    (hv' : IsMove (z' ≫ representationPointsToLocalSystemPoints X W) v')
    (e : v ≫ (localSystemPoints X W).hom = v' ≫ (localSystemPoints X W).hom) : v = v' := by
  have hq (z : K ⟶ pullback (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) (representationPoints.toOperation X W)) :
      (z ≫ keptPointTuple X W) ≫ colourTuples.toHecke X =
        (z ≫ representationPointsToLocalSystemPoints X W) ≫ (localSystemPoints X W).hom :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (representationPointsToLocalSystemPoints_hom X W)).symm.trans (Category.assoc _ _ _).symm)
  have hr (z : K ⟶ pullback (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) (representationPoints.toOperation X W)) :
      (z ≫ keptPointTuple X W) ≫ colourTuples.toOperationTuples X =
        (z ≫ pullback.snd _ _) ≫ (representationPoints X W).hom :=
    (Category.assoc _ _ _).trans ((congrArg (z ≫ ·)
      (keptPointTuple_toOperationTuples X W)).trans (Category.assoc _ _ _).symm)
  obtain ⟨G, hG, hGv⟩ := hv.exists_transfer e
  obtain ⟨G', hG', hGv'⟩ := hv'
  have hz := (hr z).trans (congrArg (· ≫ (representationPoints X W).hom) h)
  refine points_ext e rfl (hGv.trans (Eq.trans ?_ hGv'.symm))
  refine (congrArg (G ≫ ·) (pointValue_representationPoints _ (hq z) hz z rfl rfl rfl rfl h)).trans
    (Eq.trans ?_ (congrArg (G' ≫ ·)
      (pointValue_representationPoints _ (hq z') (hr z') z' rfl rfl rfl rfl rfl)).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (hG.comp_keptTriples _ (hq z) hz (hq z') (hr z') hG')).trans (Category.assoc _ _ _))

end SatakeTheory

end
