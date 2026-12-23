import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.FramedCharts
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass

/-!
# Coordinates of points of the Grassmannian

At a rational point of the curve a uniformiser is a coordinate on the discs of all points of the
Grassmannian, and over an open subset of the curve with a coordinate its translates are.  Maps of
points keep these coordinates, and the loop of a chart with one of them has the class of the point.

## Main definitions and results

* `SatakeTheory.PointFibre.pointCoordinate`: the uniformiser on the disc.
* `SatakeTheory.PointFibre.loopTorsorClass_framedChart`: the class of a point at a rational point.
* `SatakeTheory.OpenWindow.loopTorsorClass_framedChart`: the class of a point over an open subset.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsTheory.ChainMoves (Disc)
open SatakeTheory.OneLabel (wholeDisc wholeDiscHom framedChart exists_isMove_framedChart)
open scoped PowerSeries

namespace SatakeTheory

namespace PointFibre

section Disc

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X} [Unique {p // p ∈ D.points}]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  (hx : pointTuple D default = constantPoint x D.algebra) (hD : D.punctured = ∅)

/-- Functions of the parameters are constant series. -/
theorem functionsEquiv_baseHom (c : D.algebra) :
    functionsEquiv ht hx hD (D.baseHom c) = PowerSeries.C c := by
  refine Eq.trans (congrArg (functionsEquiv ht hx hD) ?_)
    ((exists_functionsEquiv D ht hx hD).choose_spec.2.1 c)
  rw [restrictFunctions_apply, baseHom_eq (isDiscInclusion_discInclusion (pointTuple D))]
  rfl

/-- The uniformiser generates the ideal of the point. -/
theorem graphsFunctionsIdeal_eq_span_symm :
    graphsFunctionsIdeal D = Ideal.span {(functionsEquiv ht hx hD).symm PowerSeries.X} := by
  let e : (functionsFunctor.obj D : Type u) ≃+* (D.algebra : Type u)⟦X⟧ :=
    (functionsEquiv ht hx hD).toRingEquiv
  have h : (graphsFunctionsIdeal D).map e.toRingHom = Ideal.span {PowerSeries.X} :=
    (Ideal.map_map _ _).trans (Eq.trans (congrArg Ideal.span (Set.image_congr fun r _ =>
      congrArg e (restrictFunctions_apply D r).symm)) (map_discKer_functionsEquiv ht hx hD))
  refine (Ideal.comap_map_of_bijective e.toRingHom e.bijective).symm.trans (Eq.trans ?_
    (Ideal.comap_map_of_bijective e.toRingHom e.bijective))
  rw [h, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun r => Ideal.comap _ (Ideal.span {r})) (e.apply_symm_apply _).symm

end Disc

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : RootedGrassmannianPoint k H X 0} {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  (hA : ∀ i, A.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k A.point.chain.algebra)) ≫ x)
  (hB : ∀ i, B.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k B.point.chain.algebra)) ≫ x)

/-- **The uniformiser on the disc** of a point at `x`. -/
def pointCoordinate : (functionsFunctor.obj (wholeDisc A.point.chain) : Type u) :=
  letI := uniquePoint A hA
  (functionsEquiv (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _)).symm
    PowerSeries.X

theorem span_pointCoordinate : graphsFunctionsIdeal (wholeDisc A.point.chain) =
    Ideal.span {pointCoordinate ht hA} :=
  letI := uniquePoint A hA
  graphsFunctionsIdeal_eq_span_symm (D := A.point.chain.discOn Set.univ) ht rfl
    (discOn_punctured _)

/-- Maps of points keep it. -/
theorem map_pointCoordinate (φ : A ⟶ B) :
    (functionsFunctor.map (wholeDiscHom φ.hom.chain)).hom (pointCoordinate ht hA) =
      pointCoordinate ht hB := by
  let := uniquePoint A hA
  let := uniquePoint B hB
  have h := DFunLike.congr_fun (functionsEquiv_comp (D := A.point.chain.discOn Set.univ)
    (E := B.point.chain.discOn Set.univ) ht rfl (discOn_punctured _) rfl (discOn_punctured _)
    (pushOn φ)) (pointCoordinate ht hA)
  refine (AlgEquiv.eq_symm_apply _).2 (h.trans ?_)
  exact (congrArg _ (AlgEquiv.apply_symm_apply _ _)).trans (PowerSeries.map_X _)

variable [Algebra.FinitePresentation k H]

/-- **The loop of the chart** with the uniformiser as coordinate has the class of the point. -/
theorem loopTorsorClass_framedChart
    {s : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (hs : s ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) :
    loopTorsorClass k H A.point.chain.algebra
      ((framedChart (span_pointCoordinate ht hA) hs).loop 1) = pointClass A ht hA := by
  let := uniquePoint A hA
  obtain ⟨b, hb, e⟩ := exists_isMove_framedChart (ha := span_pointCoordinate ht hA) (hs := hs)
    (φ := (functionsEquiv (D := A.point.chain.discOn Set.univ) ht rfl
      (discOn_punctured _)).toAlgHom)
    (ψ := (puncturedFunctionsEquiv (D := A.point.chain.discOn Set.univ) ht rfl
      (discOn_punctured _)).toAlgHom) (AlgEquiv.apply_symm_apply _ _)
    (functionsEquiv_baseHom (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _))
    (DFunLike.congr_fun (puncturedFunctionsEquiv_comp_puncture
      (D := A.point.chain.discOn Set.univ) ht rfl (discOn_punctured _)))
  rw [← e]
  exact (pointClass_eq_loopTorsorClass ht hA hb).symm

end PointFibre

namespace OpenWindow

open PointFibre (lastNode)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {A : RootedGrassmannianPoint k H X 0} {V : X.left.Opens}
  {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (hA : IsLabelIn V A)

/-- **The loop of the chart** with the translated coordinate has the class of the point. -/
theorem loopTorsorClass_framedChart
    {t : Disc A.point.chain (lastNode A) ⟶ (A.point.chain.torsor (lastNode A)).tot}
    (ht : t ≫ (A.point.chain.torsor (lastNode A)).proj = 𝟙 _) :
    loopTorsorClass k H A.point.chain.algebra
      ((framedChart (span_openCoordinate hA.isDiscIn hV hs) ht).loop 1) = openClass hV hs hA := by
  obtain ⟨b, hb, e⟩ := exists_isMove_framedChart (ha := span_openCoordinate hA.isDiscIn hV hs)
    (hs := ht) (φ := (openSeries hA.isDiscIn hV hs).toAlgHom)
    (ψ := (openLaurent hA.isDiscIn hV hs).toAlgHom)
    (openSeries_openCoordinate hA.isDiscIn hV hs) (openSeries_baseHom hA.isDiscIn hV hs)
    (openLaurent_puncture hA.isDiscIn hV hs)
  rw [← e]
  exact (openClass_eq_loopTorsorClass hV hs hA hb).symm

end OpenWindow

end SatakeTheory

end
