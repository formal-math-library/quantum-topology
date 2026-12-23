import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.ChartedFibre
import Canon.Lemmas.SatakeTheory.Existence.Values.CoveredComposites
import Canon.Lemmas.SatakeTheory.OpenWindow.LandedClasses
import Canon.Lemmas.SatakeTheory.PointWindow.LocalWindows

/-!
# The windows of charted points cover the closed part of a level

## Main definitions and results

* `SatakeTheory.chartedClass`: the classes of the charted points, which are those of loops.
* `SatakeTheory.coversLocus_chartedWindow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)
open LanglandsTheory.ChainMoves (existsUnique_isMove)
open SatakeTheory.OneLabel (HoldsSmoothLocally exists_hom_fibreWindow fibreClass fibreWindow)
open SatakeTheory.OpenWindow (NaturalClass range_classWindow_subset)
open SatakeTheory.PointFibre (firstNode_le_offNode pointClass_eq_loopTorsorClass ratPoint)

namespace SatakeTheory

section General

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} {R : ObjectProperty P.obj}
  (hR : ∀ {a b : P.obj}, (a ⟶ b) → R a → R b)
  {L : ObjectProperty P.obj} (hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b)

/-- The points of a part that have a property, in the part. -/
@[reducible] def restrictedInclusion : (restrictPoints (restrictPoints P R hR) (fun a => L a.obj)
    fun f => hL f.hom).toBasedCategory ⥤ᵇ (restrictPoints P L hL).toBasedCategory where
  obj a := ⟨a.obj.obj, a.property⟩
  map f := ObjectProperty.homMk f.hom.hom
  w := rfl

/-- **Points with a property that holds smooth locally cover** every part. -/
theorem OneLabel.HoldsSmoothLocally.coversLocus (h : HoldsSmoothLocally R) :
    CoversLocus (restrictedInclusion hR hL) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ _ p :=
    have ⟨y, m, hy, hm⟩ := h a.obj p
    ⟨⟨⟨y, hy⟩, hL m a.property⟩, ObjectProperty.homMk m, hm⟩

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

/-- The classes of the charted points. -/
@[reducible] def chartedClass : NaturalClass H (chartedFibre 𝒜 F x hH) :=
  (fibreClass ht).restrict (isChartedAt.map hH)

variable [Algebra.FinitePresentation k H]

/-- **The classes of charted points are those of loops.** -/
theorem exists_loopTorsorClass_eq_chartedClass (a : (chartedFibre 𝒜 F x hH).obj) :
    ∃ g, loopTorsorClass k H _ g = (chartedClass hH 𝒜 F ht).cls a := by
  obtain ⟨⟨a, hx⟩, i, hi⟩ := a
  obtain ⟨s, hs⟩ := hi.exists_frame (ChainPoint.endNode a.obj.isHecke)
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (firstNode_le_offNode a.obj)
    ((ChainPoint.endNode a.obj.isHecke).around_le_offPoints Set.univ) a.obj.frame_proj hs
  exact ⟨_, (pointClass_eq_loopTorsorClass ht hx hb).symm⟩

/-- **The windows of charted points cover the closed part of their level.** -/
theorem coversLocus_chartedWindow {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (ρ : MatrixRealisation k H) (N : ℕ) :
    CoversLocus ((chartedClass hH 𝒜 F ht).window ρ N)
      {a | Set.range a.2.left ⊆ closure (ρ.levelPoints N Set.univ)} :=
  CoversLocus.comp (Φ := fibreWindow ht ρ N)
    { mem b _ := range_classWindow_subset hH ht b.property
      exists_smooth a ha hred := exists_hom_fibreWindow hH P ht a hred ha }
    ((holdsSmoothLocally_isChartedAt hH).coversLocus (isChartedAt.map hH)
      (fibreClass ht).level_of_hom)

end SatakeTheory

end
