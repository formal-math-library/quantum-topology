import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.LanglandsTheory.SpectralFibration.Fibration
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedSections
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ReadingFullyFaithful
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.UniversalTuples
import Canon.Lemmas.SatakeTheory.Tori.Localisation.VertexTuples

/-!
# Sheaves with marked points are full among sections over further labels

A sheaf on local systems with a finite subset of the curve and marks in it restricts to the tuples
of points with labels under the marks, and these tuples have a universal one with each set of
entries.  So the maps of such sheaves are those of the resulting sections of the spectral family.

## Main results

* `SatakeTheory.isFullyFaithful_markedSections`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat LanglandsStatement
open LanglandsTheory.SpectralFibration LanglandsSpectral CartesianMonoidalCategory MonoidalCategory

noncomputable section

namespace SatakeTheory

namespace LabelledOperator

variable (n : ℕ)

instance (S : proj.{u + 1}.Fiber (PlainOperator.moduleObject n)) :
    NeZero ((underModule.{u} n).obj S).size :=
  ⟨Nat.succ_ne_zero _⟩

/-- Operations keep the labels under those of the module. -/
private theorem surjective_labelMap {S S' : proj.{u + 1}.Fiber (PlainOperator.moduleObject n)}
    (f : S ⟶ S') : Function.Surjective (labelMap (underModule.{u} n) f) := fun i =>
  let ⟨j, hj⟩ := Hom.surjective f.1 i.down
  ⟨⟨j⟩, ULift.ext _ _ hj⟩

/-- Surjections of labels that keep the marks are operations. -/
private theorem existsUnique_labelMap (S S₀ : proj.{u + 1}.Fiber (PlainOperator.moduleObject n))
    (f : TupleLabels (underModule.{u} n) S → TupleLabels (underModule.{u} n) S₀)
    (hf : Function.Surjective f)
    (hm : f ∘ (underMarks.{u} n).label S = (underMarks.{u} n).label S₀) :
    ∃! φ : S ⟶ S₀, labelMap (underModule.{u} n) φ = f := by
  obtain ⟨⟨P, c, l⟩, h⟩ := S
  obtain rfl : P = PlainOperator.moduleObject n := h
  obtain ⟨⟨P, c₀, l₀⟩, h⟩ := S₀
  obtain rfl : P = PlainOperator.moduleObject n := h
  let X : LabelledOperator.{u + 1} := ⟨PlainOperator.moduleObject n, c, l⟩
  let Y : LabelledOperator.{u + 1} := ⟨PlainOperator.moduleObject n, c₀, l₀⟩
  let ψ : X ⟶ Y :=
    { operator := 𝟙 _
      label := fun i => (f ⟨i⟩).down
      surjective := fun i => by
        obtain ⟨j, hj⟩ := hf ⟨i⟩
        exact ⟨j.down, congrArg ULift.down hj⟩
      comm := fun i => congrArg ULift.down (congrFun hm ⟨i⟩) : Hom X Y }
  have : proj.IsHomLift (𝟙 (PlainOperator.moduleObject n)) ψ :=
    inferInstanceAs (proj.IsHomLift (proj.map ψ) ψ)
  refine ⟨Functor.Fiber.homMk proj _ ψ, rfl, fun φ hφ => Functor.Fiber.hom_ext (Hom.ext ?_ ?_)⟩
  · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ proj X Y (𝟙 _) φ.1 φ.2).symm
  · exact funext fun i => congrArg ULift.down (congrFun hφ ⟨i⟩)

end LabelledOperator

open LabelledOperator

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (n : ℕ)

/-- **Sheaves with marks are full among the sections** of the spectral family over the non-empty
finite sets of labels under the marks. -/
theorem isFullyFaithful_markedSections : InfinityCat.IsFullyFaithful (markedSections X W n) := by
  let m := underMarks.{u} n
  have hM := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have := Prestack.quasicategory_dgPoints
    (Prestack.prod (localSystems X W) (markedRan X (ULift.{u} (Fin n))))
  refine isFullyFaithful_overFiber_reading
    (m.labelledPoints X W (surjective_labelMap n) (keepsLabels_underModule n))
    m.hasOnePosition (m.toRan_algebra X W _) (isCoCartesianFibration_moduleFamilyProj k)
    (leftFibrations_dgPointsOver X W) (liftsAlongOutputs_localSystemPoints X W)
    (hasPartitionExtensions_of_isCoCartesianFamily hM) (fun i => ?_) (fun y => ?_) (fun d => ?_)
    (θ := pullback.fst _ _ ≫ pullback.fst _ _) ?_ _ ?_
  · exact isDiscreteLeftFibration_withTuplesMarked X W _
  · refine exists_isInitial_fibrePoints_toMarked X W m _ (fun c μ => ?_) y
    exact ⟨⟨⟨PlainOperator.moduleObject n, c, fun i => (μ ⟨i⟩).down⟩, rfl⟩, Equiv.refl _, rfl,
      fun S f hf hm => existsUnique_labelMap n S _ f hf hm⟩
  · refine ⟨m.vertexTuples X W d, m.toReplacement_mk₀ X W d, m.descends_vertexTuples X W
      (n := d.1.card + 1) ?_ (isCoCartesianFibration_moduleFamilyProj k).1 _⟩
    exact congrArg (fun P : PlainOperator.{u + 1} =>
      (⟨P.points, MarkedFin.of 0, d.1.card + 1⟩ : HeckeActionOperad.{u + 1})) d.2
  · exact (IsPullback.of_hasPullback (pullback.snd (spectralFamily.proj X W) _)
      (nerveMap LabelledOperator.relabel)).paste_horiz (IsPullback.of_hasPullback _ _)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
      (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))

end SatakeTheory

end
