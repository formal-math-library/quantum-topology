import Canon.Lemmas.HomotopyGroup.MappingFiber
import Canon.Lemmas.StableHomotopy.Loop

/-!
# The homotopy fibre of a map of spectra

For a map of spectra `f : X → Y` the homotopy fibre `fiber f` has as `n`-th space the homotopy
fibre of `f_n : X_n → Y_n` over the base point: the space of pairs of a point `x` of `X_n` and a
path in `Y_n` from `f_n x` to the base point.  It projects to `X`, it receives the loop spectrum
`ΩY`, the composite `fiber f → X → Y` is null-homotopic, and a commutative square of maps of
spectra induces a map of homotopy fibres.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

variable {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y)

/-- The homotopy fibre of a map of spectra `f : X → Y`: its `n`-th space is the homotopy fibre
of `f_n` over the base point, the space of pairs of a point `x` of `X_n` and a path in `Y_n`
from `f_n x` to the base point; its structure maps apply those of `X` to the point and those of
`Y` at each time of the path. -/
abbrev fiber : SequentialSpectrum.{u} where
  space n := (Hom.app f n).MappingFiber (Y.base n)
  base n := ContinuousMap.MappingFiber.base (Hom.app f n) (f.app_base n)
  structMap n :=
    ⟨fun q => ⟨(X.structMap n (q.1, q.2.1.1), Y.pathSpectrum.structMap n (q.1, q.2.1.2)),
        (congrArg (fun y => Y.structMap n (q.1, y)) q.2.2.1).trans
          (f.app_structMap n q.1 q.2.1.1).symm,
        (congrArg (fun y => Y.structMap n (q.1, y)) q.2.2.2).trans (Y.structMap_base n q.1)⟩,
      Continuous.subtype_mk (((X.structMap n).continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
          ((Y.pathSpectrum.structMap n).continuous.comp (continuous_fst.prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _⟩
  structMap_zero n q := ContinuousMap.MappingFiber.ext (X.structMap_zero n q.1.1)
    fun r => Y.structMap_zero n (q.1.2 r)
  structMap_one n q := ContinuousMap.MappingFiber.ext (X.structMap_one n q.1.1)
    fun r => Y.structMap_one n (q.1.2 r)
  structMap_base n t := ContinuousMap.MappingFiber.ext (X.structMap_base n t)
    fun _ => Y.structMap_base n t

/-- The projection of the homotopy fibre of a map of spectra `f : X → Y` to `X`. -/
def fiberProj : fiber f ⟶ X where
  app n := ContinuousMap.MappingFiber.proj (Hom.app f n)
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The paths of the points of the homotopy fibre of a map of spectra `f : X → Y`, a map to the
path spectrum of `Y`. -/
def fiberPath : fiber f ⟶ Y.pathSpectrum where
  app n := ContinuousMap.MappingFiber.path (Hom.app f n)
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The inclusion of the loop spectrum of `Y` in the homotopy fibre of a map of spectra
`f : X → Y`: a loop is a path from the image of the base point to the base point. -/
def fiberIncl : Y.loop ⟶ fiber f where
  app n := ContinuousMap.MappingFiber.ofLoop (Hom.app f n) (f.app_base n)
  app_base _ := rfl
  app_structMap n t _ := ContinuousMap.MappingFiber.ext (X.structMap_base n t).symm fun _ => rfl

/-- A loop of `Y` included in the homotopy fibre projects to the base point of `X`. -/
theorem fiberIncl_fiberProj : fiberIncl f ≫ fiberProj f = toPoint Y.loop ≫ fromPoint X := rfl

/-- The composite of the projection of the homotopy fibre with the map is null-homotopic: the
paths of the points of the homotopy fibre contract it. -/
def fiberProjHomotopy : Homotopy (fiberProj f ≫ f) (toPoint (fiber f) ≫ fromPoint Y) where
  hom := fiberPath f
  eval_zero := hom_ext fun _ q => q.2.1
  eval_one := hom_ext fun _ q => q.2.2

/-- The composite of the projection of the homotopy fibre with the map is constant in the
homotopy category. -/
theorem map_fiberProj_comp :
    toHomotopyCategory.map (fiberProj f ≫ f) =
      toHomotopyCategory.map (toPoint (fiber f) ≫ fromPoint Y) :=
  (fiberProjHomotopy f).eq_in_ho

variable {f} {X' Y' : SequentialSpectrum.{u}} {f' : X' ⟶ Y'}

/-- The map of homotopy fibres induced by a commutative square of maps of spectra. -/
def fiberMap (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') : fiber f ⟶ fiber f' where
  app n :=
    ⟨fun q => ⟨(Hom.app a n q.1.1, (Hom.app b n).comp q.1.2),
        (congrArg (Hom.app b n) q.2.1).trans
          (congrArg (fun φ : X ⟶ Y' => Hom.app φ n q.1.1) h),
        (congrArg (Hom.app b n) q.2.2).trans (b.app_base n)⟩,
      Continuous.subtype_mk (((Hom.app a n).continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
          ((ContinuousMap.continuous_postcomp (Hom.app b n)).comp
            (continuous_snd.comp continuous_subtype_val))) _⟩
  app_base n := ContinuousMap.MappingFiber.ext (a.app_base n) fun _ => b.app_base n
  app_structMap n t q := ContinuousMap.MappingFiber.ext (a.app_structMap n t q.1.1)
    fun r => b.app_structMap n t (q.1.2 r)

/-- The induced map of homotopy fibres commutes with the projections. -/
theorem fiberMap_fiberProj (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    fiberMap a b h ≫ fiberProj f' = fiberProj f ≫ a := rfl

/-- The induced map of homotopy fibres commutes with the inclusions of the loop spectra. -/
theorem fiberIncl_fiberMap (a : X ⟶ X') (b : Y ⟶ Y') (h : f ≫ b = a ≫ f') :
    fiberIncl f ≫ fiberMap a b h = loopMap b ≫ fiberIncl f' :=
  hom_ext fun n _ => ContinuousMap.MappingFiber.ext (a.app_base n) fun _ => rfl

end SequentialSpectrum
