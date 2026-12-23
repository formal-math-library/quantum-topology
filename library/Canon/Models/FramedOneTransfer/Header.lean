import Canon.Geometry.Manifold.Bordism.FullyExtended
import Canon.Geometry.Manifold.Bordism.Cobordism

noncomputable section

open Set Topology Manifold Module
open scoped Manifold ContDiff

/-- The model of `Cobordism` at `n = 0`. -/
local notation "𝓑0" => ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)
/-- Its model space. -/
local notation "ℍ0" => ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)

namespace FramedOneTransfer

/-- The model change `ℝ⁰ × [0, ∞) ≃ₜ [0, ∞)` on model spaces. -/
def modelEquiv : ℍ0 ≃ₜ EuclideanHalfSpace 1 :=
  Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)

/-- `[0, ∞)` charted on `ℝ⁰ × [0, ∞)` by the single chart `modelEquiv.symm`. -/
@[instance_reducible]
def halfOnB : ChartedSpace ℍ0 (EuclideanHalfSpace 1) :=
  modelEquiv.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- `ℝ⁰ × [0, ∞)` charted on `[0, ∞)` by the single chart `modelEquiv`. -/
@[instance_reducible]
def bOnHalf : ChartedSpace (EuclideanHalfSpace 1) ℍ0 :=
  modelEquiv.toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- A space charted on `[0, ∞)`, read on `ℝ⁰ × [0, ∞)` (the carrier of the cobordism of a framed
bordism). -/
def OnB (W : Type) : Type := W

/-- A space charted on `ℝ⁰ × [0, ∞)`, read on `[0, ∞)` (the carrier of the framed bordism of a
cobordism). -/
def OnH (V : Type) : Type := V

/-- The topology of `OnB W` is that of `W`. -/
instance (W : Type) [t : TopologicalSpace W] : TopologicalSpace (OnB W) := t

/-- The topology of `OnH V` is that of `V`. -/
instance (V : Type) [t : TopologicalSpace V] : TopologicalSpace (OnH V) := t

/-- `OnB W` is compact when `W` is. -/
instance (W : Type) [TopologicalSpace W] [CompactSpace W] : CompactSpace (OnB W) :=
  inferInstanceAs (CompactSpace W)

/-- `OnB W` is Hausdorff when `W` is. -/
instance (W : Type) [TopologicalSpace W] [T2Space W] : T2Space (OnB W) :=
  inferInstanceAs (T2Space W)

/-- `OnH V` is compact when `V` is. -/
instance (V : Type) [TopologicalSpace V] [CompactSpace V] : CompactSpace (OnH V) :=
  inferInstanceAs (CompactSpace V)

/-- `OnH V` is Hausdorff when `V` is. -/
instance (V : Type) [TopologicalSpace V] [T2Space V] : T2Space (OnH V) :=
  inferInstanceAs (T2Space V)

/-- The charts of `OnB W`: those of `W` followed by `modelEquiv.symm`. -/
instance (W : Type) [TopologicalSpace W] [c : ChartedSpace (EuclideanHalfSpace 1) W] :
    ChartedSpace ℍ0 (OnB W) :=
  @ChartedSpace.comp ℍ0 _ (EuclideanHalfSpace 1) _ W _ halfOnB c

/-- The charts of `OnH V`: those of `V` followed by `modelEquiv`. -/
instance (V : Type) [TopologicalSpace V] [c : ChartedSpace ℍ0 V] :
    ChartedSpace (EuclideanHalfSpace 1) (OnH V) :=
  @ChartedSpace.comp (EuclideanHalfSpace 1) _ ℍ0 _ V _ bOnHalf c

/-- The identification `W → OnB W`. -/
def toOnB (W : Type) : W → OnB W := id

/-- The identification `OnB W → W`. -/
def ofOnB (W : Type) : OnB W → W := id

/-- The identification `V → OnH V`. -/
def toOnH (V : Type) : V → OnH V := id

/-- The identification `OnH V → V`. -/
def ofOnH (V : Type) : OnH V → V := id

/-- F1a: a smooth manifold on `𝓡∂ 1` is a smooth manifold on `𝓑 0` (read on `OnB`). -/
def F1a : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
    [IsManifold (𝓡∂ 1) ∞ W], IsManifold 𝓑0 ∞ (OnB W)

/-- F1a': a smooth manifold on `𝓑 0` is a smooth manifold on `𝓡∂ 1` (read on `OnH`). -/
def F1a' : Prop :=
  ∀ (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V] [IsManifold 𝓑0 ∞ V],
    IsManifold (𝓡∂ 1) ∞ (OnH V)

/-- F1b: the identifications `W ⇄ OnB W` are smooth with injective derivatives. -/
def F1b : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
    [IsManifold (𝓡∂ 1) ∞ W],
    ContMDiff (𝓡∂ 1) 𝓑0 ∞ (toOnB W) ∧ ContMDiff 𝓑0 (𝓡∂ 1) ∞ (ofOnB W) ∧
      (∀ x, Function.Injective (mfderiv (𝓡∂ 1) 𝓑0 (toOnB W) x)) ∧
      ∀ x, Function.Injective (mfderiv 𝓑0 (𝓡∂ 1) (ofOnB W) x)

/-- F1b': the identifications `V ⇄ OnH V` are smooth with injective derivatives. -/
def F1b' : Prop :=
  ∀ (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V] [IsManifold 𝓑0 ∞ V],
    ContMDiff 𝓑0 (𝓡∂ 1) ∞ (toOnH V) ∧ ContMDiff (𝓡∂ 1) 𝓑0 ∞ (ofOnH V) ∧
      (∀ x, Function.Injective (mfderiv 𝓑0 (𝓡∂ 1) (toOnH V) x)) ∧
      ∀ x, Function.Injective (mfderiv (𝓡∂ 1) 𝓑0 (ofOnH V) x)

/-- F1c: the model change keeps the boundary, both ways. -/
def F1c : Prop :=
  (∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W],
    (𝓑0).boundary (OnB W) = toOnB W '' (𝓡∂ 1).boundary W) ∧
  ∀ (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V],
    (𝓡∂ 1).boundary (OnH V) = toOnH V '' (𝓑0).boundary V

/-- F1e (a hole of the sizing: F4 needs the derivative itself, not only its injectivity, to match
`framing_in/out` with `IsBoundaryOrientation`, whose outward test is the last coordinate `< 0`):
`d(toOnB) v = (0, v)`, `d(ofOnB) (a, v) = v`, and the same on `OnH`. -/
def F1e : Prop :=
  (∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
    [IsManifold (𝓡∂ 1) ∞ W] (x : W) (v : EuclideanSpace ℝ (Fin 1)),
    mfderiv (𝓡∂ 1) 𝓑0 (toOnB W) x v =
      ((0, v) : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1)) ∧
    ∀ (a : EuclideanSpace ℝ (Fin 0)), mfderiv 𝓑0 (𝓡∂ 1) (ofOnB W) (toOnB W x) (a, v) = v) ∧
  ∀ (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V] [IsManifold 𝓑0 ∞ V] (y : V)
    (a : EuclideanSpace ℝ (Fin 0)) (v : EuclideanSpace ℝ (Fin 1)),
    mfderiv 𝓑0 (𝓡∂ 1) (toOnH V) y (a, v) = v ∧
      mfderiv (𝓡∂ 1) 𝓑0 (ofOnH V) (toOnH V y) v =
        ((0, v) : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 1))

/-- F1d (a hole of the sizing: the transport of orientations): an orientation of `W` on `𝓡∂ 1`
gives one of `OnB W` on `𝓑 0` carried by `toOnB`, and conversely on `OnH`. -/
def F1d : Prop :=
  (∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
    [IsManifold (𝓡∂ 1) ∞ W] [IsManifold 𝓑0 ∞ (OnB W)] (o : TangentOrientation (𝓡∂ 1) W 1),
    ∃ o' : TangentOrientation 𝓑0 (OnB W) 1, ∀ x (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x))
      (b' : Basis (Fin 1) ℝ (TangentSpace 𝓑0 (toOnB W x))),
      (∀ i, b' i = mfderiv (𝓡∂ 1) 𝓑0 (toOnB W) x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (toOnB W x))) ∧
  ∀ (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V] [IsManifold 𝓑0 ∞ V]
    [IsManifold (𝓡∂ 1) ∞ (OnH V)] (o : TangentOrientation 𝓑0 V 1),
    ∃ o' : TangentOrientation (𝓡∂ 1) (OnH V) 1, ∀ x (b : Basis (Fin 1) ℝ (TangentSpace 𝓑0 x))
      (b' : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) (toOnH V x))),
      (∀ i, b' i = mfderiv 𝓑0 (𝓡∂ 1) (toOnH V) x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (toOnH V x))

/-- F4e (the module-free core of the ends of F4): an injective map of a compact `0`-manifold
into the boundary of a manifold on `𝓑 0` is a smooth embedding.

A more general statement, allowing a point to be sent to the interior, is false: the normal form
asks for a chart of the maximal atlas sending the point to `0`, which is a boundary point of the
model. -/
def F4e : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Y]
    [IsManifold (𝓡 0) ∞ Y] [CompactSpace Y] (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V]
    [IsManifold 𝓑0 ∞ V] [T2Space V] (ι : Y → V), Function.Injective ι →
    range ι ⊆ (𝓑0).boundary V → IsSmoothEmbedding (𝓡 0) 𝓑0 ∞ ι

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  [IsManifold (𝓡∂ 1) ∞ W]

/-- The value `φ_x(v) ∈ ℝ` of a `1`-framing on `v ∈ T_x W`: the coordinate sum of the
trivialisation at `(0, v)`; the same term as `Manifold.DFraming.coord` (FramedOne.lean:107). -/
def frCoord (φ : DFraming (𝓡∂ 1) W 1) (x : W) (v : TangentSpace (𝓡∂ 1) x) : ℝ :=
  ∑ i, WithLp.ofLp (φ.toFraming.toTrivialization ⟨x, (0, v)⟩).2.1 i +
    ∑ i, WithLp.ofLp (φ.toFraming.toTrivialization ⟨x, (0, v)⟩).2.2 i

/-- F2a: an orientation of a compact `1`-manifold gives a `1`-framing, positive exactly on the
oriented vectors. -/
def F2a : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
    [IsManifold (𝓡∂ 1) ∞ W] [CompactSpace W] [T2Space W] (o : TangentOrientation (𝓡∂ 1) W 1),
    ∃ φ : DFraming (𝓡∂ 1) W 1, ∀ x (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x)),
      b.orientation = o.toFun x ↔ 0 < frCoord φ x (b 0)

/-- F2b: a `1`-framing of a `1`-manifold gives an orientation, the vectors of positive value. -/
def F2b : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
    [IsManifold (𝓡∂ 1) ∞ W] (φ : DFraming (𝓡∂ 1) W 1),
    ∃ o : TangentOrientation (𝓡∂ 1) W 1, ∀ x (b : Basis (Fin 1) ℝ (TangentSpace (𝓡∂ 1) x)),
      b.orientation = o.toFun x ↔ 0 < frCoord φ x (b 0)

/-- The orientation-to-framing map, read off F2a. -/
def orientationToFraming (h : F2a) [CompactSpace W] [T2Space W]
    (o : TangentOrientation (𝓡∂ 1) W 1) : DFraming (𝓡∂ 1) W 1 :=
  (h W o).choose

/-- The framing-to-orientation map, read off F2b. -/
def framingToOrientation (h : F2b) (φ : DFraming (𝓡∂ 1) W 1) : TangentOrientation (𝓡∂ 1) W 1 :=
  (h W φ).choose

end FramedOneTransfer
