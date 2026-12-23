import Canon.Other.Proofs.Manifold.ManifoldSpinStructure

/-!
# Pulling back spin structures

A smooth map preserving orientations carries positive frames to positive frames and full turns in
planes to full turns in planes, so spin structures pull back along it.

## Main definitions

* `Canon.PositiveFrames.push`: the induced map of frame spaces;
* `Canon.ManifoldSpinStructure.pullback`: the pulled back spin structure.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {o : ManifoldOrientation I X}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
  {o' : ManifoldOrientation J Y} {n : ℕ} {g : X → Y}

/-- A map preserving orientation carries positive frames to positive frames. -/
theorem IsOrientationPreserving.isPositiveTangentFrame {h : X → Y}
    (hh : IsOrientationPreserving o o' h) {e : Fin n → TangentBundle I X}
    (he : IsPositiveTangentFrame o e) :
    IsPositiveTangentFrame o' fun i => tangentMap I J h (e i) := by
  obtain ⟨x, hn, hx, hp⟩ := he
  obtain ⟨hd, hA⟩ := hh x
  refine ⟨h x, hd.trans hn, fun i => congrArg h (hx i), ?_⟩
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 ((hA _).1 hp)
  show mfderiv I J h (e _).proj (e _).2 = _
  rw [hx]
  rfl

/-- Frames whose images under a map preserving orientation are positive are positive. -/
theorem IsOrientationPreserving.isPositiveTangentFrame_of_image [NeZero n]
    (hg : IsOrientationPreserving o o' g) (hn : finrank ℝ E = n) {e : Fin n → TangentBundle I X}
    {x : X} (hx : ∀ i, (e i).proj = x)
    (he : IsPositiveTangentFrame o' fun i => tangentMap I J g (e i)) :
    IsPositiveTangentFrame o e := by
  obtain ⟨y, hn', hy, hp⟩ := he
  obtain ⟨hd, hA⟩ := hg x
  refine ⟨x, hn, hx, (hA _).2 ?_⟩
  obtain rfl : g x = y := (congrArg g (hx 0)).symm.trans (hy 0)
  refine (iff_of_eq (congrArg _ (funext fun i => ?_))).2 hp
  show _ = mfderiv I J g (e _).proj (e _).2
  rw [hx]
  rfl

variable [NeZero n]

/-- The frames of the source, as frames of the target. -/
def PositiveFrames.push (hg : IsOrientationPreserving o o' g) (hs : ContMDiff I J 1 g) :
    C(PositiveFrames o n, PositiveFrames o' n) :=
  ⟨fun e => ⟨_, hg.isPositiveTangentFrame e.2⟩, Continuous.subtype_mk (continuous_pi fun i =>
    (hs.continuous_tangentMap le_rfl).comp
      ((continuous_apply i).comp continuous_subtype_val)) _⟩

/-- The image of a full turn in a plane is one. -/
theorem IsPlaneTurn.push (hg : IsOrientationPreserving o o' g) (hs : ContMDiff I J 1 g)
    {γ : C(Circle, PositiveFrames o n)} (hγ : IsPlaneTurn γ) :
    IsPlaneTurn ((PositiveFrames.push hg hs).comp γ) := by
  obtain ⟨e, he⟩ := hγ
  obtain ⟨x, -, hx, -⟩ := e.2
  refine ⟨PositiveFrames.push hg hs e, fun t i => ⟨congrArg g (he t i).1, ?_⟩⟩
  intro v
  let L : E →L[ℝ] E' := differential I J g x
  have hv : ∀ k, v k = L (e.1 k).2 := fun k => by
    show mfderiv I J g (e.1 k).proj (e.1 k).2 = _
    rw [hx]
    rfl
  show mfderiv I J g ((γ (Circle.exp t)).1 i).proj ((γ (Circle.exp t)).1 i).2 = _
  let u : Fin n → E := fun k => (e.1 k).2
  rw [(he t i).1, hx, (he t i).2, hv, hv, hv]
  show L (if i = 0 then Real.cos t • u 0 + Real.sin t • u 1
    else if i = 1 then -Real.sin t • u 0 + Real.cos t • u 1 else u i) = _
  split_ifs
  · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
  · exact (L.map_add _ _).trans (congrArg₂ _ (L.map_smul _ _) (L.map_smul _ _))
  · rfl

/-- A spin structure pulled back along a smooth map preserving orientations. -/
def ManifoldSpinStructure.pullback (τ : ManifoldSpinStructure o' n) (hn : finrank ℝ E = n)
    (hg : IsOrientationPreserving o o' g) (hs : ContMDiff I J 1 g) :
    ManifoldSpinStructure o n where
  finrank_eq := hn
  monodromy := τ.monodromy.comp (singularHomologyMap 1 (PositiveFrames.push hg hs))
  monodromy_planeTurn γ hγ := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    exact τ.monodromy_planeTurn _ (hγ.push hg hs)

/-- The monodromy of a pulled back spin structure. -/
theorem ManifoldSpinStructure.pullback_monodromy (τ : ManifoldSpinStructure o' n)
    (hn : finrank ℝ E = n) (hg : IsOrientationPreserving o o' g) (hs : ContMDiff I J 1 g)
    (γ : C(Circle, PositiveFrames o n)) :
    (τ.pullback hn hg hs).monodromy (closedCurveClass γ) =
      τ.monodromy (closedCurveClass ((PositiveFrames.push hg hs).comp γ)) := by
  show τ.monodromy.comp (singularHomologyMap 1 (PositiveFrames.push hg hs)) _ = _
  rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]

end Canon

end
