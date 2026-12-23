/-
Configurations in charts of two pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.PointMap

/-!
# Configurations of a manifold in charts of two pieces

When two manifolds are mapped onto disjoint open parts of a third one, a product of charts of the
two gives coordinates of configurations of the third.  Between these and a product of its own
charts there is a change of coordinates, whose Jacobian is the product over the points, and forms
of top degree transform with it.

## Main definitions

* `QuantisationTheory.BVBFV.PieceMaps`: two maps with their open sets.
* `QuantisationTheory.BVBFV.PieceMaps.mixedCoefficient`: the coefficient of a form in mixed charts.

## Main results

* `QuantisationTheory.BVBFV.setIntegral_mixedCoefficient`: the change of variables.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- Two maps into `B`, one from each piece, with the sets on which they are used. -/
structure PieceMaps {d : ℕ} {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H)
    {A₁ : Type*} [TopologicalSpace A₁] [ChartedSpace H A₁] [IsManifold I ∞ A₁]
    {A₂ : Type*} [TopologicalSpace A₂] [ChartedSpace H A₂] [IsManifold I ∞ A₂]
    {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
    (o₁ : Manifold.Orientation I A₁) (o₂ : Manifold.Orientation I A₂)
    (o : Manifold.Orientation I B) where
  /-- The map of the first piece. -/
  fst : A₁ → B
  /-- The map of the second piece. -/
  snd : A₂ → B
  /-- Its set in the first piece. -/
  domFst : Set A₁
  /-- Its set in the second piece. -/
  domSnd : Set A₂
  /-- The first map is one of points. -/
  isPointMap_fst : IsPointMap o₁ o fst domFst 1
  /-- The second map is one of points. -/
  isPointMap_snd : IsPointMap o₂ o snd domSnd 1
  /-- The two parts are disjoint. -/
  ne : ∀ x ∈ domFst, ∀ y ∈ domSnd, fst x ≠ snd y

namespace PieceMaps

section Point

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {A₁ : Type*} [TopologicalSpace A₁] [ChartedSpace H A₁] [IsManifold I ∞ A₁]
  {A₂ : Type*} [TopologicalSpace A₂] [ChartedSpace H A₂] [IsManifold I ∞ A₂]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  {o₁ : Manifold.Orientation I A₁} {o₂ : Manifold.Orientation I A₂} {o : Manifold.Orientation I B}
  (Φ : PieceMaps I o₁ o₂ o)

/-- The coordinates of the chart of a point of a piece. -/
def target : A₁ ⊕ A₂ → Set (EuclideanSpace ℝ (Fin d))
  | .inl a => (extChartAt I a).target
  | .inr a => (extChartAt I a).target

/-- The coordinates of points in the set of the piece. -/
def domain : A₁ ⊕ A₂ → Set (EuclideanSpace ℝ (Fin d))
  | .inl a => (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' Φ.domFst
  | .inr a => (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' Φ.domSnd

/-- The point with given coordinates. -/
def point : A₁ ⊕ A₂ → EuclideanSpace ℝ (Fin d) → B
  | .inl a, z => Φ.fst ((extChartAt I a).symm z)
  | .inr a, z => Φ.snd ((extChartAt I a).symm z)

/-- The frame sign of the chart of the piece. -/
def sign : A₁ ⊕ A₂ → EuclideanSpace ℝ (Fin d) → ℝ
  | .inl a, z => Manifold.frameSign (o₁.toFun ((extChartAt I a).symm z))
      (chartFrame I a ((extChartAt I a).symm z))
  | .inr a, z => Manifold.frameSign (o₂.toFun ((extChartAt I a).symm z))
      (chartFrame I a ((extChartAt I a).symm z))

/-- The differential of the chart of the piece followed by that of its map. -/
def tangent : A₁ ⊕ A₂ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  | .inl a, z =>
      (show EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) from
        mfderiv I I Φ.fst ((extChartAt I a).symm z)).comp
          (tangentCoordChange I a ((extChartAt I a).symm z) ((extChartAt I a).symm z))
  | .inr a, z =>
      (show EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) from
        mfderiv I I Φ.snd ((extChartAt I a).symm z)).comp
          (tangentCoordChange I a ((extChartAt I a).symm z) ((extChartAt I a).symm z))

/-- The change to the chart at `b`. -/
def transition : A₁ ⊕ A₂ → B → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | .inl a, b => pointTransition I Φ.fst a b
  | .inr a, b => pointTransition I Φ.snd a b

/-- Its differential. -/
def transitionDeriv : A₁ ⊕ A₂ → B → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)
  | .inl a, b => pointTransitionDeriv I Φ.fst a b
  | .inr a, b => pointTransitionDeriv I Φ.snd a b

variable {Φ} {a : A₁ ⊕ A₂} {b : B} {z : EuclideanSpace ℝ (Fin d)}

/-- The change of coordinates reads the point. -/
theorem transition_eq : Φ.transition a b z = extChartAt I b (Φ.point a z) := by
  cases a <;> rfl

/-- The domain lies in the coordinates of the chart. -/
theorem domain_subset_target : Φ.domain a ⊆ target (I := I) a := by
  cases a <;> exact inter_subset_left

omit [IsManifold I ∞ A₁] [IsManifold I ∞ A₂] in
/-- The coordinates lie in the range of the model. -/
theorem target_subset_range : target (I := I) a ⊆ range I := by
  cases a <;> exact extChartAt_target_subset_range _

/-- The differential of the change of coordinates. -/
theorem hasFDerivWithinAt_transition (hz : z ∈ Φ.domain a)
    (hb : Φ.point a z ∈ (extChartAt I b).source) :
    HasFDerivWithinAt (Φ.transition a b) (Φ.transitionDeriv a b z) (range I) z := by
  cases a with
  | inl a => exact Φ.isPointMap_fst.hasFDerivWithinAt_pointTransition hz.1 hb
  | inr a => exact Φ.isPointMap_snd.hasFDerivWithinAt_pointTransition hz.1 hb

/-- It carries the tangent vectors of one chart to those of the other. -/
theorem tangentCoordChange_transitionDeriv (hb : Φ.point a z ∈ (extChartAt I b).source)
    (w : EuclideanSpace ℝ (Fin d)) :
    tangentCoordChange I b (Φ.point a z) (Φ.point a z) (Φ.transitionDeriv a b z w) =
      Φ.tangent a z w := by
  cases a with
  | inl a => exact tangentCoordChange_pointTransitionDeriv hb w
  | inr a => exact tangentCoordChange_pointTransitionDeriv hb w

/-- The signs of frames differ by that of the Jacobian. -/
theorem sign_eq (hz : z ∈ Φ.domain a) (hb : Φ.point a z ∈ (extChartAt I b).source) :
    sign (o₁ := o₁) (o₂ := o₂) a z = SignType.sign (Φ.transitionDeriv a b z).det *
      Manifold.frameSign (o.toFun (Φ.point a z)) (chartFrame I b (Φ.point a z)) := by
  cases a with
  | inl a => exact (Φ.isPointMap_fst.frameSign_pointTransition hz.1 hz.2 hb).trans (by
      rw [one_mul]; rfl)
  | inr a => exact (Φ.isPointMap_snd.frameSign_pointTransition hz.1 hz.2 hb).trans (by
      rw [one_mul]; rfl)

/-- The coordinates of one point of the glued manifold in a chart of a piece are unique. -/
theorem point_injOn : InjOn (Φ.point a) (Φ.domain a) := by
  cases a with
  | inl a =>
    intro z hz z' hz' h
    exact (extChartAt I a).symm.injOn hz.1 hz'.1 (Φ.isPointMap_fst.injOn hz.2 hz'.2 h)
  | inr a =>
    intro z hz z' hz' h
    exact (extChartAt I a).symm.injOn hz.1 hz'.1 (Φ.isPointMap_snd.injOn hz.2 hz'.2 h)

/-- The image of the domain of one mixed chart. -/
theorem mem_image_point_iff {x : B} :
    x ∈ Φ.point a '' Φ.domain a ↔
      x ∈ match a with
        | .inl a => Φ.fst '' (Φ.domFst ∩ (extChartAt I a).source)
        | .inr a => Φ.snd '' (Φ.domSnd ∩ (extChartAt I a).source) := by
  cases a with
  | inl a =>
    refine ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨hz.2, (extChartAt I a).map_target hz.1⟩, e⟩, ?_⟩
    rintro ⟨p, ⟨hp, hps⟩, rfl⟩
    refine ⟨extChartAt I a p, ⟨(extChartAt I a).map_source hps, ?_⟩, ?_⟩
    · rw [mem_preimage, (extChartAt I a).left_inv hps]; exact hp
    · show Φ.fst _ = _; rw [(extChartAt I a).left_inv hps]
  | inr a =>
    refine ⟨fun ⟨z, hz, e⟩ => ⟨_, ⟨hz.2, (extChartAt I a).map_target hz.1⟩, e⟩, ?_⟩
    rintro ⟨p, ⟨hp, hps⟩, rfl⟩
    refine ⟨extChartAt I a p, ⟨(extChartAt I a).map_source hps, ?_⟩, ?_⟩
    · rw [mem_preimage, (extChartAt I a).left_inv hps]; exact hp
    · show Φ.snd _ = _; rw [(extChartAt I a).left_inv hps]

/-- The coordinates of the domain form a measurable set. -/
theorem measurableSet_domain : MeasurableSet (Φ.domain a) := by
  cases a with
  | inl a =>
    exact measurableSet_inter_preimage (Manifold.measurableSet_extChartAt_target _ a)
      (continuousOn_extChartAt_symm a) Φ.isPointMap_fst.isOpen
  | inr a =>
    exact measurableSet_inter_preimage (Manifold.measurableSet_extChartAt_target _ a)
      (continuousOn_extChartAt_symm a) Φ.isPointMap_snd.isOpen

/-- The point depends continuously on its coordinates. -/
theorem continuousOn_point : ContinuousOn (Φ.point a) (target (I := I) a) := by
  cases a with
  | inl a =>
    exact Φ.isPointMap_fst.smooth.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm a)
  | inr a =>
    exact Φ.isPointMap_snd.smooth.continuous.comp_continuousOn
      (continuousOn_extChartAt_symm a)

end Point

section Configuration

variable {n K m : ℕ}
  {A₁ : Type*} [TopologicalSpace A₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) A₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ A₁]
  {A₂ : Type*} [TopologicalSpace A₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) A₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ A₂]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {B₁ : Type*} [TopologicalSpace B₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B₁]
  [IsManifold (𝓡 n) ∞ B₁]
  {B₂ : Type*} [TopologicalSpace B₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B₂]
  [IsManifold (𝓡 n) ∞ B₂]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {oA₁ : Manifold.Orientation (𝓡∂ (n + 1)) A₁} {oA₂ : Manifold.Orientation (𝓡∂ (n + 1)) A₂}
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M}
  {oB₁ : Manifold.Orientation (𝓡 n) B₁} {oB₂ : Manifold.Orientation (𝓡 n) B₂}
  {oN : Manifold.Orientation (𝓡 n) N}
  (Φ : PieceMaps (𝓡∂ (n + 1)) oA₁ oA₂ oM) (Ψ : PieceMaps (𝓡 n) oB₁ oB₂ oN)
  (c : Fin K → A₁ ⊕ A₂) (e : Fin m → B₁ ⊕ B₂)

/-- The bulk points with given mixed coordinates. -/
def bulkPoints (u : ConfigurationVector n K m) (v : Fin K) : M :=
  Φ.point (c v) (u.1 v)

/-- The boundary points with given mixed coordinates. -/
def boundaryPoints (u : ConfigurationVector n K m) (v : Fin m) : N :=
  Ψ.point (e v) (u.2 v)

/-- Coordinates of distinct points in the sets of the pieces. -/
def mixedTarget : Set (ConfigurationVector n K m) :=
  {u | (∀ v, u.1 v ∈ Φ.domain (c v)) ∧ (∀ v, u.2 v ∈ Ψ.domain (e v)) ∧
    Injective (Φ.bulkPoints c u) ∧ Injective (Ψ.boundaryPoints e u)}

/-- The coordinates of the mixed target with points in the charts at `(c', e')`. -/
def mixedOverlap (c' : Fin K → M) (e' : Fin m → N) : Set (ConfigurationVector n K m) :=
  mixedTarget Φ Ψ c e ∩
    {u | IsInCharts (n := n) c' e' (Φ.bulkPoints c u) (Ψ.boundaryPoints e u)}

/-- The differential at mixed coordinates. -/
def mixedTangent (u : ConfigurationVector n K m) :
    ConfigurationVector n K m →L[ℝ] ConfigurationVector n K m :=
  (ContinuousLinearMap.pi fun v => (Φ.tangent (c v) (u.1 v)).comp
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.pi fun v => (Ψ.tangent (e v) (u.2 v)).comp
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.snd ℝ _ _)))

/-- The coefficient, with its sign, of `F` in mixed coordinates. -/
def mixedCoefficient (F : (Fin K → M) → (Fin m → N) →
      (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ)
    (u : ConfigurationVector n K m) : ℂ :=
  (((∏ v, sign (o₁ := oA₁) (o₂ := oA₂) (c v) (u.1 v)) *
      ∏ v, sign (o₁ := oB₁) (o₂ := oB₂) (e v) (u.2 v) : ℝ) : ℂ) *
    F (Φ.bulkPoints c u) (Ψ.boundaryPoints e u)
      (⇑(mixedTangent Φ Ψ c e u) ∘ ⇑(configurationBasis n K m))

/-- The change to the charts at `(c', e')`. -/
def mixedTransition (c' : Fin K → M) (e' : Fin m → N) (u : ConfigurationVector n K m) :
    ConfigurationVector n K m :=
  (fun v => Φ.transition (c v) (c' v) (u.1 v), fun v => Ψ.transition (e v) (e' v) (u.2 v))

/-- Its differential. -/
def mixedTransitionDeriv (c' : Fin K → M) (e' : Fin m → N) (u : ConfigurationVector n K m) :
    ConfigurationVector n K m →L[ℝ] ConfigurationVector n K m :=
  (ContinuousLinearMap.pi fun v => (Φ.transitionDeriv (c v) (c' v) (u.1 v)).comp
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))).prod
    (ContinuousLinearMap.pi fun v => (Ψ.transitionDeriv (e v) (e' v) (u.2 v)).comp
      ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.snd ℝ _ _)))

variable {Φ Ψ c e} {c' : Fin K → M} {e' : Fin m → N} {u : ConfigurationVector n K m}
  {F : (Fin K → M) → (Fin m → N) → (Fin (K * (n + 1) + m * n) → ConfigurationVector n K m) → ℂ}

/-- The transformed coordinates have the same points. -/
theorem points_mixedTransition (hu : u ∈ mixedOverlap Φ Ψ c e c' e') :
    configurationBulkPoint c' (mixedTransition Φ Ψ c e c' e' u) = Φ.bulkPoints c u ∧
      configurationBoundaryPoint e' (mixedTransition Φ Ψ c e c' e' u) =
        Ψ.boundaryPoints e u :=
  ⟨funext fun v => (congrArg _ transition_eq).trans
      ((extChartAt (𝓡∂ (n + 1)) (c' v)).left_inv (hu.2.1 v)),
    funext fun v => (congrArg _ transition_eq).trans
      ((extChartAt (𝓡 n) (e' v)).left_inv (hu.2.2 v))⟩

/-- The differential of the change of coordinates. -/
theorem hasFDerivWithinAt_mixedTransition (hu : u ∈ mixedOverlap Φ Ψ c e c' e') :
    HasFDerivWithinAt (mixedTransition Φ Ψ c e c' e') (mixedTransitionDeriv Φ Ψ c e c' e' u)
      (mixedOverlap Φ Ψ c e c' e') u := by
  refine HasFDerivWithinAt.prodMk (hasFDerivWithinAt_pi.2 fun v => ?_)
    (hasFDerivWithinAt_pi.2 fun v => ?_)
  · exact (hasFDerivWithinAt_transition (hu.1.1 v) (hu.2.1 v)).comp u
      (ContinuousLinearMap.hasFDerivWithinAt (f := ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin K => EuclideanSpace ℝ (Fin (n + 1))) v).comp
          (ContinuousLinearMap.fst ℝ _ (Fin m → EuclideanSpace ℝ (Fin n))))))
      fun x hx => target_subset_range (domain_subset_target (hx.1.1 v))
  · exact (hasFDerivWithinAt_transition (hu.1.2.1 v) (hu.2.2 v)).comp u
      (ContinuousLinearMap.hasFDerivWithinAt (f := ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) v).comp
          (ContinuousLinearMap.snd ℝ (Fin K → EuclideanSpace ℝ (Fin (n + 1))) _))))
      fun x hx => target_subset_range (domain_subset_target (hx.1.2.1 v))

/-- The Jacobian is the product over the points. -/
theorem det_mixedTransitionDeriv :
    (mixedTransitionDeriv Φ Ψ c e c' e' u).det =
      (∏ v, (Φ.transitionDeriv (c v) (c' v) (u.1 v)).det) *
        ∏ v, (Ψ.transitionDeriv (e v) (e' v) (u.2 v)).det := by
  refine Eq.trans ?_ (congrArg₂ (· * ·)
    (LinearMap.det_pi fun v => (Φ.transitionDeriv (c v) (c' v) (u.1 v)).toLinearMap)
    (LinearMap.det_pi fun v => (Ψ.transitionDeriv (e v) (e' v) (u.2 v)).toLinearMap))
  rw [← LinearMap.det_prodMap]
  rfl

/-- **The coefficients in mixed coordinates and in a product of charts differ by the Jacobian.** -/
theorem mixedCoefficient_transition (hF : IsTopForm F)
    (hu : u ∈ mixedOverlap Φ Ψ c e c' e') :
    mixedCoefficient Φ Ψ c e F u = |(mixedTransitionDeriv Φ Ψ c e c' e' u).det| •
      chartCoefficient oM oN F c' e' (mixedTransition Φ Ψ c e c' e' u) := by
  set T := mixedTransition Φ Ψ c e c' e' u
  obtain ⟨h1, h2⟩ := points_mixedTransition hu
  obtain ⟨Ω, hΩ⟩ := hF (Φ.bulkPoints c u) (Ψ.boundaryPoints e u)
  have hframe : configurationFrame c' (configurationBulkPoint c' T) e'
      (configurationBoundaryPoint e' T) =
      ⇑(chartTangent c' e' T) ∘ ⇑(configurationBasis n K m) := funext fun i =>
    (configurationFrame_eq_chartTangent c' e' T i).trans
      (congrArg (chartTangent c' e' T) (configurationBasis_apply i).symm)
  have hT : (chartTangent c' e' T).comp (mixedTransitionDeriv Φ Ψ c e c' e' u) =
      mixedTangent Φ Ψ c e u := by
    refine ContinuousLinearMap.ext fun x => Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp only [ContinuousLinearMap.comp_apply, chartTangent, mixedTransitionDeriv, T, h1]
      exact tangentCoordChange_transitionDeriv (hu.2.1 v) _
    · simp only [ContinuousLinearMap.comp_apply, chartTangent, mixedTransitionDeriv, T, h2]
      exact tangentCoordChange_transitionDeriv (hu.2.2 v) _
  have hval : F (Φ.bulkPoints c u) (Ψ.boundaryPoints e u)
      (⇑(mixedTangent Φ Ψ c e u) ∘ ⇑(configurationBasis n K m)) =
      (mixedTransitionDeriv Φ Ψ c e c' e' u).det • F (configurationBulkPoint c' T)
        (configurationBoundaryPoint e' T) (configurationFrame c' (configurationBulkPoint c' T) e'
          (configurationBoundaryPoint e' T)) := by
    rw [hframe, h1, h2, hΩ, hΩ, ← hT]
    exact Manifold.alternatingMap_apply_comp_basis (configurationBasis n K m)
      (Ω.compLinearMap (chartTangent c' e' T).toLinearMap)
      (mixedTransitionDeriv Φ Ψ c e c' e' u).toLinearMap
  have hsign : (∏ v, sign (o₁ := oA₁) (o₂ := oA₂) (c v) (u.1 v)) *
      ∏ v, sign (o₁ := oB₁) (o₂ := oB₂) (e v) (u.2 v) =
      SignType.sign (mixedTransitionDeriv Φ Ψ c e c' e' u).det *
        configurationSign oM oN c' (configurationBulkPoint c' T) e'
          (configurationBoundaryPoint e' T) := by
    rw [det_mixedTransitionDeriv, sign_mul, SignType.coe_mul, h1, h2]
    simp only [← signHom_apply, map_prod]
    rw [← SignType.castHom_apply (α := ℝ), ← SignType.castHom_apply (α := ℝ), map_prod, map_prod]
    simp only [SignType.castHom_apply, signHom_apply]
    rw [Finset.prod_congr rfl fun v _ => sign_eq (Φ := Φ) (hu.1.1 v) (hu.2.1 v),
      Finset.prod_congr rfl fun v _ => sign_eq (Φ := Ψ) (hu.1.2.1 v) (hu.2.2 v),
      Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    unfold configurationSign
    simp only [bulkPoints, boundaryPoints]
    rw [mul_assoc, mul_mul_mul_comm, ← mul_assoc]
    rfl
  simp only [mixedCoefficient, chartCoefficient]
  rw [hval, hsign, ← sign_mul_self]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- The change of coordinates is injective. -/
theorem injOn_mixedTransition :
    InjOn (mixedTransition Φ Ψ c e c' e') (mixedOverlap Φ Ψ c e c' e') := by
  intro u hu u' hu' h
  have h1 := congrArg (configurationBulkPoint c') h
  have h2 := congrArg (configurationBoundaryPoint e') h
  rw [(points_mixedTransition hu).1, (points_mixedTransition hu').1] at h1
  rw [(points_mixedTransition hu).2, (points_mixedTransition hu').2] at h2
  exact Prod.ext (funext fun v => point_injOn (hu.1.1 v) (hu'.1.1 v) (congrFun h1 v))
    (funext fun v => point_injOn (hu.1.2.1 v) (hu'.1.2.1 v) (congrFun h2 v))

/-- The transformed coordinates are those of configurations in the images. -/
theorem image_mixedTransition :
    mixedTransition Φ Ψ c e c' e' '' mixedOverlap Φ Ψ c e c' e' =
      configurationTarget c' e' ∩
        {w | (∀ v, configurationBulkPoint c' w v ∈ Φ.point (c v) '' Φ.domain (c v)) ∧
          ∀ v, configurationBoundaryPoint e' w v ∈ Ψ.point (e v) '' Ψ.domain (e v)} := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨h1, h2⟩ := points_mixedTransition hu
    refine ⟨⟨fun v => ?_, fun v => ?_, ?_, ?_⟩, ?_, ?_⟩
    · show Φ.transition (c v) (c' v) (u.1 v) ∈ _
      rw [transition_eq]
      exact (extChartAt (𝓡∂ (n + 1)) (c' v)).map_source (hu.2.1 v)
    · show Ψ.transition (e v) (e' v) (u.2 v) ∈ _
      rw [transition_eq]
      exact (extChartAt (𝓡 n) (e' v)).map_source (hu.2.2 v)
    · exact (congrArg Injective h1).mpr hu.1.2.2.1
    · exact (congrArg Injective h2).mpr hu.1.2.2.2
    · exact fun v => ⟨_, hu.1.1 v, (congrFun h1 v).symm⟩
    · exact fun v => ⟨_, hu.1.2.1 v, (congrFun h2 v).symm⟩
  · choose p hp hpe using hw.2.1
    choose q hq hqe using hw.2.2
    have h1 : Φ.bulkPoints c ((p, q) : ConfigurationVector n K m) =
        configurationBulkPoint c' w := funext hpe
    have h2 : Ψ.boundaryPoints e ((p, q) : ConfigurationVector n K m) =
        configurationBoundaryPoint e' w := funext hqe
    refine ⟨(p, q), ⟨⟨hp, hq, h1 ▸ hw.1.2.2.1, h2 ▸ hw.1.2.2.2⟩, ?_⟩,
      Prod.ext (funext fun v => ?_) (funext fun v => ?_)⟩
    · show IsInCharts c' e' _ _
      rw [h1, h2]
      exact ⟨fun v => (extChartAt (𝓡∂ (n + 1)) (c' v)).map_target (hw.1.1 v),
        fun v => (extChartAt (𝓡 n) (e' v)).map_target (hw.1.2.1 v)⟩
    · show Φ.transition (c v) (c' v) (p v) = _
      rw [transition_eq, hpe]
      exact (extChartAt (𝓡∂ (n + 1)) (c' v)).right_inv (hw.1.1 v)
    · show Ψ.transition (e v) (e' v) (q v) = _
      rw [transition_eq, hqe]
      exact (extChartAt (𝓡 n) (e' v)).right_inv (hw.1.2.1 v)

variable [T2Space M] [T2Space N]

/-- The mixed overlap is measurable. -/
theorem measurableSet_mixedOverlap : MeasurableSet (mixedOverlap Φ Ψ c e c' e') := by
  set D : Set (ConfigurationVector n K m) :=
    {u | (∀ v, u.1 v ∈ Φ.domain (c v)) ∧ ∀ v, u.2 v ∈ Ψ.domain (e v)}
  have hD : MeasurableSet D := by
    rw [show D = (univ.pi fun v => Φ.domain (c v)) ×ˢ univ.pi fun v => Ψ.domain (e v) by
      ext u; simp [D]]
    exact (MeasurableSet.univ_pi fun v => measurableSet_domain).prod
      (MeasurableSet.univ_pi fun v => measurableSet_domain)
  have hc1 : ∀ v, ContinuousOn (fun u => Φ.bulkPoints (n := n) (m := m) c u v) D := fun v =>
    continuousOn_point.comp ((continuous_apply v).comp continuous_fst).continuousOn
      fun u hu => domain_subset_target (hu.1 v)
  have hc2 : ∀ v, ContinuousOn (fun u => Ψ.boundaryPoints (n := n) (K := K) e u v) D := fun v =>
    continuousOn_point.comp ((continuous_apply v).comp continuous_snd).continuousOn
      fun u hu => domain_subset_target (hu.2 v)
  have h : mixedOverlap Φ Ψ c e c' e' =
      ({u | u ∈ D ∧ Injective (Φ.bulkPoints c u)} ∩ {u | u ∈ D ∧ Injective (Ψ.boundaryPoints e u)}) ∩
        ((⋂ v, Dᶜ ∪ (D ∩ (fun u => Φ.bulkPoints c u v) ⁻¹'
            (extChartAt (𝓡∂ (n + 1)) (c' v)).source)) ∩
          ⋂ v, Dᶜ ∪ (D ∩ (fun u => Ψ.boundaryPoints e u v) ⁻¹'
            (extChartAt (𝓡 n) (e' v)).source)) := by
    ext u
    simp only [mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · have huD : u ∈ D := ⟨hu.1.1, hu.1.2.1⟩
      exact ⟨⟨⟨huD, hu.1.2.2.1⟩, huD, hu.1.2.2.2⟩, fun v => Or.inr ⟨huD, hu.2.1 v⟩,
        fun v => Or.inr ⟨huD, hu.2.2 v⟩⟩
    · obtain ⟨⟨⟨huD, hi⟩, -, hi'⟩, ha, hb⟩ := hu
      exact ⟨⟨huD.1, huD.2, hi, hi'⟩, fun v => ((ha v).resolve_left (not_not.2 huD)).2,
        fun v => ((hb v).resolve_left (not_not.2 huD)).2⟩
  rw [h]
  exact ((measurableSet_injective hD _ hc1).inter (measurableSet_injective hD _ hc2)).inter
    ((MeasurableSet.iInter fun v => hD.compl.union
        (measurableSet_inter_preimage hD (hc1 v) (isOpen_extChartAt_source (c' v)))).inter
      (MeasurableSet.iInter fun v => hD.compl.union
        (measurableSet_inter_preimage hD (hc2 v) (isOpen_extChartAt_source (e' v)))))

/-- **The change of variables between mixed coordinates and a product of charts.** -/
theorem setIntegral_mixedCoefficient (hF : IsTopForm F) :
    (IntegrableOn (mixedCoefficient Φ Ψ c e F) (mixedOverlap Φ Ψ c e c' e') ↔
      IntegrableOn (chartCoefficient oM oN F c' e')
        (mixedTransition Φ Ψ c e c' e' '' mixedOverlap Φ Ψ c e c' e')) ∧
    ∫ u in mixedOverlap Φ Ψ c e c' e', mixedCoefficient Φ Ψ c e F u =
      ∫ u in mixedTransition Φ Ψ c e c' e' '' mixedOverlap Φ Ψ c e c' e',
        chartCoefficient oM oN F c' e' u := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := K) (m := m)
  have hmeas := measurableSet_mixedOverlap (Φ := Φ) (Ψ := Ψ) (c := c) (e := e) (c' := c') (e' := e')
  have hd := fun u (hu : u ∈ mixedOverlap Φ Ψ c e c' e') => hasFDerivWithinAt_mixedTransition hu
  have hinj := injOn_mixedTransition (Φ := Φ) (Ψ := Ψ) (c := c) (e := e) (c' := c') (e' := e')
  have hiff := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hmeas hd hinj
    (chartCoefficient oM oN F c' e')
  have hint := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas hd hinj
    (chartCoefficient oM oN F c' e')
  have heq : EqOn (fun u => |(mixedTransitionDeriv Φ Ψ c e c' e' u).det| •
      chartCoefficient oM oN F c' e' (mixedTransition Φ Ψ c e c' e' u))
      (mixedCoefficient Φ Ψ c e F) (mixedOverlap Φ Ψ c e c' e') := fun u hu =>
    (mixedCoefficient_transition hF hu).symm
  rw [integrableOn_congr_fun heq hmeas] at hiff
  rw [setIntegral_congr_fun hmeas heq] at hint
  exact ⟨hiff.symm, hint.symm⟩

end Configuration

end PieceMaps

end QuantisationTheory.BVBFV
