/-
Four-space as a cobordism from the space with no points to the 3-sphere.
-/
import Canon.TopologicalTheories.Excision.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.InstantonFloer.Webs.EmptyModel
import Canon.Lemmas.Supplements.Cobordisms.PolarCharts
import Canon.Lemmas.Supplements.Cobordisms.ProductInstanton

/-!
# The four-ball as a cobordism

A ball of four-space, with a half-cylinder attached to its boundary, is a cobordism from the space
with no points to the round 3-sphere.  The half-cylinder is the outside of the ball in polar
coordinates.  The underlying space is the product of the line with neither end.

## Main definitions

* `Supplements.ballCobordism`: the cobordism.

## Main results

* `Supplements.isInstanton_ballCobordism`: the product connection is an instanton on it.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
  InstantonWeb.CylinderModel InstantonWeb.EmptyModel
open GaugeAnalysis

noncomputable section

namespace Supplements

/-- A smooth positive function, the identity from `1` on. -/
def positiveRamp (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1) * s + (1 - Real.smoothTransition (2 * s - 1))

/-- The properties of the function. -/
theorem positiveRamp_spec : ContDiff ℝ ∞ positiveRamp ∧ (∀ s, 0 < positiveRamp s) ∧
    ∀ s, 1 ≤ s → positiveRamp s = s := by
  have hχ : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 * s - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine ⟨(hχ.mul contDiff_id).add (contDiff_const.sub hχ), fun s => ?_, fun s hs => ?_⟩
  · rcases le_or_gt s (1 / 2) with h | h
    · simp [positiveRamp, Real.smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)]
    · have h0 := Real.smoothTransition.nonneg (2 * s - 1)
      have h1 := Real.smoothTransition.le_one (2 * s - 1)
      unfold positiveRamp
      nlinarith
  · simp [positiveRamp, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 1 by linarith)]

/-- The metric `|dx|² / |x|²`, made smooth inside the unit ball. -/
def ballMetric : BifoldMetric ((isCoordinateSystem_polar splitDiffeomorph.bijective).atlas
    (isTranslationCover_diffeomorph splitDiffeomorph)) :=
  IsCoordinateSystem.metric _ _ (G := fun y => (positiveRamp (‖y‖ ^ 2))⁻¹ • 1)
    (fun _ _ => (((positiveRamp_spec.1.comp (contDiff_id.norm_sq ℝ)).inv
      fun _ => (positiveRamp_spec.2.1 _).ne').mul contDiff_const).contDiffOn)
    (fun _ _ => Matrix.PosDef.one.smul (inv_pos.2 (positiveRamp_spec.2.1 _)))
    fun _ _ _ _ h => by rw [splitDiffeomorph.injective h]

/-- Far out the metric is the product of the line with the round sphere. -/
theorem gram_ballMetric (b : Bool) {z : Coord 4} (hz : 0 ≤ z 0) :
    ballMetric.gram (some b) z = blockOne (roundGram (spaceProj z)) := by
  have h : ‖polarChart b z‖ = Real.exp (z 0) := norm_polarPoint _
  change (jacobian (polarChart b) z)ᵀ * ((positiveRamp (‖polarChart b z‖ ^ 2))⁻¹ • 1) *
    jacobian (polarChart b) z = _
  rw [h, positiveRamp_spec.2.2 _ (one_le_pow₀ (Real.one_le_exp hz)), Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, jacobian_polarChart_gram,
    inv_smul_smul₀ (pow_pos (Real.exp_pos _) 2).ne']

/-- The half-cylinder over the sphere. -/
def ballEnd (q : ℝ × Sphere3) : ℝ × Coord 3 := splitDiffeomorph (polarPoint q)

/-- The half-cylinder over the space with no points, in any space. -/
def noEnd {W : Type*} (q : ℝ × NoPoints) : W := (no_point q.2).elim

/-- The points at distances beyond a sphere. -/
theorem image_ballEnd {T : Set ℝ} {P : ℝ → Prop} (hT : ∀ t, t ∈ T ↔ P (Real.exp t)) (h0 : ¬ P 0) :
    ballEnd '' (T ×ˢ univ) = splitDiffeomorph '' {y | P ‖y‖} := by
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, by simpa [norm_polarPoint] using (hT q.1).1 hq.1, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hy)
    obtain ⟨p, hp⟩ := exists_polarPoint hy0
    refine ⟨(Real.log ‖y‖, p), ⟨(hT _).2 ?_, mem_univ _⟩, congrArg splitDiffeomorph hp⟩
    rwa [Real.exp_log (norm_pos_iff.2 hy0)]

/-- Nothing lies over the space with no points. -/
theorem image_noEnd {W : Type*} (s : Set (ℝ × NoPoints)) : (noEnd : _ → W) '' s = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => no_point q.2

/-- Two half-cylinders are the only ends of a space. -/
structure CobordismData.IsEndPair {N₀ N₁ W : Type*} [TopologicalSpace W] (l : ℝ × N₀ → W)
    (r : ℝ × N₁ → W) : Prop where
  /-- The ends are disjoint. -/
  disjoint : Disjoint (l '' (Iio (-1 : ℝ) ×ˢ univ)) (r '' (Ioi (1 : ℝ) ×ˢ univ))
  /-- The rest is compact. -/
  isCompact : IsCompact (l '' (Iio (-2 : ℝ) ×ˢ univ) ∪ r '' (Ioi (2 : ℝ) ×ˢ univ))ᶜ
  /-- The left end is properly embedded. -/
  isClosed_left : ∀ a : ℝ, a < -1 → IsClosed (l '' (Iic a ×ˢ univ))
  /-- The right end is properly embedded. -/
  isClosed_right : ∀ b : ℝ, 1 < b → IsClosed (r '' (Ici b ×ˢ univ))

section CylindricalEnd

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {S : Set N}
  {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Coord 3) ∅} {B : BifoldAtlas 3 I N S}

/-- Over the times `T` the map `e` is a cylindrical end: there the charts and the metric are the
products of the line with those of the cross-section. -/
structure CylindricalEnd (g : BifoldMetric A) (h : BifoldMetric B) (e : ℝ × N → ℝ × Coord 3)
    (T : Set ℝ) where
  /-- The chart over a chart of the cross-section. -/
  index : B.Index → A.Index
  /-- Different charts lie over different charts. -/
  index_injective : Function.Injective index
  /-- The end is embedded. -/
  injOn : InjOn e (T ×ˢ univ)
  /-- The domains are products with the times `T`. -/
  domain_index : ∀ i, A.domain (index i) = {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ B.domain i}
  /-- The charts are products. -/
  chart_index : ∀ i (z : Coord 4), z 0 ∈ T → spaceProj z ∈ B.domain i →
    A.chart (index i) z = e (z 0, B.chart i (spaceProj z))
  /-- The metric is a product. -/
  gram_index : ∀ i (z : Coord 4), z 0 ∈ T → spaceProj z ∈ B.domain i →
    g.gram (index i) z = blockOne (h.gram i (spaceProj z))

/-- Over the times `T'` of the end the connection `C` is the pullback of `c`. -/
def CylindricalEnd.IsPullback {g : BifoldMetric A} {h : BifoldMetric B}
    {e : ℝ × N → ℝ × Coord 3} {T : Set ℝ} (L : CylindricalEnd g h e T)
    {U w : Set (ℝ × Coord 3)} {U' w' : Set N} (C : MarkedConnection A U w)
    (c : MarkedConnection B U' w') (T' : Set ℝ) : Prop :=
  ∀ i (z : Coord 4), z 0 ∈ T' → spaceProj z ∈ B.domain i →
    (C.form (L.index i) z 0 = 0 ∧
      ∀ μ : Fin 3, C.form (L.index i) z μ.succ = c.form i (spaceProj z) μ) ∧
    ∀ j (y : Coord 4), y 0 = z 0 → spaceProj y ∈ B.domain j →
      B.chart i (spaceProj z) = B.chart j (spaceProj y) →
        C.bundle.transition (L.index i) (L.index j) z y =
          c.bundle.transition i j (spaceProj z) (spaceProj y)

/-- The self-dual part of a two-form. -/
def selfDual {V : Type*} [AddCommGroup V] [Module ℝ V] (g : BifoldMetric A)
    (F : A.Index → Coord 4 → Fin 4 → Fin 4 → V) (i : A.Index) (z : Coord 4) (μ ν : Fin 4) : V :=
  (1 / 2 : ℝ) • (F i z μ ν + (Real.sqrt (g.gram i z).det / 2) •
    ∑ σ : Equiv.Perm (Fin 4), if σ 2 = μ ∧ σ 3 = ν then
      ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∑ k : Fin 4, ∑ l : Fin 4,
        ((g.gram i z)⁻¹ (σ 0) k * (g.gram i z)⁻¹ (σ 1) l) • F i z k l
      else 0)

end CylindricalEnd

/-- The outside of a ball is the only end of four-space. -/
theorem isEndPair_ball : CobordismData.IsEndPair noEnd ballEnd := by
  refine ⟨by simp [image_noEnd], ?_, fun _ _ => by rw [image_noEnd]; exact isClosed_empty,
    fun b _ => ?_⟩
  · have h : (noEnd '' (Iio (-2 : ℝ) ×ˢ univ) ∪ ballEnd '' (Ioi (2 : ℝ) ×ˢ univ))ᶜ =
        splitDiffeomorph '' Metric.closedBall 0 (Real.exp 2) := by
      rw [image_noEnd, empty_union, image_ballEnd (P := fun r => Real.exp 2 < r) (by simp)
        (not_lt.2 (Real.exp_pos _).le), ← image_compl_eq (f := splitDiffeomorph)
          splitDiffeomorph.bijective]
      congr 1
      ext y
      simp
    rw [h]
    exact (isCompact_closedBall _ _).image splitDiffeomorph.continuous
  · rw [image_ballEnd (P := fun r => Real.exp b ≤ r) (by simp) (not_le.2 (Real.exp_pos _))]
    exact splitDiffeomorph.toHomeomorph.isClosedMap _ (isClosed_le continuous_const continuous_norm)

/-- A cobordism from the space with no points to the round 3-sphere, on four-space. -/
structure BallCobordism where
  /-- The bifold structure. -/
  atlas : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Coord 3) ∅
  /-- It is oriented. -/
  isOriented : atlas.IsOriented
  /-- The metric. -/
  metric : BifoldMetric atlas
  /-- The end over the space with no points. -/
  left : CylindricalEnd metric baseMetric noEnd (Iio (-1))
  /-- The end over the sphere. -/
  right : CylindricalEnd metric sphereMetric ballEnd (Ioi 1)
  /-- There are no other ends. -/
  isEndPair : CobordismData.IsEndPair noEnd ballEnd

/-- **The four-ball as a cobordism** from the space with no points to the round 3-sphere, with
everything marked and nothing dual to `w₂`. -/
def ballCobordism : BallCobordism where
  atlas := _
  isOriented := IsCoordinateSystem.isOriented _ _
  metric := ballMetric
  left := ⟨nofun, (fun i => nomatch i), fun q => (no_point q.2).elim, (fun i => nomatch i),
    (fun i => nomatch i), (fun i => nomatch i)⟩
  right :=
    { index := some
      index_injective := Option.some_injective _
      injOn := by
        rintro ⟨t, p⟩ - ⟨s, q⟩ - h
        have h' : polarPoint (t, p) = polarPoint (s, q) := splitDiffeomorph.injective h
        obtain rfl : t = s := by simpa [norm_polarPoint] using congrArg norm h'
        exact Prod.ext rfl (Subtype.ext (smul_right_injective _ (Real.exp_pos t).ne' h'))
      domain_index := fun b => Set.ext fun z => by
        change z ∈ polarDomains (some b) ↔ 1 < z 0 ∧ True
        cases b <;> simp [polarDomains]
      chart_index := fun _ _ _ _ => rfl
      gram_index := fun b _ hz _ => gram_ballMetric b (zero_le_one.trans (mem_Ioi.1 hz).le) }
  isEndPair := isEndPair_ball

/-- The product connection is an instanton on the four-ball. -/
theorem isInstanton_ballCobordism :
    ballCobordism.left.IsPullback (productConnection ballCobordism.atlas)
      (productConnection baseAtlas) (Iic (-2)) ∧
    ballCobordism.right.IsPullback (productConnection ballCobordism.atlas)
      (productConnection sphereCharts) (Ici 2) ∧
    ∀ i, ∀ z ∈ ballCobordism.atlas.domain i, ∀ μ ν, selfDual ballCobordism.metric
      (curvature (productConnection ballCobordism.atlas).form) i z μ ν = 0 := by
  refine ⟨?_, ?_, fun i z _ μ ν => ?_⟩
  · simp [CylindricalEnd.IsPullback, productConnection, trivialBifoldBundle]
  · simp [CylindricalEnd.IsPullback, productConnection, trivialBifoldBundle]
  · simp [selfDual, curvature, productConnection, pderiv]

end Supplements

end
