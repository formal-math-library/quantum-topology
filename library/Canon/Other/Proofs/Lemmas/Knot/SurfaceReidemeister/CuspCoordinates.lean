import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.EventCoordinates
import Canon.Other.Proofs.Lemmas.Knot.PlaneReidemeister.CuspMove

/-!
# A cusp in the coordinates at its point

In the coordinates at its point a cusp of a moving link over a surface unfolds as one of a moving
plane curve does. The self-meeting it gives birth to exists on the side in time given by the two
determinants of the cusp, and there the velocities turn against the first of them.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

namespace SurfaceFamily

variable (G : SurfaceFamily A) {τ₀ : ℝ} {x : Fin G.numComponents × ℝ}

/-- The acceleration crossed with the third derivative at a cusp, in the coordinates there. -/
def cuspTurn (τ₀ : ℝ) (x : Fin G.numComponents × ℝ) : ℝ :=
  Link.planeCross
    (partialParam (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)) (τ₀, x.2))
    (partialParam (partialParam (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)))
      (τ₀, x.2))

/-- The acceleration crossed with the change in time of the velocity at a cusp, in the coordinates
there. -/
def cuspSpeed (τ₀ : ℝ) (x : Fin G.numComponents × ℝ) : ℝ :=
  Link.planeCross
    (partialParam (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)) (τ₀, x.2))
    (partialTime (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1)) (τ₀, x.2))

variable {G}

/-- Near a cusp the projection is immersed at other times, and it meets itself exactly once and
transversally on the side in time given by the two determinants of the cusp, not at all on the
other one. -/
theorem IsCuspAt.exists_unfolding (h : G.IsCuspAt τ₀ x) : ∀ ε > 0, ∃ l r : ℝ,
    x.2 - ε ≤ l ∧ l < x.2 ∧ x.2 < r ∧ r ≤ x.2 + ε ∧ ∀ᶠ τ in 𝓝 τ₀,
      (∀ t ∈ Icc l r, G.shadow x.1 (τ, t) ∈ A.base (G.shadow x.1 (τ₀, x.2))) ∧
      (0 ≤ G.cuspTurn τ₀ x * G.cuspSpeed τ₀ x * (τ - τ₀) →
        InjOn (fun t => G.shadow x.1 (τ, t)) (Icc l r)) ∧
      (τ ≠ τ₀ → ∀ t ∈ Icc l r, G.velocity τ (x.1, t) ≠ 0) ∧
      (G.cuspTurn τ₀ x * G.cuspSpeed τ₀ x * (τ - τ₀) < 0 → ∃ u v, l ≤ u ∧ u < v ∧ v ≤ r ∧
        G.shadow x.1 (τ, u) = G.shadow x.1 (τ, v) ∧
        G.cuspTurn τ₀ x * Link.planeCross
          (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1) (τ, u))
          (partialParam (G.plane (G.shadow x.1 (τ₀, x.2)) x.1) (τ, v)) < 0 ∧
        ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
          G.shadow x.1 (τ, s) = G.shadow x.1 (τ, t) → s = u ∧ t = v) := by
  obtain ⟨i, s₀⟩ := x
  set b := G.shadow i (τ₀, s₀) with hb_def
  have hb₀ : G.shadow i (τ₀, s₀) ∈ A.base b := A.mem_base b
  obtain ⟨f, hf, hfe⟩ := G.exists_plane_extension hb₀
  -- derivatives of the extension are those of the coordinates
  have hd := @eventuallyEq_partialParam (ℝ × ℝ) _ _
  have ha := (hd (hd hfe)).self_of_nhds
  have hz : partialParam f (τ₀, s₀) = 0 := by
    rw [(hd hfe).self_of_nhds, G.partialParam_plane (a := (i, s₀)) hb₀, h.eq_zero, map_zero]
  have hturn : Link.planeCross (partialParam (partialParam f) (τ₀, s₀))
      (partialParam (partialParam (partialParam f)) (τ₀, s₀)) = G.cuspTurn τ₀ (i, s₀) := by
    rw [ha, (hd (hd (hd hfe))).self_of_nhds]
    rfl
  have hspeed : Link.planeCross (partialParam (partialParam f) (τ₀, s₀))
      (partialTime (partialParam f) (τ₀, s₀)) = G.cuspSpeed τ₀ (i, s₀) := by
    rw [ha, show partialTime (partialParam f) (τ₀, s₀) =
      partialTime (partialParam (G.plane b i)) (τ₀, s₀) by
        simp [partialTime, (hd hfe).fderiv_eq]]
    rfl
  have hunf := exists_cusp_unfolding_signed hf rfl hz hturn.symm hspeed.symm h.third_ne h.speed_ne
  -- windows on which the extension is the coordinate
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
    (hfe.and ((hd hfe).and (G.eventually_mem_base hb₀)))
  intro ε hε
  obtain ⟨l, r, hl, hl', hr', hr, hev⟩ := hunf (min ε (η / 2)) (lt_min hε (half_pos hη))
  have h₁ := min_le_left ε (η / 2)
  have h₂ := min_le_right ε (η / 2)
  refine ⟨l, r, by linarith, hl', hr', by linarith, ?_⟩
  filter_upwards [hev, Metric.ball_mem_nhds τ₀ hη] with τ hτ hτη
  have hF : ∀ t ∈ Icc l r, f (τ, t) = G.plane b i (τ, t) ∧
      partialParam f (τ, t) = partialParam (G.plane b i) (τ, t) ∧
      G.shadow i (τ, t) ∈ A.base b := fun t ht => hη' (y := (τ, t)) (by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hτη, ?_⟩
    rw [Real.dist_eq, abs_lt]
    dsimp only at hl hr ⊢
    constructor <;> linarith [ht.1, ht.2])
  have hiff : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r,
      (f (τ, s) = f (τ, t) ↔ G.shadow i (τ, s) = G.shadow i (τ, t)) := fun s hs t ht => by
    rw [(hF s hs).1, (hF t ht).1, G.plane_eq_iff (hF s hs).2.2 (hF t ht).2.2]
  refine ⟨fun t ht => (hF t ht).2.2,
    fun hs s hsI t htI e => hτ.1 hs hsI htI ((hiff s hsI t htI).2 e),
    fun hne t ht e => hτ.2.1 hne t ht ?_, fun hs => ?_⟩
  · rw [(hF t ht).2.1, G.partialParam_plane (a := (i, t)) (hF t ht).2.2, e, map_zero]
  obtain ⟨u, v, hlu, huv, hvr, he, hx, huniq⟩ := hτ.2.2 hs
  have hu : u ∈ Icc l r := ⟨hlu, huv.le.trans hvr⟩
  have hv : v ∈ Icc l r := ⟨hlu.trans huv.le, hvr⟩
  refine ⟨u, v, hlu, huv, hvr, (hiff u hu v hv).1 he, ?_,
    fun s hsI t htI hst e => huniq s hsI t htI hst ((hiff s hsI t htI).2 e)⟩
  simpa [Link.planeCross, (hF u hu).2.1, (hF v hv).2.1] using hx

/-- At a cusp the projection moves away from its point with increasing distance. -/
theorem IsCuspAt.eventually_radialRate_pos (h : G.IsCuspAt τ₀ x) {b : F}
    (hx : G.shadow x.1 (τ₀, x.2) = b) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → 0 < r * radialRate (surfaceCoord I A.model b b)
      (G.plane b x.1 (τ₀, x.2 + r)) (partialParam (G.plane b x.1) (τ₀, x.2 + r)) := by
  subst hx
  set b := G.shadow x.1 (τ₀, x.2) with hb_def
  have hb : G.shadow x.1 (τ₀, x.2) ∈ A.base b := A.mem_base b
  obtain ⟨f, hf, hfe⟩ := G.exists_plane_extension hb
  have hd := eventuallyEq_partialParam hfe
  have h₁ : partialParam f (τ₀, x.2) = 0 := by
    rw [hd.self_of_nhds, G.partialParam_plane (a := x) hb, h.eq_zero, map_zero]
  have h₂ : partialParam (partialParam f) (τ₀, x.2) ≠ 0 := fun e => h.third_ne (by
    rw [show partialParam (partialParam (G.plane b x.1)) (τ₀, x.2) = 0 by
      rw [← e]
      simp [partialParam, hd.fderiv_eq]]
    simp [Link.planeCross])
  have ht : Tendsto (fun r : ℝ => (τ₀, x.2 + r)) (𝓝 0) (𝓝 (τ₀, x.2)) :=
    (continuous_const.prodMk (continuous_const.add continuous_id)).tendsto' _ _ (by simp)
  filter_upwards [eventually_radialRate_pos_of_critical hf h₁ h₂,
    ht.eventually hfe.eventuallyEq_nhds] with r hr he hr0
  have h₀ : f (τ₀, x.2) = surfaceCoord I A.model b b := by
    rw [hfe.self_of_nhds, plane]
  have hv : partialParam f (τ₀, x.2 + r) = partialParam (G.plane b x.1) (τ₀, x.2 + r) := by
    simp [partialParam, he.fderiv_eq]
  rw [← h₀, ← he.self_of_nhds, ← hv]
  exact hr hr0

end SurfaceFamily

end Canon
