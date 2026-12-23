import Canon.Other.Proofs.Lemmas.Knot.Virtual.ShadowExtension
import Canon.Other.Proofs.Lemmas.Manifold.EdgeChart
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.ChartCoord

/-!
# Signs of frames along fields of pairs on an oriented surface

Positivity of a pair of tangent vectors is the sign of their cross product times a constant that
depends on the point. It is locally constant along continuous fields of independent pairs, and so
constant along such a field over a connected set of parameters.
-/

noncomputable section

open Bundle Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace Canon

open SmoothDisc (cross)

/-- The cross product of an independent pair is not zero. -/
theorem cross_ne_zero_of_linearIndependent {v w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v, w]) : cross v w ≠ 0 := by
  intro h0
  simp only [cross] at h0
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (w 0) (-v 0) (plane_ext
    (by simp; ring) (by simp; linarith))
  obtain ⟨h3, h4⟩ := LinearIndependent.pair_iff.1 h (w 1) (-v 1) (plane_ext
    (by simp; linarith) (by simp; ring))
  exact h.ne_zero 0 (plane_ext (by simpa using h2) (by simpa using h4))

/-- A linear change of an independent pair keeps or reverses positivity as its determinant is
positive or negative. -/
theorem isPositiveFrame_planeFrame_combination
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : LinearIndependent ℝ ![v, w]) {a b c d : ℝ}
    (hdet : a * d - b * c ≠ 0) :
    IsPositiveFrame o (planeFrame (a • v + b • w) (c • v + d • w)) ↔
      (IsPositiveFrame o (planeFrame v w) ↔ 0 < a * d - b * c) := by
  obtain ⟨k, hk, hiff⟩ := exists_isPositiveFrame_planeFrame_iff o
  rw [hiff, hiff]
  have hne : k * cross v w ≠ 0 := mul_ne_zero hk (cross_ne_zero_of_linearIndependent h)
  rw [show k * cross (a • v + b • w) (c • v + d • w) = (k * cross v w) * (a * d - b * c) by
    simp [cross]; ring]
  rcases hne.lt_or_gt with h1 | h1 <;> rcases hdet.lt_or_gt with h2 | h2 <;>
    simp [mul_pos_iff, h1, h2, h1.not_gt, h2.not_gt]

variable {S : ClosedOrientedManifold 2} {X : Type*} [TopologicalSpace X]
  {V W : X → TangentBundle (𝓡 2) S.carrier}

/-- Positivity of an independent pair of fields over one curve is locally constant, and so is
independence. -/
theorem eventually_isPositiveFrame_planeFrame_iff {x₀ : X} (hV : ContinuousAt V x₀)
    (hW : ContinuousAt W x₀) (hproj : ∀ x, (W x).proj = (V x).proj)
    (h : LinearIndependent ℝ ![((V x₀).2 : (EuclideanSpace ℝ (Fin 2))), (W x₀).2]) :
    ∀ᶠ x in 𝓝 x₀, LinearIndependent ℝ ![((V x).2 : (EuclideanSpace ℝ (Fin 2))), (W x).2] ∧
      (IsPositiveFrame (S.orientation.orient (V x).proj) (planeFrame (V x).2 (W x).2) ↔
        IsPositiveFrame (S.orientation.orient (V x₀).proj) (planeFrame (V x₀).2 (W x₀).2)) := by
  set y₀ := (V x₀).proj
  have hp : ContinuousAt (fun x => (V x).proj) x₀ :=
    (FiberBundle.continuous_proj _ _).continuousAt.comp hV
  have hsrc : IsOpen (TotalSpace.proj ⁻¹' (extChartAt (𝓡 2) y₀).source :
      Set (TangentBundle (𝓡 2) S.carrier)) :=
    (isOpen_extChartAt_source y₀).preimage (FiberBundle.continuous_proj _ _)
  have hc : ∀ {U : X → TangentBundle (𝓡 2) S.carrier}, ContinuousAt U x₀ →
      (U x₀).proj = y₀ → ContinuousAt (fun x => (Skein.tangentCoord (𝓡 2) y₀ (U x)).2) x₀ := by
    intro U hU hy
    have hmem : U x₀ ∈ TotalSpace.proj ⁻¹' (extChartAt (𝓡 2) y₀).source := by
      rw [mem_preimage, hy]
      exact mem_extChartAt_source y₀
    have h1 : ContinuousAt (Skein.tangentCoord (𝓡 2) y₀) (U x₀) :=
      ((Skein.contMDiffOn_tangentCoord y₀).contMDiffAt (hsrc.mem_nhds hmem)).continuousAt
    have h2 := ContinuousAt.comp (f := U) (g := Skein.tangentCoord (𝓡 2) y₀) h1 hU
    exact continuous_snd.continuousAt.comp h2
  set cV := fun x => (Skein.tangentCoord (𝓡 2) y₀ (V x)).2
  set cW := fun x => (Skein.tangentCoord (𝓡 2) y₀ (W x)).2
  set D : X → ℝ := fun x => cV x 0 * cW x 1 - cV x 1 * cW x 0
  have hD : ContinuousAt D x₀ := by
    have h1 := hc hV rfl
    have h2 := hc hW (hproj x₀)
    have happ : ∀ i : Fin 2, Continuous fun v : (EuclideanSpace ℝ (Fin 2)) => v i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (((happ 0).continuousAt.comp h1).mul ((happ 1).continuousAt.comp h2)).sub
      (((happ 1).continuousAt.comp h1).mul ((happ 0).continuousAt.comp h2))
  -- the coordinate change to the chart at the first point
  have hT : ∀ x, (V x).proj ∈ (extChartAt (𝓡 2) y₀).source → ∀ v : (EuclideanSpace ℝ (Fin 2)),
      mfderiv (𝓡 2) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) (extChartAt (𝓡 2) y₀) (V x).proj v =
        tangentCoordChange (𝓡 2) (V x).proj y₀ (V x).proj v := fun x hx v => by
    rw [extChartAt_source] at hx
    rw [← (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 2) hx)]
    rfl
  have hcoord : ∀ x, (V x).proj ∈ (extChartAt (𝓡 2) y₀).source →
      cV x = tangentCoordChange (𝓡 2) (V x).proj y₀ (V x).proj (V x).2 ∧
      cW x = tangentCoordChange (𝓡 2) (V x).proj y₀ (V x).proj (W x).2 := fun x hx => by
    refine ⟨hT x hx _, ?_⟩
    show mfderiv (𝓡 2) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) (extChartAt (𝓡 2) y₀) (W x).proj ((W x).2 : (EuclideanSpace ℝ (Fin 2))) = _
    rw [hproj x]
    exact hT x hx _
  have h₀ : cV x₀ = (V x₀).2 ∧ cW x₀ = (W x₀).2 := by
    obtain ⟨a, b⟩ := hcoord x₀ (mem_extChartAt_source _)
    exact ⟨a.trans (tangentCoordChange_self (mem_extChartAt_source y₀)),
      b.trans (tangentCoordChange_self (mem_extChartAt_source y₀))⟩
  have hD0 : D x₀ ≠ 0 := by
    simp only [D, h₀.1, h₀.2]
    exact cross_ne_zero_of_linearIndependent h
  obtain ⟨k, hk, hiff⟩ := exists_isPositiveFrame_planeFrame_iff (S.orientation.orient y₀)
  have hsign : ∀ᶠ x in 𝓝 x₀, (0 < k * D x ↔ 0 < k * D x₀) ∧ D x ≠ 0 := by
    have hkD : ContinuousAt (fun x => k * D x) x₀ := hD.const_mul k
    rcases (mul_ne_zero hk hD0).lt_or_gt with hl | hl
    · filter_upwards [hkD.eventually (gt_mem_nhds hl)] with x hx
      exact ⟨iff_of_false hx.not_gt hl.not_gt, right_ne_zero_of_mul hx.ne⟩
    · filter_upwards [hkD.eventually (lt_mem_nhds hl)] with x hx
      exact ⟨iff_of_true hx hl, right_ne_zero_of_mul hx.ne'⟩
  filter_upwards [hsign, hp.eventually (S.orientation.eventually_preserves y₀),
    hp.eventually (extChartAt_source_mem_nhds (I := 𝓡 2) y₀)] with x ⟨hs, hne⟩ ⟨_, hpres⟩ hx
  obtain ⟨e₁, e₂⟩ := hcoord x hx
  refine ⟨?_, ?_⟩
  · have hli : LinearIndependent ℝ ![cV x, cW x] :=
      SmoothDisc.linearIndependent_of_cross hne
    refine LinearIndependent.pair_iff.2 fun s t hst => LinearIndependent.pair_iff.1 hli s t ?_
    have hl : ∀ (T : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))) (v w : (EuclideanSpace ℝ (Fin 2))), s • v + t • w = 0 → s • T v + t • T w = 0 :=
      fun T v w h => by rw [← map_smul, ← map_smul, ← map_add, h, map_zero]
    rw [e₁, e₂]
    exact hl _ _ _ hst
  · rw [hpres, hiff (V x₀).2 (W x₀).2]
    have hfr : frameMap (tangentCoordChange (𝓡 2) (V x).proj y₀ (V x).proj).toLinearMap rfl
        (planeFrame (V x).2 (W x).2) = planeFrame (cV x) (cW x) := by
      funext j
      obtain ⟨j, rfl⟩ : ∃ i : Fin 2, Fin.cast finrank_euclideanSpace_fin.symm i = j :=
        ⟨Fin.cast finrank_euclideanSpace_fin j, rfl⟩
      fin_cases j <;> simp [frameMap, planeFrame, e₁, e₂]
    rw [hfr, hiff]
    simp only [D, h₀.1, h₀.2] at hs
    exact hs

/-- Along a connected set of parameters an independent pair of fields has one sign. -/
theorem isPositiveFrame_planeFrame_iff_of_isPreconnected {s : Set X} (hs : IsPreconnected s)
    (hV : ∀ x ∈ s, ContinuousAt V x) (hW : ∀ x ∈ s, ContinuousAt W x)
    (hproj : ∀ x, (W x).proj = (V x).proj)
    (h : ∀ x ∈ s, LinearIndependent ℝ ![((V x).2 : (EuclideanSpace ℝ (Fin 2))), (W x).2]) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) :
    IsPositiveFrame (S.orientation.orient (V x).proj) (planeFrame (V x).2 (W x).2) ↔
      IsPositiveFrame (S.orientation.orient (V y).proj) (planeFrame (V y).2 (W y).2) := by
  refine hs.induction₂ (fun a b =>
    IsPositiveFrame (S.orientation.orient (V a).proj) (planeFrame (V a).2 (W a).2) ↔
      IsPositiveFrame (S.orientation.orient (V b).proj) (planeFrame (V b).2 (W b).2))
    (fun a ha => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) hx hy
  filter_upwards [nhdsWithin_le_nhds (eventually_isPositiveFrame_planeFrame_iff (hV a ha) (hW a ha)
    hproj (h a ha))] with b hb using hb.2.symm

end Canon
