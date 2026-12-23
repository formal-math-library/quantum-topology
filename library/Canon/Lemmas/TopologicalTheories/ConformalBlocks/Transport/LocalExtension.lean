/-
Extensions of a smooth path of pointed curves near a time, and the locality of covariant
constancy.
-/
import Canon.TopologicalTheories.ConformalBlocks.FlatSections
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.BaseCurve
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Coordinates
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SmoothFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.PathPoints
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Extensions of a path near a time

Near a time a smooth path of pointed curves extends by fixed further points off its points, with
coordinates there normalised for given directions.  A change of time which is the identity near
that time makes the extension a path on the whole line, and motions and covariant constancy at
the time depend on the path near it alone.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsMotion.congr_of_eventuallyEq`: motions are local.
* `FarTopology.ConformalBlocks.IsHorizontal.hasDerivAt_of_eventuallyEq`: so is covariant
  constancy.
* `FarTopology.ConformalBlocks.PointedCurve.IsSmoothPath.exists_normalised_extension`: the
  extension of a path near a time.
-/

noncomputable section

open BordismB CFT Set Filter Manifold Function
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

/-- **A change of time**, smooth, the identity near a given time, with values near it. -/
theorem exists_timeRetraction (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ᶠ t in 𝓝 t₀, σ t = t) ∧ ∀ t, σ t ∈ Metric.ball t₀ δ := by
  let f : ContDiffBump t₀ := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  refine ⟨fun t => t₀ + (t - t₀) * f t,
    contDiff_const.add ((contDiff_id.sub contDiff_const).mul f.contDiff),
    f.eventuallyEq_one.mono fun t ht => ?_, fun t => ?_⟩
  · simp only [ht, Pi.one_apply, mul_one, add_sub_cancel]
  · rw [Metric.mem_ball, dist_self_add_left, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg f.nonneg]
    by_cases ht : |t - t₀| < δ / 2
    · exact (mul_le_of_le_one_right (abs_nonneg _) f.le_one).trans_lt (by linarith)
    · rw [f.zero_of_le_dist (by rw [Real.dist_eq]; exact not_lt.1 ht), mul_zero]
      exact hδ

namespace PointedCurve

variable {c c' : ℝ → PointedCurve S m} {t₀ : ℝ}

/-- Coordinate families at a time depend on the path near it alone. -/
theorem IsCoordinateFamilyAt.congr_of_eventuallyEq {z : ℝ → S.surface.carrier → ℂ}
    {x : S.surface.carrier} (hz : IsCoordinateFamilyAt c z t₀ x) (he : c' =ᶠ[𝓝 t₀] c) :
    IsCoordinateFamilyAt c' z t₀ x := by
  obtain ⟨U, hU, hs, hh, hb⟩ := hz
  obtain ⟨J, hJ, hJo, htJ⟩ := eventually_nhds_iff.1 he
  refine ⟨U ∩ J ×ˢ univ, inter_mem hU (prod_mem_nhds (hJo.mem_nhds htJ) univ_mem),
    hs.mono inter_subset_left, fun τ => ?_, hb⟩
  intro y hy
  rw [hJ τ hy.2.1]
  exact hh τ y hy.1

/-- **Motions at a time depend on the path near it alone.** -/
theorem IsMotion.congr_of_eventuallyEq {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ : PointIndex S m → LaurentSeries ℂ} (h : IsMotion c t₀ V ℓ) (he : c' =ᶠ[𝓝 t₀] c) :
    IsMotion c' t₀ V ℓ := by
  refine ⟨fun x hx => ?_, fun i => ?_⟩
  · rw [he.eq_of_nhds] at hx ⊢
    obtain ⟨z, hz, hW⟩ := h.1 x hx
    exact ⟨z, hz.congr_of_eventuallyEq he, hW⟩
  · have hf : flowSpeed (fun τ => (c' τ).coord i) t₀ V =
        flowSpeed (fun τ => (c τ).coord i) t₀ V := funext fun y => by
      simp only [flowSpeed]
      rw [EventuallyEq.deriv_eq (he.mono fun τ hτ => congrArg (fun a => a.coord i y) hτ :
        (fun τ => (c' τ).coord i y) =ᶠ[𝓝 t₀] fun τ => (c τ).coord i y), he.eq_of_nhds]
      rfl
    rw [hf, he.eq_of_nhds]
    exact h.2 i

end PointedCurve

/-- **Covariant constancy at a time depends on the path near it alone.** -/
theorem IsHorizontal.hasDerivAt_of_eventuallyEq {N : ℕ} {hN : 2 ≤ N} {K : ℕ}
    {l : S.points → Weight N K} {Φ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)}
    {c c' : ℝ → PointedCurve S m} {t₀ : ℝ} (hc' : PointedCurve.IsSmoothPath c')
    (h : IsHorizontal hN c' l fun t => Φ (c' t)) (he : c' =ᶠ[𝓝 t₀] c) {V : ∀ y : S.surface.carrier, TangentSpace (𝓡 2) y}
    {ℓ σ : PointIndex S m → LaurentSeries ℂ} (hV : PointedCurve.IsMotion c t₀ V ℓ)
    (hσ : IsNormalisedConnectionAt (c t₀) σ) (u : StateSpace hN l m) :
    HasDerivAt (fun t => Φ (c t) u) (Φ (c t₀) (connectionOperator hN l ℓ σ u)) t₀ := by
  have hd := (isHorizontal_iff hc' S.isIntegralLagrangian).1 h t₀ V ℓ σ
    (hV.congr_of_eventuallyEq he) (he.eq_of_nhds ▸ hσ) u
  simp only [he.eq_of_nhds] at hd
  exact hd.congr_of_eventuallyEq (he.symm.mono fun t ht => congrArg (fun a => Φ a u) ht)

/-- **Extensions near a time**: after a change of time which is the identity near the given time a
smooth path extends by further points fixed off the points of that time, with coordinates
normalised there for the given directions. -/
theorem PointedCurve.IsSmoothPath.exists_normalised_extension {c : ℝ → PointedCurve S m}
    (hc : IsSmoothPath c) (t₀ : ℝ) {n : ℕ} (x : Fin n ↪ S.surface.carrier)
    (hx : ∀ k, x k ∉ Set.range (c t₀).point) {v : ∀ k, TangentSpace (𝓡 2) (x k)}
    (hv : ∀ k, v k ≠ 0) :
    ∃ (σ : ℝ → ℝ) (e : ℝ → PointedCurve S (m + n)), ContDiff ℝ ∞ σ ∧
      (∀ᶠ t in 𝓝 t₀, σ t = t) ∧ IsSmoothPath e ∧
      ∀ t, (e t).complexStructure = (c (σ t)).complexStructure ∧
        IsExtension (Fin.castAddEmb n) (c (σ t)) (e t) ∧
        ∀ k, (e t).point (Sum.inr (Fin.natAdd m k)) = x k ∧
          IsNormalisedAt (x k) (v k) ((e t).coord (Sum.inr (Fin.natAdd m k))) := by
  have hoff : ∀ᶠ t in 𝓝 t₀, ∀ k, x k ∉ Set.range (c t).point := by
    refine eventually_all.2 fun k => ?_
    simp only [Set.mem_range, not_exists]
    exact eventually_all.2 fun i =>
      ((hc.continuous_point i).tendsto t₀).eventually_ne fun h => hx k ⟨i, h⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hoff
  obtain ⟨σ, hσ, hσe, hσb⟩ := exists_timeRetraction t₀ hδ
  have hc' : IsSmoothPath fun t => c (σ t) := IsSmoothFamily.isSmoothPath_comp hc hσ
  have hC : ComplexStructure.IsSmoothFamily fun t => (c (σ t)).complexStructure :=
    IsSmoothFamily.structureFamily (P := ℝ) hc'
  choose z hz _ using fun k => exists_isNormalisedFamilyOn_univ hC (x k) (hv k) isClosed_empty
    isOpen_empty (Subset.refl _) (z₀ := fun _ _ => 0) fun p hp => absurd hp (notMem_empty p)
  choose E hE hEx hEU using fun k => exists_coordinates_of_isNormalisedFamilyOn (hz k)
  choose e heC hext hold hnew using fun t => (c (σ t)).exists_extension_coord x
    (hball _ (hσb t)) (f := fun k => E k t) (fun k => hE k t) (fun k => (hEx k t).1)
    fun k => ((hEx k t).2 (x k)).trans (hz k t trivial).1.1
  have hcoord : ∀ t k, (e t).coord (Sum.inr (Fin.natAdd m k)) = z k t := fun t k =>
    (hnew t k).2.1.trans (funext (hEx k t).2)
  refine ⟨σ, e, hσ, hσe, ?_, fun t => ⟨heC t, hext t, fun k => ⟨(hnew t k).1, ?_⟩⟩⟩
  · refine ⟨fun t y => ?_, fun t i => ?_⟩
    · obtain ⟨z', U, hU, hs, hh, hb⟩ := hc'.1 t y
      exact ⟨z', U, hU, hs, fun τ => (heC τ).symm ▸ hh τ, hb⟩
    · have hsplit : (∃ i' : PointIndex S m, i'.map id (Fin.castAddEmb n) = i) ∨
          ∃ k, Sum.inr (Fin.natAdd m k) = i := by
        rcases i with p | a
        · exact Or.inl ⟨Sum.inl p, rfl⟩
        · induction a using Fin.addCases with
          | left k => exact Or.inl ⟨Sum.inr k, rfl⟩
          | right k => exact Or.inr ⟨k, rfl⟩
      rcases hsplit with ⟨i', rfl⟩ | ⟨k, rfl⟩
      · obtain ⟨U, hU, hd, hs⟩ := hc'.2 t i'
        rw [((hext t).2 i').1]
        exact ⟨U, hU, fun q hq => (hold q.1 i').2.symm ▸ hd q hq,
          hs.congr fun q _ => congrFun (hold q.1 i').1 q.2⟩
      · rw [(hnew t k).1]
        obtain ⟨-, W, hW, hs, -⟩ := hz k t trivial
        refine ⟨{q | q.2 ∈ (E k q.1).source} ∩ W, inter_mem (hEU k t) hW,
          fun q hq => (hnew q.1 k).2.2.symm ▸ hq.1,
          (hs.mono inter_subset_right).congr fun q _ => ?_⟩
        rw [hcoord q.1 k]
  · exact hcoord t k ▸ (hz k t trivial).1

end FarTopology.ConformalBlocks

end
