import Canon.Other.Proofs.Manifold.ManifoldSpinStructure
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Paths of frames

Along a continuous path of tuples of independent tangent vectors with common feet, being a positive
frame is constant: in a chart a form representing the orientation does not vanish on the tuples.

## Main results

* `Canon.IsPositiveTangentFrame.of_path`
-/

noncomputable section

open Module Set Filter Bundle
open scoped Manifold Topology ContDiff

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : ManifoldOrientation I M} {n : ℕ}

/-- A positive frame carried continuously through independent tuples of tangent vectors stays
positive. -/
theorem IsPositiveTangentFrame.of_path [NeZero n] {S : Type*} [TopologicalSpace S]
    [PreconnectedSpace S] {b : S → M} {w : S → Fin n → E} (hn : finrank ℝ E = n)
    (hc : ∀ i, Continuous fun s => (⟨b s, w s i⟩ : TangentBundle I M))
    (hli : ∀ s, LinearIndependent ℝ (w s)) {s₀ : S}
    (h : IsPositiveTangentFrame o fun i => (⟨b s₀, w s₀ i⟩ : TangentBundle I M)) (s : S) :
    IsPositiveTangentFrame o fun i => (⟨b s, w s i⟩ : TangentBundle I M) := by
  subst hn
  have hiff : ∀ s, IsPositiveTangentFrame o (fun i => (⟨b s, w s i⟩ : TangentBundle I M)) ↔
      IsPositiveFrame (o.orient (b s)) (w s) := fun s => by
    refine ⟨?_, fun hp => ⟨b s, rfl, fun _ => rfl, hp⟩⟩
    rintro ⟨x, h3, hx, hp⟩
    obtain rfl : b s = x := hx 0
    exact hp
  have hloc : IsLocallyConstant fun s => IsPositiveFrame (o.orient (b s)) (w s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have hb : ContinuousAt b t :=
      ((FiberBundle.continuous_proj E (TangentSpace I)).comp (hc 0)).continuousAt
    induction hx : o.orient (b t) using Module.Ray.ind with | h f hf =>
    -- the tuples read in the chart at the middle point
    let u : S → Fin (finrank ℝ E) → E := fun s i => tangentCoordChange I (b s) (b t) (b s) (w s i)
    have hu : ∀ i, ContinuousAt (fun s => u s i) t := fun i =>
      ((FiberBundle.continuousAt_totalSpace E _).1 ((hc i).continuousAt (x := t))).2
    have hut : u t = w t := funext fun i =>
      tangentCoordChange_self (mem_extChartAt_source (I := I) (b t))
    have hfc : Continuous fun v : Fin (finrank ℝ E) → E => f v := by
      set β := finBasis ℝ E
      have hf' : (fun v : Fin (finrank ℝ E) → E => f v) = fun v => f β * (β.toMatrix v).det := by
        funext v
        conv_lhs => rw [f.eq_smul_basis_det β]
        simp [Basis.det_apply]
      rw [hf']
      exact continuous_const.mul (Continuous.matrix_det (continuous_pi fun i => continuous_pi
        fun j => (β.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)))
    have hfu : ContinuousAt (fun s => f (u s)) t :=
      hfc.continuousAt.comp (continuousAt_pi.2 hu)
    have hne0 : f (u t) ≠ 0 := by
      rw [hut]
      have := f.map_basis_ne_zero_iff (basisOfLinearIndependentOfCardEqFinrank (hli t)
        (Fintype.card_fin _)) |>.2 hf
      simpa using this
    have hsign : ∀ᶠ s in 𝓝 t, (0 < f (u s) ↔ 0 < f (u t)) := by
      rcases hne0.lt_or_gt with hneg | hpos
      · filter_upwards [hfu.eventually_lt_const hneg] with s hs
        exact iff_of_false hs.not_gt hneg.not_gt
      · filter_upwards [hfu.eventually_const_lt hpos] with s hs
        exact iff_of_true hs hpos
    filter_upwards [hb.eventually (o.eventually_preserves (b t)), hsign] with s hs hsf
    refine propext ?_
    rw [hx] at hs
    have h1 : IsPositiveFrame (o.orient (b s)) (w s) ↔ 0 < f (u s) :=
      (hs.2 (w s)).trans (isPositiveFrame_rayOfNeZero hf)
    rw [h1, isPositiveFrame_rayOfNeZero, hsf, hut]
  exact (hiff s).2 ((hloc.apply_eq_of_preconnectedSpace s s₀).symm ▸ (hiff s₀).1 h)

end Canon

end
