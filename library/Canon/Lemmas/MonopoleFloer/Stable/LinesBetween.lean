/-
Regular flow lines between given monopoles persist.
-/
import Canon.Lemmas.MonopoleFloer.Stable.Flow
import Canon.Lemmas.MonopoleFloer.Stable.NearMonopoles
import Canon.Lemmas.MonopoleFloer.Stable.PathEnds
import Canon.Lemmas.MonopoleFloer.Stable.Persistence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.GaugedLine
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Exponentials
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Degrees.GaugeIndex

/-!
# Regular flow lines between given monopoles

Let monopoles for small changes of the perturbation tend to the ends of a regular flow line with the
flow one.  The flow lines for these changes which tend to the given one can be chosen such that they
run between gauge transforms of these monopoles, and their flow is one, too.

## Main results

* `MonopoleFloer.TendsToPath.gauge`: gauge transforms of the members of a sequence of paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNondegenerate.gaugeField`: gauge transforms of
  nondegenerate monopoles.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsToPath_between`: **the flow lines**.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten (contMDiff_direction)
open scoped ContDiff Topology

noncomputable section

namespace MonopoleFloer

/-- **The members of a converging sequence of paths** may be changed by gauge transformations. -/
theorem TendsToPath.gauge {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {γ : ℝ → BlownUp Y} {γ' : ℕ → ℝ → BlownUp Y}
    (h : TendsToPath he u γ' γ) (hu0 : ∀ x, u x ≠ 0) {k : ℕ → Y → ℂ}
    (hk : ∀ n, k n ∈ gaugeGroup Y) : TendsToPath he u (fun n t => (γ' n t).gauge he u (k n)) γ := by
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', h⟩ := h
  have h0 (n : ℕ) (y : Y) (c : ℂ) : k n y * ((k n y)⁻¹ * c) = c :=
    mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [(hk n).2 y])) c
  refine ⟨g, fun n y => (k n y)⁻¹ * g' n y, θ, θ', hg, hθ, ?_, fun m r hr => ?_⟩
  · filter_upwards [hθ'] with n hn
    have h1 := mul_mem_gaugeGroup (inv_mem_gaugeGroup (hk n)) hn.1
    refine ⟨h1, ?_⟩
    simpa only [gauge_gauge_point hu0 h1 (hk n), h0] using hn.2
  · filter_upwards [hθ', h m r hr] with n hn h1 t
    have h2 : (fun y => (k n y)⁻¹ * g' n y * Complex.exp (θ' n t y * Complex.I)) ∈
        gaugeGroup Y := by
      refine mul_mem_gaugeGroup (mul_mem_gaugeGroup (inv_mem_gaugeGroup (hk n)) hn.1) ?_
      simpa only [one_mul] using exp_mem_gaugeGroup (f := fun y => θ' n t y)
        (hn.2.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) 1
    rw [gauge_gauge_point hu0 h2 (hk n)]
    simpa only [mul_assoc, h0] using h1 t

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Gauge transforms of nondegenerate monopoles are nondegenerate. -/
theorem IsNondegenerate.gaugeField {x : MonopoleFloer.Field D.Slice} (hx : D.IsNondegenerate x)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    D.IsNondegenerate (gaugeField D.isLocalFrameOn D.field g x) := by
  have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
  refine ⟨hx.1.gaugeField D.isTame D.field_ne_zero hn hg, ?_⟩
  rw [blowUp_gaugeField D.field_ne_zero hg]
  exact hx.2.gauge D.contMDiff_field D.field_ne_zero D.isTame hg

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {Q : TameFamily D.isLocalFrameOn D.field E} {ε : ℕ → E} (hε : Tendsto ε atTop (𝓝 0))
  (hc : ∀ n c, IsCriticalPoint D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c →
    MonopoleFloer.IsNondegenerate D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation c)
include hε hc

/-- **Regular flow lines between given monopoles.**  A regular flow line with the flow one persists,
and the new ones run between gauge transforms of the monopoles that tend to its ends. -/
theorem exists_tendsToPath_between {x y : MonopoleFloer.Field D.Slice} (hx : D.IsNondegenerate x)
    (hy : D.IsNondegenerate y) {x' y' : ℕ → MonopoleFloer.Field D.Slice}
    (hx' : ∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n))
    (hy' : ∀ n, IsStationary D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (y' n))
    (hxx : ∀ k, Tendsto (fun n => fieldNorm D.frame k (x' n - x)) atTop (𝓝 0))
    (hyy : ∀ k, Tendsto (fun n => fieldNorm D.frame k (y' n - y)) atTop (𝓝 0))
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x
      (gaugeField D.isLocalFrameOn D.field g y) z)
    (hr : IsRegularWithin D.isLocalFrameOn D.field D.perturbation univ
      fun t => blowUp D.frame (z t))
    (h1 : D.flow x (gaugeField D.isLocalFrameOn D.field g y) = 1) :
    ∃ z' : ℕ → ℝ → MonopoleFloer.Field D.Slice,
      MonopoleFloer.TendsToPath D.isLocalFrameOn D.field (fun n t => blowUp D.frame (z' n t))
        (fun t => blowUp D.frame (z t)) ∧
      ∀ᶠ n in atTop, IsRegularWithin D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation univ
        (fun t => blowUp D.frame (z' n t)) ∧ ∃ g' ∈ gaugeGroup D.Slice,
          IsFlowLine D.isLocalFrameOn D.field (D.change Q (ε n)).perturbation (x' n)
            (gaugeField D.isLocalFrameOn D.field g' (y' n)) (z' n) ∧
          (D.change Q (ε n)).flow (x' n) (gaugeField D.isLocalFrameOn D.field g' (y' n)) = 1 := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hn := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  have hgy := hy.gaugeField hg
  obtain ⟨z₀, hz₀, h2⟩ := exists_tendsToPath hε hx hgy hz hr h1 hc
  -- the ends of the lines
  obtain ⟨p, h3⟩ := Filter.Eventually.choice (β := {p : MonopoleFloer.Field D.Slice ×
    MonopoleFloer.Field D.Slice // IsSmoothField p.1 ∧ IsSmoothField p.2})
    (r := fun n p => (D.change Q (ε n)).IsNondegenerate p.1.1 ∧
      (D.change Q (ε n)).IsNondegenerate p.1.2 ∧ IsFlowLine D.isLocalFrameOn D.field
        (D.change Q (ε n)).perturbation p.1.1 p.1.2 (z₀ n)) (h2.mono fun n ⟨_, a, b, ha, hb, h⟩ =>
          ⟨⟨(a, b), ha.1.smooth, hb.1.smooth⟩, ha, hb, h⟩)
  obtain ⟨k, hk, f, hf, hlim⟩ := exists_tendsto_ends hx.1 hgy.1 hz
    (fun n => (D.change Q (ε n)).isTame) (h3.mono fun n h => ⟨h.1.1, h.2.1.1, h.2.2⟩) hz₀
  have hexp (n : ℕ) : (fun y => Complex.exp (f n y * Complex.I)) ∈ gaugeGroup D.Slice := by
    simpa only [one_mul] using exp_mem_gaugeGroup (hf n) 1
  have hkf (n : ℕ) := mul_mem_gaugeGroup (hk n) (hexp n)
  -- they are gauge transforms of the given monopoles
  obtain ⟨ρ, hρ, h4⟩ := hx.isMorseAt.exists_forall_isNearPair hu hu0 D.isTame hx.1.smooth
  obtain ⟨ρ', hρ', h5⟩ := hy.isMorseAt.exists_forall_isNearPair hu hu0 D.isTame hy.1.smooth
  have h6 := hx.eventually_forall_isNearPair (Q := Q) hε hx' hxx hx.1.smooth (half_lt_self hρ) h4
  have h7 := hy.eventually_forall_isNearPair (Q := Q) hε hy' hyy hgy.1.smooth (half_lt_self hρ')
    fun w hw h => h5 w hw <| by
      have h8 := (h.symm hu hu0 hw.smooth hgy.1.smooth).gaugeField hu0 (inv_mem_gaugeGroup hg)
      rw [gaugeField_inv_gaugeField hu0 hg] at h8
      exact h8.symm hu hu0 hy.1.smooth hw.smooth
  obtain ⟨l, h8⟩ := Filter.Eventually.choice (β := {l // l ∈ gaugeGroup D.Slice})
    (r := fun n l => gaugeField D.isLocalFrameOn D.field l (p n).1.1 = x' n) <| by
      filter_upwards [h6, h3, (hlim 0).1.eventually_le_const (half_pos hρ)] with n h6 h3 hn
      obtain ⟨l, hl, h⟩ := h6 _ h3.1.1.toIsStationary ⟨_, hk n, hn⟩
      exact ⟨⟨l, hl⟩, h⟩
  refine ⟨fun n t => gaugeField D.isLocalFrameOn D.field (l n) (z₀ n t), ?_, ?_⟩
  · simpa only [blowUp_gaugeField hu0 (l _).2] using hz₀.gauge hu0 fun n => (l n).2
  filter_upwards [h2, h3, h7, h8, (hlim 0).2.eventually_le_const (half_pos hρ'),
    hx.eventually_flow_eq (Q := Q) hε hgy (fun n => isSmoothField_gaugeField hn (hk n) (p n).2.1)
      (fun n => isSmoothField_gaugeField hn (hkf n) (p n).2.2) (fun k => (hlim k).1)
        fun k => (hlim k).2] with n h2 ⟨ha, hb, h9⟩ h7 h8 h10 h11
  have hq := (D.change Q (ε n)).isTame
  have hkb := isSmoothField_gaugeField (he := D.isLocalFrameOn) hn (hk n) hb.1.smooth
  have h12 := h9.gaugeField hu hu0 hq ha.1.smooth hb.1.smooth (l n).2
  obtain ⟨g', hg', h13⟩ := h7 _ hb.1.toIsStationary ⟨_, hkf n, h10⟩
  have h14 := (isRegularWithin_univ_iff hu hu0 hq h9 ha.1 hb.1).1 h2.1
  have h15 := IsRegularLine.gaugeField h14 hn hu0 hq (l n).2 ha.1.smooth hb.1.smooth h9.smooth
  have h16 : (D.change Q (ε n)).flow (gaugeField D.isLocalFrameOn D.field (l n) (p n).1.1)
      (gaugeField D.isLocalFrameOn D.field (l n) (p n).1.2) = 1 := by
    have h16 := flow_gaugeField_exp (D := D.change Q (ε n)) hkb (hf n)
    rw [gaugeField_gaugeField hu0 (hexp n) (hk n)] at h16
    have h17 := flow_add (D := D.change Q (ε n))
      (isSmoothField_gaugeField hn (hk n) ha.1.smooth) hkb
        (isSmoothField_gaugeField hn (hkf n) hb.1.smooth)
    rw [h16, add_zero, h11, h1] at h17
    rw [← h17]
    exact ((D.change Q (ε n)).flow_gaugeField_gaugeField (l n).2 ha.1.smooth hb.1.smooth).trans
      ((D.change Q (ε n)).flow_gaugeField_gaugeField (hk n) ha.1.smooth hb.1.smooth).symm
  refine ⟨(isRegularWithin_univ_iff hu hu0 hq h12 ((ha.gaugeField (l n).2).1)
    ((hb.gaugeField (l n).2).1)).2 h15, _,
      mul_mem_gaugeGroup (inv_mem_gaugeGroup hg') (l n).2, ?_⟩
  rw [← gaugeField_gaugeField hu0 (l n).2 (inv_mem_gaugeGroup hg'), ← h13,
    gaugeField_inv_gaugeField hu0 hg', ← h8]
  exact ⟨h12, h16⟩

end FurtherProofs.MonopoleKnot.SliceDatum
