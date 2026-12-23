/-
Signs of generators at gauge transforms.
-/
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns

/-!
# Signs at gauge transforms

The limit of operators at a monopole for a one-form is determined, and gauge transformations act on
it.  They keep the sign of a generator beside the limit.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.eq`: the limit at a monopole is unique.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.HasEndSign.smul`: **the sign of a generator** at
  gauge transforms of the limit.
* `FurtherProofs.MonopoleKnot.SliceDatum.Change.IsLimitSign.eq`: the signs of the limits are
  unique.
-/

open MeasureTheory MonopoleFloer
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {ρ : D.Limit → D.Limit →
  BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)}
  {v : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice} {s t : D.Limit}

/-- The limit at a monopole is unique. -/
theorem IsLimitAt.eq (h : D.IsLimitAt v x s) (h' : D.IsLimitAt v x t) : s = t := by
  obtain ⟨_, _, T, hT, rfl⟩ := h
  obtain ⟨_, _, T', hT', rfl⟩ := h'
  exact congrArg Sum.inl (Subtype.ext (hT.trans hT'.symm))

/-- The limit at a gauge transform. -/
theorem IsLimitAt.smul (h : D.IsLimitAt v x s) (g : D.turns) :
    D.IsLimitAt v (gaugeField D.isLocalFrameOn D.field (fun y => (g.1 y : ℂ)) x) (g • s) := by
  obtain ⟨hv, hx, T, hT, rfl⟩ := h
  have h1 := isSmoothField_gaugeField (contMDiff_direction D.isLocalFrameOn D.field
    D.contMDiff_field D.field_ne_zero) (coe_mem_gaugeGroup g) hx
  refine ⟨hv, h1, g • T, Prod.ext ?_ ?_, rfl⟩
  · exact (congrArg (fun c : BlownUp D.Slice => c.gauge (e := D.frame) D.isLocalFrameOn D.field
      fun y => (g.1 y : ℂ)) (congrArg Prod.fst hT)).trans
        (blowUp_gaugeField D.field_ne_zero (coe_mem_gaugeGroup g) x).symm
  · exact (congrArg (turnTerm g) (congrArg Prod.snd hT)).trans
      ((carriesTerm_turnTerm g _).eq (carriesTerm_limitTerm (N := D.perturb hv) g hx h1))

/-- The sign of the linearised equations is unique. -/
theorem HasClockSign.eq {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field D.Slice} {n n' : ℤ} (h : D.HasClockSign ρ b η s t z n)
    (h' : D.HasClockSign ρ b η s t z n') : n = n' := by
  obtain ⟨L, hL, -, rfl⟩ := h
  obtain ⟨L', hL', -, rfl⟩ := h'
  rw [hL.eq hL']

namespace Change

variable {c : D.Change} {hc : c.datum.HasRegularLines}

/-- **The sign of a generator** at a gauge transform of the limit. -/
theorem HasEndSign.smul {κ : D.LimitPath → ℤ} (hκ : IsPathSign ρ κ) {e : c.datum.Label → ℤ}
    (he : ∀ (g : c.datum.turns) s, e (g • s) = e s) {r : ℝ} {a : c.datum.CriticalClass} {n : ℤ}
    (h : c.HasEndSign hc κ e r s a n) (g : D.turns) : c.HasEndSign hc κ e r (g • s) a n := by
  obtain ⟨y, T, T', ε, rfl, hy, hT, hr, hj, rfl⟩ := h
  let k : c.datum.turns := g
  exact ⟨k • y, g • T, g • T', ε, rfl, hy.gaugeField (coe_mem_gaugeGroup g),
    (c.toLimit_smul hc g (.inl y)).trans (congrArg (g • ·) hT),
    ((carriesTerm_turnTerm g _).norm_sub_le (carriesTerm_turnTerm g _)).trans hr,
    hκ.areJoined_smul hj g, congrArg (· * ε) (he k (.inl y)).symm⟩

/-- **The signs of the limits** are unique. -/
theorem IsLimitSign.eq (hρ : D.IsLimitLine ρ) {σ : c.datum.LineSigns} {e e' : c.datum.Label → ℤ}
    (h : c.IsLimitSign hc ρ σ e) (h' : c.IsLimitSign hc ρ σ e') : e = e' := by
  obtain ⟨β⟩ : Nonempty c.datum.ComplexTerm := inferInstance
  refine funext fun s => ?_
  obtain ⟨p, q, S, hS, i⟩ :=
    (isGlueing_lines hc (-1) (by norm_num) 0 s s (.inr β)).second.exists_isInvertible
  have h1 := h.isMultiple s (.inr β) S hS i
  have h2 := h'.isMultiple s (.inr β) S hS i
  rw [h.eq_one, mul_one] at h1
  rw [h'.eq_one, mul_one] at h2
  have h3 := hρ.orients (c.toLimit hc s) (c.toLimit hc (.inr β))
  rw [term_toLimit, term_toLimit] at h3
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one (h3.mul_self hS i)) (h1.symm.trans h2)

end Change

end FurtherProofs.MonopoleKnot.SliceDatum
