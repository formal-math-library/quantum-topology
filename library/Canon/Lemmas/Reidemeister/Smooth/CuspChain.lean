/-
The chain of curves at a cusp of a smooth family of plane curves.
-/
import Canon.Lemmas.Diagram.KinkChain
import Canon.Lemmas.Reidemeister.Smooth.CuspData

/-!
# The chain of curves at a cusp

Near a nondegenerate cusp of a smooth family of plane curves, the arc of a small window of the
parameter is embedded at the times on one side of the time of the cusp and has a kink at the times
on the other side.  This file joins an arc with a kink to an embedded arc by a chain of curves:
through segments of regular arcs to the kink of the model of the first Reidemeister move, from
the finger of the model through segments of regular arcs to a capped arc, and from there through
a family of regular capped arcs back across the time of the cusp.

## Main definitions

* `Diagram.IsCuspChain`: the chain of curves at a cusp.

## Main results

* `Reidemeister.Smooth.exists_cusp_chain`: at a nondegenerate cusp there is a chain of curves.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Diagram

open Skein.SurfaceDiagram

/-- **The chain of curves at a cusp.**  `c` is a family of plane
curves with a cusp at the point `x₀`, `Bd` the determinant of its acceleration and third
derivative there; `u₀` is a time at which the arc of the window `|s - t₀| < ρ` is embedded, `u₁`
a time at which it has a kink.  The structure holds: a family `W u` of capped arcs, regular at
all times between `u₀` and `u₁`, equal to `c u₀` at the time `u₀`; and four arcs `w₁`, `w₂`,
`w₃`, `w₄` at the time `u₁`, such that the segments from `c u₁` to `w₁`, from `w₁` to `w₂`,
from `w₃` to `w₄` and from `w₄` to `W u₁` consist of regular arcs, while in the affine
coordinates `x ↦ L (x - q)` the arc `w₂` is the kink model and `w₃` the finger model in the
window `bigonKinkWindow`, the two agreeing beyond it.  All arcs agree with `c` near the ends of
the window (`ρ' ≤ |s - t₀|`) and stay within `ε` of `x₀` on the inner part. -/
structure IsCuspChain (c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (x₀ : EuclideanSpace ℝ (Fin 2))
    (Bd t₀ ρ ρ' ε u₀ u₁ : ℝ) (W : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (w₁ w₂ w₃ w₄ : ℝ → EuclideanSpace ℝ (Fin 2))
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))
    (a b : ℝ) (τ : ℤ) : Prop where
  /-- The capped family is jointly smooth on the window. -/
  contDiffOn_cap : ContDiffOn ℝ ∞ (Function.uncurry W) (Set.univ ×ˢ Metric.ball t₀ ρ)
  /-- Near the ends of the window the capped arcs are the arcs of the family. -/
  cap_outer : ∀ u ∈ Set.uIcc u₀ u₁, ∀ s, ρ' ≤ |s - t₀| → |s - t₀| < ρ → W u s = c u s
  /-- The inner parts of the capped arcs stay near the cusp. -/
  cap_inner : ∀ u ∈ Set.uIcc u₀ u₁, ∀ s, |s - t₀| ≤ ρ' → dist (W u s) x₀ ≤ ε
  /-- The capped arcs are regular. -/
  cap_regular : ∀ u ∈ Set.uIcc u₀ u₁, IsRegularArc (W u) (Metric.ball t₀ ρ)
  /-- At the time `u₀` nothing is capped. -/
  cap_start : ∀ s, |s - t₀| < ρ → W u₀ s = c u₀ s
  /-- The four arcs are smooth on the window. -/
  contDiffOn_arc : ContDiffOn ℝ ∞ w₁ (Metric.ball t₀ ρ) ∧ ContDiffOn ℝ ∞ w₂ (Metric.ball t₀ ρ) ∧
    ContDiffOn ℝ ∞ w₃ (Metric.ball t₀ ρ) ∧ ContDiffOn ℝ ∞ w₄ (Metric.ball t₀ ρ)
  /-- Near the ends of the window the four arcs are the arc of the time `u₁`. -/
  arc_outer : ∀ s, ρ' ≤ |s - t₀| → |s - t₀| < ρ →
    w₁ s = c u₁ s ∧ w₂ s = c u₁ s ∧ w₃ s = c u₁ s ∧ w₄ s = c u₁ s
  /-- The inner parts of the arc of the time `u₁` and of the four arcs stay near the cusp. -/
  arc_inner : ∀ s, |s - t₀| ≤ ρ' → dist (c u₁ s) x₀ ≤ ε ∧ dist (w₁ s) x₀ ≤ ε ∧
    dist (w₂ s) x₀ ≤ ε ∧ dist (w₃ s) x₀ ≤ ε ∧ dist (w₄ s) x₀ ≤ ε
  /-- The segment from the arc of the time `u₁` to `w₁` consists of regular arcs. -/
  regular₀₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => (1 - t) • c u₁ s + t • w₁ s) (Metric.ball t₀ ρ)
  /-- The segment from `w₁` to `w₂` consists of regular arcs. -/
  regular₁₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => (1 - t) • w₁ s + t • w₂ s) (Metric.ball t₀ ρ)
  /-- The segment from `w₃` to `w₄` consists of regular arcs. -/
  regular₃₄ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => (1 - t) • w₃ s + t • w₄ s) (Metric.ball t₀ ρ)
  /-- The segment from `w₄` to the capped arc of the time `u₁` consists of regular arcs. -/
  regular₄₅ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    IsRegularArc (fun s => (1 - t) • w₄ s + t • W u₁ s) (Metric.ball t₀ ρ)
  /-- The affine coordinates preserve the orientation. -/
  det_pos : 0 < planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))
  /-- The window of the model lies near the cusp. -/
  window_subset : ∀ z ∈ bigonKinkWindow, dist (q + L.symm z) x₀ ≤ ε
  /-- In the window, `w₂` is the kink of the model. -/
  kink : ∀ z ∈ bigonKinkWindow,
    (∃ s, |s - t₀| < ρ ∧ L (w₂ s - q) = z) ↔
      (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨ (0 ≤ z 0 ∧ |z 1| = |bigonGap (z 0)|)
  /-- In the window, `w₃` is the finger of the model. -/
  finger : ∀ z ∈ bigonKinkWindow,
    (∃ s, |s - t₀| < ρ ∧ L (w₃ s - q) = z) ↔
      (z 0 < 0 ∧ |bigonGap (z 0)| = roundedAbs (z 1)) ∨
        (0 ≤ z 0 ∧ |z 1| = roundedAbs (bigonGap (z 0)))
  /-- Beyond the window the two arcs agree. -/
  eq_of_lt : ∀ s, |s - t₀| < ρ → 22 < (L (w₂ s - q)) 0 ∨ 22 < (L (w₃ s - q)) 0 → w₃ s = w₂ s
  /-- The part of `w₂` with first coordinate at most `22` lies in a box inside the window. -/
  mem_box₂ : ∀ s, |s - t₀| < ρ → (L (w₂ s - q)) 0 ≤ 22 →
    -6 ≤ (L (w₂ s - q)) 0 ∧ |(L (w₂ s - q)) 1| ≤ 17
  /-- The part of `w₃` with first coordinate at most `22` lies in a box inside the window. -/
  mem_box₃ : ∀ s, |s - t₀| < ρ → (L (w₃ s - q)) 0 ≤ 22 →
    -6 ≤ (L (w₃ s - q)) 0 ∧ |(L (w₃ s - q)) 1| ≤ 17
  /-- The two parameters of the crossing of `w₂` lie in the window. -/
  mem_window : |a - t₀| < ρ ∧ |b - t₀| < ρ ∧ a < b
  /-- The crossing of `w₂` is the crossing of the model. -/
  crossing : L (w₂ a - q) = !₂[6, 0] ∧ L (w₂ b - q) = !₂[6, 0]
  /-- The slope of the first branch is `τ = ± 1`, opposite to the sign of `Bd`. -/
  slope : (τ = 1 ∨ τ = -1) ∧ (τ : ℝ) * Bd < 0
  /-- Near `a` the arc `w₂` runs on the line of slope `τ` through the crossing. -/
  line_fst : ∀ᶠ s in 𝓝 a, (L (w₂ s - q)) 1 = τ * ((L (w₂ s - q)) 0 - 6)
  /-- Near `b` the arc `w₂` runs on the line of slope `-τ` through the crossing. -/
  line_snd : ∀ᶠ s in 𝓝 b, (L (w₂ s - q)) 1 = -τ * ((L (w₂ s - q)) 0 - 6)

/-- A vector of the plane is given by its two coordinates. -/
theorem mk_apply_zero_apply_one (v : EuclideanSpace ℝ (Fin 2)) : !₂[v 0, v 1] = v := by
  ext i
  fin_cases i <;> simp

/-- A point of the plane from its affine coordinates `x ↦ L (x - q)`. -/
theorem add_symm_mk_eq (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q x : EuclideanSpace ℝ (Fin 2)) : q + L.symm !₂[(L (x - q)) 0, (L (x - q)) 1] = x := by
  rw [mk_apply_zero_apply_one, L.symm_apply_apply, add_sub_cancel]

/-- The affine coordinates `x ↦ L (x - q)` of the point with the coordinates `z`. -/
theorem map_add_symm_sub (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q z : EuclideanSpace ℝ (Fin 2)) : L (q + L.symm z - q) = z := by
  rw [add_sub_cancel_left, L.apply_symm_apply]

/-- The segment between two points given in affine coordinates. -/
theorem segment_add_symm (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) (t x y x' y' : ℝ) :
    (1 - t) • (q + L.symm !₂[x, y]) + t • (q + L.symm !₂[x', y']) =
      q + L.symm !₂[(1 - t) * x + t * x', (1 - t) * y + t * y'] := by
  have h1 : (!₂[(1 - t) * x + t * x', (1 - t) * y + t * y'] : EuclideanSpace ℝ (Fin 2)) =
      (1 - t) • !₂[x, y] + t • !₂[x', y'] := by
    ext i
    fin_cases i <;> simp
  rw [h1, map_add, map_smul, map_smul, smul_add, smul_add]
  module

/-- A plane curve given by two smooth coordinates in affine coordinates is smooth. -/
theorem contDiffOn_add_symm_mk (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2)) {f g : ℝ → ℝ} {J : Set ℝ} (hf : ContDiffOn ℝ ∞ f J)
    (hg : ContDiffOn ℝ ∞ g J) : ContDiffOn ℝ ∞ (fun s => q + L.symm !₂[f s, g s]) J := by
  refine contDiffOn_const.add (L.symm.contDiff.comp_contDiffOn ?_)
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · simpa using hf
  · simpa using hg

/-- A plane curve given by its two coordinates in affine coordinates is regular if the curve of
the coordinates is. -/
theorem IsRegularArc.add_symm_mk {L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {q : EuclideanSpace ℝ (Fin 2)} {f g : ℝ → ℝ} {J : Set ℝ}
    (h : IsRegularArc (fun s => !₂[f s, g s]) J) :
    IsRegularArc (fun s => q + L.symm !₂[f s, g s]) J :=
  (isRegularArc_const_add_comp_iff L.symm q).2 h

end Diagram

namespace Reidemeister.Smooth

open Diagram

/-- **Existence of the chain of curves at a cusp.**  Let `c u` be a jointly smooth family of plane
curves such that the velocity of `c e` vanishes at `t₀`, with `S = planeDet w v₂ ≠ 0` and
`B = planeDet v₂ v₃ ≠ 0` (`v₂` the acceleration, `v₃` the third derivative of `c e` at `t₀`, `w`
the time derivative of the velocity).  Then there are arbitrarily small windows
`|s - t₀| < ρ` such that for every `ε > 0` there are `ρ' < ρ` and `δ > 0` for which: all arcs of
the window at the times within `δ` of `e` stay within `1` of the cusp, and for all times `u₀`,
`u₁` within `δ` of `e`, with `S * B * (u₀ - e) < 0 < S * B * (u₁ - e)`, there is a chain of
curves in the sense of `Diagram.IsCuspChain`. -/
theorem exists_cusp_chain {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ} (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∀ ρ₀ > 0, ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ ε > 0, ∃ ρ' δ : ℝ, 0 < ρ' ∧ ρ' < ρ ∧ 0 < δ ∧
      (∀ u s, |u - e| < δ → |s - t₀| < ρ → dist (c u s) (c e t₀) ≤ 1) ∧
      ∀ u₀ u₁ : ℝ, |u₀ - e| < δ → |u₁ - e| < δ →
        planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₀ - e) < 0 →
        0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₁ - e) →
        ∃ (W : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (w₁ w₂ w₃ w₄ : ℝ → EuclideanSpace ℝ (Fin 2))
          (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
          (q : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (τ : ℤ),
          IsCuspChain c (c e t₀) (planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀))
            t₀ ρ ρ' ε u₀ u₁ W w₁ w₂ w₃ w₄ L q a b τ := by
  intro ρ₀ hρ₀
  obtain ⟨ρ, hρ, hρρ₀, hdata⟩ := exists_cusp_data hc h0 hnd hcusp ρ₀ hρ₀
  refine ⟨ρ, hρ, hρρ₀, fun ε hε => ?_⟩
  obtain ⟨ρ', δ, hρ', hρ'ρ, hδ, hbound, hdata'⟩ := hdata ε hε
  refine ⟨ρ', δ, hρ', hρ'ρ, hδ, hbound, fun u₀ u₁ hu₀ hu₁ hk₀ hk₁ => ?_⟩
  obtain ⟨W, L, q, σ, a, b, τ, hWs, hWo, hWi, hWr, hW0, hLdet, hbox, hci, hτ, hτB, hfst, hkd⟩ :=
    hdata' u₀ u₁ hu₀ hu₁ hk₀ hk₁
  obtain ⟨X₂, Y₁, Y₃, hch⟩ := exists_isKinkChain hkd
  -- the coordinates of the arc with the kink and of the capped arc
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun s => (L (c u₁ s - q)) 0 := ⟨_, rfl⟩
  obtain ⟨Yc, hYc⟩ : ∃ Yc : ℝ → ℝ, Yc = fun s => (L (c u₁ s - q)) 1 := ⟨_, rfl⟩
  obtain ⟨Y₅, hY₅⟩ : ∃ Y₅ : ℝ → ℝ, Y₅ = fun s => (L (W u₁ s - q)) 1 := ⟨_, rfl⟩
  rw [← hX, ← hYc, ← hY₅] at hkd hch
  have hcX : ∀ s, c u₁ s = q + L.symm !₂[X s, Yc s] := fun s => by
    rw [hX, hYc]
    exact (add_symm_mk_eq L q (c u₁ s)).symm
  have hJ : ∀ s, |s - t₀| < ρ ↔ s ∈ Ioo (t₀ - ρ) (t₀ + ρ) := fun s => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hball : Metric.ball t₀ ρ = Ioo (t₀ - ρ) (t₀ + ρ) := Real.ball_eq_Ioo t₀ ρ
  have hWX : ∀ s, |s - t₀| < ρ → W u₁ s = q + L.symm !₂[X s, Y₅ s] := fun s hs => by
    rw [hX, hY₅]
    show W u₁ s = q + L.symm !₂[(L (c u₁ s - q)) 0, (L (W u₁ s - q)) 1]
    rw [← hfst s hs]
    exact (add_symm_mk_eq L q (W u₁ s)).symm
  -- near the ends of the window the first coordinate is at least `29`
  have h29 : ∀ s, ρ' ≤ |s - t₀| → |s - t₀| < ρ → 29 ≤ X s := by
    intro s h1 h2
    have hs := (hJ s).1 h2
    rcases le_abs.1 h1 with h | h
    · exact hkd.le_right.trans (hkd.strictMonoOn.monotoneOn ⟨hkd.mem_right.1.le, hkd.mem_right.2⟩
        ⟨hkd.mem_right.1.le.trans (by linarith), hs.2⟩ (by linarith))
    · exact hkd.le_left.trans (hkd.strictAntiOn.antitoneOn ⟨hs.1, (by linarith : s ≤ t₀ - ρ').trans
        hkd.mem_left.2.le⟩ ⟨hkd.mem_left.1, hkd.mem_left.2.le⟩ (by linarith))
  have hout : ∀ s, |s - t₀| < ρ → 29 ≤ X s →
      q + L.symm !₂[X s, Y₁ s] = c u₁ s ∧ q + L.symm !₂[X₂ s, Y₁ s] = c u₁ s ∧
        q + L.symm !₂[X₂ s, Y₃ s] = c u₁ s ∧ q + L.symm !₂[X s, Y₃ s] = c u₁ s := by
    intro s hs h
    obtain ⟨e1, e2, e3⟩ := hch.outer s ((hJ s).1 hs) h
    rw [e1, e2, e3, ← hcX s]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hin : ∀ x y : ℝ, -7 < x → x < 30 → |y| < 34 →
      dist (q + L.symm !₂[x, y]) (c e t₀) ≤ ε := fun x y h1 h2 h3 =>
    hbox !₂[x, y] (by simpa using h1) (by simpa using h2) (by simpa using h3)
  have hL2 : ∀ x y : ℝ, L (q + L.symm !₂[x, y] - q) = !₂[x, y] := fun x y =>
    map_add_symm_sub L q _
  have hL0 : ∀ x y : ℝ, (L (q + L.symm !₂[x, y] - q)) 0 = x := fun x y => by
    rw [hL2]
    simp
  have hL1 : ∀ x y : ℝ, (L (q + L.symm !₂[x, y] - q)) 1 = y := fun x y => by
    rw [hL2]
    simp
  have ha : a ∈ Ioo (t₀ - ρ) (t₀ + ρ) := ⟨hkd.mem_fst.1, hkd.mem_fst.2.trans hkd.tip_mem.2⟩
  have hb : b ∈ Ioo (t₀ - ρ) (t₀ + ρ) := ⟨hkd.tip_mem.1.trans hkd.mem_snd.1, hkd.mem_snd.2⟩
  refine ⟨W, fun s => q + L.symm !₂[X s, Y₁ s], fun s => q + L.symm !₂[X₂ s, Y₁ s],
    fun s => q + L.symm !₂[X₂ s, Y₃ s], fun s => q + L.symm !₂[X s, Y₃ s], L, q, a, b, τ, ?_⟩
  exact
    { contDiffOn_cap := hWs
      cap_outer := hWo
      cap_inner := hWi
      cap_regular := hWr
      cap_start := hW0
      contDiffOn_arc := by
        rw [hball]
        exact ⟨contDiffOn_add_symm_mk L q hkd.contDiffOn_fst hch.contDiffOn.2.1,
          contDiffOn_add_symm_mk L q hch.contDiffOn.1 hch.contDiffOn.2.1,
          contDiffOn_add_symm_mk L q hch.contDiffOn.1 hch.contDiffOn.2.2,
          contDiffOn_add_symm_mk L q hkd.contDiffOn_fst hch.contDiffOn.2.2⟩
      arc_outer := fun s h1 h2 => hout s h2 (h29 s h1 h2)
      arc_inner := fun s hs => by
        have hsρ : |s - t₀| < ρ := hs.trans_lt hρ'ρ
        have hsJ := (hJ s).1 hsρ
        refine ⟨hci s hs, ?_⟩
        rcases le_or_gt 29 (X s) with h | h
        · obtain ⟨e1, e2, e3, e4⟩ := hout s hsρ h
          rw [e1, e2, e3, e4]
          exact ⟨hci s hs, hci s hs, hci s hs, hci s hs⟩
        · obtain ⟨i1, i2, i3, i4⟩ := hch.inner s hsJ h.le
          have i0 := hkd.le_fst hsJ
          exact ⟨hin _ _ (by linarith) (by linarith) (by linarith),
            hin _ _ (by linarith) (by linarith) (by linarith),
            hin _ _ (by linarith) (by linarith) (by linarith),
            hin _ _ (by linarith) (by linarith) (by linarith)⟩
      regular₀₁ := fun t ht => by
        have h1 : (fun s => (1 - t) • c u₁ s + t • (q + L.symm !₂[X s, Y₁ s])) =
            fun s => q + L.symm !₂[X s, (1 - t) * Yc s + t * Y₁ s] := by
          funext s
          rw [hcX s, segment_add_symm, show (1 - t) * X s + t * X s = X s by ring]
        rw [h1, hball]
        exact (hch.regular₀₁ t ht).add_symm_mk
      regular₁₂ := fun t ht => by
        have h1 : (fun s => (1 - t) • (q + L.symm !₂[X s, Y₁ s]) +
            t • (q + L.symm !₂[X₂ s, Y₁ s])) =
            fun s => q + L.symm !₂[(1 - t) * X s + t * X₂ s, Y₁ s] := by
          funext s
          rw [segment_add_symm, show (1 - t) * Y₁ s + t * Y₁ s = Y₁ s by ring]
        rw [h1, hball]
        exact (hch.regular₁₂ t ht).add_symm_mk
      regular₃₄ := fun t ht => by
        have h1 : (fun s => (1 - t) • (q + L.symm !₂[X₂ s, Y₃ s]) +
            t • (q + L.symm !₂[X s, Y₃ s])) =
            fun s => q + L.symm !₂[(1 - t) * X₂ s + t * X s, Y₃ s] := by
          funext s
          rw [segment_add_symm, show (1 - t) * Y₃ s + t * Y₃ s = Y₃ s by ring]
        rw [h1, hball]
        exact (hch.regular₃₄ t ht).add_symm_mk
      regular₄₅ := fun t ht => by
        rw [hball]
        refine ((hch.regular₄₅ t ht).add_symm_mk (L := L) (q := q)).congr isOpen_Ioo
          fun s hs => ?_
        rw [hWX s ((hJ s).2 hs), segment_add_symm, show (1 - t) * X s + t * X s = X s by ring]
      det_pos := hLdet
      window_subset := fun z hz => hbox z hz.1 (hz.2.1.trans (by norm_num)) hz.2.2
      kink := fun z hz => by
        rw [← hch.kink z hz]
        constructor
        · rintro ⟨s, hs, h⟩
          exact ⟨s, (hJ s).1 hs, (hL2 _ _).symm.trans h⟩
        · rintro ⟨s, hs, h⟩
          exact ⟨s, (hJ s).2 hs, (hL2 _ _).trans h⟩
      finger := fun z hz => by
        rw [← hch.finger z hz]
        constructor
        · rintro ⟨s, hs, h⟩
          exact ⟨s, (hJ s).1 hs, (hL2 _ _).symm.trans h⟩
        · rintro ⟨s, hs, h⟩
          exact ⟨s, (hJ s).2 hs, (hL2 _ _).trans h⟩
      eq_of_lt := fun s hs h => by
        rw [hL0, hL0, or_self] at h
        show q + L.symm !₂[X₂ s, Y₃ s] = q + L.symm !₂[X₂ s, Y₁ s]
        rw [hch.eq_of_lt s ((hJ s).1 hs) h]
      mem_box₂ := fun s hs h => by
        rw [hL0] at h ⊢
        rw [hL1]
        obtain ⟨h1, h2, -⟩ := hch.mem_box s ((hJ s).1 hs) h
        exact ⟨by linarith, h2⟩
      mem_box₃ := fun s hs h => by
        rw [hL0] at h ⊢
        rw [hL1]
        obtain ⟨h1, -, h3⟩ := hch.mem_box s ((hJ s).1 hs) h
        exact ⟨by linarith, h3⟩
      mem_window := ⟨(hJ a).2 ha, (hJ b).2 hb, hkd.mem_fst.2.trans hkd.mem_snd.1⟩
      crossing := by
        rw [hL2, hL2, hch.crossing.1, hch.crossing.2.1, hch.crossing.2.2.1, hch.crossing.2.2.2]
        exact ⟨rfl, rfl⟩
      slope := ⟨hτ, hτB⟩
      line_fst := by
        filter_upwards [hch.line_fst] with s hs
        rw [hL0, hL1]
        exact hs
      line_snd := by
        filter_upwards [hch.line_snd] with s hs
        rw [hL0, hL1]
        exact hs }

end Reidemeister.Smooth
