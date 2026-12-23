/-
The calculus of maps of the time and a bounded position.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedTimeMaps
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Bounded maps of the time and the position

A map of the time and the position is a time map if it is smooth and its derivatives are bounded
while the position is bounded.  Time maps are closed under linear and bilinear maps, sums,
composition in the position and derivatives.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsTimeMap`: the property.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsTimeMap.comp`: composition in the position.
* `FarTopology.InstantonClosed.Cylinder.IsTimeMap.fderiv`: derivatives.
-/

open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The map is smooth and its derivatives are bounded while the position is bounded. -/
structure IsTimeMap (f : ℝ × X → Y) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ f
  /-- The bounds. -/
  bound : ∀ (l : ℕ) (r : ℝ), ∃ C, ∀ z : ℝ × X, ‖z.2‖ ≤ r → ‖iteratedFDeriv ℝ l f z‖ ≤ C

namespace IsTimeMap

variable {f g : ℝ × X → Y}

/-- Bounded smooth paths. -/
theorem of_path {L : ℝ → Y} (hL : ∀ j, IsBddSmooth j L) : IsTimeMap fun z : ℝ × X => L z.1 :=
  ⟨(contDiff_of_forall_isBddSmooth hL).comp contDiff_fst, exists_bound_time hL⟩

/-- Constants. -/
theorem const (c : Y) : IsTimeMap fun _ : ℝ × X => c := by
  refine ⟨contDiff_const, fun l r => ⟨‖c‖, fun z _ => ?_⟩⟩
  rcases l with _ | l
  · rw [norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne l.succ_ne_zero, Pi.zero_apply, norm_zero]
    exact norm_nonneg c

/-- The position. -/
theorem position : IsTimeMap fun z : ℝ × X => z.2 :=
  ⟨contDiff_snd, exists_bound_position⟩

/-- Sums. -/
theorem add (hf : IsTimeMap f) (hg : IsTimeMap g) : IsTimeMap fun z => f z + g z :=
  ⟨hf.contDiff.add hg.contDiff,
    exists_bound_timeMap_add hf.contDiff hg.contDiff hf.bound hg.bound⟩

/-- Linear maps of time maps. -/
theorem map (hf : IsTimeMap f) (L : Y →L[ℝ] Z) : IsTimeMap fun z => L (f z) := by
  refine ⟨L.contDiff.comp hf.contDiff, fun l r => ?_⟩
  obtain ⟨C, hC⟩ := hf.bound l r
  exact ⟨‖L‖ * C, fun z hz => (L.norm_iteratedFDeriv_comp_left hf.contDiff.contDiffAt
    (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg L))⟩

/-- Differences. -/
theorem sub (hf : IsTimeMap f) (hg : IsTimeMap g) : IsTimeMap fun z => f z - g z := by
  simpa [sub_eq_add_neg] using hf.add (hg.map (-ContinuousLinearMap.id ℝ Y))

/-- Linear functions of the position. -/
theorem linear (L : X →L[ℝ] Y) : IsTimeMap fun z : ℝ × X => L z.2 :=
  position.map L

/-- Bounded bilinear maps. -/
theorem bilinear {h : ℝ × X → Z} (hf : IsTimeMap f) (hh : IsTimeMap h)
    (B : Y →L[ℝ] Z →L[ℝ] W) : IsTimeMap fun z => B (f z) (h z) :=
  ⟨(B.contDiff.comp hf.contDiff).clm_apply hh.contDiff,
    exists_bound_timeMap_bilinear B hf.contDiff hh.contDiff hf.bound hh.bound⟩

/-- Operators applied to vectors. -/
theorem clmApply {L : ℝ × X → Y →L[ℝ] Z} (hL : IsTimeMap L) (hf : IsTimeMap f) :
    IsTimeMap fun z => L z (f z) :=
  hL.bilinear hf (ContinuousLinearMap.id ℝ (Y →L[ℝ] Z))

/-- Multiples. -/
theorem smul {c : ℝ × X → ℝ} (hc : IsTimeMap c) (hf : IsTimeMap f) :
    IsTimeMap fun z => c z • f z :=
  hc.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Pairs. -/
theorem prod {h : ℝ × X → Z} (hf : IsTimeMap f) (hh : IsTimeMap h) :
    IsTimeMap fun z => (f z, h z) := by
  simpa using (hf.map (ContinuousLinearMap.inl ℝ Y Z)).add
    (hh.map (ContinuousLinearMap.inr ℝ Y Z))

/-- Composition in the position. -/
theorem comp {Ψ : ℝ × Y → Z} (hΨ : IsTimeMap Ψ) (hf : IsTimeMap f) :
    IsTimeMap fun z => Ψ (z.1, f z) :=
  ⟨hΨ.contDiff.comp (contDiff_fst.prodMk hf.contDiff),
    exists_bound_timeMap_comp hΨ.contDiff hf.contDiff hΨ.bound hf.bound⟩

/-- The derivative. -/
theorem fderiv (hf : IsTimeMap f) : IsTimeMap (fderiv ℝ f) := by
  refine ⟨hf.contDiff.fderiv_right (by simp), fun l r => ?_⟩
  obtain ⟨C, hC⟩ := hf.bound (l + 1) r
  exact ⟨C, fun z hz => norm_iteratedFDeriv_fderiv.trans_le (hC z hz)⟩

end IsTimeMap

end FarTopology.InstantonClosed.Cylinder

end
