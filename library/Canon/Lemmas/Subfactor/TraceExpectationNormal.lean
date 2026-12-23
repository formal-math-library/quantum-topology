import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Lemmas.VonNeumann.DirectedSup
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The trace and the trace-preserving expectation are normal

A trace `τ` of a von Neumann algebra `M` (a countable sum of vector functionals) converges along
every upward directed subset of `M` with a least upper bound, and it is faithful on positive
elements.  Hence the trace-preserving conditional expectation of `M` onto a von Neumann
subalgebra preserves least upper bounds of upward directed sets.

## Main results

* `VonNeumannAlgebra.IsTrace.tendsto_of_isLUB`: a trace is normal.
* `VonNeumannAlgebra.IsTrace.eq_zero_of_nonneg`: a positive element of trace zero vanishes.
* `VonNeumannAlgebra.IsTrace.isNormalOn_traceExpectation`: the trace-preserving conditional
  expectation is normal.
-/

open Filter Topology

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace IsTrace

variable {N M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

/-- A positive element of `M` of trace zero vanishes. -/
theorem eq_zero_of_nonneg (hτ : M.IsTrace τ) {x : H →L[ℂ] H} (hx : x ∈ M) (h0 : 0 ≤ x)
    (h : τ x = 0) : x = 0 := by
  have hr : CFC.sqrt x ∈ M := M.sqrt_mem hx
  have hrs : star (CFC.sqrt x) = CFC.sqrt x :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq
  have hrr : CFC.sqrt x * CFC.sqrt x = x := CFC.sqrt_mul_sqrt_self x h0
  have h1 := hτ.eq_zero_of_star_mul_self hr (by rw [hrs, hrr, h])
  rw [← hrr, h1, mul_zero]

/-- A trace is normal: along an upward directed subset `s` of `M` with least upper bound `x`,
the values `τ a`, `a ∈ s`, converge to `τ x`. -/
theorem tendsto_of_isLUB (hτ : M.IsTrace τ) {s : Set (H →L[ℂ] H)} (hs : s ⊆ M)
    (hne : s.Nonempty) (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) :
    Tendsto (fun a : s => τ a) atTop (𝓝 (τ x)) := by
  obtain ⟨ξ, hξ, hτξ⟩ := hτ.1
  have hxM : x ∈ M := M.mem_of_isLUB hs hne hdir hx
  obtain ⟨a₀, ha₀⟩ := hne
  have : Nonempty s := ⟨⟨a₀, ha₀⟩⟩
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have h1 : Tendsto (fun a : s => ∑' n, inner ℂ (ξ n) ((a : H →L[ℂ] H) (ξ n))) atTop
      (𝓝 (∑' n, inner ℂ (ξ n) (x (ξ n)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n => (‖a₀‖ + ‖x - a₀‖) * ‖ξ n‖ ^ 2) (hξ.mul_left _) (fun n => ?_) ?_
    · exact tendsto_const_nhds.inner (tendsto_apply_of_isLUB ⟨a₀, ha₀⟩ hdir hx (ξ n))
    · filter_upwards [eventually_ge_atTop (⟨a₀, ha₀⟩ : s)] with a ha n
      have hle : ‖(a : H →L[ℂ] H)‖ ≤ ‖a₀‖ + ‖x - a₀‖ := by
        have h1 : 0 ≤ (a : H →L[ℂ] H) - a₀ := sub_nonneg.mpr ha
        have h2 : (a : H →L[ℂ] H) - a₀ ≤ x - a₀ := sub_le_sub_right (hx.1 a.2) _
        have h3 := CStarAlgebra.norm_le_norm_of_nonneg_of_le h1 h2
        calc ‖(a : H →L[ℂ] H)‖ = ‖a₀ + ((a : H →L[ℂ] H) - a₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖a₀‖ + ‖(a : H →L[ℂ] H) - a₀‖ := norm_add_le _ _
          _ ≤ ‖a₀‖ + ‖x - a₀‖ := by gcongr
      calc ‖inner ℂ (ξ n) ((a : H →L[ℂ] H) (ξ n))‖
          ≤ ‖ξ n‖ * ‖(a : H →L[ℂ] H) (ξ n)‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ n‖ * (‖(a : H →L[ℂ] H)‖ * ‖ξ n‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖ξ n‖ * ((‖a₀‖ + ‖x - a₀‖) * ‖ξ n‖) := by gcongr
        _ = (‖a₀‖ + ‖x - a₀‖) * ‖ξ n‖ ^ 2 := by ring
  rw [hτξ x hxM]
  exact h1.congr fun a => (hτξ a (hs a.2)).symm

/-- The trace-preserving conditional expectation of `M` onto a von Neumann subalgebra `N` is
normal: it preserves least upper bounds of upward directed subsets of `M`. -/
theorem isNormalOn_traceExpectation (hτ : M.IsTrace τ) (hNM : N ≤ M) :
    Subfactor.IsNormalOn M (traceExpectation N τ) := by
  intro s hs hne hdir x hx
  have hE := hτ.isExpectation_traceExpectation (N := N) hNM
  have hxM : x ∈ M := M.mem_of_isLUB hs hne hdir hx
  have hmono : ∀ a ∈ M, ∀ b ∈ M, a ≤ b → traceExpectation N τ a ≤ traceExpectation N τ b := by
    intro a ha b hb hab
    have := hE.map_nonneg (sub_mem hb ha) (sub_nonneg.mpr hab)
    rwa [hE.map_sub hb ha, sub_nonneg] at this
  have hne' : (traceExpectation N τ '' s).Nonempty := hne.image _
  have hdir' : DirectedOn (· ≤ ·) (traceExpectation N τ '' s) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
    exact ⟨_, ⟨c, hc, rfl⟩, hmono a (hs ha) c (hs hc) hac, hmono b (hs hb) c (hs hc) hbc⟩
  have hub : traceExpectation N τ x ∈ upperBounds (traceExpectation N τ '' s) := by
    rintro _ ⟨a, ha, rfl⟩
    exact hmono a (hs ha) x hxM (hx.1 ha)
  obtain ⟨y, hy, -⟩ := exists_isLUB_and_tendsto_apply hne' hdir' ⟨_, hub⟩
  have hsN : traceExpectation N τ '' s ⊆ N := by
    rintro _ ⟨a, ha, rfl⟩
    exact hE.map_mem (hs ha)
  have hyN : y ∈ N := N.mem_of_isLUB hsN hne' hdir' hy
  have hyx : y ≤ traceExpectation N τ x := hy.2 hub
  have h1 := hτ.tendsto_of_isLUB hs hne hdir hx
  have h2 := hτ.tendsto_of_isLUB (fun _ h => hNM (hsN h)) hne' hdir' hy
  have : Nonempty s := hne.to_subtype
  have : IsDirected s (· ≤ ·) := ⟨fun a b => by
    obtain ⟨c, hc, hac, hbc⟩ := hdir a a.2 b b.2
    exact ⟨⟨c, hc⟩, hac, hbc⟩⟩
  have hf : Tendsto (fun a : s => (⟨traceExpectation N τ a, a, a.2, rfl⟩ :
      traceExpectation N τ '' s)) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab => hmono a (hs a.2) b (hs b.2) hab)
      (by rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, le_rfl⟩)
  have h3 : Tendsto (fun a : s => τ (traceExpectation N τ a)) atTop (𝓝 (τ y)) := h2.comp hf
  have h4 : τ y = τ x :=
    tendsto_nhds_unique h3 (h1.congr fun a => (hτ.traceExpectation_trace hNM (hs a.2)).symm)
  have h5 : traceExpectation N τ x - y = 0 :=
    hτ.eq_zero_of_nonneg (sub_mem (hNM (hE.map_mem hxM)) (hNM hyN)) (sub_nonneg.mpr hyx)
      (by rw [hτ.map_sub (hNM (hE.map_mem hxM)) (hNM hyN), hτ.traceExpectation_trace hNM hxM,
        h4, sub_self])
  rwa [← sub_eq_zero.mp h5] at hy

end IsTrace

end VonNeumannAlgebra
