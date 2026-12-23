/-
The two closed curves of the strip swap form a stack with regular shadows.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapStrip
import Canon.Lemmas.Skein.Fibred.ChartChange

/-!
# The stack of the strip swap

The two closed curves of the strip swap, the arc `α` closed by the connector `x = κ t` and the
arc `β` closed by the connector `x = κ (-t)`, form a core system, the *stack*: the first curve
lies above the height `1`, the second below the height `-1`.  This file describes the points of
the stack and its shape near every parameter, and shows that its shadows are regular: two
different points of the stack have the same shadow only where a connector crosses a strand of
the curve `K` between the two lines, away from the middle line of the strip, or where the two
connectors cross each other, on the middle line.

## Main definitions

* `Skein.StripSwap.stack`: the two closed curves of the swap.
* `Skein.StripSwap.crossChart`: the chart at the crossing of the two connectors.

## Main results

* `Skein.StripSwap.Setup.mem_range_stack_iff`: the points of the stack.
* `Skein.StripSwap.Setup.stack_cases`: the stack near a parameter.
* `Skein.StripSwap.Setup.isCoreSystem_stack`: the stack is a core system.
* `Skein.StripSwap.Setup.hasDerivAt_chart_of_mem_graph`: the curve `K` runs along the graphs
  between the two lines.
* `Skein.StripSwap.Setup.pair`, `Skein.StripSwap.Setup.triple`: the points of the stack with the
  same shadow.
* `Skein.StripSwap.Setup.isRegularOver_stack`: the shadows of the stack are regular.
* `Skein.StripSwap.Setup.crossingSet_stack`: the crossings of the stack.
* `Skein.StripSwap.Setup.transverse_stack`, `Skein.StripSwap.Setup.transfer_stack`: the stack
  crosses the middle line of the rectangle transversally, and off the rectangle it crosses what
  `K` crosses.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

section Defs

variable (K : ℝ → F × ℝ) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)
  (sa sb : ℝ)

/-- The stack of the strip swap: the upper and the lower closed curve. -/
def stack : Fin 2 → ℝ → F × ℝ :=
  ![upper K e P sa sb, lower K e P sa sb]

/-- The parameters of the arcs of the curve `K` which the two curves of the stack keep. -/
def arcDom : Fin 2 → Set ℝ :=
  ![Icc (sa + P.d) (sb - P.d), Icc (sb + P.d) (sa + 1 - P.d)]

/-- The heights of the arcs of `K` in the two curves of the stack. -/
def level : Fin 2 → ℝ :=
  ![2, -2]

/-- The graphs of the two connectors. -/
def connG : Fin 2 → ℝ → ℝ :=
  ![P.κ, fun t => P.κ (-t)]

/-- The heights along the two connectors. -/
def connZ : Fin 2 → ℝ → ℝ :=
  ![fun t => 2 - P.χ t, fun t => -(2 - P.χ t)]

/-- The slopes of the two connectors where they are straight. -/
def connSlope : Fin 2 → ℝ :=
  ![-P.Λ, P.Λ]

/-- The chart of the thickened surface at the crossing of the two connectors, with the sign `τ`
of its second coordinate: `(x, y, z) ↦ (e⁻¹ (x₀ + c Λ (x + τ y), c (τ y - x)),
hill (τ y) - hill x + z)`.  In it the first connector is the `x`-axis at the height `hill x` and
the second connector the `y`-axis at the height `-hill y`, as in the standard crossing. -/
def crossChart (τ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : F × ℝ :=
  thick e !₂[P.x₀ + P.c * P.Λ * (q 0 + τ * q 1), P.c * (τ * q 1 - q 0),
    hill (τ * q 1) - hill (q 0) + q 2]

end Defs

section Stack

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

/-- The second arc of a cycle of two arcs is reached from the first. -/
theorem exists_iterate_swap (p : Fin 2) : ∃ k : ℕ, (Equiv.swap (0 : Fin 2) 1)^[k] 0 = p := by
  fin_cases p
  · exact ⟨0, rfl⟩
  · exact ⟨1, by simp⟩

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- The points of the upper curve: the points of the arc `α` at the height `2` and the points of
the first connector. -/
theorem mem_range_upper_iff (x : F × ℝ) :
    (∃ s, upper K e P sa sb s = x) ↔
      (∃ σ ∈ Icc (sa + P.d) (sb - P.d), x = ((K σ).1, (2 : ℝ))) ∨
        ∃ t, |t| ≤ P.d ∧ x = thick e !₂[P.κ t, t, 2 - P.χ t] := by
  have hd := P.d_pos
  have key := mem_range_pieceCurve_iff (upperPiece K e P sa) (Equiv.swap 0 1) 0
    exists_iterate_swap (ρ := P.d / 4) (by positivity) hS.upperLength_pos hS.upper_join (x := x)
  rw [← mem_range, upper, key]
  constructor
  · rintro ⟨p, y, hy, rfl⟩
    fin_cases p
    · have hy' : y ∈ Icc 0 (sb - sa - 2 * P.d) := hy
      exact Or.inl ⟨sa + P.d + y, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, rfl⟩
    · have hy' : y ∈ Icc 0 (2 * P.d) := hy
      exact Or.inr ⟨y - P.d, abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, rfl⟩
  · rintro (⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨0, σ - sa - P.d, ?_, ?_⟩
      · show σ - sa - P.d ∈ Icc 0 (sb - sa - 2 * P.d)
        exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      · show arc K (sa + P.d) 2 (σ - sa - P.d) = _
        rw [arc_eq K (sa + P.d) 2 (by ring : sa + P.d + (σ - sa - P.d) = σ)]
    · refine ⟨1, t + P.d, ?_, ?_⟩
      · show t + P.d ∈ Icc 0 (2 * P.d)
        have := abs_le.1 ht
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · show chartArc e P.d P.κ (fun t => 2 - P.χ t) (t + P.d) = _
        simp [chartArc]

/-- The points of the lower curve: the points of the arc `β` at the height `-2` and the points
of the second connector. -/
theorem mem_range_lower_iff (x : F × ℝ) :
    (∃ s, lower K e P sa sb s = x) ↔
      (∃ σ ∈ Icc (sb + P.d) (sa + 1 - P.d), x = ((K σ).1, (-2 : ℝ))) ∨
        ∃ t, |t| ≤ P.d ∧ x = thick e !₂[P.κ (-t), t, -(2 - P.χ t)] := by
  have hd := P.d_pos
  have key := mem_range_pieceCurve_iff (lowerPiece K e P sb) (Equiv.swap 0 1) 0
    exists_iterate_swap (ρ := P.d / 4) (by positivity) hS.lowerLength_pos hS.lower_join (x := x)
  rw [← mem_range, lower, key]
  constructor
  · rintro ⟨p, y, hy, rfl⟩
    fin_cases p
    · have hy' : y ∈ Icc 0 (sa + 1 - sb - 2 * P.d) := hy
      exact Or.inl ⟨sb + P.d + y, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, rfl⟩
    · have hy' : y ∈ Icc 0 (2 * P.d) := hy
      exact Or.inr ⟨y - P.d, abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩, rfl⟩
  · rintro (⟨σ, hσ, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine ⟨0, σ - sb - P.d, ?_, ?_⟩
      · show σ - sb - P.d ∈ Icc 0 (sa + 1 - sb - 2 * P.d)
        exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      · show arc K (sb + P.d) (-2) (σ - sb - P.d) = _
        rw [arc_eq K (sb + P.d) (-2) (by ring : sb + P.d + (σ - sb - P.d) = σ)]
    · refine ⟨1, t + P.d, ?_, ?_⟩
      · show t + P.d ∈ Icc 0 (2 * P.d)
        have := abs_le.1 ht
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      · show chartArc e P.d (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) (t + P.d) = _
        simp [chartArc]

/-- **The points of the stack**: the points of the arc of `K` kept by the curve, at its level,
and the points of its connector. -/
theorem mem_range_stack_iff (i : Fin 2) (x : F × ℝ) :
    (∃ s, stack K e P sa sb i s = x) ↔
      (∃ σ ∈ arcDom P sa sb i, x = ((K σ).1, level i)) ∨
        ∃ t, |t| ≤ P.d ∧ x = thick e !₂[connG P i t, t, connZ P i t] := by
  fin_cases i
  · exact hS.mem_range_upper_iff x
  · exact hS.mem_range_lower_iff x

/-- Near every parameter the upper curve runs along the arc `α` at the height `2`, or along the
first connector. -/
theorem upper_cases (s : ℝ) :
    (∃ σ w : ℝ, 0 < w ∧ σ + w * s ∈ Icc (sa + P.d) (sb - P.d) ∧
      ∀ᶠ s' in 𝓝 s, upper K e P sa sb s' = ((K (σ + w * s')).1, (2 : ℝ))) ∨
    ∃ τ w : ℝ, 0 < w ∧ |τ + w * s| ≤ P.d ∧
      ∀ᶠ s' in 𝓝 s, upper K e P sa sb s' =
        thick e !₂[P.κ (τ + w * s'), τ + w * s', 2 - P.χ (τ + w * s')] := by
  have hd := P.d_pos
  obtain ⟨p, a, w, hw, hmem, hev⟩ := exists_eventually_pieceCurve_eq (upperPiece K e P sa)
    (Equiv.swap 0 1) 0 (ρ := P.d / 4) (by positivity) hS.upperLength_pos hS.upper_join s
  fin_cases p
  · have hmem' : a + w * s ∈ Icc 0 (sb - sa - 2 * P.d) := hmem
    refine Or.inl ⟨sa + P.d + a, w, hw, ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩, ?_⟩
    filter_upwards [hev] with s' hs'
    rw [upper, hs']
    show arc K (sa + P.d) 2 (a + w * s') = _
    rw [arc_eq K (sa + P.d) 2 (by ring : sa + P.d + (a + w * s') = sa + P.d + a + w * s')]
  · have hmem' : a + w * s ∈ Icc 0 (2 * P.d) := hmem
    refine Or.inr ⟨a - P.d, w, hw, abs_le.2 ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩, ?_⟩
    filter_upwards [hev] with s' hs'
    rw [upper, hs']
    show chartArc e P.d P.κ (fun t => 2 - P.χ t) (a + w * s') = _
    rw [chartArc, show a + w * s' - P.d = a - P.d + w * s' by ring]

/-- Near every parameter the lower curve runs along the arc `β` at the height `-2`, or along the
second connector. -/
theorem lower_cases (s : ℝ) :
    (∃ σ w : ℝ, 0 < w ∧ σ + w * s ∈ Icc (sb + P.d) (sa + 1 - P.d) ∧
      ∀ᶠ s' in 𝓝 s, lower K e P sa sb s' = ((K (σ + w * s')).1, (-2 : ℝ))) ∨
    ∃ τ w : ℝ, 0 < w ∧ |τ + w * s| ≤ P.d ∧
      ∀ᶠ s' in 𝓝 s, lower K e P sa sb s' =
        thick e !₂[P.κ (-(τ + w * s')), τ + w * s', -(2 - P.χ (τ + w * s'))] := by
  have hd := P.d_pos
  obtain ⟨p, a, w, hw, hmem, hev⟩ := exists_eventually_pieceCurve_eq (lowerPiece K e P sb)
    (Equiv.swap 0 1) 0 (ρ := P.d / 4) (by positivity) hS.lowerLength_pos hS.lower_join s
  fin_cases p
  · have hmem' : a + w * s ∈ Icc 0 (sa + 1 - sb - 2 * P.d) := hmem
    refine Or.inl ⟨sb + P.d + a, w, hw, ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩, ?_⟩
    filter_upwards [hev] with s' hs'
    rw [lower, hs']
    show arc K (sb + P.d) (-2) (a + w * s') = _
    rw [arc_eq K (sb + P.d) (-2) (by ring : sb + P.d + (a + w * s') = sb + P.d + a + w * s')]
  · have hmem' : a + w * s ∈ Icc 0 (2 * P.d) := hmem
    refine Or.inr ⟨a - P.d, w, hw, abs_le.2 ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩, ?_⟩
    filter_upwards [hev] with s' hs'
    rw [lower, hs']
    show chartArc e P.d (fun t => P.κ (-t)) (fun t => -(2 - P.χ t)) (a + w * s') = _
    rw [chartArc, show a + w * s' - P.d = a - P.d + w * s' by ring]

/-- **The stack near a parameter**: the curve runs along its arc of `K`, at its level, or along
its connector. -/
theorem stack_cases (i : Fin 2) (s : ℝ) :
    (∃ σ w : ℝ, 0 < w ∧ σ + w * s ∈ arcDom P sa sb i ∧
      ∀ᶠ s' in 𝓝 s, stack K e P sa sb i s' = ((K (σ + w * s')).1, level i)) ∨
    ∃ τ w : ℝ, 0 < w ∧ |τ + w * s| ≤ P.d ∧
      ∀ᶠ s' in 𝓝 s, stack K e P sa sb i s' =
        thick e !₂[connG P i (τ + w * s'), τ + w * s', connZ P i (τ + w * s')] := by
  fin_cases i
  · exact hS.upper_cases s
  · exact hS.lower_cases s

/-- The upper curve lies above the height `1`. -/
theorem one_le_snd_upper (s : ℝ) : 1 ≤ (upper K e P sa sb s).2 := by
  rcases (hS.mem_range_upper_iff _).1 ⟨s, rfl⟩ with ⟨σ, -, h⟩ | ⟨t, -, h⟩
  · rw [h]
    norm_num
  · rw [h]
    simp only [thick]
    simp
    linarith [P.χ_le_one t]

/-- The lower curve lies below the height `-1`. -/
theorem snd_lower_le (s : ℝ) : (lower K e P sa sb s).2 ≤ -1 := by
  rcases (hS.mem_range_lower_iff _).1 ⟨s, rfl⟩ with ⟨σ, -, h⟩ | ⟨t, -, h⟩
  · rw [h]
    norm_num
  · rw [h]
    simp only [thick]
    simp
    linarith [P.χ_le_one t]

/-- **The stack is a core system.** -/
theorem isCoreSystem_stack : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (stack K e P sa sb) := by
  have hU := hS.isCoreSystem_upper
  have hL := hS.isCoreSystem_lower
  refine ⟨fun i => ?_, fun i s => ?_, fun i s => ?_, fun i j s s' heq => ?_, fun i s => ?_⟩
  · fin_cases i
    · exact hU.1 0
    · exact hL.1 0
  · fin_cases i
    · exact hU.2.1 0 s
    · exact hL.2.1 0 s
  · fin_cases i
    · exact hU.2.2.1 0 s
    · exact hL.2.2.1 0 s
  · fin_cases i <;> fin_cases j
    · exact ⟨rfl, (hU.2.2.2.1 0 0 s s' heq).2⟩
    · exfalso
      have h1 := hS.one_le_snd_upper s
      have h2 := hS.snd_lower_le s'
      have h3 : (upper K e P sa sb s).2 = (lower K e P sa sb s').2 := congrArg Prod.snd heq
      linarith
    · exfalso
      have h1 := hS.one_le_snd_upper s'
      have h2 := hS.snd_lower_le s
      have h3 : (lower K e P sa sb s).2 = (upper K e P sa sb s').2 := congrArg Prod.snd heq
      linarith
    · exact ⟨rfl, (hL.2.2.2.1 0 0 s s' heq).2⟩
  · fin_cases i
    · exact hU.2.2.2.2 0 s
    · exact hL.2.2.2.2 0 s

end Setup

end Stack

/-! ### Velocities of the shadows -/

section Velocity

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- Two vectors of the plane with nonzero second coordinates and different slopes are linearly
independent. -/
theorem linearIndependent_pair_of_ne {a b x₁ x₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hx : x₁ ≠ x₂) :
    LinearIndependent ℝ ![a • (!₂[x₁, 1] : EuclideanSpace ℝ (Fin 2)), b • !₂[x₂, 1]] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hst
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hst
  simp at h0 h1
  have h2 : s * a * (x₁ - x₂) = 0 := by linear_combination h0 - x₂ * h1
  have h3 : s * a = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.1 h) hx
  have hs : s = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · exact h
    · exact absurd h ha
  refine ⟨hs, ?_⟩
  rw [hs, zero_mul, zero_add] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact h
  · exact absurd h hb

/-- The derivative of a curve of the plane given by its two coordinates. -/
theorem hasDerivAt_vec2 {a b : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) :
    HasDerivAt (fun s => (!₂[a s, b s] : EuclideanSpace ℝ (Fin 2))) !₂[a', b'] s := by
  have h := (ha.smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))).add
    (hb.smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)))
  have hf : (fun s => (!₂[a s, b s] : EuclideanSpace ℝ (Fin 2))) =
      (fun y => a y • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) +
        fun y => b y • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    funext s
    ext i
    fin_cases i <;> simp
  have hv : (!₂[a', b'] : EuclideanSpace ℝ (Fin 2)) = a' • !₂[1, 0] + b' • !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hf, hv]
  exact h

omit [TopologicalSpace F] in
/-- The derivative of a function of the shadow along a curve which, near a parameter, runs along
the curve `K` at a constant height and with constant speed. -/
theorem deriv_comp_arc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : F → V)
    {γ K : ℝ → F × ℝ} {s σ w z : ℝ}
    (hev : ∀ᶠ s' in 𝓝 s, γ s' = ((K (σ + w * s')).1, z)) :
    deriv (fun s' => f (γ s').1) s = w • deriv (fun u => f (K u).1) (σ + w * s) := by
  have h1 : (fun s' => f (γ s').1) =ᶠ[𝓝 s] fun s' => f (K (σ + w * s')).1 := by
    filter_upwards [hev] with s' hs'
    rw [hs']
  rw [h1.deriv_eq]
  have h2 := deriv_comp_mul_left w (fun y => f (K (σ + y)).1) s
  rw [h2, deriv_comp_const_add (fun u => f (K u).1)]

/-- The velocity, in the chart, of the shadow of a curve which, near a parameter, runs along a
graph of the chart with constant speed. -/
theorem hasDerivAt_chart_conn (he : e.target = univ) {γ : ℝ → F × ℝ} {g zf : ℝ → ℝ}
    {s τ w g' : ℝ} (hg : HasDerivAt g g' (τ + w * s))
    (hev : ∀ᶠ s' in 𝓝 s, γ s' = thick e !₂[g (τ + w * s'), τ + w * s', zf (τ + w * s')]) :
    HasDerivAt (fun s' => e (γ s').1) (w • (!₂[g', 1] : EuclideanSpace ℝ (Fin 2))) s := by
  have h1 : (fun s' => e (γ s').1) =ᶠ[𝓝 s] fun s' =>
      (!₂[g (τ + w * s'), τ + w * s'] : EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hev] with s' hs'
    rw [hs']
    simp only [thick]
    simp
    exact e.right_inv (by rw [he]; exact mem_univ _)
  have haff : HasDerivAt (fun s' => τ + w * s') w s := by
    simpa using ((hasDerivAt_id s).const_mul w).const_add τ
  have hcomp : HasDerivAt (fun s' => g (τ + w * s')) (g' * w) s := hg.comp s haff
  have h2 := hasDerivAt_vec2 hcomp haff
  have h3 : (!₂[g' * w, w] : EuclideanSpace ℝ (Fin 2)) = w • !₂[g', 1] := by
    ext i
    fin_cases i <;> simp [mul_comm]
  rw [h3] at h2
  exact h2.congr_of_eventuallyEq h1

end Velocity

/-! ### The two connectors -/

section Conn

variable (P : Profile)

/-- The connectors lie between the two lines. -/
theorem connG_mem (i : Fin 2) (t : ℝ) : 0 ≤ connG P i t ∧ connG P i t ≤ 1 := by
  fin_cases i
  · exact P.κ_mem t
  · exact P.κ_mem (-t)

/-- On the middle line both connectors pass through the same point. -/
theorem connG_zero (i : Fin 2) : connG P i 0 = P.x₀ := by
  have h0 : P.κ 0 = P.x₀ := by
    rw [P.κ_of_abs_le (by rw [abs_zero]; have := P.c_pos; positivity)]
    ring
  fin_cases i
  · exact h0
  · show P.κ (-0) = P.x₀
    rw [neg_zero]
    exact h0

/-- The two connectors meet on the middle line only. -/
theorem eq_zero_of_connG_eq {i j : Fin 2} (hij : i ≠ j) {t : ℝ}
    (h : connG P i t = connG P j t) : t = 0 := by
  have key : P.κ t = P.κ (-t) → t = 0 := by
    intro h
    rcases lt_trichotomy t 0 with ht | ht | ht
    · have h1 := P.lt_κ ht
      have h2 := P.κ_lt (neg_pos.2 ht)
      linarith
    · exact ht
    · have h1 := P.κ_lt ht
      have h2 := P.lt_κ (neg_neg_of_pos ht)
      linarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact key h
  · exact key h.symm
  · exact absurd rfl hij

/-- Where a connector is further than the margin from the two lines it is straight. -/
theorem hasDerivAt_connG (i : Fin 2) {t : ℝ} (h1 : P.η < connG P i t)
    (h2 : connG P i t < 1 - P.η) : HasDerivAt (connG P i) (connSlope P i) t := by
  fin_cases i
  · exact P.hasDerivAt_κ h1 h2
  · have h3 : HasDerivAt (fun t => P.κ (-t)) (-P.Λ * -1) t :=
      (P.hasDerivAt_κ (t := -t) h1 h2).comp t (hasDerivAt_neg t)
    have h4 : -P.Λ * -1 = P.Λ := by ring
    rw [h4] at h3
    exact h3

/-- The connectors are differentiable. -/
theorem differentiableAt_connG (i : Fin 2) (t : ℝ) : DifferentiableAt ℝ (connG P i) t := by
  fin_cases i
  · exact (P.contDiff_κ.differentiable (by simp)) t
  · exact ((P.contDiff_κ.comp contDiff_neg).differentiable (by simp)) t

/-- The two connectors have different slopes. -/
theorem connSlope_ne {i j : Fin 2} (hij : i ≠ j) : connSlope P i ≠ connSlope P j := by
  have := P.Λ_pos
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · show -P.Λ ≠ P.Λ
    intro h
    linarith
  · show P.Λ ≠ -P.Λ
    intro h
    linarith
  · exact absurd rfl hij

/-- The slopes of the connectors have absolute value `Λ`. -/
theorem abs_connSlope (i : Fin 2) : |connSlope P i| = P.Λ := by
  have := P.Λ_pos
  fin_cases i
  · show |-P.Λ| = P.Λ
    rw [abs_neg, abs_of_pos this]
  · show |P.Λ| = P.Λ
    exact abs_of_pos this

end Conn

/-! ### Points of the stack with the same shadow -/

section Regular

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

omit [ChartedSpace H F] [IsManifold I ∞ F] in
/-- The shadow of a point of the chart of the thickened surface. -/
theorem thick_fst (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (a b c : ℝ) :
    (thick e !₂[a, b, c]).1 = e.symm !₂[a, b] := by
  simp [thick]

omit [ChartedSpace H F] [IsManifold I ∞ F] in
/-- The shadow of a point of a connector lies in the rectangle. -/
theorem conn_mem_rect (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (P : Profile)
    (i : Fin 2) {t : ℝ} (ht : |t| ≤ P.d) : e.symm !₂[connG P i t, t] ∈ rect e P.d :=
  ⟨_, ⟨by simpa using (connG_mem P i t).1, by simpa using (connG_mem P i t).2,
    by simpa using ht⟩, rfl⟩

/-- The curves of a subsystem of a system of curves with regular shadows have regular
shadows. -/
theorem isRegularOver_comp {n m : ℕ} {c : Fin n → ℝ → F × ℝ} {Q : Set F}
    (hreg : IsRegularOver o Prod.fst c Q) {f : Fin m → Fin n} (hf : Injective f) :
    IsRegularOver o Prod.fst (fun j => c (f j)) Q := by
  refine ⟨fun e₀ ψ₀ h₀ j s hQ hsrc => hreg.1 e₀ ψ₀ h₀ (f j) s hQ hsrc,
    fun e₀ ψ₀ h₀ j j' s s' hQ hsrc hsh hne =>
      hreg.2.1 e₀ ψ₀ h₀ (f j) (f j') s s' hQ hsrc hsh (fun h => hne ⟨hf h.1, h.2⟩),
    fun j j' j'' s s' s'' hQ h1 h2 => ?_⟩
  rcases hreg.2.2 (f j) (f j') (f j'') s s' s'' hQ h1 h2 with h | h | h
  · exact Or.inl ⟨hf h.1, h.2⟩
  · exact Or.inr (Or.inl ⟨hf h.1, h.2⟩)
  · exact Or.inr (Or.inr ⟨hf h.1, h.2⟩)

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- Two parameters of the arcs kept by the stack which differ by an integer are the same
parameter of the same arc. -/
theorem arcDom_eq {i j : Fin 2} {σ σ' : ℝ} (hσ : σ ∈ arcDom P sa sb i)
    (hσ' : σ' ∈ arcDom P sa sb j) (hk : ∃ k : ℤ, σ' = σ + k) : i = j ∧ σ' = σ := by
  obtain ⟨k, rfl⟩ := hk
  have hd := P.d_pos
  have h1 := hS.lt_sb
  have h2 := hS.lt_sa
  fin_cases i <;> fin_cases j
  · have hσ1 : σ ∈ Icc (sa + P.d) (sb - P.d) := hσ
    have hσ2 : σ + k ∈ Icc (sa + P.d) (sb - P.d) := hσ'
    have hk1 : (k : ℝ) < 1 := by linarith [hσ1.1, hσ2.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hσ1.2, hσ2.1]
    have hk0 : k = 0 := by
      have a1 : k < 1 := by exact_mod_cast hk1
      have a2 : -1 < k := by exact_mod_cast hk2
      omega
    subst hk0
    exact ⟨rfl, by simp⟩
  · exfalso
    have hσ1 : σ ∈ Icc (sa + P.d) (sb - P.d) := hσ
    have hσ2 : σ + k ∈ Icc (sb + P.d) (sa + 1 - P.d) := hσ'
    have hk1 : (k : ℝ) < 1 := by linarith [hσ1.1, hσ2.2]
    have hk2 : (0 : ℝ) < k := by linarith [hσ1.2, hσ2.1]
    have a1 : k < 1 := by exact_mod_cast hk1
    have a2 : 0 < k := by exact_mod_cast hk2
    omega
  · exfalso
    have hσ1 : σ ∈ Icc (sb + P.d) (sa + 1 - P.d) := hσ
    have hσ2 : σ + k ∈ Icc (sa + P.d) (sb - P.d) := hσ'
    have hk1 : (k : ℝ) < 0 := by linarith [hσ1.1, hσ2.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hσ1.2, hσ2.1]
    have a1 : k < 0 := by exact_mod_cast hk1
    have a2 : -1 < k := by exact_mod_cast hk2
    omega
  · have hσ1 : σ ∈ Icc (sb + P.d) (sa + 1 - P.d) := hσ
    have hσ2 : σ + k ∈ Icc (sb + P.d) (sa + 1 - P.d) := hσ'
    have hk1 : (k : ℝ) < 1 := by linarith [hσ1.1, hσ2.2]
    have hk2 : (-1 : ℝ) < k := by linarith [hσ1.2, hσ2.1]
    have hk0 : k = 0 := by
      have a1 : k < 1 := by exact_mod_cast hk1
      have a2 : -1 < k := by exact_mod_cast hk2
      omega
    subst hk0
    exact ⟨rfl, by simp⟩

/-- Two points of the arcs kept by the stack with the same shadow are the same point. -/
theorem arc_arc_eq {i j : Fin 2} {σ σ' : ℝ} (hσ : σ ∈ arcDom P sa sb i)
    (hσ' : σ' ∈ arcDom P sa sb j) (hsh : (K σ).1 = (K σ').1) :
    ((K σ).1, level i) = ((K σ').1, level j) := by
  obtain ⟨hij, huu⟩ := hS.arcDom_eq hσ hσ' (hS.eq_add_intCast hsh)
  rw [huu, hij]

/-- Two points of the connectors with the same shadow are the same point, or the point in which
the two connectors cross, on the middle line. -/
theorem conn_conn_eq {i j : Fin 2} {t t' : ℝ}
    (hsh : e.symm !₂[connG P i t, t] = e.symm !₂[connG P j t', t']) :
    thick e !₂[connG P i t, t, connZ P i t] = thick e !₂[connG P j t', t', connZ P j t'] ∨
      (i ≠ j ∧ t = 0 ∧ t' = 0) := by
  obtain ⟨hg, htt⟩ := eq_of_symm_eq hS.chart.target_eq hsh
  subst htt
  by_cases hij : i = j
  · subst hij
    exact Or.inl rfl
  · exact Or.inr ⟨hij, eq_zero_of_connG_eq P hij hg, eq_zero_of_connG_eq P hij hg⟩

/-- The shadow of the curve `K` does not pass through the point in which the two connectors
cross. -/
theorem fst_ne_cross (σ : ℝ) : (K σ).1 ≠ e.symm !₂[P.x₀, 0] := by
  intro hK
  have hc := P.c_pos
  have hΛ := P.Λ_pos
  have hd := P.d_pos
  have hη := P.η_pos
  rcases hS.cases_of_fst_eq (s := σ) (ξ := P.x₀) (t := 0) (by rw [abs_zero]; positivity)
    (by linarith [P.η_lt]) (by linarith [P.lt_η]) hK with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, -, r, hr⟩
  · linarith [P.η_lt]
  · linarith [P.lt_η]
  · have hgap := hS.gap r 0 (by rw [abs_zero]; positivity)
    rw [← hr, sub_self, abs_zero] at hgap
    nlinarith

/-- A point of an arc kept by the stack and a point of a connector with the same shadow are the
same point, or the connector crosses there a strand of `K` between the two lines. -/
theorem arc_conn_cases (i j : Fin 2) {σ t : ℝ} (hσ : σ ∈ arcDom P sa sb i) (ht : |t| ≤ P.d)
    (heq : (K σ).1 = e.symm !₂[connG P j t, t]) :
    ((K σ).1, level i) = thick e !₂[connG P j t, t, connZ P j t] ∨
      (0 < connG P j t ∧ connG P j t < 1 ∧ ∃ r, connG P j t = h r t) := by
  have hd := P.d_pos
  have h01 := connG_mem P j t
  have hκ1 : P.κ (-P.d) = 1 := P.κ_of_le (by linarith)
  have hκ0 : P.κ P.d = 0 := P.κ_of_ge (by linarith)
  have hχ1 : P.χ (-P.d) = 0 := P.χ_of_le_abs (by rw [abs_neg, abs_of_pos hd]; linarith)
  have hχ0 : P.χ P.d = 0 := P.χ_of_le_abs (by rw [abs_of_pos hd]; linarith)
  have hd2 : |P.d| < 2 * P.d := by rw [abs_of_pos hd]; linarith
  have hd2' : |-P.d| < 2 * P.d := by rw [abs_neg, abs_of_pos hd]; linarith
  fin_cases i
  · rcases hS.cases_upper hσ ht h01.1 h01.2 heq with ⟨h0, ht', hσ'⟩ | ⟨h1, ht', hσ'⟩ | hmid
    · subst ht'
      fin_cases j
      · left
        show ((K σ).1, (2 : ℝ)) = thick e !₂[P.κ P.d, P.d, 2 - P.χ P.d]
        rw [hκ0, hχ0, hS.thick_zero hd2, hσ', sub_zero]
      · exfalso
        have h0' : P.κ (-P.d) = 0 := h0
        rw [hκ1] at h0'
        exact one_ne_zero h0'
    · subst ht'
      fin_cases j
      · left
        show ((K σ).1, (2 : ℝ)) = thick e !₂[P.κ (-P.d), -P.d, 2 - P.χ (-P.d)]
        rw [hκ1, hχ1, hS.thick_one hd2', hσ', sub_zero, sub_eq_add_neg]
      · exfalso
        have h1' : P.κ (- -P.d) = 1 := h1
        rw [neg_neg, hκ0] at h1'
        exact zero_ne_one h1'
    · exact Or.inr hmid
  · rcases hS.cases_lower hσ ht h01.1 h01.2 heq with ⟨h0, ht', hσ'⟩ | ⟨h1, ht', hσ'⟩ | hmid
    · subst ht'
      fin_cases j
      · exfalso
        have h0' : P.κ (-P.d) = 0 := h0
        rw [hκ1] at h0'
        exact one_ne_zero h0'
      · left
        show ((K σ).1, (-2 : ℝ)) = thick e !₂[P.κ (- -P.d), -P.d, -(2 - P.χ (-P.d))]
        rw [neg_neg, hκ0, hχ1, hS.thick_zero hd2', hσ', sub_zero]
        have hper := hS.periodic (sa + -P.d) 1
        rw [← hper]
        congr 3
        push_cast
        ring
    · subst ht'
      fin_cases j
      · exfalso
        have h1' : P.κ P.d = 1 := h1
        rw [hκ0] at h1'
        exact zero_ne_one h1'
      · left
        show ((K σ).1, (-2 : ℝ)) = thick e !₂[P.κ (-P.d), P.d, -(2 - P.χ P.d)]
        rw [hκ1, hχ0, hS.thick_one hd2, hσ', sub_zero]
    · exact Or.inr hmid

/-- A point of an arc kept by the stack whose shadow lies strictly inside the height of the
rectangle, between the two lines or on them, lies over one of the graphs. -/
theorem arc_cases (i : Fin 2) {σ ξ t : ℝ} (hσ : σ ∈ arcDom P sa sb i) (ht : |t| < P.d)
    (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) (hs : (K σ).1 = e.symm !₂[ξ, t]) :
    0 < ξ ∧ ξ < 1 ∧ ∃ r, ξ = h r t := by
  have ht' := abs_lt.1 ht
  fin_cases i
  · rcases hS.cases_upper hσ ht.le h0 h1 hs with ⟨-, h, -⟩ | ⟨-, h, -⟩ | hmid
    · linarith [ht'.2]
    · linarith [ht'.1]
    · exact hmid
  · rcases hS.cases_lower hσ ht.le h0 h1 hs with ⟨-, h, -⟩ | ⟨-, h, -⟩ | hmid
    · linarith [ht'.1]
    · linarith [ht'.2]
    · exact hmid

/-- **The curve `K` along a graph.**  At a parameter at which the shadow of `K` lies on one of
the graphs between the two lines, its velocity in the chart is a nonzero multiple of the tangent
vector of the graph. -/
theorem hasDerivAt_chart_of_mem_graph [Finite ι] {s₀ t₀ : ℝ} {r : ι} (ht₀ : |t₀| ≤ P.d)
    (hs₀ : (K s₀).1 = e.symm !₂[h r t₀, t₀]) :
    ∃ μ : ℝ, μ ≠ 0 ∧ HasDerivAt (fun u => e (K u).1)
      (μ • (!₂[deriv (h r) t₀, 1] : EuclideanSpace ℝ (Fin 2))) s₀ := by
  have hd := P.d_pos
  have he := hS.chart.target_eq
  have ht₀' : |t₀| < 2 * P.d := by linarith
  have hsrc : (K s₀).1 ∈ e.source := by
    rw [hs₀]
    exact e.map_target (by rw [he]; exact mem_univ _)
  have hne : deriv (fun u => e (K u).1) s₀ ≠ 0 :=
    hS.regular.1 e (thick e) hS.chart 0 s₀ (mem_univ _) hsrc
  have hdiff : DifferentiableAt ℝ (fun u => e (K u).1) s₀ :=
    differentiableAt_of_deriv_ne_zero hne
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun u => e (K u).1 with hf
  have hf0 : f s₀ = !₂[h r t₀, t₀] := by
    show e (K s₀).1 = _
    rw [hs₀]
    exact e.right_inv (by rw [he]; exact mem_univ _)
  have hf00 : f s₀ 0 = h r t₀ := by rw [hf0]; simp
  have hf01 : f s₀ 1 = t₀ := by rw [hf0]; simp
  have hξ : HasDerivAt (fun u => f u 0) (deriv f s₀ 0) s₀ :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      s₀ hdiff.hasDerivAt
  have hτ : HasDerivAt (fun u => f u 1) (deriv f s₀ 1) s₀ :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      s₀ hdiff.hasDerivAt
  have hmem := hS.mem r t₀ ht₀
  have hKcont : ContinuousAt (fun u => (K u).1) s₀ :=
    (continuous_fst.comp (hS.core.1 0).continuous).continuousAt
  have hev_src : ∀ᶠ u in 𝓝 s₀, (K u).1 ∈ e.source :=
    hKcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
  have hev_t : ∀ᶠ u in 𝓝 s₀, |f u 1| < 2 * P.d :=
    (hτ.continuousAt.abs).eventually_lt continuousAt_const (by rw [hf01]; exact ht₀')
  have hev_0 : ∀ᶠ u in 𝓝 s₀, 0 < f u 0 :=
    continuousAt_const.eventually_lt hξ.continuousAt
      (by rw [hf00]; linarith [hmem.1, P.η_pos])
  have hev_1 : ∀ᶠ u in 𝓝 s₀, f u 0 < 1 :=
    hξ.continuousAt.eventually_lt continuousAt_const
      (by rw [hf00]; linarith [hmem.2, P.η_pos])
  have hev_all : ∀ᶠ u in 𝓝 s₀, ∀ r', r' ≠ r → f u 0 ≠ h r' (f u 1) := by
    rw [eventually_all]
    intro r'
    by_cases hr' : r' = r
    · exact Eventually.of_forall fun u hu => absurd hr' hu
    · have hc1 : ContinuousAt (fun u => f u 0 - h r' (f u 1)) s₀ := by
        refine hξ.continuousAt.sub ?_
        have hc2 : ContinuousAt (h r') (f s₀ 1) := by
          rw [hf01]
          exact (hS.differentiable r' t₀ ht₀').continuousAt
        exact ContinuousAt.comp (g := h r') (f := fun u => f u 1) hc2 hτ.continuousAt
      have h0 : f s₀ 0 - h r' (f s₀ 1) ≠ 0 := by
        rw [hf00, hf01]
        intro h'
        exact hr' (hS.disjoint r r' t₀ ht₀' (sub_eq_zero.1 h')).symm
      filter_upwards [hc1.eventually_ne h0] with u hu _ h'
      exact hu (sub_eq_zero.2 h')
  have hev : (fun u => f u 0) =ᶠ[𝓝 s₀] fun u => h r (f u 1) := by
    filter_upwards [hev_src, hev_t, hev_0, hev_1, hev_all] with u h1 h2 h3 h4 h5
    have hKu : (K u).1 = e.symm !₂[f u 0, f u 1] := by
      have h6 : (!₂[f u 0, f u 1] : EuclideanSpace ℝ (Fin 2)) = f u := by
        ext i
        fin_cases i <;> simp
      rw [h6]
      exact (e.left_inv h1).symm
    obtain ⟨r', hr'⟩ := hS.mid u _ _ h2 h3 h4 hKu
    by_cases hrr : r' = r
    · rw [hr', hrr]
    · exact absurd hr' (h5 r' hrr)
  have hh : HasDerivAt (h r) (deriv (h r) t₀) (f s₀ 1) := by
    rw [hf01]
    exact (hS.differentiable r t₀ ht₀').hasDerivAt
  have hcomp : HasDerivAt (fun u => h r (f u 1)) (deriv (h r) t₀ * deriv f s₀ 1) s₀ :=
    hh.comp s₀ hτ
  have hξ' : deriv f s₀ 0 = deriv (h r) t₀ * deriv f s₀ 1 :=
    hξ.unique (hcomp.congr_of_eventuallyEq hev)
  have hvec : deriv f s₀ = deriv f s₀ 1 • (!₂[deriv (h r) t₀, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp [hξ', mul_comm]
    · simp
  refine ⟨deriv f s₀ 1, fun h0 => hne ?_, ?_⟩
  · rw [hvec, h0, zero_smul]
  · rw [← hvec]
    exact hdiff.hasDerivAt

/-- **An arc and a connector with the same shadow.**  Where the curve of the stack through a
first parameter runs along its arc of `K` and the curve through a second parameter along its
connector, and the two points have the same shadow without being the same point, the connector
crosses a strand of `K` between the two lines, off the middle line, and the two velocities of
the shadows in the chart have different slopes. -/
theorem pair_arc_conn [Finite ι] {i j : Fin 2} {s s' σ w τ w' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (hσ : σ + w * s ∈ arcDom P sa sb i)
    (hev : ∀ᶠ r in 𝓝 s, stack K e P sa sb i r = ((K (σ + w * r)).1, level i))
    (hτ : |τ + w' * s'| ≤ P.d)
    (hev' : ∀ᶠ r in 𝓝 s', stack K e P sa sb j r =
      thick e !₂[connG P j (τ + w' * r), τ + w' * r, connZ P j (τ + w' * r)])
    (hsh : (stack K e P sa sb i s).1 = (stack K e P sa sb j s').1)
    (hne : stack K e P sa sb i s ≠ stack K e P sa sb j s') :
    ∃ a b x₁ x₂ ξ t : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ x₁ ≠ x₂ ∧
      deriv (fun r => e (stack K e P sa sb i r).1) s =
        a • (!₂[x₁, 1] : EuclideanSpace ℝ (Fin 2)) ∧
      deriv (fun r => e (stack K e P sa sb j r).1) s' =
        b • (!₂[x₂, 1] : EuclideanSpace ℝ (Fin 2)) ∧
      (stack K e P sa sb i s).1 = e.symm !₂[ξ, t] ∧ 0 < ξ ∧ ξ < 1 ∧ |t| ≤ P.d ∧ t ≠ 0 := by
  have he := hS.chart.target_eq
  have hx : stack K e P sa sb i s = ((K (σ + w * s)).1, level i) := hev.self_of_nhds
  have hx' : stack K e P sa sb j s' = thick e !₂[connG P j (τ + w' * s'), τ + w' * s',
      connZ P j (τ + w' * s')] := hev'.self_of_nhds
  have hKu : (K (σ + w * s)).1 = e.symm !₂[connG P j (τ + w' * s'), τ + w' * s'] := by
    have h1 := hsh
    rw [hx, hx', thick_fst] at h1
    exact h1
  rcases hS.arc_conn_cases i j hσ hτ hKu with hsame | ⟨h0, h1, r, hr⟩
  · exact absurd (by rw [hx, hx', hsame]) hne
  · have hmem := hS.mem r _ hτ
    have ht0 : τ + w' * s' ≠ 0 := by
      intro h0'
      rw [h0', connG_zero] at hKu
      exact hS.fst_ne_cross _ hKu
    obtain ⟨μ, hμ, hderiv⟩ := hS.hasDerivAt_chart_of_mem_graph (r := r) hτ (by rw [hKu, hr])
    have hconn : HasDerivAt (connG P j) (connSlope P j) (τ + w' * s') :=
      hasDerivAt_connG P j (by rw [hr]; exact hmem.1) (by rw [hr]; exact hmem.2)
    have hslope : deriv (h r) (τ + w' * s') ≠ connSlope P j := by
      intro h'
      have h2 := hS.slope r _ hτ
      rw [h', abs_connSlope] at h2
      exact lt_irrefl _ h2
    refine ⟨w * μ, w', deriv (h r) (τ + w' * s'), connSlope P j, connG P j (τ + w' * s'),
      τ + w' * s', mul_ne_zero hw.ne' hμ, hw'.ne', hslope, ?_, ?_, ?_, h0, h1, hτ, ht0⟩
    · rw [deriv_comp_arc (fun y => e y) hev, hderiv.deriv, smul_smul]
    · exact (hasDerivAt_chart_conn he hconn hev').deriv
    · rw [hx]
      exact hKu

/-- **Two points of the stack with the same shadow.**  If two different points of the stack have
the same shadow, the velocities of the shadows in the chart are linearly independent there, and
either the two points lie on the two connectors, over their crossing on the middle line, or
their shadow lies between the two lines, off the middle line. -/
theorem pair [Finite ι] {i j : Fin 2} {s s' : ℝ}
    (hsh : (stack K e P sa sb i s).1 = (stack K e P sa sb j s').1)
    (hne : stack K e P sa sb i s ≠ stack K e P sa sb j s') :
    LinearIndependent ℝ ![deriv (fun r => e (stack K e P sa sb i r).1) s,
        deriv (fun r => e (stack K e P sa sb j r).1) s'] ∧
      ((i ≠ j ∧ (stack K e P sa sb i s).1 = e.symm !₂[P.x₀, 0]) ∨
        ∃ ξ t, (stack K e P sa sb i s).1 = e.symm !₂[ξ, t] ∧ 0 < ξ ∧ ξ < 1 ∧ |t| ≤ P.d ∧
          t ≠ 0) := by
  have he := hS.chart.target_eq
  rcases hS.stack_cases i s with ⟨σ, w, hw, hσ, hev⟩ | ⟨τ, w, hw, hτ, hev⟩ <;>
    rcases hS.stack_cases j s' with ⟨σ', w', hw', hσ', hev'⟩ | ⟨τ', w', hw', hτ', hev'⟩
  · -- two arcs
    exfalso
    have hx := hev.self_of_nhds
    have hx' := hev'.self_of_nhds
    have h1 : (K (σ + w * s)).1 = (K (σ' + w' * s')).1 := by
      have h2 := hsh
      rw [hx, hx'] at h2
      exact h2
    apply hne
    rw [hx, hx']
    exact hS.arc_arc_eq hσ hσ' h1
  · -- an arc and a connector
    obtain ⟨a, b, x₁, x₂, ξ, t, ha, hb, hx, hd1, hd2, hsh', h0, h1, ht, ht0⟩ :=
      hS.pair_arc_conn hw hw' hσ hev hτ' hev' hsh hne
    refine ⟨?_, Or.inr ⟨ξ, t, hsh', h0, h1, ht, ht0⟩⟩
    rw [hd1, hd2]
    exact linearIndependent_pair_of_ne ha hb hx
  · -- a connector and an arc
    obtain ⟨a, b, x₁, x₂, ξ, t, ha, hb, hx, hd1, hd2, hsh', h0, h1, ht, ht0⟩ :=
      hS.pair_arc_conn hw' hw hσ' hev' hτ hev hsh.symm hne.symm
    refine ⟨?_, Or.inr ⟨ξ, t, hsh.trans hsh', h0, h1, ht, ht0⟩⟩
    rw [hd1, hd2]
    exact linearIndependent_pair_of_ne hb ha hx.symm
  · -- two connectors
    have hx : stack K e P sa sb i s = thick e !₂[connG P i (τ + w * s), τ + w * s,
        connZ P i (τ + w * s)] := hev.self_of_nhds
    have hx' : stack K e P sa sb j s' = thick e !₂[connG P j (τ' + w' * s'), τ' + w' * s',
        connZ P j (τ' + w' * s')] := hev'.self_of_nhds
    have h1 : e.symm !₂[connG P i (τ + w * s), τ + w * s] =
        e.symm !₂[connG P j (τ' + w' * s'), τ' + w' * s'] := by
      have h2 := hsh
      rw [hx, hx', thick_fst, thick_fst] at h2
      exact h2
    rcases hS.conn_conn_eq h1 with hsame | ⟨hij, ht0, ht0'⟩
    · exact absurd (by rw [hx, hx', hsame]) hne
    · have hd1 : HasDerivAt (connG P i) (connSlope P i) (τ + w * s) :=
        hasDerivAt_connG P i (by rw [ht0, connG_zero]; exact P.η_lt)
          (by rw [ht0, connG_zero]; exact P.lt_η)
      have hd2 : HasDerivAt (connG P j) (connSlope P j) (τ' + w' * s') :=
        hasDerivAt_connG P j (by rw [ht0', connG_zero]; exact P.η_lt)
          (by rw [ht0', connG_zero]; exact P.lt_η)
      refine ⟨?_, Or.inl ⟨hij, ?_⟩⟩
      · rw [(hasDerivAt_chart_conn he hd1 hev).deriv, (hasDerivAt_chart_conn he hd2 hev').deriv]
        exact linearIndependent_pair_of_ne hw.ne' hw'.ne' (connSlope_ne P hij)
      · rw [hx, thick_fst, ht0, connG_zero]

/-- **No triple points.**  Of three points of the stack with the same shadow, two are the same
point. -/
theorem triple {i j k : Fin 2} {s s' s'' : ℝ}
    (h1 : (stack K e P sa sb i s).1 = (stack K e P sa sb j s').1)
    (h2 : (stack K e P sa sb j s').1 = (stack K e P sa sb k s'').1) :
    stack K e P sa sb i s = stack K e P sa sb j s' ∨
      stack K e P sa sb j s' = stack K e P sa sb k s'' ∨
      stack K e P sa sb i s = stack K e P sa sb k s'' := by
  rcases (hS.mem_range_stack_iff i _).1 ⟨s, rfl⟩ with ⟨σ, hσ, hx⟩ | ⟨t, ht, hx⟩ <;>
  rcases (hS.mem_range_stack_iff j _).1 ⟨s', rfl⟩ with ⟨σ', hσ', hx'⟩ | ⟨t', ht', hx'⟩ <;>
  rcases (hS.mem_range_stack_iff k _).1 ⟨s'', rfl⟩ with ⟨σ'', hσ'', hx''⟩ | ⟨t'', ht'', hx''⟩ <;>
  rw [hx, hx'] at h1 <;> rw [hx', hx''] at h2 <;> rw [hx, hx', hx'']
  · exact Or.inl (hS.arc_arc_eq hσ hσ' h1)
  · exact Or.inl (hS.arc_arc_eq hσ hσ' h1)
  · exact Or.inr (Or.inr (hS.arc_arc_eq hσ hσ'' (h1.trans h2)))
  · rw [thick_fst] at h1
    rw [thick_fst, thick_fst] at h2
    rcases hS.conn_conn_eq h2 with hsame | ⟨-, ht0, -⟩
    · exact Or.inr (Or.inl hsame)
    · rw [ht0, connG_zero] at h1
      exact absurd h1 (hS.fst_ne_cross σ)
  · exact Or.inr (Or.inl (hS.arc_arc_eq hσ' hσ'' h2))
  · rw [thick_fst] at h1 h2
    rcases hS.conn_conn_eq (h1.trans h2) with hsame | ⟨-, ht0, -⟩
    · exact Or.inr (Or.inr hsame)
    · rw [ht0, connG_zero] at h1
      exact absurd h1.symm (hS.fst_ne_cross σ')
  · rw [thick_fst, thick_fst] at h1
    rw [thick_fst] at h2
    rcases hS.conn_conn_eq h1 with hsame | ⟨-, -, ht0⟩
    · exact Or.inl hsame
    · rw [ht0, connG_zero] at h2
      exact absurd h2.symm (hS.fst_ne_cross σ'')
  · rw [thick_fst, thick_fst] at h1 h2
    rcases hS.conn_conn_eq h1 with hsame | ⟨hij, -, -⟩
    · exact Or.inl hsame
    · rcases hS.conn_conn_eq h2 with hsame | ⟨hjk, -, -⟩
      · exact Or.inr (Or.inl hsame)
      · rcases hS.conn_conn_eq (h1.trans h2) with hsame | ⟨hik, -, -⟩
        · exact Or.inr (Or.inr hsame)
        · exfalso
          have hi := i.isLt
          have hj := j.isLt
          have hk := k.isLt
          have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
          have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
          have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
          omega

/-- **The shadows of the stack are regular.** -/
theorem isRegularOver_stack [Finite ι] :
    IsRegularOver o Prod.fst (stack K e P sa sb) univ := by
  have hc := hS.isCoreSystem_stack
  have he := hS.chart.target_eq
  refine isRegularOver_of_exists_isFibreChart hc (fun i s _ => ?_)
    (fun i j s s' _ hsh hne => ?_) (fun i j k s s' s'' _ h1 h2 => ?_)
  · rcases hS.stack_cases i s with ⟨σ, w, hw, hσ, hev⟩ | ⟨τ, w, hw, hτ, hev⟩
    · have hx := hev.self_of_nhds
      obtain ⟨e₀, ψ₀, h₀, hsrc⟩ := hS.fibred (K (σ + w * s)) (hS.core.2.2.2.2 0 _)
      refine ⟨e₀, ψ₀, h₀, by rw [hx]; exact hsrc, ?_⟩
      show deriv (fun r => e₀ (stack K e P sa sb i r).1) s ≠ 0
      rw [deriv_comp_arc (fun y => e₀ y) hev]
      exact smul_ne_zero hw.ne' (hS.regular.1 e₀ ψ₀ h₀ 0 _ (mem_univ _) hsrc)
    · have hx := hev.self_of_nhds
      refine ⟨e, thick e, hS.chart, ?_, ?_⟩
      · rw [hx]
        exact e.map_target (by rw [he]; exact mem_univ _)
      · show deriv (fun r => e (stack K e P sa sb i r).1) s ≠ 0
        rw [(hasDerivAt_chart_conn he (differentiableAt_connG P i _).hasDerivAt hev).deriv]
        intro h0
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
        simp at h1
        exact hw.ne' h1
  · have hne' : stack K e P sa sb i s ≠ stack K e P sa sb j s' :=
      fun h => hne (hc.2.2.2.1 _ _ _ _ h)
    obtain ⟨hli, hpos⟩ := hS.pair hsh hne'
    refine ⟨e, thick e, hS.chart, ?_, hli⟩
    rcases hpos with ⟨-, hx⟩ | ⟨ξ, t, hx, -⟩
    · rw [show Prod.fst (stack K e P sa sb i s) = _ from hx]
      exact e.map_target (by rw [he]; exact mem_univ _)
    · rw [show Prod.fst (stack K e P sa sb i s) = _ from hx]
      exact e.map_target (by rw [he]; exact mem_univ _)
  · rcases hS.triple h1 h2 with h | h | h
    · exact Or.inl (hc.2.2.2.1 _ _ _ _ h)
    · exact Or.inr (Or.inl (hc.2.2.2.1 _ _ _ _ h))
    · exact Or.inr (Or.inr (hc.2.2.2.1 _ _ _ _ h))

/-- The shadows of each of the two curves of the stack are regular. -/
theorem isRegularOver_single [Finite ι] (i : Fin 2) :
    IsRegularOver o Prod.fst (fun _ : Fin 1 => stack K e P sa sb i) univ :=
  isRegularOver_comp hS.isRegularOver_stack (f := fun _ : Fin 1 => i)
    fun a b _ => Subsingleton.elim a b

/-- **The crossings of the stack**: the crossing of the two connectors on the middle line, and
points between the two lines off the middle line. -/
theorem crossingSet_stack [Finite ι] {y : F}
    (hy : y ∈ crossingSet Prod.fst (stack K e P sa sb)) :
    y = e.symm !₂[P.x₀, 0] ∨
      ∃ ξ t, y = e.symm !₂[ξ, t] ∧ 0 < ξ ∧ ξ < 1 ∧ |t| ≤ P.d ∧ t ≠ 0 := by
  obtain ⟨i, j, s, s', hi, hj, hne⟩ := hy
  have hne' : stack K e P sa sb i s ≠ stack K e P sa sb j s' :=
    fun h => hne (hS.isCoreSystem_stack.2.2.2.1 _ _ _ _ h)
  obtain ⟨-, hpos⟩ := hS.pair (hi.trans hj.symm) hne'
  rcases hpos with ⟨-, hx⟩ | ⟨ξ, t, hx, h⟩
  · exact Or.inl (hi.symm.trans hx)
  · exact Or.inr ⟨ξ, t, hi.symm.trans hx, h⟩

/-- The crossings of each of the two curves of the stack lie between the two lines, off the
middle line. -/
theorem crossingSet_single [Finite ι] (i : Fin 2) {y : F}
    (hy : y ∈ crossingSet Prod.fst (fun _ : Fin 1 => stack K e P sa sb i)) :
    ∃ ξ t, y = e.symm !₂[ξ, t] ∧ 0 < ξ ∧ ξ < 1 ∧ |t| ≤ P.d ∧ t ≠ 0 := by
  obtain ⟨a, b, s, s', hi, hj, hne⟩ := hy
  have hne' : stack K e P sa sb i s ≠ stack K e P sa sb i s' := fun h =>
    hne ⟨Subsingleton.elim a b, (hS.isCoreSystem_stack.2.2.2.1 _ _ _ _ h).2⟩
  obtain ⟨-, hpos⟩ := hS.pair (hi.trans hj.symm) hne'
  rcases hpos with ⟨hii, -⟩ | ⟨ξ, t, hx, h⟩
  · exact absurd rfl hii
  · exact ⟨ξ, t, hi.symm.trans hx, h⟩

/-- **The stack crosses the middle line transversally**: where the shadow of a curve of the stack
lies on the middle line of the rectangle, its second coordinate in the chart has nonzero
derivative. -/
theorem transverse_stack [Finite ι] (i : Fin 2) {s ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1)
    (hx : (stack K e P sa sb i s).1 = e.symm !₂[ξ, 0]) :
    deriv (fun r => e (stack K e P sa sb i r).1 1) s ≠ 0 := by
  have he := hS.chart.target_eq
  have hd := P.d_pos
  rcases hS.stack_cases i s with ⟨σ, w, hw, hσ, hev⟩ | ⟨τ, w, hw, hτ, hev⟩
  · have hK : (K (σ + w * s)).1 = e.symm !₂[ξ, 0] := by
      rw [← hx, hev.self_of_nhds]
    obtain ⟨-, -, r, hr⟩ := hS.arc_cases i hσ (by rw [abs_zero]; exact hd) h0 h1 hK
    obtain ⟨μ, hμ, hderiv⟩ := hS.hasDerivAt_chart_of_mem_graph (r := r) (t₀ := 0)
      (by rw [abs_zero]; exact hd.le) (by rw [hK, hr])
    have h2 : HasDerivAt (fun u => e (K u).1 1)
        ((μ • (!₂[deriv (h r) 0, 1] : EuclideanSpace ℝ (Fin 2))) 1) (σ + w * s) :=
      (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ hderiv
    have h3 : (μ • (!₂[deriv (h r) 0, 1] : EuclideanSpace ℝ (Fin 2))) 1 = μ := by simp
    rw [h3] at h2
    rw [deriv_comp_arc (fun y => e y 1) hev, h2.deriv]
    exact smul_ne_zero hw.ne' hμ
  · have h2 := hasDerivAt_chart_conn he (differentiableAt_connG P i _).hasDerivAt hev
    have h3 : HasDerivAt (fun r => e (stack K e P sa sb i r).1 1)
        ((w • (!₂[deriv (connG P i) (τ + w * s), 1] : EuclideanSpace ℝ (Fin 2))) 1) s :=
      (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _ h2
    have h4 : (w • (!₂[deriv (connG P i) (τ + w * s), 1] : EuclideanSpace ℝ (Fin 2))) 1 = w := by
      simp
    rw [h4] at h3
    rw [h3.deriv]
    exact hw.ne'

/-- Off the rectangle the shadow of the stack lies on the shadow of `K`. -/
theorem shadow_stack (i : Fin 2) {s : ℝ} (hx : (stack K e P sa sb i s).1 ∉ rect e P.d) :
    ∃ s', (K s').1 = (stack K e P sa sb i s).1 := by
  rcases hS.stack_cases i s with ⟨σ, w, hw, hσ, hev⟩ | ⟨τ, w, hw, hτ, hev⟩
  · exact ⟨σ + w * s, by rw [hev.self_of_nhds]⟩
  · exfalso
    apply hx
    rw [hev.self_of_nhds, thick_fst]
    exact conn_mem_rect e P i hτ

/-- Off the rectangle a function on the surface with nonzero derivative along `K` has nonzero
derivative along the stack. -/
theorem transfer_stack (i : Fin 2) (f : F → ℝ) {s : ℝ}
    (hx : (stack K e P sa sb i s).1 ∉ rect e P.d)
    (hf : ∀ s', (K s').1 = (stack K e P sa sb i s).1 → deriv (fun r => f (K r).1) s' ≠ 0) :
    deriv (fun r => f (stack K e P sa sb i r).1) s ≠ 0 := by
  rcases hS.stack_cases i s with ⟨σ, w, hw, hσ, hev⟩ | ⟨τ, w, hw, hτ, hev⟩
  · rw [deriv_comp_arc f hev]
    exact smul_ne_zero hw.ne' (hf _ (by rw [hev.self_of_nhds]))
  · exfalso
    apply hx
    rw [hev.self_of_nhds, thick_fst]
    exact conn_mem_rect e P i hτ

end Setup

end Regular

end Skein.StripSwap
