/-
The moving cable of a sweep misses the junction points of the legs.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.SweepSystem
import Canon.Lemmas.RibbonGraph.TailIndep.StaticCurves
import Canon.Lemmas.RibbonGraph.TailIndep.RuledSqueeze

/-!
# The junction points in a sweep

The junction points of a ribbon diagram are the ends of its ribbons on the coupons: the points
`D.legPath ℓ 0` at which the legs are attached. During a sweep of the core of a ruled tail of a
clear system of tails, the lower parts of the continuations of the legs of the coupon do not
pass through a junction point, once the rows are shortened enough: outside the heights at which
the cores move they stay in the band of the tail, and at these heights no core of the sweep
passes through a junction point, because a generic sweep has no event at an end of a ribbon.

* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_pos_forall_le_norm_sub`: the cores of a generic
  sweep keep a positive distance from the junction points at the heights at which they move.
* `RibbonGraphB.Diagram.TailSystem.Sweep.exists_forall_ne_legPath`: the lower parts of the
  continuations of the legs of the coupon miss the junction points at all times of the sweep,
  for all small squeeze factors.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D : Diagram A B}

namespace TailSystem

namespace Sweep

variable {τ : D.TailSystem} {c : Fin D.graph.coupons} (S : τ.Sweep c)

/-- The cores of a sweep at the times outside `[0, 1]` are those of the times `0` and `1`. -/
theorem A_eq_clamp (s z : ℝ) : S.A (s, z) = S.A (max 0 (min s 1), z) := by
  rcases le_total s 0 with h0 | h0
  · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0, S.eq_of_nonpos (s, z) h0,
      S.eq_of_nonpos (0, z) le_rfl]
  · rcases le_total s 1 with h1 | h1
    · rw [min_eq_left h1, max_eq_right h0]
    · rw [min_eq_right h1, max_eq_right zero_le_one, S.eq_of_one_le (s, z) h1,
        S.eq_of_one_le (1, z) le_rfl]

/-- **The cores of a generic sweep stay away from the junction points.** If a sweep is generic
with respect to the static curves, its cores keep a positive distance, at all times, from
every junction point at a height at which the cores move: an event at a junction point would
be an event at an end of a ribbon. -/
theorem exists_pos_forall_le_norm_sub
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁)) :
    ∃ g > 0, ∀ (ℓ : D.graph.Leg) (s : ℝ), (D.legPath ℓ 0).2.2 ∈ Icc S.b S.z₀ →
      g ≤ ‖((D.legPath ℓ 0).1, (D.legPath ℓ 0).2.1) - S.A (s, (D.legPath ℓ 0).2.2)‖ := by
  have key : ∀ ℓ : D.graph.Leg, ∃ g > 0, ∀ s : ℝ, (D.legPath ℓ 0).2.2 ∈ Icc S.b S.z₀ →
      g ≤ ‖((D.legPath ℓ 0).1, (D.legPath ℓ 0).2.1) - S.A (s, (D.legPath ℓ 0).2.2)‖ := by
    intro ℓ
    by_cases hh : (D.legPath ℓ 0).2.2 ∈ Icc S.b S.z₀
    · have hcont : Continuous fun s : ℝ =>
          ‖((D.legPath ℓ 0).1, (D.legPath ℓ 0).2.1) - S.A (s, (D.legPath ℓ 0).2.2)‖ :=
        (continuous_const.sub (S.contDiff.continuous.comp
          (continuous_id.prodMk continuous_const))).norm
      obtain ⟨s₀, -, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
        ⟨0, left_mem_Icc.2 zero_le_one⟩ hcont.continuousOn
      have hpos : 0 < ‖((D.legPath ℓ 0).1, (D.legPath ℓ 0).2.1) -
          S.A (s₀, (D.legPath ℓ 0).2.2)‖ := by
        rw [norm_pos_iff]
        intro h0
        -- an event at an end of the ribbon of the leg
        have hev : S.IsEvent τ.staticCurve (τ.staticEnd c S.z₁) (.inl (D.graph.legEnd ℓ).1)
            (s₀, level (D.graph.legEnd ℓ).2) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [staticEnd_inl]
            exact level_mem_Icc _
          · have e : τ.staticCurve (.inl (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
                D.legPath ℓ 0 := by
              simp [legPath]
            simp only [e]
            exact hh
          · have e : τ.staticCurve (.inl (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
                D.legPath ℓ 0 := by
              simp [legPath]
            simp only [gap, e]
            exact h0
        have hmem := hgen.parameter_mem _ _ hev
        rw [staticEnd_inl] at hmem
        rcases hb : (D.graph.legEnd ℓ).2 with _ | _
        · simp [hb, level] at hmem
        · simp [hb, level] at hmem
      refine ⟨_, hpos, fun s _ => ?_⟩
      rw [S.A_eq_clamp s]
      exact hmin ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    · exact ⟨1, one_pos, fun _ h => absurd h hh⟩
  choose g hg hg' using key
  obtain ⟨g₀, hg₀, hle⟩ := TailIndep.exists_pos_forall_le_of_finite hg
  exact ⟨g₀, hg₀, fun ℓ s hh => (hle ℓ).trans (hg' ℓ s hh)⟩

/-- **The moving cable misses the junction points.** Let `τ` be a clear system of tails and
let a sweep of the tail of the coupon `c` be generic with respect to the static curves. Then
for all small squeeze factors, at all times of the sweep, the lower parts of the continuations
of the legs of `c`, between the heights `a` and `z₁`, do not pass through a junction point
`D.legPath ℓ 0` of the diagram. -/
theorem exists_forall_ne_legPath (hτ : τ.IsClear)
    (hgen : S.IsGeneric τ.staticCurve (τ.staticEnd c S.z₁)) :
    ∃ ε > 0, ∀ μ₀ ∈ Ioc 0 ε, ∀ s : ℝ, ∀ ℓ ℓ' : D.graph.Leg, ℓ'.coupon = c →
      ∀ z ∈ Icc S.a S.z₁,
        atHeight (S.A (s, z) + (τ.legColumn ℓ' - (τ c).column) • S.rows μ₀ (s, z)) z ≠
          D.legPath ℓ 0 := by
  obtain ⟨g, hg, hgap⟩ := S.exists_pos_forall_le_norm_sub hgen
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := S.b) (b := S.z₀)).exists_bound_of_continuousOn
    S.isRuled.contDiff_row.continuous.continuousOn
  have hhw := (τ c).halfWidth_pos
  have hW0 : 0 < |W| + 1 := by positivity
  refine ⟨min 1 (g / (2 * ((τ c).halfWidth * (|W| + 1)))), by positivity,
    fun μ₀ hμ₀ s ℓ ℓ' hℓ' z hz heq => ?_⟩
  have hμ1 : μ₀ ≤ 1 := hμ₀.2.trans (min_le_left _ _)
  have hcol := τ.legColumn_mem ℓ'
  rw [hℓ'] at hcol
  have hξ : |τ.legColumn ℓ' - (τ c).column| ≤ (τ c).halfWidth :=
    abs_le.2 ⟨by linarith [hcol.1], by linarith [hcol.2]⟩
  by_cases hmem : z ∈ Ioo S.b S.z₀
  · -- at a height at which the cores move, the core is far from the junction point
    have hmem' : z ∈ Icc S.b S.z₀ := ⟨hmem.1.le, hmem.2.le⟩
    have hz2 : (D.legPath ℓ 0).2.2 = z := by rw [← heq]; rfl
    have hxy : ((D.legPath ℓ 0).1, (D.legPath ℓ 0).2.1) =
        S.A (s, z) + (τ.legColumn ℓ' - (τ c).column) • S.rows μ₀ (s, z) := by
      rw [← heq]
      rfl
    have h1 := hgap ℓ s (by rw [hz2]; exact hmem')
    rw [hz2, hxy, add_sub_cancel_left, S.rows_of_mem μ₀ hmem', norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hμ₀.1] at h1
    have h2 : ‖S.w z‖ ≤ |W| + 1 := by
      linarith [hW z hmem', le_abs_self W]
    have h3 : μ₀ ≤ g / (2 * ((τ c).halfWidth * (|W| + 1))) := hμ₀.2.trans (min_le_right _ _)
    have h4 : |τ.legColumn ℓ' - (τ c).column| * (μ₀ * ‖S.w z‖) ≤
        (τ c).halfWidth * (g / (2 * ((τ c).halfWidth * (|W| + 1))) * (|W| + 1)) :=
      mul_le_mul hξ (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))
        (mul_nonneg hμ₀.1.le (norm_nonneg _)) hhw.le
    have h5 : (τ c).halfWidth * (g / (2 * ((τ c).halfWidth * (|W| + 1))) * (|W| + 1)) = g / 2 := by
      field_simp
    linarith
  · -- at the other heights the point lies in the band of the tail, which misses the ribbons
    have h0 : 0 < squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z := squeezeProfile_pos hμ₀.1 hμ1 z
    have h1 : squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z ≤ 1 := squeezeProfile_le_one hμ1 z
    have hband := hτ.band_notMem_staticSet S.isRuled (z₁ := S.t₁ + (τ c).depth) le_rfl
      (z := z) ⟨S.a_pos.le.trans hz.1, hz.2.trans_lt S.z₁_lt⟩
      (ξ := (τ.legColumn ℓ' - (τ c).column) * squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z)
      (abs_le.1 (by
        rw [abs_mul, abs_of_pos h0]
        calc |τ.legColumn ℓ' - (τ c).column| * squeezeProfile S.a S.b S.z₀ S.z₁ μ₀ z
            ≤ (τ c).halfWidth * 1 := mul_le_mul hξ h1 h0.le hhw.le
          _ = (τ c).halfWidth := mul_one _))
    refine hband ?_
    rw [S.eq_of_notMem (s, z) hmem, rows, smul_smul] at heq
    rw [heq]
    refine Or.inl (Or.inl (mem_iUnion.2 ⟨(D.graph.legEnd ℓ).1, level (D.graph.legEnd ℓ).2,
      level_mem_Icc _, ?_⟩))
    simp [legPath]

end Sweep

end TailSystem

end Diagram

end RibbonGraphB

end
