import Canon.Lemmas.StatementNotions.AmpleLineBundle.Twist
import Canon.Lemmas.StatementNotions.ChernForm.FubiniStudy
import Canon.Lemmas.StatementNotions.ChernForm.Metric

/-!
# The Fubini–Study metric on the twisting sheaves of the projective line

The homogeneous coordinates are sections of `𝒪(1)`.  In the Fubini–Study metric the square of the
length of a coordinate is `1 / (1 + |z|²)` for the quotient `z` of the other coordinate by it.

## Main results

* `StatementNotions.exists_fubiniStudyMetric`: the metric on `𝒪(m)` and its curvature.
* `StatementNotions.eq_mul_of_extDeriv_log`: the curvature of `𝒪(m)` determines `m`.
-/

open AlgebraicGeometry CategoryTheory Scheme.Modules Scheme.ValuedPoints Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

open SchemePoints

attribute [local instance] linePointsChartedSpace isManifold_linePoints

/-- The line bundle `𝒪(m)` on the projective line. -/
abbrev lineTwist (m : ℕ) : (projectiveLine ℂ).left.Modules :=
  (projectiveSpaceChartData 1 ℂ).twist m

/-- The `m`-th power of a homogeneous coordinate as a generator of `𝒪(m)` on its chart. -/
def coordinatePower (m : ℕ) (i : Fin 2) : Γ(lineTwist m, lineChart i) :=
  (projectiveSpaceChartData 1 ℂ).twistGenerator m i

theorem isGenerator_coordinatePower (m : ℕ) (i : Fin 2) :
    IsGenerator (lineTwist m) (coordinatePower m i) := fun _ h =>
  (projectiveSpaceChartData 1 ℂ).bijective_smul_twistGenerator m h

/-- The other coordinate in terms of a coordinate. -/
theorem res_coordinatePower (m : ℕ) (i : Fin 2) {V : (projectiveLine ℂ).left.Opens}
    (hi : V ≤ lineChart i) (hk : V ≤ lineChart (i + 1)) :
    (lineTwist m).res hk (coordinatePower m (i + 1)) =
      (projectiveLine ℂ).left.presheaf.map (homOfLE hi).op (lineRatio i ^ m) •
        (lineTwist m).res hi (coordinatePower m i) :=
  (projectiveSpaceChartData 1 ℂ).res_twistGenerator m hi hk

/-- The square of the length of the `m`-th power of a coordinate in the Fubini–Study metric. -/
def powerLength (m : ℕ) (i : Fin 2) (p : LinePoints) : ℝ :=
  ((1 + ‖lineCoord i p‖ ^ 2) ^ m)⁻¹

theorem powerLength_eq (m : ℕ) (i k : Fin 2) (V : (projectiveLine ℂ).left.Opens)
    (hi : V ≤ lineChart i) (hk : V ≤ lineChart k) (g : Γ((projectiveLine ℂ).left, V))
    (hg : g • (lineTwist m).res hk (coordinatePower m k) =
      (lineTwist m).res hi (coordinatePower m i)) (x : LinePoints)
    (hx : x ∈ pointsIn (X := projectiveLine ℂ) V) :
    powerLength m i x = ‖evalOrZero g x‖ ^ 2 * powerLength m k x := by
  by_cases hik : i = k
  · subst hik
    have h1 : g = 1 := by
      refine (isGenerator_coordinatePower m i V hi).1 ?_
      exact hg.trans (one_smul _ _).symm
    rw [h1, evalOrZero_of_mem _ hx, map_one, norm_one, one_pow, one_mul]
  · have hik' : i = k + 1 := by revert hik; fin_cases i <;> fin_cases k <;> simp
    subst hik'
    have h1 : g = (projectiveLine ℂ).left.presheaf.map (homOfLE hk).op (lineRatio k ^ m) := by
      refine (isGenerator_coordinatePower m k V hk).1 ?_
      exact hg.trans (res_coordinatePower m k hk hi)
    have hxk := pointsIn_mono hk hx
    have hxi := pointsIn_mono hi hx
    have h0 := (mem_lineChart_succ_iff k hxk).1 hxi
    have h2 : evalOrZero g x = lineCoord k x ^ m := by
      rw [h1, evalOrZero_res hk _ hx, evalOrZero_of_mem _ hxk, map_pow, lineCoord,
        evalOrZero_of_mem _ hxk]
    have h3 : 0 < ‖lineCoord k x‖ := norm_pos_iff.2 h0
    rw [h2, powerLength, powerLength, lineCoord_succ k hxk hxi, norm_inv, norm_pow, ← pow_mul,
      mul_comm m 2, pow_mul, ← inv_pow, ← inv_pow, ← mul_pow]
    congr 1
    field_simp
    ring

theorem powerLength_pos (m : ℕ) (i : Fin 2) (x : LinePoints) : 0 < powerLength m i x := by
  rw [powerLength]
  positivity

theorem log_powerLength (m : ℕ) (i : Fin 2) (x : LinePoints) :
    Real.log (powerLength m i x) = m * planePotential (lineCoord i x) := by
  rw [powerLength, Real.log_inv, Real.log_pow, planePotential]
  ring

/-- **The Fubini–Study metric** on `𝒪(m)` has Chern form `m` times the Fubini–Study form. -/
theorem exists_fubiniStudyMetric (m : ℕ) :
    ∃ h : ∀ {W : (projectiveLine ℂ).left.Opens}, Γ(lineTwist m, W) → LinePoints → ℝ,
      (∀ {W W' : (projectiveLine ℂ).left.Opens} (hW : W' ≤ W) (t : Γ(lineTwist m, W))
        (f : Γ((projectiveLine ℂ).left, W')) (x : LinePoints),
          x ∈ pointsIn (X := projectiveLine ℂ) W' →
            h (f • (lineTwist m).res hW t) x = ‖evalOrZero f x‖ ^ 2 * h t x) ∧
      (∀ i, ∀ x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i),
        h (coordinatePower m i) x = powerLength m i x) ∧
      ∀ {W : (projectiveLine ℂ).left.Opens} (t : Γ(lineTwist m, W)), IsGenerator (lineTwist m) t →
        ∀ x ∈ pointsIn (X := projectiveLine ℂ) W, 0 < h t x ∧
          ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (h t) x ∧
            Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI fun y => Real.log (h t y)) x =
              (4 * Real.pi * m) • fubiniStudy x := by
  have hU : ∀ x : LinePoints, ∃ i, x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i) := fun x =>
    let ⟨i, _, hi⟩ := exists_chartAt_eq x
    ⟨i, hi⟩
  have hs := isGenerator_coordinatePower m
  obtain ⟨h, hh⟩ := exists_metric (X := projectiveLine ℂ) (M := LinePoints) (j := id)
    (coordinatePower m) hs hU (powerLength m) fun i k V hi hk g hg x hx =>
      powerLength_eq m i k V hi hk g hg x hx
  have ha : ∀ i (x : LinePoints), x ∈ pointsIn (X := projectiveLine ℂ) (lineChart i) →
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (powerLength m i) x := fun i x hx => by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => ((1 + ‖z‖ ^ 2) ^ m)⁻¹ :=
      ((contDiff_const.add (contDiff_norm_sq ℝ)).pow m).inv fun z => by positivity
    exact h1.contDiffAt.contMDiffAt.comp x (contMDiffAt_lineCoord i hx)
  have hreg : ∀ {W : (projectiveLine ℂ).left.Opens} (f : Γ((projectiveLine ℂ).left, W))
      (x : LinePoints), x ∈ pointsIn (X := projectiveLine ℂ) W →
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : LinePoints => evalOrZero f y) x := fun f x hx =>
    contMDiffAt_evalOrZero_linePoints f hx
  refine ⟨h, fun hW t f x hx => metric_smul_res hs hh hU hW t f x hx, fun i x hx => ?_,
    fun {W} t ht x hx => ⟨metric_pos hs hh hU (fun i x _ => powerLength_pos m i x) ht x hx,
      contMDiffAt_metric hs hh continuous_id hreg hU ha ht x hx, ?_⟩⟩
  · refine (hh le_rfl i le_rfl (coordinatePower m i) 1 (by rw [one_smul]) x hx).trans ?_
    rw [id, evalOrZero_of_mem _ hx, map_one, norm_one, one_pow, one_mul]
  obtain ⟨i, hi, hxi⟩ := exists_chartAt_eq x
  rw [extDeriv_log_metric hs hh continuous_id hreg (J := lineI)
    (fun f x hx => mvfderiv_evalOrZero_lineI f hx) (fun i x _ => powerLength_pos m i x) ha ht hx hxi
      (differentiableAt_endomorphismInChart_lineI x)]
  have hp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (planePotential ∘ lineCoord i) x :=
    (contDiff_planePotential.contDiffAt.contMDiffAt.comp x
      (contMDiffAt_lineCoord i hxi)).of_le ENat.LEInfty.out
  rw [funext (log_powerLength m i)]
  refine (extDeriv_twistedDifferential_const_mul lineI (m : ℝ) hp).trans ?_
  rw [extDeriv_planePotential hi, smul_smul, mul_comm]

/-- **The curvature of `𝒪(m)`.**  Let the lengths of sections be multiplied by `|f|ᵃ` when a section
is multiplied by `f`.  If `b d (d log h ∘ i)` is `c` times the Fubini–Study form of area one, then
`c = 2π a b m`. -/
theorem eq_mul_of_extDeriv_log {m a : ℕ} {b c : ℝ} (hb : b ≠ 0)
    {h : ∀ {W : (projectiveLine ℂ).left.Opens}, Γ(lineTwist m, W) → LinePoints → ℝ}
    (h1 : ∀ {W W' : (projectiveLine ℂ).left.Opens} (hW : W' ≤ W) (t : Γ(lineTwist m, W))
      (f : Γ((projectiveLine ℂ).left, W')) (x : LinePoints),
        x ∈ pointsIn (X := projectiveLine ℂ) W' →
          h (f • (lineTwist m).res hW t) x = ‖evalOrZero f x‖ ^ a * h t x)
    (h2 : ∀ {W : (projectiveLine ℂ).left.Opens} (t : Γ(lineTwist m, W)),
      IsGenerator (lineTwist m) t → ∀ x ∈ pointsIn (X := projectiveLine ℂ) W, 0 < h t x)
    (h3 : ∀ {W : (projectiveLine ℂ).left.Opens} (t : Γ(lineTwist m, W)),
      IsGenerator (lineTwist m) t →
        ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (h t) (pointsIn (X := projectiveLine ℂ) W))
    (h4 : ∀ {W : (projectiveLine ℂ).left.Opens} (t : Γ(lineTwist m, W)),
      IsGenerator (lineTwist m) t → ∀ x ∈ pointsIn (X := projectiveLine ℂ) W, c • fubiniStudy x =
        b • Manifold.extDeriv 𝓘(ℝ, ℂ) (twistedDifferential lineI fun y => Real.log (h t y)) x) :
    c = 2 * Real.pi * a * b * m := by
  have hs := isGenerator_coordinatePower m
  have key := eq_four_pi_mul (φ := fun i x => Real.log (h (coordinatePower m i) x))
    (k := a * m / 2) (c := b⁻¹ * c) (fun i x hx => ?_) (fun x hx hx' => ?_) fun i x hx => by
      rw [mul_smul, h4 _ (hs i) x hx, smul_smul, inv_mul_cancel₀ hb, one_smul]
  · rw [inv_mul_eq_iff_eq_mul₀ hb] at key
    rw [key]
    ring
  · have := ((h3 _ (hs i)).contMDiffAt ((isOpen_pointsIn _).mem_nhds hx))
    exact (((Real.contDiffAt_log (n := ∞)).2 (h2 _ (hs i) x hx).ne').contMDiffAt.comp x this).of_le
      ENat.LEInfty.out
  · have hV : x ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0 ⊓ lineChart 1) := by
      rw [pointsIn_inf]
      exact ⟨hx, hx'⟩
    have h0 : lineCoord 0 x ≠ 0 := (mem_lineChart_succ_iff 0 hx).1 hx'
    have e1 := h1 (inf_le_right : lineChart 0 ⊓ lineChart 1 ≤ _) (coordinatePower m 1) 1 x hV
    have e2 := h1 (inf_le_left : lineChart 0 ⊓ lineChart 1 ≤ _) (coordinatePower m 0)
      ((projectiveLine ℂ).left.presheaf.map (homOfLE inf_le_left).op (lineRatio 0 ^ m)) x hV
    have e3 := res_coordinatePower m 0 (inf_le_left : lineChart 0 ⊓ lineChart 1 ≤ _) inf_le_right
    have e4 : evalOrZero (1 : Γ((projectiveLine ℂ).left, lineChart 0 ⊓ lineChart 1)) x = 1 := by
      rw [evalOrZero_of_mem _ hV, map_one]
    have e5 : evalOrZero ((projectiveLine ℂ).left.presheaf.map
        (homOfLE (inf_le_left : lineChart 0 ⊓ lineChart 1 ≤ _)).op (lineRatio 0 ^ m)) x =
          lineCoord 0 x ^ m := by
      rw [evalOrZero_res inf_le_left _ hV, evalOrZero_of_mem _ hx, map_pow, lineCoord,
        evalOrZero_of_mem _ hx]
    rw [one_smul, e4, norm_one, one_pow, one_mul] at e1
    have e6 : h (coordinatePower m 1) x = ‖lineCoord 0 x ^ m‖ ^ a * h (coordinatePower m 0) x := by
      rw [← e1, ← e5, ← e2]
      exact congrArg (fun t => h t x) e3
    have h0' : 0 < ‖lineCoord 0 x‖ := norm_pos_iff.2 h0
    rw [e6, norm_pow, ← pow_mul, Real.log_mul (by positivity) (h2 _ (hs 0) x hx).ne', Real.log_pow,
      Real.log_pow]
    push_cast
    ring

end StatementNotions
