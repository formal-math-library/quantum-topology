import Canon.Lemmas.Supplements.CobordismAction.CutStrandCone
import Canon.Lemmas.Supplements.CobordismAction.FilledRegion

/-!
# The strand region near the strands

Near the strands the strand region, as a framed family over itself, is the product of the strands
with the discs that fill them.

## Main results

* `Supplements.exists_coreLine_eq`: the points near the strands lie over strands.
* `Supplements.mem_filledRegion_iff_strand`: the product.
* `Supplements.mem_cutGraphs_iff_strand`: the cut region near the strands.
-/

open scoped ContDiff Topology
open Bundle CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {len : Fin 3 → ℕ}

/-! ### Coordinates -/

/-- The part of a position along a strand. -/
theorem strandPart_apply (y : Fin 7 → ℝ) (q : Fin 3 → ℝ) :
    strandPart (y, q) = (![y 0, 0, 0, 0, 0, 0, y 6], q) := rfl

/-- The coordinates of a position in the plane across a strand. -/
def diskPart : (Fin 7 → ℝ) →L[ℝ] Fin 4 → ℝ :=
  ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 => ℝ) (![1, 2, 3, 4] i)

/-- A position is the sum of its parts along a strand and across it. -/
theorem extendZero_eq_add {y : Fin 7 → ℝ} (h : y 5 = 0) (q : Fin 3 → ℝ) : extendZero 7 y =
    extendZero 7 (strandPart (y, q)).1 + Function.extend ![1, 2, 3, 4] (diskPart y) 0 := by
  have e := extend_ball_eq_add (y 0) (y 6) (diskPart y)
  rw [extend_val_eq_extendZero, extend_val_eq_extendZero] at e
  refine Eq.trans (congrArg (extendZero 7) (funext fun i => ?_)) e
  fin_cases i
  exacts [rfl, rfl, rfl, rfl, rfl, h, rfl]

/-! ### The points near a strand -/

/-- A small motion towards the centre of a gap shows where the gap is. -/
theorem sub_gapOffset_eq {x θ : ℝ} {n : ℕ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) (h : |gapOffset x| < 1)
    (h₂ : |x - θ * gapOffset x - 4 * (n : ℝ)| < 1) : x - gapOffset x = 4 * (n : ℝ) := by
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  obtain ⟨h₅, h₆⟩ := abs_lt.1 h₂
  have hx : x - gapOffset x = 4 * (round (x / 4) : ℝ) := by
    rw [gapOffset]
    ring
  have h₇ : -1 < (1 - θ) * gapOffset x := by nlinarith
  have h₈ : (1 - θ) * gapOffset x < 1 := by nlinarith
  have h₉ : round (x / 4) < (n : ℤ) + 1 := by
    exact_mod_cast (show (round (x / 4) : ℝ) < n + 1 by linarith)
  have h₁₀ : (n : ℤ) < round (x / 4) + 1 := by
    exact_mod_cast (show (n : ℝ) < round (x / 4) + 1 by linarith)
  rw [hx, show round (x / 4) = (n : ℤ) by omega, Int.cast_natCast]

/-- Near a strand and outside of the beads every point lies over a strand of the cell. -/
theorem exists_coreLine_eq {q : Fin 3 → ℝ} (h₁ : cutPosition q 1 < 1) (h₀ : 0 ≤ cutPosition q 0)
    (hq : regionCollapse 1 q ∈ labelledRegion len) :
    ∃ v : GapStrand len, ∃ t ∈ Set.Ioo (-2 : ℝ) 2, coreLine q = strandPoint v t := by
  obtain ⟨o₀, o₁⟩ := abs_gapOffset_lt_of_strand h₁
  have hc : q ∈ cutCore := by
    by_contra hc
    rw [cutPosition_of_notMem hc] at h₁
    exact absurd h₁ (by norm_num)
  obtain ⟨⟨σ, hσ₀, hσ₁⟩, hσ₂⟩ := hq ((regionCollapse_mem_cutCore_iff zero_le_one le_rfl).2 hc)
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (gapOffset (q 2) ^ 2)
  have e : ∀ x y : ℝ, x - 1 * y = x - y := fun x y => by rw [one_mul]
  have e₀ : q 0 - gapOffset (q 0) = 4 * ((σ.1 : ℕ) : ℝ) :=
    sub_gapOffset_eq w₀ w₁ o₀ (by rw [← e (q 0)]; exact hσ₀)
  have e₁ : q 1 - gapOffset (q 1) = 4 * ((σ.2 : ℕ) : ℝ) :=
    sub_gapOffset_eq w₀ w₁ o₁ (by rw [← e (q 1)]; exact hσ₁)
  obtain ⟨h₂, h₃⟩ := mem_Ioo_of_sub_mul_gapOffset (n := len 2) (x := q 2) (mul_nonneg w₀ v₀)
    (mul_le_one₀ w₁ v₀ v₁) (fun h => by rw [coreWeight_of_le (r := gapOffset (q 2) ^ 2)
      (by linarith), mul_zero]) (by rw [← e (q 2), mul_assoc]; exact hσ₂)
  have hn := abs_le.1 (abs_sub_round ((q 2 + 2) / 4))
  have n₀ : -1 < round ((q 2 + 2) / 4) := by
    exact_mod_cast (show (-1 : ℝ) < round ((q 2 + 2) / 4) by linarith)
  have n₁ : round ((q 2 + 2) / 4) < (len 2 : ℤ) + 1 := by
    exact_mod_cast (show (round ((q 2 + 2) / 4) : ℝ) < len 2 + 1 by linarith)
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ round ((q 2 + 2) / 4) by omega)
  rw [hn'] at hn n₁
  have hn₀ : (((n : ℕ) : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
  rw [hn₀] at hn
  let v : GapStrand len := (σ, ⟨n, by omega⟩)
  have hv : coreLine q = strandPoint v (q 2 - (4 * (n : ℝ) - 2)) := by
    funext i
    fin_cases i
    · exact e₀
    · exact e₁
    · show q 2 = 4 * (n : ℝ) - 2 + (q 2 - (4 * (n : ℝ) - 2))
      ring
  have hpos : 0 ≤ (strandCurve v (q 2 - (4 * (n : ℝ) - 2))).1 0 := by
    show 0 ≤ cutPosition (strandPoint v _) 0
    rw [← hv, ← (cutPosition_of_lt_strand h₁).2.1]
    exact h₀
  refine ⟨v, _, ⟨lt_of_le_of_ne (by linarith) fun h => ?_, lt_of_le_of_ne (by linarith)
    fun h => ?_⟩, hv⟩
  · exact hpos.not_gt (strandCurve_bead v (Or.inr h.symm))
  · exact hpos.not_gt (strandCurve_bead v (Or.inl h))

variable {q : Fin 3 → ℝ} {v : GapStrand len} {t : ℝ}

/-- Near a strand the part of a position along it is a point of its curve. -/
theorem strandPart_position (h₁ : cutPosition q 1 < 1) (h : coreLine q = strandPoint v t) :
    strandPart (cutPosition q, regionCollapse 1 q) = strandCurve v t := by
  obtain ⟨-, e₀, -, -, e₆, e⟩ := cutPosition_of_lt_strand h₁
  rw [strandCurve, ← h, strandPart_apply, strandPart_apply, e₀, e₆, e]

/-- Near a strand the part of a position across it is a point of the disc. -/
theorem capEquation_diskPart (h₁ : cutPosition q 1 < 1) :
    capEquation (diskPart (cutPosition q)) = 0 := by
  obtain ⟨e, -, e₂, -⟩ := cutPosition_of_lt_strand h₁
  rw [lowerRise_eq_coneRise h₁.le, ← add_assoc] at e
  exact (capEquation_eq_zero_iff _).2 ⟨e₂, e⟩

/-- The strand near a point does not change with the point. -/
theorem eventually_coreLine_eq (h₁ : cutPosition q 1 < 1) (h : coreLine q = strandPoint v t) :
    ∀ᶠ q' in 𝓝 q, cutPosition q' 1 < 1 ∧ coreLine q' = strandPoint v (t + (q' 2 - q 2)) := by
  have hc : Continuous fun q => cutPosition q 1 :=
    (continuous_apply 1).comp contDiff_cutPosition.continuous
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h₁,
    (continuous_apply 0).continuousAt.eventually (eventually_sub_gapOffset (q 0)),
    (continuous_apply 1).continuousAt.eventually (eventually_sub_gapOffset (q 1))] with q' h₂ h₃ h₄
  obtain ⟨o₀, o₁⟩ := abs_gapOffset_lt_of_strand h₂
  refine ⟨h₂, funext fun i => ?_⟩
  fin_cases i
  · exact (h₃ o₀).trans (congrFun h 0)
  · exact (h₄ o₁).trans (congrFun h 1)
  · have h₅ : q 2 = 4 * ((v.2 : ℕ) : ℝ) - 2 + t := congrFun h 2
    show q' 2 = 4 * ((v.2 : ℕ) : ℝ) - 2 + (t + (q' 2 - q 2))
    rw [h₅]
    ring

/-- The parts of the vectors near a strand. -/
theorem regionVector_strand (h₁ : cutPosition q 1 < 1) (h : coreLine q = strandPoint v t)
    (ξ : Fin 3 → ℝ) : strandPart (regionVector q ξ) = ξ 2 • deriv (strandCurve v) t ∧
      fderiv ℝ capEquation (diskPart (cutPosition q)) (diskPart (regionVector q ξ).1) = 0 ∧
      (regionVector q ξ).1 5 = 0 := by
  have hev := eventually_coreLine_eq h₁ h
  have hp := (contDiff_cutPosition.differentiable (by simp) q).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have e₁ := strandPart.hasFDerivAt.comp q
      (contDiff_position.differentiable (by simp) q).hasFDerivAt
    have e₂ : HasFDerivAt (fun q' : Fin 3 → ℝ => strandCurve v (t + (q' 2 - q 2))) _ q :=
      HasFDerivAt.comp (g := strandCurve v) (f := fun q' : Fin 3 → ℝ => t + (q' 2 - q 2)) q
        (by rw [sub_self, add_zero]
            exact (hasDerivAt_strandCurve v t).differentiableAt.hasDerivAt.hasFDerivAt)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt.sub_const
          (q 2)).const_add t)
    have e₃ := e₁.unique (e₂.congr_of_eventuallyEq (hev.mono fun q' h' =>
      strandPart_position h'.1 h'.2))
    rw [regionVector, ← fderiv_position]
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] _ => L ξ) e₃
  · have e₀ : HasFDerivAt (fun q => capEquation (diskPart (cutPosition q))) _ q :=
      HasFDerivAt.comp (g := capEquation) q
        (contDiff_capEquation.differentiable (by simp) _).hasFDerivAt
        (diskPart.hasFDerivAt.comp q hp)
    have e₁ := e₀.unique ((hasFDerivAt_const (0 : Fin 2 → ℝ) q).congr_of_eventuallyEq
      (hev.mono fun q' h' => capEquation_diskPart h'.1))
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] _ => L ξ) e₁
  · have e₁ := (hasFDerivAt_pi'.1 hp 5).unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq
      (hev.mono fun q' h' => (cutPosition_of_lt_strand h'.1).2.2.2.1))
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] _ => L ξ) e₁

/-- The vectors along a strand and the tangent vectors of the disc across it come from vectors of
the region. -/
theorem exists_regionVector_strand (h₁ : cutPosition q 1 < 1) (h : coreLine q = strandPoint v t)
    (c : ℝ) {u : Fin 4 → ℝ} (hu : fderiv ℝ capEquation (diskPart (cutPosition q)) u = 0) :
    ∃ ξ : Fin 3 → ℝ, ξ 2 = c ∧ diskPart (regionVector q ξ).1 = u := by
  set D := (fderiv ℝ capEquation (diskPart (cutPosition q))).toLinearMap with hD
  let f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × LinearMap.ker D :=
    (LinearMap.proj 2).prod (((diskPart.comp (fderiv ℝ cutPosition q)).toLinearMap).codRestrict
      (LinearMap.ker D) fun ξ => (regionVector_strand h₁ h ξ).2.1)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    have h₂ : ξ 2 = 0 := congrArg Prod.fst hξ
    have h₃ : diskPart (regionVector q ξ).1 = 0 := congrArg (fun x => (x.2 : Fin 4 → ℝ)) hξ
    obtain ⟨h₄, -, h₅⟩ := regionVector_strand h₁ h ξ
    rw [h₂, zero_smul] at h₄
    have h₆ : regionVector q ξ = 0 := by
      refine Prod.ext (funext fun i => ?_)
        (show (strandPart (regionVector q ξ)).2 = 0 from congrArg Prod.snd h₄)
      fin_cases i
      exacts [congrFun (congrArg Prod.fst h₄) 0, congrFun h₃ 0, congrFun h₃ 1, congrFun h₃ 2,
        congrFun h₃ 3, h₅, congrFun (congrArg Prod.fst h₄) 6]
    exact eq_zero_of_cutFrame ((congrArg (cutFrame _ _) h₆).trans (map_zero _))
  have hd : Module.finrank ℝ (Fin 3 → ℝ) = Module.finrank ℝ (ℝ × LinearMap.ker D) := by
    have := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (surjective_fderiv_capEquation _ (capEquation_diskPart h₁)),
      finrank_top] at this
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_prod,
      Module.finrank_self] at this ⊢
    omega
  obtain ⟨ξ, hξ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hf
    (c, ⟨u, hu⟩)
  exact ⟨ξ, congrArg Prod.fst hξ, congrArg (fun x => (x.2 : Fin 4 → ℝ)) hξ⟩

/-- Near a strand the framing of the region is that of the disc. -/
theorem cutFrame_strand (h₁ : cutPosition q 1 < 1) (h : coreLine q = strandPoint v t)
    (u : (Fin 7 → ℝ) × (Fin 3 → ℝ)) : cutFrame (cutPosition q) (regionCollapse 1 q) u =
      capFrame (diskPart (cutPosition q)) (diskPart u.1,
        strandRegionFrame (strandCurve v t).1 (strandCurve v t).2 (strandPart u)) := by
  have hp := strandPart_position h₁ h
  have hq : regionCollapse 1 q = (strandCurve v t).2 := congrArg Prod.snd hp
  have h₆ : cutPosition q 6 = (strandCurve v t).1 6 := congrFun (congrArg Prod.fst hp) 6
  obtain ⟨o₀, o₁⟩ := gapOffset_strandPoint v t
  have hg := gapVector_regionCollapse zero_le_one le_rfl (strandPoint v t)
  have g₀ : gapOffset ((strandCurve v t).2 0) = 0 := (congrFun hg 0).trans (by
    show (1 - 1 * _) * gapOffset (strandPoint v t 0) = 0
    rw [o₀, mul_zero])
  have g₁ : gapOffset ((strandCurve v t).2 1) = 0 := (congrFun hg 1).trans (by
    show (1 - 1 * _) * gapOffset (strandPoint v t 1) = 0
    rw [o₁, mul_zero])
  have hs : strandWeight (strandCurve v t).2 = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [g₀, g₁]; norm_num)
  have hr : upperRise (cutPosition q 1) = 0 := upperRise_eq_zero h₁.le
  rw [hq]
  ext d
  fin_cases d
  · show (1 - strandWeight (strandCurve v t).2) * u.2 0 + strandWeight (strandCurve v t).2 *
      (u.1 3 + (u.1 1 + upperRise (cutPosition q 1) * u.1 0) * cutPosition q 3) =
        u.1 3 + u.1 1 * cutPosition q 3
    rw [hs, hr]
    ring
  · show (1 - strandWeight (strandCurve v t).2) * u.2 1 + strandWeight (strandCurve v t).2 *
      (u.1 4 + (u.1 1 + upperRise (cutPosition q 1) * u.1 0) * cutPosition q 4) =
        u.1 4 + u.1 1 * cutPosition q 4
    rw [hs, hr]
    ring
  · show (1 - strandWeight (strandCurve v t).2 * beadWeight (strandCurve v t).2) * u.2 2 +
      strandWeight (strandCurve v t).2 * beadWeight (strandCurve v t).2 *
        (u.1 6 + u.1 0 * cutPosition q 6) =
      (1 - strandWeight (strandCurve v t).2 * beadWeight (strandCurve v t).2) * u.2 2 +
      strandWeight (strandCurve v t).2 * beadWeight (strandCurve v t).2 *
        (u.1 6 + u.1 0 * (strandCurve v t).1 6)
    rw [h₆]

/-- Every point of the disc across a strand comes from a point of the region. -/
theorem exists_position_strand {s : Fin 4 → ℝ} (hs : capEquation s = 0) (h : s 0 < 1) :
    ∃ q, cutPosition q 1 < 1 ∧ coreLine q = strandPoint v t ∧ diskPart (cutPosition q) = s := by
  obtain ⟨h₁, h₂⟩ := (capEquation_eq_zero_iff s).1 hs
  obtain ⟨o₀, o₁⟩ := gapOffset_strandPoint v t
  obtain ⟨e₁, e₂⟩ := cutPosition_add_across o₀ o₁ h (p := ![s 2, s 3]) (by
    rw [lowerRise_eq_coneRise h.le, ← add_assoc]
    exact h₂)
  set q := strandPoint v t + (Real.exp (s 0) / 100) • ![(![s 2, s 3] : Fin 2 → ℝ) 0,
    (![s 2, s 3] : Fin 2 → ℝ) 1, 0] with hq
  have hlt : cutPosition q 1 < 1 := by
    rw [e₁]
    exact h
  obtain ⟨-, f₀, -, -, f₆, f⟩ := cutPosition_of_lt_strand hlt
  refine ⟨q, hlt, ?_, ?_⟩
  · rw [← cutReturn_cutPosition zero_le_one le_rfl (coreLine q),
      ← cutReturn_cutPosition zero_le_one le_rfl (strandPoint v t), ← f, e₂,
      cutPosition_of_gapOffset (q := coreLine q) (gapOffset_sub_self _) (gapOffset_sub_self _),
      cutPosition_of_gapOffset o₀ o₁, ← f₀, ← f₆, e₁]
    rfl
  · rw [e₁]
    funext i
    fin_cases i
    exacts [rfl, h₁.symm, rfl, rfl]

/-- **Near the strands the region is the product with the discs.** -/
theorem mem_filledRegion_iff_strand {z : FramedGraph l} (h : z.1.1.1 1 < 1) (h₀ : 0 ≤ z.1.1.1 0)
    (hq : z.1.1.2.1 ∈ labelledRegion len) : z ∈ filledRegion l ↔
      z ∈ levelProduct ![1, 2, 3, 4] capEquation capFrame (cutGraphs len l 2) := by
  constructor
  · rintro ⟨q, ξ, e₁, e₂, e₃, e₄⟩
    have h₁ : cutPosition q 1 < 1 := by
      rw [e₁] at h
      exact h
    have h₂ : 0 ≤ cutPosition q 0 := by
      rw [e₁] at h₀
      exact h₀
    rw [e₂] at hq
    obtain ⟨v, t, ht, hv⟩ := exists_coreLine_eq h₁ h₂ hq
    have hp := strandPart_position h₁ hv
    obtain ⟨g₁, g₂, g₃⟩ := regionVector_strand h₁ hv ξ
    let zS : (gapDatum len).toShape.Graph 2 l :=
      (((extendZero 7 (strandCurve v t).1, ((strandCurve v t).2, z.1.1.2.2)),
        (extendZero 7 (ξ 2 • deriv (strandCurve v) t).1, (ξ 2 • deriv (strandCurve v) t).2)),
        ⟨WithTopology.toTopology ⊥ v, strandRegionFrame (strandCurve v t).1 (strandCurve v t).2
          (ξ 2 • deriv (strandCurve v) t)⟩)
    refine ⟨zS, mem_cutGraphs_two_iff.2 ⟨v, t, ξ 2, ht, ?_, rfl, rfl, rfl⟩,
      diskPart (cutPosition q), diskPart (regionVector q ξ).1, capEquation_diskPart h₁, g₂,
      Prod.ext ?_ (Prod.ext ?_ rfl), Prod.ext ?_ ?_, ?_⟩
    · rw [← hp]
      exact h₂
    · rw [e₁, extendZero_eq_add (cutPosition_of_lt_strand h₁).2.2.2.1 (regionCollapse 1 q), hp]
    · rw [e₂]
      exact congrArg Prod.snd hp
    · rw [e₃]
      show extendZero 7 (regionVector q ξ).1 = _
      rw [extendZero_eq_add g₃ (regionVector q ξ).2]
      show extendZero 7 (strandPart (regionVector q ξ)).1 + _ = _
      rw [g₁]
    · rw [e₃]
      show (regionVector q ξ).2 = (ξ 2 • deriv (strandCurve v) t).2
      rw [← g₁]
      rfl
    · rw [e₄, cutFrame_strand h₁ hv, g₁]
  · rintro ⟨zS, hS, s, u, hs, hu, e₁, e₂, e₃⟩
    obtain ⟨v, t, c, ht, h₂, f₁, f₂, f₃⟩ := mem_cutGraphs_two_iff.1 hS
    have hL : Function.Injective (![1, 2, 3, 4] : Fin 4 → ℕ) := by decide
    have hs₀ : s 0 < 1 := by
      have e : z.1.1.1 1 = s 0 := by
        rw [e₁]
        show zS.1.1.1 1 + Function.extend ![1, 2, 3, 4] s 0 ((![1, 2, 3, 4] : Fin 4 → ℕ) 0) = s 0
        rw [← show extendZero 7 (strandCurve v t).1 = zS.1.1.1 from congrArg Prod.fst f₁,
          hL.extend_apply]
        exact zero_add _
      rwa [← e]
    obtain ⟨q, h₁, hv, rfl⟩ := exists_position_strand (v := v) (t := t) hs hs₀
    obtain ⟨ξ, rfl, rfl⟩ := exists_regionVector_strand h₁ hv c hu
    have hp := strandPart_position h₁ hv
    obtain ⟨g₁, g₂, g₃⟩ := regionVector_strand h₁ hv ξ
    refine ⟨q, ξ, ?_, ?_, ?_, ?_⟩
    · rw [extendZero_eq_add (cutPosition_of_lt_strand h₁).2.2.2.1 (regionCollapse 1 q), hp, e₁,
        show extendZero 7 (strandCurve v t).1 = zS.1.1.1 from congrArg Prod.fst f₁]
    · rw [e₁]
      exact (congrArg Prod.snd f₁).symm.trans (congrArg Prod.snd hp).symm
    · rw [e₂, ← f₂, ← g₁]
      refine Prod.ext ?_ rfl
      exact (extendZero_eq_add g₃ (regionVector q ξ).2).symm
    · rw [e₃, ← f₃, cutFrame_strand h₁ hv, g₁]

/-! ### The cut region near the strands -/

/-- The regular part of the cut region is the part of the strand region in the orthant. -/
theorem mem_strandComplement_cutGraphs_iff {z : FramedGraph l} :
    z ∈ strandComplement (cutGraphs len l 0) ↔
      z ∈ filledRegion l ∧ 0 ≤ z.1.1.1 0 ∧ 0 ≤ z.1.1.1 1 := by
  constructor
  · intro hz
    obtain ⟨q, ξ, h₀, h₁, e₁, e₂, e₃⟩ := mem_cutGraphs_zero_iff.1 hz
    have e₁' : extendZero 7 (cutPosition q) = z.1.1.1 := congrArg Prod.fst e₁
    refine ⟨⟨q, ξ, e₁'.symm, (congrArg Prod.snd e₁).symm, e₂.symm, ?_⟩, ?_, ?_⟩
    · exact (congrArg (fun y : TotalSpace (EuclideanSpace ℝ (Fin 3)) (Trivial
        (WithDiscreteTopology PUnit) (EuclideanSpace ℝ (Fin 3))) => (⟨PUnit.unit, y.snd⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) (Trivial PUnit _))) e₃).symm
    · rw [← e₁']
      exact h₀
    · rw [← e₁']
      exact h₁
  · rintro ⟨⟨q, ξ, e₁, e₂, e₃, e₄⟩, h₀, h₁⟩
    rw [e₁] at h₀ h₁
    refine mem_cutGraphs_zero_iff.2 ⟨q, ξ, h₀, h₁, Prod.ext e₁.symm e₂.symm, e₃.symm, ?_⟩
    rw [e₄]
    rfl

/-- **Near the strands the cut region is the product with the cones** on their links. -/
theorem mem_cutGraphs_iff_strand {z : (gapDatum len).toShape.Graph 0 l} (hz : z.1.1.1 1 < 1)
    (hq : z.1.1.2.1 ∈ labelledRegion len) :
    z ∈ cutGraphs len l 0 ↔ z ∈ (gapDatum len).toShape.coneGraph 1 0 (cutGraphs len l 2) := by
  let z' : FramedGraph l := (z.1, ⟨PUnit.unit, z.2.snd⟩)
  have hG : ∀ z ∈ cutGraphs len l 2, 0 ≤ z.1.1.1 0 ∧ z.1.1.1 1 = 0 := fun z hz => by
    obtain ⟨v, t, c, -, h₀, e, -⟩ := mem_cutGraphs_two_iff.1 hz
    rw [← show extendZero 7 (strandCurve v t).1 = z.1.1.1 from congrArg Prod.fst e]
    exact ⟨h₀, rfl⟩
  have hcone : z ∈ (gapDatum len).toShape.coneGraph 1 0 (cutGraphs len l 2) →
      0 ≤ z.1.1.1 0 ∧ 0 ≤ z.1.1.1 1 := by
    rintro ⟨zS, hS, zE, -, a, b, ha, e, -⟩
    have hl : ∀ p < 2, linkEmb 3 1 zE.1.1.1 p = 0 := fun p hp =>
      linkEmb_eq_zero (fun q => by
        rw [linkCoord]
        split_ifs <;> omega) _
    rw [e]
    constructor
    · show 0 ≤ (Pi.single 1 a : ℕ → ℝ) 0 + linkEmb 3 1 zE.1.1.1 0 + zS.1.1.1 0
      rw [hl 0 two_pos, add_zero, Pi.single_eq_of_ne zero_ne_one, zero_add]
      exact (hG zS hS).1
    · show 0 ≤ (Pi.single 1 a : ℕ → ℝ) 1 + linkEmb 3 1 zE.1.1.1 1 + zS.1.1.1 1
      rw [hl 1 one_lt_two, add_zero, Pi.single_eq_same, (hG zS hS).2, add_zero]
      exact ha
  have key := fun h => mem_levelProduct_cap_iff (fun e : GapBead len => ((e.1, e.2.castSucc) :
    GapStrand len)) (fun e => (e.1, e.2.succ)) (fun z hz => (hG z hz).2) (z := z') h hz
  have hreg := mem_strandComplement_cutGraphs_iff (len := len) (z := z')
  constructor
  · intro h
    obtain ⟨h₁, h₂, h₃⟩ := hreg.1 h
    exact (key h₃).1 ((mem_filledRegion_iff_strand hz h₂ hq).1 h₁)
  · intro h
    obtain ⟨h₂, h₃⟩ := hcone h
    exact hreg.2 ⟨(mem_filledRegion_iff_strand hz h₂ hq).2 ((key h₃).2 h), h₂, h₃⟩

end Supplements
