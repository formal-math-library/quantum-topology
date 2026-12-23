/-
Inserting a small step in a segment gives a plane isotopic picture.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Isotopy
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.StepHorizontal
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Reparam

/-!
# Inserting a step

* `LowDimensionalTopology.GridPicture.exists_stepTiming`: roundings and windows for the clock exist.
* `LowDimensionalTopology.GridPicture.planeIsotopic_of_step`: a picture and the picture with a small step
  inserted in its last horizontal segment are plane isotopic.
-/

open Real Set Grid.RoundStair Filter

open scoped ContDiff Manifold Real Topology

namespace LowDimensionalTopology.GridPicture

variable {n : ℕ} {K c c₀ η τ σ : ℝ} {ψ : ℝ → ℝ} {a b lev a' b' lev' : ℤ → ℝ} {q p : ℤ}

/-- The clock of an inserted step, with roundings and windows. -/
theorem exists_stepTiming (hn : 0 < n) : ∃ (φ ψ : ℝ → ℝ) (c c₀ η : ℝ),
    Diagram.IsCircleReparam φ ∧ (∀ τ, ψ τ = φ (τ * (π / n)) / (π / (n + 1 : ℕ))) ∧
      IsStepTiming n K c c₀ η ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hs, hd, hper, hknot, hmid, hlast⟩ := exists_stepClock hn
  obtain ⟨η, hη, hsmall⟩ := exists_isSmall K
  have hcont := hs.continuous
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hd
  have e1 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ η ∧ ∀ k ∈ Finset.Icc (0 : ℤ) (2 * n),
      ψ (k + x) ≤ ψ k + η ∧ ψ k - η ≤ ψ (k - x) := by
    refine ((eventually_le_nhds hη).filter_mono nhdsWithin_le_nhds).and
      ((Finset.eventually_all _).2 fun k _ => ?_)
    have l1 : Tendsto (fun x : ℝ => ψ (k + x)) (𝓝 0) (𝓝 (ψ k)) :=
      (hcont.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp)
    have l2 : Tendsto (fun x : ℝ => ψ (k - x)) (𝓝 0) (𝓝 (ψ k)) :=
      (hcont.comp (continuous_const.sub continuous_id)).tendsto' 0 _ (by simp)
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [l1.eventually (eventually_le_nhds (show ψ k < ψ k + η by linarith)),
      l2.eventually (eventually_ge_nhds (show ψ k - η < ψ k by linarith))] with x h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨c₀, ⟨hle, hwin⟩, hc₀⟩ := (e1.and self_mem_nhdsWithin).exists
  have e2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < c₀ ∧ ∀ k ∈ Finset.Icc (0 : ℤ) (2 * n),
      ψ k + x < ψ (k + c₀) ∧ ψ (k - c₀) < ψ k - x := by
    refine ((eventually_lt_nhds hc₀).filter_mono nhdsWithin_le_nhds).and
      ((Finset.eventually_all _).2 fun k _ => ?_)
    have g1 : (0 : ℝ) < ψ (k + c₀) - ψ k := sub_pos.2 (hmono (lt_add_of_pos_right _ hc₀))
    have g2 : (0 : ℝ) < ψ k - ψ (k - c₀) := sub_pos.2 (hmono (sub_lt_self _ hc₀))
    refine Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [eventually_lt_nhds g1, eventually_lt_nhds g2] with x h1 h2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨c, ⟨hlt, hwin'⟩, hc⟩ := (e2.and self_mem_nhdsWithin).exists
  have hc' : (0 : ℝ) < c := hc
  refine ⟨φ, ψ, c, c₀, η, hφ, hψ, hsmall η hη.le le_rfl, hsmall c₀ (hc'.trans hlt).le hle,
    hsmall c hc'.le (hlt.le.trans hle), hc', hlt, hle, hs, hd, hper, hknot, hmid, hlast,
    fun k h0 h1 => ?_⟩
  obtain ⟨w1, w3⟩ := hwin k (Finset.mem_Icc.2 ⟨h0, h1⟩)
  obtain ⟨w2, w4⟩ := hwin' k (Finset.mem_Icc.2 ⟨h0, h1⟩)
  exact ⟨w1, w2, w3, w4⟩

/-- The height is periodic. -/
theorem level_add_period (hl : ∀ m, lev (m + 2 * n) = lev m) (c τ : ℝ) (j : ℤ) :
    level lev c (τ + 2 * ((n * j : ℤ) : ℝ)) = level lev c τ := by
  rw [show 2 * ((n * j : ℤ) : ℝ) = (j : ℝ) * (2 * n) by push_cast; ring]
  exact Function.Periodic.int_mul (periodic_level hl c) j τ

/-- At a crossing of the blend at the end of the interpolation the levels of the new picture are
those of the old. -/
theorem IsStepData.levels_at_crossing (h : IsStepData n K a b a' b')
    (T : IsStepTiming n K c c₀ η ψ) (hl : ∀ m, lev (m + 2 * n) = lev m)
    (hl' : ∀ m, lev' (m + 2 * (n + 1 : ℕ)) = lev' m)
    (hlev : ∀ m : ℤ, 0 ≤ m → m < 2 * n → lev' m = lev m)
    (hlast : lev' (2 * n + 1) = lev (2 * n - 1)) (hx : Crosses a b q p)
    (hτ : τ ∈ Icc (2 * (q : ℝ) + c₀) (2 * q + 1 - c₀))
    (hσ : σ ∈ Icc (2 * (p : ℝ) + 1 + c₀) (2 * p + 2 - c₀))
    (he : stair a' (shift c (ψ τ)) = stair a' (shift c (ψ σ))) :
    level lev' c (ψ τ) = lev (2 * q) ∧ level lev' c (ψ σ) = lev (2 * p + 1) := by
  have hn := h.pos
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  obtain ⟨q₀, jq, q0, q1, rfl⟩ : ∃ (q₀ j : ℤ), 0 ≤ q₀ ∧ q₀ < n ∧ q = q₀ + n * j :=
    ⟨q % n, q / n, Int.emod_nonneg q hn'.ne', Int.emod_lt_of_pos q hn',
      (Int.emod_add_mul_ediv q n).symm⟩
  obtain ⟨p₀, jp, p0, p1, rfl⟩ : ∃ (p₀ j : ℤ), 0 ≤ p₀ ∧ p₀ < n ∧ p = p₀ + n * j :=
    ⟨p % n, p / n, Int.emod_nonneg p hn'.ne', Int.emod_lt_of_pos p hn',
      (Int.emod_add_mul_ediv p n).symm⟩
  -- back into the first period
  obtain ⟨τ₀, rfl⟩ : ∃ τ₀, τ = τ₀ + 2 * ((n * jq : ℤ) : ℝ) :=
    ⟨τ - 2 * ((n * jq : ℤ) : ℝ), by ring⟩
  obtain ⟨σ₀, rfl⟩ : ∃ σ₀, σ = σ₀ + 2 * ((n * jp : ℤ) : ℝ) :=
    ⟨σ - 2 * ((n * jp : ℤ) : ℝ), by ring⟩
  have hτ₀ : τ₀ ∈ Icc (2 * (q₀ : ℝ) + c₀) (2 * q₀ + 1 - c₀) := by
    push_cast at hτ
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hσ₀ : σ₀ ∈ Icc (2 * (p₀ : ℝ) + 1 + c₀) (2 * p₀ + 2 - c₀) := by
    push_cast at hσ
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have el : ∀ (m j : ℤ), lev (m + 2 * (n * j)) = lev m := fun m j => by
    rw [show 2 * ((n : ℤ) * j) = j * (2 * n) by ring]
    exact Function.Periodic.int_mul hl j m
  rw [mul_add, el, show 2 * (p₀ + (n : ℤ) * jp) + 1 = 2 * p₀ + 1 + 2 * (n * jp) by ring, el,
    T.period, T.period, level_add_period hl', level_add_period hl']
  rw [T.period, T.period, shift_add_two_mul, shift_add_two_mul,
    stair_add a' fun q => add_mul_eq h.new.periodic_fst q jq,
    stair_add a' fun q => add_mul_eq h.new.periodic_fst q jp] at he
  obtain ⟨kq, -, kq'⟩ := T.knot_vertical q0 q1
  obtain ⟨-, wq, -, -⟩ := T.window (2 * q₀) (by omega) (by omega)
  obtain ⟨-, -, -, wq'⟩ := T.window (2 * q₀ + 1) (by omega) (by omega)
  push_cast at wq wq'
  rw [kq] at wq
  rw [kq'] at wq'
  have t1 := wq.trans_le (T.strictMono.monotone hτ₀.1)
  have t2 := (T.strictMono.monotone hτ₀.2).trans_lt wq'
  have htv : level lev' c (ψ τ₀) = lev (2 * q₀) := by
    rw [level_vertical T.small T.pos ⟨t1.le, t2.le⟩, hlev _ (by omega) (by omega)]
  refine ⟨htv, ?_⟩
  obtain ⟨-, -, kp⟩ := T.knot_vertical p0 p1
  obtain ⟨-, wp, -, -⟩ := T.window (2 * p₀ + 1) (by omega) (by omega)
  obtain ⟨-, -, -, wp'⟩ := T.window (2 * p₀ + 2) (by omega) (by omega)
  push_cast at wp wp'
  rw [kp] at wp
  have s1 := wp.trans_le (T.strictMono.monotone hσ₀.1)
  have s2 := (T.strictMono.monotone hσ₀.2).trans_lt wp'
  rcases lt_or_eq_of_le (show p₀ + 1 ≤ n by omega) with g | g
  · rw [T.knot_horizontal p0 g] at s2
    rw [level_horizontal T.small T.pos ⟨s1.le, s2.le⟩, hlev _ (by omega) (by omega)]
  -- in the three parts of the step the crossing keeps away from the step
  have hp : (p₀ : ℝ) + 1 = n := by rw [← Int.cast_natCast (R := ℝ) n, ← g]; push_cast; ring
  rw [show 2 * (p₀ : ℝ) + 2 = 2 * n by linarith, T.last] at s2
  have hX : Crosses a b q₀ ((n : ℤ) - 1) := by
    obtain ⟨hA, hB⟩ := hx
    rw [show (n : ℤ) - 1 = p₀ by omega]
    have A := fun i => add_mul_eq h.old.periodic_fst i
    have B := fun i => add_mul_eq h.old.periodic_snd i
    simp only [add_right_comm _ ((n : ℤ) * _) 1, A, B] at hA hB
    exact ⟨hA, hB⟩
  have far := h.one_le_abs_step hX
  have hv := abs_le.1 (abs_shift_sub_le T.small.1 (ψ τ₀))
  have eV : stair a' (shift c (ψ τ₀)) = a q₀ := by
    rw [(hasDerivAt_rest (a := a') (q := q₀) (c := c) (by linarith) (by linarith)).1,
      h.fst_eq q₀ q0 q1]
  rw [eV] at he
  have ha' := fun q => (h.new.step_fst q).2
  have notNear : ∀ {x : ℝ}, |x - a' n| ≤ 1 / 4 → a q₀ ≠ x := by
    rintro x hx rfl
    rw [abs_sub_comm] at hx
    linarith
  rcases le_or_gt (ψ σ₀) (2 * (n : ℝ)) with r | r
  · have hmem : ψ σ₀ ∈ Icc (2 * ((n - 1 : ℤ) : ℝ) + 1 + c) (2 * ((n - 1 : ℤ) : ℝ) + 2 - c) := by
      refine ⟨by push_cast; linarith, not_lt.1 fun hlt => ?_⟩
      have := abs_sub_end_le (a := a') (q := (n : ℤ) - 1) (x := ψ σ₀) ha' T.small T.small le_rfl
        ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast at hlt ⊢; linarith)
      rw [sub_add_cancel] at this
      exact notNear this he
    rw [level_horizontal T.small T.pos hmem, hlev _ (by omega) (by omega)]
    congr 1
    omega
  rcases le_or_gt (ψ σ₀) (2 * (n : ℝ) + 1) with r' | r'
  · exact absurd he (notNear (abs_sub_le ha' T.small (q := (n : ℤ))
      ⟨by push_cast; linarith, by push_cast; linarith⟩))
  · have hmem : ψ σ₀ ∈ Icc (2 * ((n : ℤ) : ℝ) + 1 + c) (2 * ((n : ℤ) : ℝ) + 2 - c) := by
      refine ⟨not_lt.1 fun hlt => ?_, by push_cast; linarith⟩
      exact notNear (abs_sub_start_le (a := a') (q := (n : ℤ)) (x := ψ σ₀) ha' T.small T.small
        le_rfl ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast at hlt ⊢; linarith))
        he
    rw [level_horizontal T.small T.pos hmem, hlast]
    congr 1
    omega

/-- **A small step inserted in the last segment.**  A picture of spread data and a picture of the
data with a small step inserted in the last horizontal segment, the levels of the parts kept, are
plane isotopic. -/
theorem planeIsotopic_of_step {D D' : Diagram.PlaneDiagram 1} (h : IsStepData n K a b a' b')
    (hD : IsPicture n a b lev D) (hD' : IsPicture (n + 1) a' b' lev' D')
    (hlev : ∀ m : ℤ, 0 ≤ m → m < 2 * n → lev' m = lev m)
    (hlast : lev' (2 * n + 1) = lev (2 * n - 1)) : D.PlaneIsotopic D' := by
  have hn := h.pos
  obtain ⟨-, -, -, -, -, -, -, hl, -, -⟩ := id hD
  obtain ⟨-, -, -, -, -, -, -, hl', -, -⟩ := id hD'
  obtain ⟨φ, ψ, c, c₀, η, hφ, hψ, T⟩ := exists_stepTiming (K := K) hn
  have hc₀ : 0 < c₀ := T.pos.trans T.lt_window
  let w : ℝ → ℝ := smoothTransition
  have hw : ∀ u, w u ∈ Icc (0 : ℝ) 1 :=
    fun u => ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hN : ∀ u, IsNearCurve n c₀ a b (blend c ψ a a' 0 (w u)) (blend c ψ b b' 1 (w u)) :=
    fun u => h.isNearCurve_blend T (hw u)
  choose F hF hFproj using fun u =>
    (hN u).exists_link h.spread hl hn T.small_window hc₀
  choose E hE using fun u => Diagram.exists_isProjectionOf_of_isGeneric (F u)
    (by simpa only [hFproj u] using (hN u).isGeneric h.spread hn hc₀)
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 i x.2 := by
    intro i
    rw [Subsingleton.elim i 0]
    simp only [hF]
    have hw' : ContDiff ℝ ∞ fun x : ℝ × ℝ => w x.1 := smoothTransition.contDiff.comp contDiff_fst
    have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 / (π / n) := contDiff_snd.div_const _
    have gb : ∀ (f g : ℤ → ℝ) (e : ℝ),
        ContDiff ℝ ∞ fun x : ℝ × ℝ => blend c ψ f g e (w x.1) (x.2 / (π / n)) := fun f g e =>
      ((contDiff_const.sub hw').mul
          ((contDiff_stair_shift f c).comp (ht.add contDiff_const))).add
        (hw'.mul ((contDiff_stair_shift g c).comp ((T.contDiff.comp ht).add contDiff_const)))
    have hwt : ContDiff ℝ ∞ fun x : ℝ × ℝ => weight c₀ (x.2 / (π / n)) :=
      smoothTransition.contDiff.comp
        (contDiff_const.add ((contDiff_sin.comp (contDiff_const.mul ht)).div_const _))
    rw [contDiff_euclidean]
    intro j
    fin_cases j
    · exact gb a a' 0
    · exact gb b b' 1
    · show ContDiff ℝ ∞ fun x : ℝ × ℝ => level lev c₀ (x.2 / (π / n))
      exact (hwt.mul ((contDiff_stair_shift (fun q => lev (2 * q)) c₀).comp ht)).add
        ((contDiff_const.sub hwt).mul
          ((contDiff_stair_shift (fun q => lev (2 * q - 1)) c₀).comp (ht.add contDiff_const)))
  have key := Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic
    (Diagram.numberedIsotopic_of_family F hsmooth zero_le_one E fun u _ => hE u)
  have hcur : ∀ u s, E u 0 s =
      IsNearCurve.plane n (blend c ψ a a' 0 (w u)) (blend c ψ b b' 1 (w u)) s :=
    fun u s => by rw [(hE u).1, hFproj]
  -- the double points along the interpolation
  have dp : ∀ u s t, E u 0 s = E u 0 t → ¬ Diagram.SameParam (0 : Fin 1) 0 s t →
      ∃ (q p : ℤ) (τ σ : ℝ),
        (s / (π / n) = τ ∧ t / (π / n) = σ ∨ t / (π / n) = τ ∧ s / (π / n) = σ) ∧
        Crosses a b q p ∧ τ ∈ Icc (2 * (q : ℝ) + c₀) (2 * q + 1 - c₀) ∧
        σ ∈ Icc (2 * (p : ℝ) + 1 + c₀) (2 * p + 2 - c₀) := by
    intro u s t he hne
    rw [hcur, hcur] at he
    rcases (hN u).plane_sameParam_or_crosses h.spread hn he with
      hk | ⟨q, p, τ, σ, h1, h2, h3, h4, -⟩
    · exact absurd ⟨rfl, hk⟩ hne
    · exact ⟨q, p, τ, σ, h1, h2, h3, h4⟩
  -- the start of the interpolation is a picture of the old data
  obtain ⟨L, hL⟩ := exists_link h.old hl hn T.small T.pos
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric L
    (by simpa only [vertProj_eq_curve hL] using isGeneric_curve h.old hn T.small T.pos)
  have h0 : P = E 0 := by
    refine diagram_eq_of_same_order hP (hE 0) (fun i s => ?_) fun i j s t hst hne => ?_
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [hP.1, vertProj_eq_curve hL, hcur]
      ext k
      fin_cases k <;> simp [IsNearCurve.plane, curve, blend, w, smoothTransition.zero]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have he : E 0 0 s = E 0 0 t := by
        simp only [hP.1, vertProj_eq_curve hL] at hst
        rw [hcur, hcur]
        simp only [IsNearCurve.plane, blend, w, smoothTransition.zero] at hst ⊢
        simpa [curve] using hst
      obtain ⟨q, p, τ, σ, hcase, -, hτ, hσ⟩ := dp 0 s t he hne
      have hτc : τ ∈ Icc (2 * (q : ℝ) + c) (2 * q + 1 - c) :=
        ⟨by linarith [hτ.1, T.lt_window], by linarith [hτ.2, T.lt_window]⟩
      have hσc : σ ∈ Icc (2 * (p : ℝ) + 1 + c) (2 * p + 2 - c) :=
        ⟨by linarith [hσ.1, T.lt_window], by linarith [hσ.2, T.lt_window]⟩
      rw [hL, hL, hF, hF]
      rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simp [e1, e2, level_vertical T.small T.pos hτc, level_horizontal T.small T.pos hσc,
          level_vertical T.small_window hc₀ hτ, level_horizontal T.small_window hc₀ hσ]
  -- its end is a picture of the new data, reparametrised
  obtain ⟨M, hM⟩ := exists_link h.new hl' (Nat.succ_pos n) T.small T.pos
  obtain ⟨Q, hQ⟩ := Diagram.exists_isProjectionOf_of_isGeneric M
    (by simpa only [vertProj_eq_curve hM] using
      isGeneric_curve h.new (Nat.succ_pos n) T.small T.pos)
  have hclock : ∀ s, φ s / (π / ((n : ℝ) + 1)) = ψ (s / (π / n)) := fun s => by
    rw [hψ, div_mul_cancel₀ s (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))]
    push_cast
    rfl
  have hQE : ∀ i t, E 1 i t = Q i (φ t) := fun i t => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hcur, hQ.1, vertProj_eq_curve hM]
    ext k
    fin_cases k <;>
      simp [IsNearCurve.plane, curve, blend, w, smoothTransition.one, hclock]
  have h1 : Q.PlaneIsotopic (E 1) := by
    refine planeIsotopic_of_reparam (φ := fun _ => φ) (fun _ => hφ) hQE fun i j s t hst hne => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hQst : Q 0 (φ s) = Q 0 (φ t) := by rw [← hQE, ← hQE, hst]
    have hne' : ¬ Diagram.SameParam (0 : Fin 1) 0 (φ s) (φ t) := by
      rintro ⟨-, m, hm⟩
      refine hne ⟨rfl, m, ?_⟩
      have : φ s = φ (t + m * (2 * π)) := by rw [hφ.add_int_mul]; linarith
      linarith [hφ.strictMono.injective this]
    obtain ⟨q, p, τ, σ, hcase, hx, hτ, hσ⟩ := dp 1 s t hst hne
    have hx' : stair a' (shift c (ψ (s / (π / n)))) = stair a' (shift c (ψ (t / (π / n)))) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hQst
      simpa [hQ.1, vertProj_eq_curve hM, curve_apply_zero, ← hclock] using this
    rw [(hE 1).2 0 0 s t hst hne, hQ.2 0 0 _ _ hQst hne', hF, hF, hM, hM]
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hx'
    · obtain ⟨l1, l2⟩ := h.levels_at_crossing T hl.periodic hl'.periodic hlev hlast hx hτ hσ hx'
      simp [hclock, e1, e2, l1, l2, level_vertical T.small_window hc₀ hτ,
        level_horizontal T.small_window hc₀ hσ]
    · obtain ⟨l1, l2⟩ :=
        h.levels_at_crossing T hl.periodic hl'.periodic hlev hlast hx hτ hσ hx'.symm
      simp [hclock, e1, e2, l1, l2, level_vertical T.small_window hc₀ hτ,
        level_horizontal T.small_window hc₀ hσ]
  have p0 := hD.planeIsotopic ⟨K, c, L, hn, T.pos, T.small, h.old, hl, hL, hP⟩
  have p1 := hD'.planeIsotopic ⟨K, c, M, Nat.succ_pos n, T.pos, T.small, h.new, hl', hM, hQ⟩
  rw [h0] at p0
  exact p0.trans (key.trans (h1.symm.trans p1.symm))

end LowDimensionalTopology.GridPicture
