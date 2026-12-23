/-
The framing relation for turned rectangles.
-/
import Canon.Lemmas.Supplements.TurnedArcs.BallPush
import Canon.Lemmas.Skein.Relative.ArcUnit

/-!
# Full turns of a rectangle

A rectangle of a relative framed link which is turned by `z` full turns about its centre line
changes the class of the link by the factor `(-A³)^z`.

## Main results

* `Supplements.TurnedArcs.exists_isTurn_full`: the class after `z` full turns of one rectangle.
-/

open scoped ContDiff
open Set Skein StripSurgery ArcSurgery ArcUnit KRel

noncomputable section

namespace Supplements.TurnedArcs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Full turns of a rectangle.**  One rectangle of a relative framed link can be turned by `z`
full turns so that the class is multiplied by `(-A³)^z`. -/
theorem exists_isTurn_full (o : Manifold.Orientation I W) (hE : Module.finrank ℝ E = 3) (R : Type*)
    [CommRing R] (A : Rˣ) (h : IsRelLinkParam I N ξ b a) (j₀ : Fin m) (z : ℤ) :
    ∃ (D : Fin m → ℝ × ℝ × W → W) (θ : Fin m → ℝ → ℝ) (η : ℝ), IsTurn o ξ a D θ η ∧
      (∀ j, θ j 0 = 0) ∧ θ j₀ 1 = 2 * Real.pi * z ∧ (∀ j, j ≠ j₀ → θ j 1 = 0) ∧
      IsGermClass o N ξ R A b (fun j => turnRect (D j) (θ j) (a j))
        ((((-(A ^ 3)) ^ z : Rˣ) : R) • Directed.RelSkeinModule.mk o N ξ R A
          (bandSet b ∪ arcSet a)) := by
  classical
  -- a long flat ball along the middle of the rectangle, and its translations
  obtain ⟨ε, φ, hε, hε12, hφ, hinj, hφN, hflat, hplane⟩ :=
    h.exists_flatBall o hE j₀ (t₀ := 1 / 2) (c := 1 / 7) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hDφ⟩ := exists_isPush_of_ball hφ.1 hinj hφ.2.1 5
  set D' : ℝ × ℝ × W → W := fun p => D (p.1, p.2.1 * (4 * ε)⁻¹, p.2.2) with hD'
  have hD'p : IsPush I D' := hD.scale contDiff_const
  -- the angles
  have h0 : ∀ t, t ≤ -2 → turnAngle z t = 0 := fun _ => turnAngle_of_le z
  have h1 : ∀ t, 2 ≤ t → turnAngle z t = z * (2 * Real.pi) := fun _ ht =>
    turnAngle_of_nonneg z (by linarith)
  have hcs := cos_sin_of_turns h0 h1
  set θ : Fin m → ℝ → ℝ := fun j s => if j = j₀ then turnAngle z (7 * (s - 1 / 2)) else 0 with hθ
  have hθj₀ : ∀ s, θ j₀ s = turnAngle z (7 * (s - 1 / 2)) := fun s => if_pos rfl
  have hθj : ∀ j, j ≠ j₀ → ∀ s, θ j s = 0 := fun j hj s => if_neg hj
  have hflatθ : ∀ j s, j ≠ j₀ ∨ 2 ≤ |7 * (s - 1 / 2)| →
      Real.cos (θ j s) = 1 ∧ Real.sin (θ j s) = 0 := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hθj₀]
      exact hcs _ (hs.resolve_left fun h => h hj)
    · rw [hθj j hj]
      exact ⟨Real.cos_zero, Real.sin_zero⟩
  have hθ0 : ∀ j, ∀ s ≤ 3 / 14, θ j s = 0 := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hθj₀, h0 _ (by linarith)]
    · exact hθj j hj s
  have hθ1 : ∀ j, ∀ s, 11 / 14 ≤ s → θ j s = θ j 1 := fun j s hs => by
    by_cases hj : j = j₀
    · rw [hj, hθj₀, hθj₀, h1 _ (by linarith), h1 _ (by norm_num)]
    · rw [hθj j hj, hθj j hj]
  have hend : ∀ j, (Real.cos (θ j 0) = 1 ∧ Real.sin (θ j 0) = 0) ∧
      Real.cos (θ j 1) = 1 ∧ Real.sin (θ j 1) = 0 := fun j =>
    ⟨hflatθ j 0 (Or.inr (by norm_num [abs_le])), hflatθ j 1 (Or.inr (by norm_num [abs_le]))⟩
  have hturn : IsTurn o ξ a (fun _ => D') θ (3 / 14) :=
    { pos := by norm_num
      lt := by norm_num
      push := fun _ => hD'p
      contDiff := fun j => by
        by_cases hj : j = j₀
        · rw [hj, show θ j₀ = fun s => turnAngle z (7 * (s - 1 / 2)) from funext hθj₀]
          exact (contDiff_turnAngle z).comp (by fun_prop)
        · rw [show θ j = fun _ => 0 from funext (hθj j hj)]
          exact contDiff_const
      left := fun j s hs => by rw [hθ0 j s hs, hθ0 j 0 (by norm_num)]
      right := fun j s hs => hθ1 j s (by linarith)
      sin_left := fun j => (hend j).1.2
      sin_right := fun j => (hend j).2.2
      positive := fun j s _ hs => by
        by_cases hj : j = j₀
        · rw [hj]
          have h2 : |7 * (s - 1 / 2)| < 2 := not_le.1 fun h => hs (hflatθ j s (Or.inr h)).2
          rw [abs_lt] at h2
          exact isPositiveAt_of_flat hφ.1 hφ.2.1 hDφ (by norm_num) hε hflat
            ⟨by linarith [h2.1], by linarith [h2.2]⟩
        · exact absurd (hflatθ j s (Or.inl hj)).2 hs
      ends := fun j => by
        simpa only [(hend j).1.1, (hend j).2.1, mul_one] using h.2.2.2.2.2.2.2.1 j
      surjective := h.2.2.2.2.2.2.2.2 }
  -- the widths
  set w : Fin m → ℝ → ℝ := fun j s => if j = j₀ then taperFun (1 / 14) ε s else 1 with hw
  have hwj₀ : ∀ s, w j₀ s = taperFun (1 / 14) ε s := fun s => if_pos rfl
  have hwj : ∀ j, j ≠ j₀ → ∀ s, w j s = 1 := fun j hj s => if_neg hj
  have ht : IsTaper ε (taperFun (1 / 14) ε) := isTaper_taperFun hε (by linarith)
  have hwε : ∀ s ∈ Icc (1 / 14 : ℝ) (13 / 14), w j₀ s = ε := fun s hs => by
    rw [hwj₀, taperFun_eq (by norm_num) hs.1 (by linarith [hs.2])]
  have hwidth : IsWidth 1 w :=
    { pos := one_pos
      le_one := le_rfl
      contDiff := fun j => by
        by_cases hj : j = j₀
        · rw [hj, show w j₀ = taperFun (1 / 14) ε from funext hwj₀]
          exact ht.contDiff
        · rw [show w j = fun _ => 1 from funext (hwj j hj)]
          exact contDiff_const
      width_pos := fun j s hs => by
        by_cases hj : j = j₀
        · rw [hj, hwj₀]
          exact ht.width_pos s hs
        · rw [hwj j hj]
          exact one_pos
      width_le_one := fun j s hs => by
        by_cases hj : j = j₀
        · rw [hj, hwj₀]
          exact ht.width_le_one s hs
        · rw [hwj j hj]
      width_ends := fun j => by
        by_cases hj : j = j₀
        · rw [hj, hwj₀, hwj₀]
          exact ⟨ht.width_zero, ht.width_one⟩
        · exact ⟨hwj j hj 0, hwj j hj 1⟩ }
  -- the narrowed rectangle runs through the ball as the flat strip
  have hwide : IsArcWide I o N ξ b (narrowArc w a) φ j₀ (1 / 2) (1 / 7) 1 :=
    isArcWide_narrowArc h j₀ (by norm_num) (by norm_num) (by norm_num) hε hε12 hφ hφN hflat
      hplane hwidth.contDiff hwidth.width_pos hwidth.width_le_one hwidth.width_ends fun s hs =>
        hwε s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  -- the turned rectangle is the surgery along the turning strip
  let ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun j => j.elim0
  have hcongr : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      narrowArc w (fun j => turnRect D' (θ j) (a j)) j p =
        arcs (narrowArc w a) φ j₀ (1 / 2) (1 / 7) 1 (angleStrip (turnAngle z)) j p := by
    rintro j ⟨σ, s⟩ hp
    rw [narrowArc_apply, turnRect]
    have ht : (σ - 1 / 2) / (1 / 7) = 7 * (σ - 1 / 2) := by ring
    by_cases hj : j = j₀ ∧ |(σ - 1 / 2) / (1 / 7)| ≤ 9 / 4
    · obtain ⟨rfl, hσ⟩ := hj
      rw [arcs_of_le hσ]
      rw [ht] at hσ ⊢
      have hσ' := abs_le.1 hσ
      have hs := hp.2
      have hc := abs_le.1 (Real.abs_cos_le_one (θ j σ))
      have hy : |s / 4 * Real.cos (θ j σ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> nlinarith [hs.1, hs.2]
      have e1 := hflat (7 * (σ - 1 / 2)) ⟨by linarith, by linarith⟩ (s / 4 * Real.cos (θ j σ))
        (abs_le.1 (hy.trans (by norm_num)))
      have e2 : a j (σ, ε * s * Real.cos (θ j σ)) =
          φ !₂[7 * (σ - 1 / 2), s / 4 * Real.cos (θ j σ), 0] := by
        rw [e1]
        congr 2 <;> ring
      have hn : ‖(!₂[7 * (σ - 1 / 2), s / 4 * Real.cos (θ j σ), 0] : EuclideanSpace ℝ (Fin 3))‖ ≤
          5 := by
        rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        nlinarith [sq_le_sq' hσ'.1 hσ'.2, (sq_le_one_iff_abs_le_one _).2 hy]
      simp only [hwε σ ⟨by linarith, by linarith⟩, e2, hD', hDφ _ _ hn, angleStrip, one_mul, ← hθj₀]
      congr 1
      ext i
      fin_cases i
      · simp
      · simp
      · simp
        field_simp
    · rw [arcs_of_not hj, narrowArc_apply]
      obtain ⟨hc, hs⟩ := hflatθ j σ (by
        by_contra hcon
        push Not at hcon
        exact hj ⟨hcon.1, by rw [ht]; linarith [hcon.2]⟩)
      simp only [hc, hs, mul_one, mul_zero, hD'p.zero]
  have hsurg := bands_fin_zero b φ ℓ ▸
    isRelLinkParam_surgery hwide (isStripOn_angleStrip (contDiff_turnAngle z) h0 h1 ℓ)
  have hiso := h.relBandIsotopic_narrow one_pos le_rfl hwidth.contDiff hwidth.width_pos
    hwidth.width_le_one hwidth.width_ends
  rw [thinBand_one] at hiso
  refine ⟨fun _ => D', θ, 3 / 14, hturn, fun j => hθ0 j 0 (by norm_num), ?_,
    fun j hj => hθj j hj 1, 1, w, hwidth, ?_, ?_⟩
  · rw [hθj₀, h1 _ (by norm_num)]
    ring
  · rw [thinBand_one]
    exact isRelLinkParam_congr hsurg hcongr
  · rw [thinBand_one, arcSet_congr hcongr,
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o N ξ R A hiso,
      ← mk_surgerySet_angleStrip hwide R A ℓ (contDiff_turnAngle z) h0 h1, surgerySet,
      bands_fin_zero]

end Supplements.TurnedArcs
