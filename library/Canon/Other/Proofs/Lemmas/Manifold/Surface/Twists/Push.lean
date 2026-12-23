import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pushing a point along the core of a band

A point of the core of a band is pushed back along it by a map isotopic to the identity inside the
band, which keeps the height of every point and moves only points near the segment passed over.

## Main results

* `IsAnnularBand.exists_push`
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The point of the core at `t₁` is pushed back to `ρ`, each point keeping its height, and points
at height at least `r` or at a parameter of the period at least `d` away from the segment are
fixed. The map keeps the height and fixes what lies off a window about the segment. -/
theorem IsAnnularBand.exists_push (he : IsAnnularBand I e) {ρ t₁ d r : ℝ} (hd : 0 < d)
    (hdρ : d ≤ ρ) (hρt : ρ ≤ t₁) (ht : t₁ + d ≤ 1) (hwide : t₁ - ρ + 2 * d < 1) (hr : 0 < r) :
    ∃ g : M → M, ∃ f : ℝ × ℝ → ℝ, IsIsotopicToIdIn I (range e) g ∧ Continuous f ∧
      (∀ q, g (e q) = e (f q, q.2)) ∧ f (t₁, 0) = ρ ∧
      (∀ t s, r ≤ |s| ∨ t ∈ Icc (0 : ℝ) 1 \ Ioo (ρ - d) (t₁ + d) → f (t, s) = t) ∧
      (∀ z, z ∉ e '' (Icc 0 (t₁ + d) ×ˢ Icc (-r) r) → g z = z) ∧
      ∀ z, (g z ∈ range e ↔ z ∈ range e) ∧
        (z ∈ range e → extend e Prod.snd (0 : M → ℝ) (g z) = extend e Prod.snd 0 z) := by
  -- a bump along the core
  set m := (ρ + t₁) / 2 with hm
  set R' := (t₁ - ρ) / 2 with hR'
  set R := R' + d with hR
  set c := cos (2 * π * R) with hc
  set k := cos (2 * π * R') - c with hk
  have hπ := pi_pos
  have hk0 : 0 < k := sub_pos.2 (cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg (by positivity) (by rw [hR']; linarith)) (by nlinarith)
    (by rw [hR]; nlinarith))
  set β : ℝ → ℝ := fun t => smoothTransition ((cos (2 * π * (t - m)) - c) / k) with hβ
  have hβs : ContDiff ℝ ∞ β := smoothTransition.contDiff.comp
    (((contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
      contDiff_const).div_const k)
  have hβp : Periodic β 1 := fun t => by
    simp only [hβ]
    rw [show 2 * π * (t + 1 - m) = 2 * π * (t - m) + 2 * π by ring, cos_add_two_pi]
  have hcos : ∀ x y, |x| ≤ |y| → |y| ≤ π → cos y ≤ cos x := fun x y hxy hy => by
    rw [← cos_abs x, ← cos_abs y]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy hxy
  have hβ1 : ∀ t ∈ Icc ρ t₁, β t = 1 := fun t hti => by
    refine smoothTransition.one_of_one_le ((one_le_div hk0).2 (sub_le_sub_right ?_ _))
    refine hcos _ _ ?_ ?_
    · rw [abs_mul (2 * π) (t - m), abs_mul (2 * π) R', abs_of_nonneg (show 0 ≤ R' by linarith)]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
        linarith [hti.1, hti.2]
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (show 0 ≤ R' by linarith))]
      nlinarith
  have hβ0 : ∀ t ∈ Icc (0 : ℝ) 1 \ Ioo (ρ - d) (t₁ + d), β t = 0 := fun t hto => by
    refine smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hk0.le)
    obtain ⟨⟨h0, h1⟩, hout⟩ := hto
    have hR1 : R ≤ |t - m| := by
      by_contra hlt
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 hlt)
      exact hout ⟨by linarith, by linarith⟩
    have hR2 : |t - m| ≤ 1 - R := abs_le.2 ⟨by linarith, by linarith⟩
    set u := |t - m| with hu
    have hcu : cos (2 * π * (t - m)) = cos (2 * π * u) := by
      rw [← cos_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    rw [hcu]
    rcases le_total u (1 / 2) with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (by linarith))
        (by nlinarith) (by nlinarith)
    · rw [← cos_two_pi_sub (2 * π * u)]
      exact cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (by linarith))
        (by nlinarith) (by nlinarith)
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_periodic (hβs.continuous_deriv (by simp))
    (fun t => show deriv β (t + 1) = deriv β t by
      rw [← deriv_comp_add_const, show (fun x => β (x + 1)) = β from funext hβp])
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) * (t₁ - ρ))
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt
    (mul_nonneg (by linarith [(norm_nonneg _).trans (hC 0)]) (by linarith)) hN
  set ε := (t₁ - ρ) / N with hε
  have hε0 : 0 ≤ ε := div_nonneg (by linarith) hN0.le
  have hεC : ε * (C + 1) < 1 := by
    rw [hε, div_mul_eq_mul_div, div_lt_one hN0, mul_comm]
    exact hN
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set w : ℝ × ℝ → ℝ := fun q => -ε * β q.1 * χ q.2 with hw
  have hws : ContDiff ℝ ∞ w :=
    (contDiff_const.mul (hβs.comp contDiff_fst)).mul (χ.contDiff.comp contDiff_snd)
  have hwpos : ∀ q : ℝ × ℝ, 0 < 1 + fderiv ℝ w q (1, 0) := fun q => by
    have hd : HasDerivAt (fun t : ℝ => w (t, q.2)) (-ε * deriv β q.1 * χ q.2) q.1 :=
      ((hβs.differentiable (by simp) q.1).hasDerivAt.const_mul (-ε)).mul_const (χ q.2)
    have hl : HasDerivAt (fun t : ℝ => w (t, q.2)) (fderiv ℝ w q (1, 0)) q.1 :=
      (hws.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 (f := fun t => (t, q.2))
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const _ _))
    rw [hl.unique hd]
    have h1 : |ε * deriv β q.1 * χ q.2| ≤ ε * (C + 1) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε0, abs_of_nonneg (χ.nonneg (x := q.2))]
      refine (mul_le_of_le_one_right (mul_nonneg hε0 (abs_nonneg _)) χ.le_one).trans
        (mul_le_mul_of_nonneg_left ?_ hε0)
      rw [← Real.norm_eq_abs]
      linarith [hC q.1]
    linarith [(abs_le.1 h1).2]
  obtain ⟨T, U, hT⟩ := exists_isotopy_along hws (B := ε) (fun q => by
    rw [hw, abs_mul, abs_mul, abs_neg, abs_of_nonneg hε0,
      abs_of_nonneg (smoothTransition.nonneg _), abs_of_nonneg (χ.nonneg (x := q.2))]
    exact mul_le_of_le_one_right (mul_nonneg hε0 (smoothTransition.nonneg _)) χ.le_one |>.trans
      (mul_le_of_le_one_right hε0 (smoothTransition.le_one _))) ((1 : ℝ), (0 : ℝ)) hwpos
  obtain ⟨g₁, hg₁, hg₁e⟩ := he.exists_isIsotopicToIdIn_apply_eq_add
    (X := fun q => w q • ((1 : ℝ), (0 : ℝ)))
    (fun q => by simp only [hw, Prod.fst_add, Prod.snd_add, add_zero, hβp q.1]) (r := r)
    (fun q hq => by
      simp only [hw]
      rw [show χ q.2 = 0 from χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero,
        zero_smul])
    ⟨T, U, hT⟩ (V := range e) fun x s _ => mem_range_self _
  set f₁ : ℝ × ℝ → ℝ := fun q => q.1 + w q with hf₁
  have hg₁' : ∀ q : ℝ × ℝ, g₁ (e q) = e (f₁ q, q.2) := fun q => by
    rw [hg₁e]
    congr 1
    ext <;> simp [hf₁]
  -- the steps are iterated
  suffices hit : ∀ n ≤ N, ∃ g : M → M, ∃ f : ℝ × ℝ → ℝ, IsIsotopicToIdIn I (range e) g ∧
      Continuous f ∧ (∀ q, g (e q) = e (f q, q.2)) ∧ f (t₁, 0) = t₁ - n * ε ∧
      ∀ t s, r ≤ |s| ∨ t ∈ Icc (0 : ℝ) 1 \ Ioo (ρ - d) (t₁ + d) → f (t, s) = t by
    obtain ⟨g, f, hg, hf, hge, hf0, hfix⟩ := hit N le_rfl
    refine ⟨g, f, hg, hf, hge, by rw [hf0, hε, mul_div_cancel₀ _ hN0.ne']; ring, hfix,
      fun z hz => ?_, fun z => ?_⟩
    · by_cases hze : z ∈ range e
      · obtain ⟨⟨t, s⟩, rfl⟩ := hze
        rw [← he.apply_fract t s] at hz ⊢
        rw [hge]
        congr 2
        refine hfix _ _ ?_
        by_contra hcon
        rw [not_or, not_le, Set.mem_sdiff] at hcon
        obtain ⟨hs, hin⟩ := hcon
        obtain ⟨-, hu⟩ := not_not.1 fun h' => hin
          ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, h'⟩
        exact hz ⟨_, ⟨⟨Int.fract_nonneg t, by linarith⟩, abs_le.1 hs.le⟩, rfl⟩
      · exact hg.apply_of_notMem hze
    · have happ : ∀ q, extend e Prod.snd (0 : M → ℝ) (e q) = q.2 := fun q =>
        (he.factorsThrough (g := Prod.snd) fun _ _ _ => rfl).extend_apply _ q
      refine ⟨⟨fun hz => by_contra fun hze => hze ?_, ?_⟩, ?_⟩
      · rwa [hg.apply_of_notMem hze] at hz
      · rintro ⟨q, rfl⟩
        rw [hge]
        exact mem_range_self _
      · rintro ⟨q, rfl⟩
        rw [hge, happ, happ]
  intro n hn
  induction n with
  | zero => exact ⟨id, Prod.fst, .id, continuous_fst, fun q => rfl, by simp, fun t s _ => rfl⟩
  | succ n ih =>
    obtain ⟨g, f, hg, hf, hge, hf0, hfix⟩ := ih (by omega)
    refine ⟨g₁ ∘ g, fun q => f₁ (f q, q.2), hg₁.comp hg,
      (continuous_fst.add hws.continuous).comp (hf.prodMk continuous_snd),
      fun q => by rw [comp_apply, hge, hg₁'], ?_, fun t s hts => ?_⟩
    · have hin : t₁ - n * ε ∈ Icc ρ t₁ := by
        refine ⟨?_, by nlinarith⟩
        have : (n : ℝ) * ε ≤ N * ε :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ N)) hε0
        rw [hε, mul_div_cancel₀ _ hN0.ne'] at this
        rw [hε]
        linarith
      simp only [hf₁, hw, hf0, hβ1 _ hin, show χ 0 = 1 from χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_self]; exact χ.rIn_pos.le), mul_one]
      push_cast
      ring
    · simp only [hf₁, hw, hfix t s hts]
      rcases hts with h | h
      · rw [show χ s = 0 from χ.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), mul_zero,
          add_zero]
      · rw [hβ0 t h, mul_zero, zero_mul, add_zero]

end Canon
