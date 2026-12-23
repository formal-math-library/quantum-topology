/-
Partitions of unity of the product of a line with a three-manifold by functions on small balls.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxChart
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ComponentFunction
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Partitions of unity in small balls

Finitely many coordinates by open sets of `ℂ × ℂ`, moved in time, cover the product of the line with
a closed three-manifold `Y`.  For each large `ρ` there is a partition of unity by functions with
support in balls of radius `1 / ρ` in these coordinates.  Their derivatives are at most a multiple
of `ρ`, and the number of the functions that are not zero near a point is bounded.

## Main result

* `SeibergWitten.VortexPosition.exists_partition_of_boxes`
-/

open EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface (contMDiff_pathDeriv pathDeriv pathDeriv_comp pathDeriv_congr
  pathDeriv_mul unit)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.VortexPosition

/-- There is a smooth function of one variable whose translates by integers have the sum one. -/
theorem exists_sum_sub_int_eq_one : ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) ∧
    (∀ x, 1 ≤ |x| → τ x = 0) ∧ ∀ x₀, ∃ T : Finset ℤ, T.card ≤ 4 ∧ ∀ᶠ x in 𝓝 x₀,
      (∀ n ∉ T, τ (x - n) = 0) ∧ ∑ n ∈ T, τ (x - n) = 1 := by
  set S := Real.smoothTransition with hS
  have h0 : ∀ x, 1 ≤ |x| → S (x + 1) - S x = 0 := fun x hx => by
    obtain h | h := le_abs.1 hx
    · rw [hS, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le h, sub_self]
    · rw [hS, Real.smoothTransition.zero_of_nonpos (by linarith),
        Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  refine ⟨fun x => S (x + 1) - S x, (Real.smoothTransition.contDiff.comp
    (contDiff_id.add contDiff_const)).sub Real.smoothTransition.contDiff,
    fun x => ⟨sub_nonneg.2 (Real.smoothTransition.monotone (by linarith)),
      (sub_le_self _ (Real.smoothTransition.nonneg x)).trans (Real.smoothTransition.le_one _)⟩, h0,
    fun x₀ => ?_⟩
  set k := ⌊x₀⌋
  refine ⟨(Finset.range 4).map ⟨fun m : ℕ => k - 1 + m, fun m n h => by simpa using h⟩, by simp, ?_⟩
  have h1 := Int.floor_le x₀
  have h2 := Int.lt_floor_add_one x₀
  filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 < x₀ by linarith)
    (show x₀ < k + 2 by linarith)] with x hx
  refine ⟨fun n hn => h0 _ ?_, ?_⟩
  · by_contra! h
    rw [abs_lt] at h
    have h3 : k - 2 < n := by exact_mod_cast (by push_cast; linarith [hx.1] : ((k - 2 : ℤ) : ℝ) < n)
    have h4 : n < k + 3 := by exact_mod_cast (by push_cast; linarith [hx.2] : (n : ℝ) < (k + 3 : ℤ))
    refine hn (Finset.mem_map.2 ⟨(n - k + 1).toNat, Finset.mem_range.2 (by omega), ?_⟩)
    show k - 1 + ((n - k + 1).toNat : ℤ) = n
    omega
  · have h3 := Finset.sum_range_sub' (fun m : ℕ => S (x - (k - 1 + m) + 1)) 4
    rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun m _ => ?_).trans (h3.trans ?_)
    · show S (x - ((k - 1 + m : ℤ) : ℝ) + 1) - S (x - ((k - 1 + m : ℤ) : ℝ)) = _
      push_cast
      congr 2
      ring
    · rw [hS, Real.smoothTransition.one_of_one_le (by push_cast; linarith [hx.1]),
        Real.smoothTransition.zero_of_nonpos (by push_cast; linarith [hx.2]), sub_zero]

/-- There is a smooth function with support in a ball of `ℂ × ℂ` whose translates by a lattice have
the sum one. -/
theorem exists_sum_sub_lattice_eq_one : ∃ (β : ℂ × ℂ → ℝ) (c : (Fin 4 → ℤ) → ℂ × ℂ),
    ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧ (∀ x, 2 ≤ ‖x‖ → β x = 0) ∧
      ∀ x₀, ∃ T : Finset (Fin 4 → ℤ), T.card ≤ 256 ∧ ∀ᶠ x in 𝓝 x₀,
        (∀ l ∉ T, β (x - c l) = 0) ∧ ∑ l ∈ T, β (x - c l) = 1 := by
  obtain ⟨τ, hτ, hτ0, hτ1, hτT⟩ := exists_sum_sub_int_eq_one
  choose T hT hT1 using hτT
  let κ : Fin 4 → ℂ × ℂ → ℝ :=
    ![fun x => x.1.re, fun x => x.1.im, fun x => x.2.re, fun x => x.2.im]
  have hκ (k : Fin 4) : ContDiff ℝ ∞ (κ k) := by
    fin_cases k
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_snd
  let c : (Fin 4 → ℤ) → ℂ × ℂ := fun l => (⟨l 0, l 1⟩, ⟨l 2, l 3⟩)
  have hc (x : ℂ × ℂ) (l : Fin 4 → ℤ) (k : Fin 4) : κ k (x - c l) = κ k x - l k := by
    fin_cases k <;> rfl
  refine ⟨fun x => ∏ k, τ (κ k x), c, contDiff_prod fun k _ => hτ.comp (hκ k),
    fun x => ⟨Finset.prod_nonneg fun k _ => (hτ0 _).1,
      Finset.prod_le_one (fun k _ => (hτ0 _).1) fun k _ => (hτ0 _).2⟩, fun x hx => ?_, fun x₀ =>
      ⟨Fintype.piFinset fun k => T (κ k x₀), ?_, ?_⟩⟩
  · by_contra h
    have h1 (k : Fin 4) : |κ k x| < 1 := by
      by_contra! h1
      exact h (Finset.prod_eq_zero (Finset.mem_univ k) (hτ1 _ h1))
    have h2 := (Complex.norm_le_abs_re_add_abs_im x.1).trans_lt (add_lt_add (h1 0) (h1 1))
    have h3 := (Complex.norm_le_abs_re_add_abs_im x.2).trans_lt (add_lt_add (h1 2) (h1 3))
    rw [one_add_one_eq_two] at h2 h3
    exact (max_lt h2 h3).not_ge hx
  · rw [Fintype.card_piFinset]
    exact (Finset.prod_le_prod' fun k _ => hT _).trans (by simp)
  · have h1 (k : Fin 4) := (hκ k).continuous.continuousAt.eventually (hT1 (κ k x₀))
    filter_upwards [eventually_all.2 h1] with x hx
    simp only [hc]
    refine ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 hl)
      exact Finset.prod_eq_zero (Finset.mem_univ k) ((hx k).1 _ hk)
    · exact (Finset.prod_univ_sum (fun k => T (κ k x₀)) fun k n => τ (κ k x - n)).symm.trans
        (Finset.prod_eq_one fun k _ => (hx k).2)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- A function with compact support in a chart is a sum of functions on small balls. -/
theorem exists_sum_of_chart {Θ : OpenPartialHomeomorph (ℝ × Y) (ℂ × ℂ)}
    (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Θ Θ.source) {θ : ℝ × Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ θ) (h0 : ∀ p, 0 ≤ θ p) {K : Set (ℝ × Y)}
    (hK : IsCompact K) (hK0 : K.Nonempty) (hθK : ∀ p ∉ K, θ p = 0) (hKs : K ⊆ Θ.source) :
    ∃ C, ∀ ρ, C ≤ ρ → ∃ (χ : (Fin 4 → ℤ) → ℝ × Y → ℝ) (c : (Fin 4 → ℤ) → ℂ × ℂ),
      (∀ l, closedBall (c l) (1 / ρ) ⊆ Θ.target ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ l) ∧
        tsupport (χ l) ⊆ Θ.symm '' ball (c l) (1 / ρ) ∧ ∀ p, 0 ≤ χ l p ∧ χ l p ≤ θ p ∧
          ∀ k, |pathDeriv e (fun t y => χ l (t, y)) p.1 p.2 (unit k)| ≤ C * ρ) ∧
      ∀ p, ∃ S : Finset (Fin 4 → ℤ), S.card ≤ 256 ∧ ∀ᶠ p' in 𝓝 p, (∀ l ∉ S, χ l p' = 0) ∧
        ∑ l ∈ S, χ l p' = θ p' := by
  obtain ⟨β, c, hβ, hβ0, hβ2, hβT⟩ := exists_sum_sub_lattice_eq_one
  obtain ⟨F, hF, hFΘ, -⟩ := FurtherProofs.PropertyP.exists_contMDiff_eqOn
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) hK.isClosed univ_mem (f := Θ) fun p hp =>
      ⟨_, Θ.open_source.mem_nhds (hKs hp), Θ, hΘ, fun _ _ => rfl⟩
  -- the constants
  have hβc : HasCompactSupport β := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 2) fun x hx => mem_closedBall_zero_iff.2 (not_lt.1 fun h =>
      hx (hβ2 x h.le))
  obtain ⟨B, hB⟩ := (hβ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hβc.fderiv (𝕜 := ℝ))
  have h1 (k : Fin 4) := hK.exists_bound_of_continuousOn
    (contMDiff_pathDeriv he (f := fun t y => θ (t, y)) hθ (unit k)).continuous.continuousOn
  have h2 (k : Fin 4) := hK.exists_bound_of_continuousOn
    (contMDiff_pathDeriv he (f := fun t y => F (t, y)) hF (unit k)).continuous.continuousOn
  choose B₁ hB₁ using h1
  choose B₂ hB₂ using h2
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hθ.continuous.continuousOn
  have hΘK : Θ '' K ⊆ Θ.target := (image_mono hKs).trans Θ.image_source_eq_target.subset
  obtain ⟨δ, hδ, hδt⟩ := (hK.image_of_continuousOn
    (Θ.continuousOn.mono hKs)).exists_cthickening_subset_open Θ.open_target hΘK
  refine ⟨max (max 1 (2 / δ)) (∑ k, (|B₁ k| + 4 * |B₀| * |B| * |B₂ k|)), fun ρ hρ => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hρδ : 2 / ρ ≤ δ := by
    rw [div_le_iff₀ hρ0, mul_comm, ← div_le_iff₀ hδ]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  let χ : (Fin 4 → ℤ) → ℝ × Y → ℝ := fun l p => θ p * β ((4 * ρ) • F p - c l)
  have hsupp (l : Fin 4 → ℤ) {p : ℝ × Y} (hp : p ∈ tsupport (χ l)) :
      p ∈ K ∧ ‖Θ p - (4 * ρ)⁻¹ • c l‖ ≤ 1 / (2 * ρ) := by
    have h3 : IsClosed (K ∩ {p | ‖F p - (4 * ρ)⁻¹ • c l‖ ≤ 1 / (2 * ρ)}) :=
      hK.isClosed.inter (isClosed_le (hF.continuous.sub continuous_const).norm continuous_const)
    have h4 := closure_minimal (fun p hp => ?_) h3 hp
    · rw [← hFΘ h4.1]
      exact h4
    · obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 hp
      have h7 : ‖(4 * ρ) • F p - c l‖ < 2 := not_le.1 fun h => h6 (hβ2 _ h)
      have h8 : F p - (4 * ρ)⁻¹ • c l = (4 * ρ)⁻¹ • ((4 * ρ) • F p - c l) := by
        rw [smul_sub, inv_smul_smul₀ (by positivity)]
      refine ⟨not_not.1 (mt (hθK p) h5), ?_⟩
      show ‖F p - (4 * ρ)⁻¹ • c l‖ ≤ 1 / (2 * ρ)
      rw [h8, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h7.le (by positivity)).trans_eq ?_
      field_simp
      norm_num
  have hc (l : Fin 4 → ℤ) : ∃ c' : ℂ × ℂ, closedBall c' (1 / ρ) ⊆ Θ.target ∧
      tsupport (χ l) ⊆ Θ.symm '' ball c' (1 / ρ) := by
    have h12 : 1 / (2 * ρ) < 1 / ρ := one_div_lt_one_div_of_lt hρ0 (by linarith)
    obtain h3 | ⟨p, hp⟩ := (tsupport (χ l)).eq_empty_or_nonempty
    · obtain ⟨p, hp⟩ := hK0
      refine ⟨Θ p, (closedBall_subset_cthickening (mem_image_of_mem Θ hp) _).trans
        ((cthickening_mono ?_ _).trans hδt), h3 ▸ empty_subset _⟩
      exact le_trans (by gcongr; norm_num) hρδ
    · obtain ⟨hpK, h4⟩ := hsupp l hp
      refine ⟨(4 * ρ)⁻¹ • c l, fun x hx => hδt (closedBall_subset_cthickening
        (mem_image_of_mem Θ hpK) _ (mem_closedBall_iff_norm.2 ?_)), fun q hq => ?_⟩
      · refine (norm_sub_le_norm_sub_add_norm_sub _ ((4 * ρ)⁻¹ • c l) _).trans (le_trans ?_ hρδ)
        rw [norm_sub_rev _ (Θ p)]
        have h5 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
        rw [h5]
        exact add_le_add (mem_closedBall_iff_norm.1 hx) (h4.trans h12.le)
      · obtain ⟨hqK, h5⟩ := hsupp l hq
        exact ⟨Θ q, mem_ball_iff_norm.2 (h5.trans_lt h12), Θ.left_inv (hKs hqK)⟩
  choose c' hc' using hc
  have hβF (l : Fin 4 → ℤ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p => β ((4 * ρ) • F p - c l) :=
    ContMDiff.comp (g := fun w : ℂ × ℂ => β ((4 * ρ) • w - c l)) (hβ.comp
      ((contDiff_id.const_smul (4 * ρ)).sub contDiff_const)).contMDiff hF
  refine ⟨χ, c', fun l => ⟨(hc' l).1, hθ.mul (hβF l), (hc' l).2, fun p =>
    ⟨mul_nonneg (h0 p) (hβ0 _).1, mul_le_of_le_one_right (h0 p) (hβ0 _).2, fun k => ?_⟩⟩,
      fun p => ?_⟩
  · refine le_trans (b := (|B₁ k| + 4 * |B₀| * |B| * |B₂ k|) * ρ) ?_ ?_
    · by_cases hp : p ∈ K
      · have h3 : HasFDerivAt (fun w : ℂ × ℂ => β ((4 * ρ) • w - c l))
            ((fderiv ℝ β ((4 * ρ) • F p - c l)).comp
              ((4 * ρ) • ContinuousLinearMap.id ℝ (ℂ × ℂ))) (F p) :=
          HasFDerivAt.comp (F p) (hβ.differentiable (by simp) _).hasFDerivAt
            (((hasFDerivAt_id (F p)).const_smul (4 * ρ)).sub_const (c l))
        have h4 := pathDeriv_comp (e := e) (f := fun t y => F (t, y))
          (g := fun w : ℂ × ℂ => β ((4 * ρ) • w - c l)) (t := p.1) (y := p.2)
          ((hF p).mdifferentiableAt (by simp)) h3.differentiableAt (unit k)
        have h5 := pathDeriv_mul (e := e) (c := fun t y => θ (t, y))
          (f := fun t y => β ((4 * ρ) • F (t, y) - c l)) (t := p.1) (y := p.2)
          ((hθ p).mdifferentiableAt (by simp)) ((hβF l p).mdifferentiableAt (by simp)) (unit k)
        have h6 : |β ((4 * ρ) • F p - c l)| ≤ 1 := (abs_of_nonneg (hβ0 _).1).trans_le (hβ0 _).2
        have h7 : ‖fderiv ℝ β ((4 * ρ) • F p - c l)
            ((4 * ρ) • pathDeriv e (fun t y => F (t, y)) p.1 p.2 (unit k))‖ ≤
              |B| * (4 * ρ * |B₂ k|) := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          · exact (hB _).trans (le_abs_self B)
          · exact (hB₂ k p hp).trans (le_abs_self _)
        refine (congrArg abs h5).trans_le ((abs_add_le _ _).trans ?_)
        rw [h4, h3.fderiv, abs_mul, abs_mul]
        have h8 := (hB₁ k p hp).trans (le_abs_self _)
        have h9 := (hB₀ p hp).trans (le_abs_self _)
        calc _ ≤ |B₁ k| * 1 + |B₀| * (|B| * (4 * ρ * |B₂ k|)) :=
              add_le_add (mul_le_mul h8 h6 (abs_nonneg _) (abs_nonneg _))
                (mul_le_mul h9 h7 (norm_nonneg _) (abs_nonneg _))
          _ ≤ |B₁ k| * ρ + |B₀| * (|B| * (4 * ρ * |B₂ k|)) := by gcongr
          _ = _ := by ring
      · have h3 : pathDeriv e (fun t y => χ l (t, y)) p.1 p.2 =
            pathDeriv e (fun _ _ => (0 : ℝ)) p.1 p.2 := by
          refine pathDeriv_congr ?_
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
          simp [χ, hθK q hq]
        have h4 : pathDeriv e (fun _ _ => (0 : ℝ)) p.1 p.2 (unit k) = 0 := by
          simp [pathDeriv, FrameHodge.frameDeriv_constant]
        rw [h3, h4, abs_zero]
        positivity
    · have h3 := Finset.single_le_sum (f := fun k => |B₁ k| + 4 * |B₀| * |B| * |B₂ k|)
        (fun _ _ => by positivity) (Finset.mem_univ k)
      gcongr
      exact h3.trans (le_max_right _ _)
  · obtain ⟨S, hS, h3⟩ := hβT ((4 * ρ) • F p)
    have h4 : Continuous fun q => (4 * ρ) • F q :=
      (continuous_const_smul (4 * ρ)).comp hF.continuous
    refine ⟨S, hS, (h4.continuousAt.eventually h3).mono fun q hq => ⟨fun l hl => ?_, ?_⟩⟩
    · rw [show χ l q = θ q * β ((4 * ρ) • F q - c l) from rfl, hq.1 l hl, mul_zero]
    · rw [← Finset.mul_sum, hq.2, mul_one]

/-- **Partitions of unity** in small balls of coordinates of `ℝ × Y`. -/
theorem exists_partition_of_boxes {κ : Type*} {Φ : κ → ℂ × ℂ → ℝ × Y}
    {U : κ → Set (ℂ × ℂ)} (hU : ∀ j, IsOpen (U j))
    (hΦ : ∀ j, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (Φ j) (U j) ∧ InjOn (Φ j) (U j) ∧
      ∀ p ∈ U j, Function.Injective (boxDeriv (Φ j) p))
    (hcov : ∀ y, ∃ j, ∃ p ∈ U j, (Φ j p).2 = y) : ∃ (C : ℝ) (N : ℕ), ∀ ρ, C ≤ ρ →
      ∃ (σ : Type) (χ : σ → ℝ × Y → ℝ) (j : σ → κ) (s : σ → ℝ) (c : σ → ℂ × ℂ),
        (∀ i, closedBall (c i) (1 / ρ) ⊆ U (j i) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ i) ∧
          tsupport (χ i) ⊆ (fun x => raise (s i) (Φ (j i) x)) '' ball (c i) (1 / ρ) ∧
          ∀ t y, 0 ≤ χ i (t, y) ∧ ∀ k, |pathDeriv e (fun t y => χ i (t, y)) t y (unit k)| ≤ C * ρ) ∧
        ∀ p, ∃ S : Finset σ, S.card ≤ N ∧ ∀ᶠ p' in 𝓝 p, (∀ i ∉ S, χ i p' = 0) ∧
          ∑ i ∈ S, χ i p' = 1 := by
  have hbox (j : κ) : IsBox (fun _ : Y => ContinuousLinearMap.id ℝ _) (U j) (Φ j)
      (fun _ => ContinuousLinearMap.id ℝ _) :=
    ⟨(hΦ j).1, (hΦ j).2.1, (hΦ j).2.2, contDiffOn_const, fun _ _ _ => rfl⟩
  choose Θ hΘs hΘt _ hΘΦ hΘ _ using fun j => (hbox j).exists_openPartialHomeomorph (hU j)
  -- windows in the charts
  have hwin (y : Y) : ∃ (j : κ) (t a : ℝ) (V : Set Y), 0 < a ∧ IsOpen V ∧ y ∈ V ∧
      Icc (t - a) (t + a) ×ˢ V ⊆ (Θ j).source := by
    obtain ⟨j, p, hp, rfl⟩ := hcov y
    have h1 : Φ j p ∈ (Θ j).source := hΘs j ▸ mem_image_of_mem _ hp
    obtain ⟨I, hI, V, hV, h2⟩ := mem_nhds_prod_iff.1 ((Θ j).open_source.mem_nhds h1)
    obtain ⟨a, ha, h3⟩ := nhds_basis_closedBall.mem_iff.1 hI
    obtain ⟨V', h4, h5, h6⟩ := mem_nhds_iff.1 hV
    refine ⟨j, (Φ j p).1, a, V', ha, h5, h6, (prod_mono ?_ h4).trans h2⟩
    rwa [← Real.closedBall_eq_Icc]
  choose j t a V ha hV hyV hwin using hwin
  obtain ⟨M, y, hy⟩ : ∃ (M : ℕ) (y : Fin M → Y), univ ⊆ ⋃ m, V (y m) := by
    obtain ⟨F, -, hF⟩ := isCompact_univ.elim_nhds_subcover V fun y _ => (hV y).mem_nhds (hyV y)
    refine ⟨F.card, fun m => F.equivFin.symm m, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF hx)
    exact mem_iUnion.2 ⟨F.equivFin ⟨y, hy⟩, by simpa using hxy⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ
    (fun m => V (y m)) (fun m => hV _) hy
  obtain ⟨τ, hτ, hτ0, hτ1, hτT⟩ := exists_sum_sub_int_eq_one
  let θ : Fin M → ℝ × Y → ℝ := fun m p => f m p.2 * τ ((p.1 - t (y m)) / a (y m))
  let K : Fin M → Set (ℝ × Y) := fun m =>
    Icc (t (y m) - a (y m)) (t (y m) + a (y m)) ×ˢ insert (y m) (tsupport (f m))
  have hparts (m : Fin M) := exists_sum_of_chart he (hΘ (j (y m))) (θ := θ m) (K := K m)
    (((f m).contMDiff.comp contMDiff_snd).mul (hτ.contMDiff.comp
      (ContMDiff.comp (g := fun s : ℝ => (s - t (y m)) / a (y m)) 
        ((contDiff_id.sub contDiff_const).div_const _).contMDiff contMDiff_fst)))
    (fun p => mul_nonneg (f.nonneg m _) (hτ0 _).1)
    (isCompact_Icc.prod ((isClosed_tsupport _).isCompact.insert _))
    ⟨(t (y m), y m), by simp [(ha _).le], mem_insert _ _⟩ (fun p hp => ?_)
    ((prod_mono_right (insert_subset (hyV _) (hf m))).trans (hwin (y m)))
  swap
  · by_contra h
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    have h3 : |(p.1 - t (y m)) / a (y m)| < 1 := not_le.1 fun h => h2 (hτ1 _ h)
    rw [abs_div, abs_of_pos (ha (y m)), div_lt_one (ha _), abs_lt] at h3
    exact hp ⟨⟨by linarith, by linarith⟩, mem_insert_of_mem _ (subset_tsupport _ h1)⟩
  choose C hC using hparts
  refine ⟨1 + ∑ m, |C m|, M * 1024, fun ρ hρ => ?_⟩
  have hCρ (m : Fin M) : C m ≤ ρ :=
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ m))).trans ((le_add_of_nonneg_left zero_le_one).trans hρ)
  choose χ c h1 S hS using fun m => hC m ρ (hCρ m)
  refine ⟨(_ : (_ : Fin M) × ℤ) × (Fin 4 → ℤ),
    fun i p => χ i.1.1 i.2 (p.1 - i.1.2 * a (y i.1.1), p.2), fun i => j (y i.1.1),
    fun i => i.1.2 * a (y i.1.1), fun i => c i.1.1 i.2, fun i => ?_, fun p => ?_⟩
  · obtain ⟨⟨m, n⟩, l⟩ := i
    obtain ⟨h2, h3, h4, h5⟩ := h1 m l
    have h6 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × Y => (p.1 - n * a (y m), p.2) :=
      (ContMDiff.comp (g := fun s : ℝ => s - n * a (y m))
        (contDiff_id.sub contDiff_const).contMDiff contMDiff_fst).prodMk contMDiff_snd
    refine ⟨hΘt (j (y m)) ▸ h2, h3.comp h6, fun p hp => ?_, fun t' y' => ⟨(h5 _).1, fun k => ?_⟩⟩
    · obtain ⟨x, hx, hxp⟩ := h4 (tsupport_comp_subset_preimage (χ m l) h6.continuous hp)
      refine ⟨x, hx, ?_⟩
      rw [hΘΦ] at hxp
      simp [raise, hxp]
    · have h7 : pathDeriv e (fun t y' => χ m l (t - n * a (y m), y')) t' y' (unit k) =
          pathDeriv e (fun t y' => χ m l (t, y')) (t' - n * a (y m)) y' (unit k) := by
        simp only [pathDeriv]
        rw [deriv_comp_sub_const (fun t => χ m l (t, y'))]
      refine (congrArg abs h7).trans_le (((h5 (t' - n * a (y m), y')).2.2 k).trans ?_)
      have h8 := Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ m)
      have h9 : 0 ≤ ρ := le_trans (by positivity) hρ
      gcongr
      exact ((le_abs_self _).trans h8).trans (le_add_of_nonneg_left zero_le_one)
  · choose T hT hT1 using fun m => hτT ((p.1 - t (y m)) / a (y m))
    have hθ (m : Fin M) (n : ℤ) (q : ℝ × Y) :
        θ m (q.1 - n * a (y m), q.2) = f m q.2 * τ ((q.1 - t (y m)) / a (y m) - n) := by
      have h2 := (ha (y m)).ne'
      simp only [θ]
      congr 2
      field_simp
      ring
    refine ⟨(Finset.univ.sigma T).sigma fun i => S i.1 (p.1 - i.2 * a (y i.1), p.2), ?_, ?_⟩
    · rw [Finset.card_sigma]
      refine (Finset.sum_le_card_nsmul _ _ 256 fun i _ => (hS _ _).1).trans ?_
      rw [Finset.card_sigma, smul_eq_mul, show M * 1024 = M * 4 * 256 by ring]
      gcongr
      refine (Finset.sum_le_card_nsmul _ _ 4 fun m _ => hT m).trans ?_
      simp
    · have h2 (m : Fin M) : ContinuousAt (fun q : ℝ × Y => (q.1 - t (y m)) / a (y m)) p := by
        fun_prop
      have h3 (i : (_ : Fin M) × ℤ) :
          ContinuousAt (fun q : ℝ × Y => (q.1 - i.2 * a (y i.1), q.2)) p := by
        fun_prop
      filter_upwards [eventually_all.2 fun m => (h2 m).eventually (hT1 m),
        (Filter.eventually_all_finset (Finset.univ.sigma T)).2 fun i _ =>
          (h3 i).eventually (hS i.1 (p.1 - i.2 * a (y i.1), p.2)).2] with q h4 h5
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨m, n⟩, l⟩ hi
        by_cases hn : n ∈ T m
        · have hmn : (⟨m, n⟩ : (_ : Fin M) × ℤ) ∈ Finset.univ.sigma T :=
            Finset.mem_sigma.2 ⟨Finset.mem_univ m, hn⟩
          exact (h5 _ hmn).1 l fun hl => hi (Finset.mem_sigma.2 ⟨hmn, hl⟩)
        · obtain ⟨-, -, -, h6⟩ := h1 m l
          obtain ⟨h7, h8, -⟩ := h6 (q.1 - n * a (y m), q.2)
          rw [hθ, (h4 m).1 n hn, mul_zero] at h8
          exact h8.antisymm h7
      · rw [Finset.sum_sigma, Finset.sum_congr rfl fun i hi => (h5 i hi).2, Finset.sum_sigma]
        simp only [hθ, ← Finset.mul_sum, (h4 _).2, mul_one]
        rw [← finsum_eq_sum_of_fintype]
        exact f.sum_eq_one (mem_univ q.2)

end SeibergWitten.VortexPosition
