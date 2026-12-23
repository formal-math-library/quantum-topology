/-
Shi's local derivative estimates up to the initial time.
-/
import Canon.Lemmas.RicciFlow.Continuation.DerivBound
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarContractions
import Canon.Lemmas.Riemannian.Surgery.Shi.DistanceCutoff
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.FlowExhaustion

/-!
# Derivative estimates up to the initial time

Where the derivatives of the curvature are bounded at time `0`, a bound on `|Rm|²` bounds them up
to time `0`. The cutoff does not depend on time. Its Laplacian changes by the integral of
`|∇Ric| |dχ|`, and as `|dχ|² ≤ A χ` this is at most the square root of the maximum that is to be
bounded, so the estimate of Bernstein at that maximum closes.

* `Riemannian.Coord.exists_cutoff_mul_derivSq_le`: one step, with a fixed cutoff.
* `Riemannian.Coord.exists_derivSq_le_of_initial`: all orders, on the sublevels of a function
  with bounded differential and Hessian at time `0`.
-/

open scoped ContDiff Topology
open Set Filter

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- **The step up to the initial time.** With `|∇ʲRm|² ≤ B` for `j ≤ k` on the support of a cutoff
and `|∇ᵏ⁺¹Rm|² ≤ B` there at time `0`, the product `χ |∇ᵏ⁺¹Rm|²` is bounded by a constant of
`n`, `k`, `B`, a bound `τ` on the time and the bound `A` on the cutoff at time `0`. -/
theorem exists_cutoff_mul_derivSq_le (n k : ℕ) (B A : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C : ℝ, ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U K : Set (Space n))
      (χ : Space n → ℝ) (τ' : ℝ), 0 < τ' → τ' ≤ τ →
      IsFlowOn G (Icc 0 τ') U → IsCompact K → K ⊆ U → (∀ y ∈ U, y ∉ K → χ y = 0) →
      ContDiffOn ℝ ∞ χ U → (∀ y ∈ U, 0 ≤ χ y ∧ χ y ≤ 1) →
      (∀ y ∈ U, ∀ v, fderiv ℝ χ y v ^ 2 ≤ A * χ y * G 0 y v v) →
      (∀ y ∈ U, ∀ v, |∑ i, ∑ j, v i * v j * hess (G 0) χ i j y| ≤ A * G 0 y v v) →
      (∀ y ∈ U, 0 < χ y → derivSq (G 0) (k + 1) y ≤ B) →
      (∀ j ≤ k, ∀ t ∈ Icc 0 τ', ∀ y ∈ U, 0 < χ y → derivSq (G t) j y ≤ B) →
      ∀ t ∈ Icc 0 τ', ∀ y ∈ U, χ y * derivSq (G t) (k + 1) y ≤ C := by
  set B' : ℝ := max B 0 with hB'
  set A' : ℝ := max A 0 with hA'
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hA0 : 0 ≤ A' := le_max_right _ _
  set S : ℝ := √B' + 1 with hSdef
  have hS1 : 1 ≤ S := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  obtain ⟨c₁, hc₁, hkey₁⟩ := exists_heat_derivSq_le n (k + 1)
  obtain ⟨c₀, hc₀, hkey₀⟩ := exists_heat_derivSq_le n k
  set c : ℝ := c₁ * ((k + 2) * S ^ 2) + c₀ * ((k + 1) * S ^ 3) with hcdef
  have hc : 0 ≤ c := by positivity
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_weighted_bound (n := n) hB0 hc (zero_le_one.trans (le_refl (1 : ℝ)))
  set e : ℝ := Real.exp (2 * √((n : ℝ) ^ 2 * B') * τ) with he
  set R : ℝ := (n : ℝ) ^ 2 * A' * e with hR
  set α : ℝ := n * (A' * e) + A' * e with hα
  set β : ℝ := n * (3 * √R * e * τ * e) with hβ
  have he0 : 0 < e := Real.exp_pos _
  have hR0 : 0 ≤ R := by positivity
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨max ((9 * B' + 1) * B') (2 * (C₀ * (1 + α)) + (C₀ * β) ^ 2 + B'), ?_⟩
  intro G U K χ τ' hτ' hττ hG hK hKU hχK hχs hχ01 hgrad hhess hinit hlow t ht y hy
  set f : ℕ → ℝ → Space n → ℝ := fun j r w => derivSq (G r) j w with hf
  have hd0 : ∀ j r, ∀ w ∈ U, 0 ≤ f j r w := fun j r w hw =>
    compSq_nonneg (hG.isMetricOn r) hw _
  have hI : (Icc (0 : ℝ) τ').Nontrivial :=
    nontrivial_of_mem_mem_ne (left_mem_Icc.2 hτ'.le) (right_mem_Icc.2 hτ'.le) hτ'.ne
  set Λ : ℝ := 8 * B' + 1 with hΛ
  set W : ℝ × Space n → ℝ := fun p => χ p.2 * ((Λ + f k p.1 p.2) * f (k + 1) p.1 p.2) with hW
  have hW0 : ∀ r, ∀ w ∈ U, 0 ≤ W (r, w) := fun r w hw =>
    mul_nonneg (hχ01 w hw).1 (mul_nonneg (by linarith [hd0 k r w hw]) (hd0 _ _ _ hw))
  have hle : χ y * f (k + 1) t y ≤ W (t, y) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hd0 _ _ _ hy) (by linarith [hd0 k t y hy]))
      (hχ01 y hy).1
  refine le_trans hle ?_
  have hC : 0 ≤ max ((9 * B' + 1) * B') (2 * (C₀ * (1 + α)) + (C₀ * β) ^ 2 + B') :=
    le_max_of_le_left (by positivity)
  by_cases hyK : y ∈ K
  swap
  · simpa [hW, hχK y hy hyK] using hC
  have hcont : ContinuousOn W (Icc 0 τ' ×ˢ K) := by
    have h := fun j => (((hG.isMetricFamilyOn ordConnected_Icc hI).contDiffOn_derivSq j).continuousOn).mono
      (prod_mono subset_rfl hKU)
    exact ((hχs.continuousOn.mono hKU).comp continuousOn_snd fun p hp => hp.2).mul
      ((continuousOn_const.add (h k)).mul (h (k + 1)))
  obtain ⟨⟨s, z⟩, ⟨hs, hzK⟩, hmax⟩ :=
    (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t, y), ht, hyK⟩ hcont
  have hz : z ∈ U := hKU hzK
  set M : ℝ := W (s, z) with hM
  have hgz : ∀ v, 0 ≤ G 0 z v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [by simp, ((hG.isMetricOn 0).pos z hz v hv).le]
  have hglob : ∀ r ∈ Icc 0 τ', ∀ w ∈ U, W (r, w) ≤ M := by
    intro r hr w hw
    by_cases hwK : w ∈ K
    · exact hmax (show (r, w) ∈ Icc 0 τ' ×ˢ K from ⟨hr, hwK⟩)
    · have : W (r, w) = 0 := by simp [hW, hχK w hw hwK]
      exact this.trans_le (hW0 s z hz)
  refine (hglob t ht y hy).trans ?_
  rcases (hχ01 z hz).1.eq_or_lt with h | hχz
  · simpa [hM, hW, ← h] using hC
  have hlow' : ∀ j ≤ k, ∀ r ∈ Icc 0 τ', f j r z ≤ B' := fun j hj r hr =>
    (hlow j hj r hr z hz hχz).trans (le_max_left _ _)
  rcases hs.1.eq_or_lt with h | hs0
  · refine le_max_of_le_left ?_
    have h1 : f (k + 1) s z ≤ B' := by
      subst h
      exact (hinit z hz hχz).trans (le_max_left _ _)
    have h2 := hlow' k le_rfl s hs
    exact (mul_le_of_le_one_left (mul_nonneg (by linarith [hd0 k s z hz]) (hd0 _ _ _ hz))
      (hχ01 z hz).2).trans (mul_le_mul (by linarith) h1 (hd0 _ _ _ hz) (by positivity))
  refine le_max_of_le_right ?_
  have hM0 : 0 ≤ M := hW0 s z hz
  -- the differential and the Laplacian of the cutoff
  have hK₁ : ∀ r ∈ Icc 0 τ',
      compSq (G r) (covIter (G r) 1 (ricComp (G r))) z ≤ (n : ℝ) ^ 2 * (B' + M / χ z) := by
    intro r hr
    refine (compSq_covIter_ricComp_le (hG.isMetricOn r) hz 1).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    have hdiv : 0 ≤ M / χ z := div_nonneg hM0 hχz.le
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have h1 : χ z * f (k + 1) r z ≤ M := (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (hd0 _ _ _ hz) (by linarith [hd0 k r z hz])) hχz.le).trans
          (hglob r hr z hz)
      rw [← le_div_iff₀' hχz] at h1
      subst hk
      linarith
    · linarith [hlow' 1 hk r hr]
  obtain ⟨hq₀, hlap₀⟩ := hG.gradInner_le_and_abs_lap_le (f := χ) (S := A' * χ z) (B := A')
    (K₀ := (n : ℝ) ^ 2 * B') (K₁ := (n : ℝ) ^ 2 * (B' + M / χ z)) hτ' (by positivity) hA0 hz
    (fun v => (hgrad z hz v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hχz.le)
      (hgz v)))
    (fun v => (hhess z hz v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hgz v)))
    (fun r hr => (compSq_covIter_ricComp_le (hG.isMetricOn r) hz 0).trans
      (mul_le_mul_of_nonneg_left (hlow' 0 (Nat.zero_le k) r hr) (sq_nonneg _)))
    hK₁ hs
  have he' : Real.exp (2 * √((n : ℝ) ^ 2 * B') * τ') ≤ e := Real.exp_le_exp.2 (by gcongr)
  have hq : gradInner (G s) χ χ z ≤ A' * χ z * e := hq₀.trans (by gcongr)
  have hlap : |lap (G s) χ z| ≤
      n * ((A' + 3 * √((n : ℝ) ^ 2 * (B' + M / χ z) * (A' * χ z * e)) * e * τ) * e) :=
    hlap₀.trans (by gcongr)
  set A₁ : ℝ := α + β * √(B' + M) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hroot : √((n : ℝ) ^ 2 * (B' + M / χ z) * (A' * χ z * e)) ≤ √R * √(B' + M) := by
    rw [← Real.sqrt_mul hR0]
    refine Real.sqrt_le_sqrt ?_
    rw [show (n : ℝ) ^ 2 * (B' + M / χ z) * (A' * χ z * e) = R * (B' * χ z + M) by
      rw [hR]; field_simp]
    exact mul_le_mul_of_nonneg_left
      (by linarith [mul_le_of_le_one_right hB0 (hχ01 z hz).2]) hR0
  have hlap' : 0 - lap (G s) χ z ≤ A₁ := by
    have h1 : (n : ℝ) * ((A' + 3 * √((n : ℝ) ^ 2 * (B' + M / χ z) * (A' * χ z * e)) * e * τ) * e) ≤
        (n : ℝ) * ((A' + 3 * (√R * √(B' + M)) * e * τ) * e) := by gcongr
    have h2 : (n : ℝ) * ((A' + 3 * (√R * √(B' + M)) * e * τ) * e) =
        n * (A' * e) + β * √(B' + M) := by
      rw [hβ]; ring
    have h3 : 0 ≤ A' * e := mul_nonneg hA0 he0.le
    linarith [neg_abs_le (lap (G s) χ z), hlap.trans (h1.trans h2.le)]
  have hq' : gradInner (G s) χ χ z ≤ A₁ * χ z := by
    refine hq.trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hχz.le
    linarith [mul_nonneg hβ0 (Real.sqrt_nonneg (B' + M)),
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (mul_nonneg hA0 he0.le)]
  -- the evolution at the maximum
  have hfS : ∀ j ≤ k, √(f j s z) ≤ S := fun j hj => by
    linarith [Real.sqrt_le_sqrt (hlow' j hj s hs)]
  obtain ⟨f', hf', hle₁⟩ := hkey₁ _ _ _ hG ordConnected_Icc hI s hs z hz
  obtain ⟨h', hh', hle₀⟩ := hkey₀ _ _ _ hG ordConnected_Icc hI s hs z hz
  have hf'' : f' - lap (G s) (f (k + 1) s) z ≤
      -2 * f (k + 2) s z + c * (f (k + 1) s z + 1) := by
    refine hle₁.trans (add_le_add le_rfl ?_)
    have h1 := mul_le_mul_of_nonneg_left
      (Shi.sum_quad_le_of_top (fun j => f j s z) hS1 hfS (hd0 _ _ _ hz)) hc₁
    rw [← mul_assoc] at h1
    refine le_trans h1 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by linarith [hd0 (k + 1) s z hz])
  have hh'' : h' - lap (G s) (f k s) z ≤ -2 * f (k + 1) s z + c := by
    refine hle₀.trans (add_le_add le_rfl ?_)
    have h1 := mul_le_mul_of_nonneg_left (Shi.sum_quad_le_of_lower (fun j => f j s z) hfS) hc₀
    rw [← mul_assoc] at h1
    exact h1.trans (le_add_of_nonneg_left (by positivity))
  have hsub : Icc 0 s ⊆ Icc 0 τ' := Icc_subset_Icc le_rfl hs.2
  have hmax' : IsLocalMax (fun w => χ w * ((Λ + f k s w) * f (k + 1) s w)) z :=
    eventually_of_mem ((hG.isMetricOn s).isOpen.mem_nhds hz) fun w hw => hglob s hs w hw
  have hrate : 0 ≤ χ z * (h' * f (k + 1) s z + (Λ + f k s z) * f') := by
    refine Shi.deriv_nonneg_of_le_left hs0
      ((((hh'.mono hsub).const_add Λ).mul (hf'.mono hsub)).const_mul (χ z)) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hglob r (hsub hr) z hz
  have hbound := hpoint (G s) U z χ (f (k + 1) s) (f k s) 0 f' h' (f (k + 2) s z) 1 A₁ hA₁0
    (hG.isMetricOn s) hz hχs (contDiffOn_derivSq (hG.isMetricOn s) _)
    (contDiffOn_derivSq (hG.isMetricOn s) _) (hd0 _ _ _ hz) (hd0 _ _ _ hz) (hlow' k le_rfl s hs)
    (hd0 _ _ _ hz) (gradInner_derivSq_le (hG.isMetricOn s) hz (k + 1))
    (gradInner_derivSq_le (hG.isMetricOn s) hz k) hf'' hh'' hχz (hχ01 z hz).2 hq' hlap' zero_le_one
    le_rfl hmax' (by linarith [hW0 s z hz])
  rw [one_mul] at hbound
  have h3 : C₀ * β * √(B' + M) ≤ (C₀ * β) ^ 2 / 2 + (B' + M) / 2 := by
    have h := two_mul_le_add_sq (C₀ * β) (√(B' + M))
    rw [Real.sq_sqrt (add_nonneg hB0 hM0)] at h
    linarith only [h]
  change M ≤ C₀ * (1 + A₁) at hbound
  rw [hA₁] at hbound
  linarith only [hbound, h3]

/-- **Derivative estimates up to the initial time.** Let `f` have bounded differential and Hessian
at time `0` and compact sublevels. A bound on `|Rm|²` where `f ≤ L + k`, and bounds at time `0` on
its derivatives up to order `k` there, bound `|∇ᵏRm|²` where `f ≤ L` on the whole interval, uniformly for the intervals of length at
most `τ`. -/
theorem exists_derivSq_le_of_initial (n k : ℕ) (B S : ℝ) {τ : ℝ} (hτ : 0 < τ) (D : ℕ → ℝ) :
    ∃ C : ℝ, ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (U : Set (Space n))
      (f : Space n → ℝ) (L τ' : ℝ), 0 < τ' → τ' ≤ τ →
      IsFlowOn G (Icc 0 τ') U → ContDiffOn ℝ ∞ f U →
      (∀ c ≤ L + k, IsCompact {y | y ∈ U ∧ f y ≤ c}) →
      (∀ y ∈ U, ∀ v, fderiv ℝ f y v ^ 2 ≤ S * G 0 y v v) →
      (∀ y ∈ U, ∀ v, |∑ i, ∑ j, v i * v j * hess (G 0) f i j y| ≤ S * G 0 y v v) →
      (∀ j ≤ k, ∀ y ∈ U, f y ≤ L + k → derivSq (G 0) j y ≤ D j) →
      (∀ t ∈ Icc 0 τ', ∀ y ∈ U, f y ≤ L + k → derivSq (G t) 0 y ≤ B) →
      ∀ t ∈ Icc 0 τ', ∀ y ∈ U, f y ≤ L → derivSq (G t) k y ≤ C := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · exact ⟨B, fun G U f L τ' _ _ _ _ _ _ _ _ hB t ht y hy hyL => hB t ht y hy (by simpa using hyL)⟩
    choose C hC using fun j : Fin (k + 1) => ih j.1 j.2
    obtain ⟨P, hP, hPd⟩ := Shi.exists_deriv_distanceProfile_bound (zero_lt_one (α := ℝ))
    set S' : ℝ := max S 0 with hS'
    have hS0 : 0 ≤ S' := le_max_right _ _
    set B₁ : ℝ := |D (k + 1)| + ∑ j, |C j| with hB₁
    obtain ⟨C', hC'⟩ := exists_cutoff_mul_derivSq_le n k B₁ (2 * (P * S')) hτ
    refine ⟨C', ?_⟩
    intro G U f L τ' hτ' hττ hG hf hc hgrad hhess hinit hB t ht y hy hyL
    have hU := (hG.isMetricOn 0).isOpen
    set φ : ℝ → ℝ := fun r => Shi.distanceProfile 0 1 (r - L) with hφ
    have hφd : ∀ r, ∃ d₁ d₂, HasDerivAt φ d₁ r ∧ HasDerivAt (deriv φ) d₂ r ∧
        |d₁| ≤ P ∧ d₁ ^ 2 ≤ P * φ r ∧ |d₂| ≤ P := by
      intro r
      obtain ⟨d₁, d₂, h1, h2, h3, h4, h5, h6⟩ := hPd (r - L)
      refine ⟨d₁, d₂, h1.comp_sub_const r L, ?_, abs_le.2 ⟨by linarith, by linarith⟩, h5, h6⟩
      rw [show deriv φ = fun r => deriv (Shi.distanceProfile 0 1) (r - L) from
        funext fun r => deriv_comp_sub_const (f := Shi.distanceProfile 0 1) (a := L) (x := r)]
      exact h2.comp_sub_const r L
    have hφs : ContDiff ℝ ∞ φ :=
      (Shi.contDiff_distanceProfile 0 1).comp (contDiff_id.sub contDiff_const)
    have hχ : ∀ z, 0 < (φ ∘ f) z → f z ≤ L + 1 := fun z hz => by
      have := Shi.lt_of_distanceProfile_pos zero_lt_one hz
      linarith
    have hgv : ∀ z ∈ U, ∀ v, 0 ≤ G 0 z v v := fun z hz v => by
      rcases eq_or_ne v 0 with rfl | hv
      exacts [by simp, ((hG.isMetricOn 0).pos z hz v hv).le]
    have hone : (φ ∘ f) y = 1 := Shi.distanceProfile_eq_one zero_lt_one (by linarith)
    have hk : L + 1 ≤ L + ((k + 1 : ℕ) : ℝ) := by simp
    have := hC' G U {z | z ∈ U ∧ f z ≤ L + 1} (φ ∘ f) τ' hτ' hττ hG (hc _ hk) (fun z hz => hz.1)
      (fun z hz hzK => Shi.distanceProfile_eq_zero zero_lt_one (by
        by_contra h
        exact hzK ⟨hz, by linarith⟩))
      (hφs.comp_contDiffOn hf)
      (fun z _ => ⟨sq_nonneg _, pow_le_one₀ (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩)
      (fun z hz v => ?_) (fun z hz v => ?_)
      (fun z hz h => (hinit (k + 1) le_rfl z hz ((hχ z h).trans hk)).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _))))
      (fun j hj r hr z hz h => ?_) t ht y hy
    · rwa [hone, one_mul] at this
    · obtain ⟨d₁, d₂, h1, -, -, h4, -⟩ := hφd (f z)
      rw [(h1.comp_hasFDerivAt z
        (differentiableAt_of_contDiffOn hU hf hz).hasFDerivAt).fderiv, _root_.smul_apply,
        smul_eq_mul, mul_pow, Function.comp_apply]
      refine (mul_le_mul h4 ((hgrad z hz v).trans (mul_le_mul_of_nonneg_right (le_max_left S 0)
        (hgv z hz v))) (sq_nonneg _) ((sq_nonneg d₁).trans h4)).trans ?_
      have h0 : 0 ≤ P * φ (f z) * (S' * G 0 z v v) :=
        mul_nonneg ((sq_nonneg d₁).trans h4) (mul_nonneg hS0 (hgv z hz v))
      linarith
    · obtain ⟨d₁, d₂, h1, h2, h3, -, h5⟩ := hφd (f z)
      have e1 : ∑ i, ∑ j, v i * v j * hess (G 0) (φ ∘ f) i j z =
          deriv φ (f z) * ∑ i, ∑ j, v i * v j * hess (G 0) f i j z +
            d₂ * fderiv ℝ f z v ^ 2 := by
        rw [sq, fderiv_apply_eq_sum f z v]
        simp only [hess_comp hU hf hz
          (Eventually.of_forall fun r => ((hφs.differentiable (by simp)) r).hasDerivAt) h2,
          Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e1, h1.deriv]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (fderiv ℝ f z v))]
      have a1 := mul_le_mul h3 ((hhess z hz v).trans (mul_le_mul_of_nonneg_right
        (le_max_left S 0) (hgv z hz v))) (abs_nonneg _) hP
      have a2 := mul_le_mul h5 ((hgrad z hz v).trans (mul_le_mul_of_nonneg_right
        (le_max_left S 0) (hgv z hz v))) (sq_nonneg _) hP
      linarith
    · refine (hC ⟨j, Nat.lt_succ_of_le hj⟩ G U f (L + 1) τ' hτ' hττ hG hf (fun c hc' => hc c ?_) hgrad hhess
        (fun i hi w hw hwL => hinit i ?_ w hw ?_) (fun u hu w hw hwL => hB u hu w hw ?_)
        r hr z hz (hχ z h)).trans ((le_abs_self _).trans ((Finset.single_le_sum
          (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)).trans
            (le_add_of_nonneg_left (abs_nonneg _))))
      all_goals (have hj' : (j : ℝ) ≤ k := Nat.cast_le.2 hj; push_cast at *; linarith)

end Coord

end Riemannian
