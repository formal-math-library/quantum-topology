/-
The index of a relatively continuous path of symmetric operators does not see how the path is run.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingStability
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WindowFamily
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The index does not see the parametrisation

A relatively continuous path `A` of symmetric operators with eigenbases is run by functions `θ`
of the time which agree with fixed values before and after some times.  In finitely many windows the
Green operators move continuously with `θ`, so the index of the equation with the operators
`A (θ t)` and a fixed term of order zero is the same for all these functions.  The windows only
need the runs to have values in a proper metric space, so they compare nearby members of a family.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isFredholm_graphMap_comp`: the equation is Fredholm.
* `FarTopology.InstantonClosed.Cylinder.eventually_exists_correction`: nearby runs.
* `FarTopology.InstantonClosed.Cylinder.isLocallyConstant_pathIndex_comp`: the index along runs.
* `FarTopology.InstantonClosed.Cylinder.pathIndex_eq_of_limits`: only the limits of the term count.
* `FarTopology.InstantonClosed.Cylinder.pathIndex_eq_of_family`: members have the index of the ends.
* `FarTopology.InstantonClosed.Cylinder.pathIndex_comp_eq`: the invariance.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A wider bump, one where the bump of the same integer is not zero. -/
def wideBump (k : ℤ) (s : ℝ) : ℝ :=
  smoothTransition (s - k + 2) - smoothTransition (s - k - 1)

/-- The wider bump is one near its integer. -/
theorem wideBump_eq_one {k : ℤ} {s : ℝ} (h : |s - k| ≤ 1) : wideBump k s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [wideBump, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- The wider bump lives near its integer. -/
theorem wideBump_eq_zero {k : ℤ} {s : ℝ} (h : 2 ≤ |s - k|) : wideBump k s = 0 := by
  rcases le_abs.1 h with h | h
  · rw [wideBump, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [wideBump, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_self]

/-- The bump is smooth. -/
theorem contDiff_unitBump (k : ℤ) : ContDiff ℝ ∞ (unitBump k) := by
  unfold unitBump
  exact (smoothTransition.contDiff.comp (by fun_prop)).sub
    (smoothTransition.contDiff.comp (by fun_prop))

/-- The wider bump is smooth. -/
theorem contDiff_wideBump (k : ℤ) : ContDiff ℝ ∞ (wideBump k) := by
  unfold wideBump
  exact (smoothTransition.contDiff.comp (by fun_prop)).sub
    (smoothTransition.contDiff.comp (by fun_prop))

/-- The derivative of a smooth function with bounded support, with bounds of both. -/
theorem exists_deriv_bound {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a : ℝ}
    (h0 : ∀ t, a ≤ |t| → χ t = 0) :
    ∃ d : ℝ → ℝ, ∃ C : ℝ, (∀ t, HasDerivAt χ (d t) t) ∧ Continuous d ∧
      ∀ t, |χ t| ≤ C ∧ |d t| ≤ C := by
  have hs : HasCompactSupport χ := HasCompactSupport.intro (isCompact_Icc (a := -|a|) (b := |a|))
    fun t ht => h0 t (le_of_not_gt fun h => ht (abs_le.1 (h.le.trans (le_abs_self a))))
  obtain ⟨C₁, h₁⟩ := hs.exists_bound_of_continuous hχ.continuous
  obtain ⟨C₂, h₂⟩ := hs.deriv.exists_bound_of_continuous (hχ.continuous_deriv (by simp))
  exact ⟨deriv χ, max C₁ C₂, fun t => (hχ.differentiable (by simp) t).hasDerivAt,
    hχ.continuous_deriv (by simp),
    fun t => ⟨(h₁ t).trans (le_max_left _ _), (h₂ t).trans (le_max_right _ _)⟩⟩

variable {Y S H : Type*} [PseudoMetricSpace Y] [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : Y → S →ₗ[ℝ] H}
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
    (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
  {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {lo hi : Y} {a : ℝ}
  {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hp : IsEndOperator i (A hi) Bp Gp)
  (hm : IsEndOperator i (A lo) Bm Gm)
  (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))

omit [CompleteSpace H] in
include hrel in
/-- The pairs of a run path form a closed space. -/
theorem isClosed_weakGraph_comp {θ : ℝ → Y} (hθ : Continuous θ) :
    IsClosed (weakGraph i (fun t => A (θ t)) B : Set ((ℝ →ᵇ H) × (ℝ →ᵇ H))) :=
  isClosed_weakGraph (fun φ => (continuous_apply_of_relative hrel φ).comp hθ) B

include hsymm hrel heig hp hm hBp hBm in
/-- **A run path has a Fredholm equation.** -/
theorem isFredholm_graphMap_comp {θ : ℝ → Y} (hθ : Continuous θ)
    (hθm : ∀ t, t ≤ -a → θ t = lo) (hθp : ∀ t, a ≤ t → θ t = hi) :
    ContinuousLinearMap.IsFredholm (graphMap i (fun t => A (θ t)) B) := by
  have : CompleteSpace (weakGraph i (fun t => A (θ t)) B) :=
    (isClosed_weakGraph_comp hrel hθ).completeSpace_coe
  have hsymm' : ∀ t φ ψ, ⟪A (θ t) φ, i ψ⟫ = ⟪i φ, A (θ t) ψ⟫ := fun t => hsymm (θ t)
  have hrel' : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ,
      ‖A (θ t) φ - A (θ s) φ‖ ≤ ε * (‖A (θ s) φ‖ + ‖i φ‖) :=
    fun s ε hε => (hθ.tendsto s).eventually (hrel (θ s) ε hε)
  have hAp : ∀ t, a ≤ t → A (θ t) = A hi := fun t ht => by rw [hθp t ht]
  have hAm : ∀ t, t ≤ -a → A (θ t) = A lo := fun t ht => by rw [hθm t ht]
  exact isFredholm_graphMap
    (exists_finiteDimensional_solutions_symmetric (A := fun t => A (θ t)) hsymm' hrel' hp hm hAp
      hAm (exists_le_of_tendsto_atTop hBp) (exists_le_of_tendsto_atBot hBm) fun s => heig (θ s))
    (exists_finiteDimensional_cokernel_symmetric (A := fun t => A (θ t)) hsymm' hrel' hp hm hAp
      hAm (exists_le_of_tendsto_atTop hBp) (exists_le_of_tendsto_atBot hBm) fun s => heig (θ s))

include hsymm hrel heig in
/-- **Nearby runs have nearly the same pairs.**  Runs which agree outside a bounded interval and
tend to one uniformly in the time have pairs of right hand sides and solutions identified with
those of that one by `1 + N` with `N` as small as wanted. -/
theorem eventually_exists_correction [ProperSpace Y] {ι : Type*} {l : Filter ι} {θ₀ : ℝ → Y}
    (hθ₀ : Continuous θ₀) {θ : ι → ℝ → Y} (hθ : ∀ x, Continuous (θ x)) {a : ℝ}
    (hout : ∀ x t, |a| ≤ |t| → θ x t = θ₀ t)
    (hlim : ∀ ε > 0, ∀ᶠ x in l, ∀ t, dist (θ x t) (θ₀ t) ≤ ε)
    (B : ℝ →ᵇ (H →L[ℝ] H)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∀ᶠ x in l, ∃ N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)), ‖N‖ < δ₀ ∧
      (∀ p ∈ weakGraph i (fun t => A (θ₀ t)) B, p + N p ∈ weakGraph i (fun t => A (θ x t)) B) ∧
      ∀ p ∈ weakGraph i (fun t => A (θ x t)) B, p - N p ∈ weakGraph i (fun t => A (θ₀ t)) B := by
  classical
  -- windows
  have hwin : ∀ t : ℝ, ∃ η > 0, ∃ (c r : ℝ),
      0 < r ∧ (∀ τ, |τ - t| < η → dist (θ₀ τ) (θ₀ t) < r / 2) ∧
      ∃ C : ℝ, (∀ s : ℝ → Y, Continuous s → (∀ τ, dist (s τ) (θ₀ t) ≤ r) →
        ∃ G, IsPathOperator i (fun τ => A (s τ)) (fun _ => c • ContinuousLinearMap.id ℝ H) G ∧
          ‖G‖ ≤ C) ∧
      ∀ ζ > 0, ∃ ρ > 0, ∀ (s s' : ℝ → Y) (G G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
        Continuous s → Continuous s' → (∀ τ, dist (s τ) (θ₀ t) ≤ r) →
        (∀ τ, dist (s' τ) (θ₀ t) ≤ r) → (∀ τ, dist (s' τ) (s τ) ≤ ρ) →
        IsPathOperator i (fun τ => A (s τ)) (fun _ => c • ContinuousLinearMap.id ℝ H) G →
        IsPathOperator i (fun τ => A (s' τ)) (fun _ => c • ContinuousLinearMap.id ℝ H) G' →
        ‖G' - G‖ ≤ ζ := fun t => by
    obtain ⟨κ, b, e, lam, hie, hAe, hfin⟩ := heig (θ₀ t)
    obtain ⟨c, μ, -, hμ, -, hgap⟩ := exists_shift_gap hfin
    obtain ⟨r, hr, C, hG, hclose⟩ := exists_window_family hsymm hrel hie hAe hfin hμ hgap
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 hθ₀.continuousAt (r / 2) (half_pos hr)
    refine ⟨η, hη, c, r, hr, fun τ hτ => ?_, C, hG, hclose⟩
    exact hη' (by rwa [Real.dist_eq])
  choose η hη c r hr hnear C hgreen hclose using hwin
  set R := |a| + 2 with hR
  have hR0 : 0 < R := by positivity
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := -R) (b := R))
    (c := fun t : Icc (-R) R => Metric.ball (t : ℝ) (η t)) (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hη x)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * R / δ) R)
  have hn0 : (0 : ℝ) < n := hR0.trans ((le_max_right _ _).trans_lt hn)
  set h := R / n with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hh, div_le_one hn0]
    exact ((le_max_right _ _).trans_lt hn).le
  have hhδ : 2 * h < δ := by
    rw [hh, ← mul_div_assoc, div_lt_iff₀ hn0]
    have := (le_max_left _ _).trans_lt hn
    rw [div_lt_iff₀ hδ] at this
    linarith
  set k : Fin (2 * n + 1) → ℤ := fun j => -(n : ℤ) + (j : ℕ) with hk
  set x : Fin (2 * n + 1) → ℝ := fun j => k j * h
  have hx : ∀ j, x j ∈ Icc (-R) R := fun j => by
    have h1 : -(n : ℝ) ≤ (k j : ℝ) := by simp [hk]
    have h2 : (k j : ℝ) ≤ n := by
      have := Nat.le_of_lt_succ j.2
      have : ((j : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast this
      simp [hk]
      linarith
    have hnh : (n : ℝ) * h = R := by rw [hh]; field_simp
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_right h1 hh0.le],
      by nlinarith [mul_le_mul_of_nonneg_right h2 hh0.le]⟩
  choose w hw using fun j => hleb (x j) (hx j)
  -- bumps
  have hkle : ∀ j, |(k j : ℝ)| * h ≤ R := fun j => by
    rw [← abs_of_pos hh0, ← abs_mul]
    exact abs_le.2 (hx j)
  have hsupp : ∀ j (m : ℝ) t, m ≤ 2 → R + 2 * h ≤ |t| → m ≤ |t / h - k j| := fun j m t hm ht => by
    refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
    rw [abs_div, abs_of_pos hh0, le_sub_iff_add_le, le_div_iff₀ hh0]
    have := hkle j
    nlinarith
  choose d C₁ hd hdc hC₁ using fun j => exists_deriv_bound
    ((contDiff_unitBump (k j)).comp (contDiff_id.div_const h)) (a := R + 2 * h)
    fun t ht => unitBump_eq_zero (hsupp j 1 t one_le_two ht)
  choose dη C₂ hdη hdηc hC₂ using fun j => exists_deriv_bound
    ((contDiff_wideBump (k j)).comp (contDiff_id.div_const h)) (a := R + 2 * h)
    fun t ht => wideBump_eq_zero (hsupp j 2 t le_rfl ht)
  set Cb := ∑ j, (|C₁ j| + |C₂ j|)
  have hCb : ∀ j, C₁ j ≤ Cb ∧ C₂ j ≤ Cb := fun j => by
    have := Finset.single_le_sum (f := fun j => |C₁ j| + |C₂ j|) (fun j _ => by positivity)
      (Finset.mem_univ j)
    constructor <;> linarith [le_abs_self (C₁ j), le_abs_self (C₂ j), abs_nonneg (C₁ j),
      abs_nonneg (C₂ j)]
  obtain ⟨K, hK⟩ := exists_windowCorrection (i := i)
    (Bj := fun j => BoundedContinuousFunction.const ℝ (c (w j) • ContinuousLinearMap.id ℝ H))
    hd hdη hdc hdηc (C := Cb) (fun j t => ⟨(hC₁ j t).1.trans (hCb j).1,
      (hC₁ j t).2.trans (hCb j).1, (hC₂ j t).1.trans (hCb j).2, (hC₂ j t).2.trans (hCb j).2⟩)
    (fun j t hne => wideBump_eq_one (le_of_not_gt fun hgt => hne (unitBump_eq_zero hgt.le))) B
  set ζ := δ₀ / (2 * (|K| + 1))
  have hζ : 0 < ζ := by positivity
  choose ρ hρ hρ' using fun j => hclose (w j) ζ hζ
  have hev : ∀ᶠ y in l, ∀ j, ∀ t,
      dist (θ y t) (θ₀ t) ≤ ρ j ∧ dist (θ y t) (θ₀ t) ≤ r (w j) / 2 :=
    eventually_all.2 fun j => ((hlim _ (hρ j)).and (hlim _ (half_pos (hr (w j))))).mono
      fun y hy t => ⟨hy.1 t, hy.2 t⟩
  filter_upwards [hev] with y hy
  set cl : Fin (2 * n + 1) → ℝ → ℝ := fun j t => max (x j - 2 * h) (min (x j + 2 * h) t)
  have hcl : ∀ j, Continuous (cl j) := fun j => by fun_prop
  have hclr : ∀ j t, dist (θ₀ (cl j t)) (θ₀ (w j)) < r (w j) / 2 := fun j t => by
    refine hnear (w j) (cl j t) ?_
    have hmem : cl j t ∈ Metric.ball (x j) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_left (x j - 2 * h) (min (x j + 2 * h) t)]
      · linarith [max_le (show x j - 2 * h ≤ x j + 2 * h by linarith)
          (min_le_left (x j + 2 * h) t)]
    simpa [Real.dist_eq] using hw j hmem
  have h0r : ∀ j t, dist (θ₀ (cl j t)) (θ₀ (w j)) ≤ r (w j) := fun j t =>
    (hclr j t).le.trans (half_le_self (hr (w j)).le)
  have hσr : ∀ j t, dist (θ y (cl j t)) (θ₀ (w j)) ≤ r (w j) := fun j t =>
    ((dist_triangle _ _ _).trans (add_le_add (hy j (cl j t)).2 (hclr j t).le)).trans
      (add_halves _).le
  choose G hG _ using fun j => hgreen (w j) _ (hθ₀.comp (hcl j)) (h0r j)
  choose G' hG' _ using fun j => hgreen (w j) _ ((hθ y).comp (hcl j)) (hσr j)
  have hcl' : ∀ j t, wideBump (k j) (t / h) ≠ 0 → cl j t = t := fun j t hne => by
    have hlt : |t / h - k j| < 2 := lt_of_not_ge fun hge => hne (wideBump_eq_zero hge)
    have hlt' : |t - x j| < 2 * h := by
      rw [show t - x j = (t / h - k j) * h by simp only [x]; field_simp, abs_mul, abs_of_pos hh0]
      exact mul_lt_mul_of_pos_right hlt hh0
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt'
    simp only [cl]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  obtain ⟨N, hN, hto, hfrom⟩ := hK (fun t => A (θ₀ t)) (fun t => A (θ y t))
    (fun j t => A (θ₀ (cl j t))) (fun j t => A (θ y (cl j t))) G G' ζ
    (fun j => hρ' j _ _ _ _ (hθ₀.comp (hcl j)) ((hθ y).comp (hcl j)) (h0r j) (hσr j)
      (fun t => (hy j _).1) (hG j) (hG' j))
    hG hG'
    (fun j t hne => by simp only [hcl' j t hne])
    (fun j t hne => by simp only [hcl' j t hne])
    fun t ht => by
      refine congrArg A (hout y t (le_of_not_gt fun hlt => ht ?_))
      show ∑ j, unitBump (k j) (t / h) = 1
      simp only [hk]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => unitBump (-(n : ℤ) + (j : ℤ)) (t / h)),
        sum_range_unitBump]
      have hth : |t / h| ≤ n := by
        rw [abs_div, abs_of_pos hh0, div_le_iff₀ hh0, hh, mul_div_cancel₀ _ hn0.ne']
        linarith
      obtain ⟨h1, h2⟩ := abs_le.1 hth
      push_cast
      rw [smoothTransition.one_of_one_le (by linarith),
        smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  refine ⟨N, hN.trans_lt ?_, hto, hfrom⟩
  rw [show K * ζ = K * δ₀ / (2 * (|K| + 1)) from (mul_div_assoc _ _ _).symm,
    div_lt_iff₀ (by positivity)]
  nlinarith [le_abs_self K, abs_nonneg K]

include hsymm hrel heig in
/-- **The index along runs.**  Runs which agree outside a bounded interval and move continuously,
uniformly in the time, have one index. -/
theorem isLocallyConstant_pathIndex_comp [ProperSpace Y] {X : Type*} [TopologicalSpace X]
    (hp : IsEndOperator i (A hi) Bp Gp) (hm : IsEndOperator i (A lo) Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm)) {θ : X → ℝ → Y}
    (hθ : ∀ σ, Continuous (θ σ)) (hθm : ∀ σ t, t ≤ -a → θ σ t = lo)
    (hθp : ∀ σ t, a ≤ t → θ σ t = hi)
    (hlim : ∀ σ₀, ∀ ε > 0, ∀ᶠ σ in 𝓝 σ₀, ∀ t, dist (θ σ t) (θ σ₀ t) ≤ ε) :
    IsLocallyConstant fun σ => pathIndex i (fun t => A (θ σ t)) B := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun σ₀ => ?_
  obtain ⟨δ₀, hδ₀, hstab⟩ := exists_pos_pathIndex_eq (isClosed_weakGraph_comp hrel (hθ σ₀))
    (isFredholm_graphMap_comp hsymm hrel heig hp hm hBp hBm (hθ σ₀) (hθm σ₀) (hθp σ₀))
  have hout : ∀ σ t, |a| ≤ |t| → θ σ t = θ σ₀ t := fun σ t ht => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [hθp σ t ((le_abs_self a).trans ht), hθp σ₀ t ((le_abs_self a).trans ht)]
    · rw [abs_of_nonpos h] at ht
      rw [hθm σ t (by linarith [le_abs_self a]), hθm σ₀ t (by linarith [le_abs_self a])]
  filter_upwards [eventually_exists_correction hsymm hrel heig (hθ σ₀) hθ hout (hlim σ₀) B hδ₀]
    with σ ⟨N, hN, hto, hfrom⟩
  exact (hstab _ _ (isClosed_weakGraph_comp hrel (hθ σ)) N hN hto hfrom).2

include hsymm hrel heig in
/-- **Only the limits of the term count.** -/
theorem pathIndex_eq_of_limits {θ : ℝ → Y} (hθ : Continuous θ) (hθm : ∀ t, t ≤ -a → θ t = lo)
    (hθp : ∀ t, a ≤ t → θ t = hi) (hp : IsEndOperator i (A hi) Bp Gp)
    (hm : IsEndOperator i (A lo) Bm Gm) (hBp : Tendsto B atTop (𝓝 Bp))
    (hBm : Tendsto B atBot (𝓝 Bm)) {B' : ℝ →ᵇ (H →L[ℝ] H)} (hBp' : Tendsto B' atTop (𝓝 Bp))
    (hBm' : Tendsto B' atBot (𝓝 Bm)) :
    pathIndex i (fun t => A (θ t)) B = pathIndex i (fun t => A (θ t)) B' := by
  set C : ℝ → ℝ →ᵇ (H →L[ℝ] H) := fun s => B + s • (B' - B)
  suffices h : IsLocallyConstant fun s => pathIndex i (fun t => A (θ t)) (C s) by
    have h01 := h.apply_eq_of_preconnectedSpace 0 1
    have h0 : C 0 = B := by ext t x; simp [C]
    have h1 : C 1 = B' := by ext t x; simp [C]
    simpa only [h0, h1] using h01
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
  have hsp : Tendsto (⇑(C s₀)) atTop (𝓝 Bp) := by
    simpa [C, Pi.add_def, Pi.smul_def, Pi.sub_def] using
      hBp.add ((hBp'.sub hBp).const_smul s₀)
  have hsm : Tendsto (⇑(C s₀)) atBot (𝓝 Bm) := by
    simpa [C, Pi.add_def, Pi.smul_def, Pi.sub_def] using
      hBm.add ((hBm'.sub hBm).const_smul s₀)
  obtain ⟨δ, hδ, hstab⟩ := exists_pos_pathIndex_eq (isClosed_weakGraph_comp hrel hθ)
    (isFredholm_graphMap_comp hsymm hrel heig hp hm hsp hsm hθ hθm hθp)
  have hc : Continuous fun s : ℝ => |s - s₀| * ‖B' - B‖ := by fun_prop
  filter_upwards [(hc.tendsto s₀).eventually (gt_mem_nhds (by simpa using hδ))] with s hs₁
  have hs : ‖C s - C s₀‖ < δ := by
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_) hs₁
    rw [show (C s - C s₀) t = (s - s₀) • (B' - B) t by simp [C, sub_smul], norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((B' - B).norm_coe_le_norm t) (abs_nonneg _)
  set Δ := C s - C s₀
  set N : ((ℝ →ᵇ H) × (ℝ →ᵇ H)) →L[ℝ] ((ℝ →ᵇ H) × (ℝ →ᵇ H)) :=
    ContinuousLinearMap.prod (mulOp Δ ∘L ContinuousLinearMap.snd ℝ _ _) 0
  have hN : ‖N‖ < δ := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Δ) fun p => ?_).trans_lt hs
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · exact ((mulOp Δ).le_opNorm _).trans
        (mul_le_mul (norm_mulOp_le _) (norm_snd_le p) (norm_nonneg _) (norm_nonneg _))
    · simp [N, mul_nonneg]
  refine (hstab _ _ (isClosed_weakGraph_comp hrel hθ) N hN (fun p hp => ?_) fun p hp => ?_).2
  · show IsWeakPath i _ _ _ _
    convert IsWeakPath.change hp (C s) using 1 <;> funext t <;> simp [N, Δ]
  · show IsWeakPath i _ _ _ _
    (convert IsWeakPath.change hp (C s₀) using 1 <;> funext t <;> simp [N, Δ]); abel

omit [PseudoMetricSpace Y] in
/-- **The index is that of the ends**: along a family of paths which agree outside one interval, the
members have one index, for terms of the same limits. -/
theorem pathIndex_eq_of_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
    {A : P × ℝ → S →ₗ[ℝ] H} (hsymm : ∀ z φ ψ, ⟪A z φ, i ψ⟫ = ⟪i φ, A z ψ⟫)
    (hrel : ∀ z ε, 0 < ε → ∀ᶠ y in 𝓝 z, ∀ φ, ‖A y φ - A z φ‖ ≤ ε * (‖A z φ‖ + ‖i φ‖))
    (heig : ∀ z, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A z (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    {a : ℝ} (ha : 0 ≤ a) {Ap Am : S →ₗ[ℝ] H} (hAp : ∀ q t, a ≤ t → A (q, t) = Ap)
    (hAm : ∀ q t, t ≤ -a → A (q, t) = Am) (hp : IsEndOperator i Ap Bp Gp)
    (hm : IsEndOperator i Am Bm Gm) (hBp : Tendsto B atTop (𝓝 Bp))
    (hBm : Tendsto B atBot (𝓝 Bm)) {B' : ℝ →ᵇ (H →L[ℝ] H)} (hBp' : Tendsto B' atTop (𝓝 Bp))
    (hBm' : Tendsto B' atBot (𝓝 Bm)) (q q' : P) :
    pathIndex i (fun t => A (q, t)) B = pathIndex i (fun t => A (q', t)) B' := by
  set b := a + 1
  set χ : ℝ → ℝ := fun t => max 0 (min 1 (b - |t|))
  set θ : P → ℝ → P × ℝ := fun σ t => (χ t • σ, max (-b) (min b t))
  have hθ : ∀ σ, Continuous (θ σ) := fun σ => by fun_prop
  have hχ0 : ∀ t, b ≤ |t| → χ t = 0 := fun t ht =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hθp : ∀ σ t, b ≤ t → θ σ t = ((0 : P), b) := fun σ t ht => by
    simp only [θ, hχ0 t (ht.trans (le_abs_self t)), zero_smul, min_eq_left ht]
    rw [max_eq_right (by linarith)]
  have hθm : ∀ σ t, t ≤ -b → θ σ t = ((0 : P), -b) := fun σ t ht => by
    simp only [θ, hχ0 t (by linarith [neg_le_abs t]), zero_smul]
    rw [max_eq_left ((min_le_right _ _).trans ht)]
  have hrun : ∀ σ, (fun t => A (θ σ t)) = fun t => A (σ, t) := fun σ => funext fun t => by
    simp only [θ]
    rcases le_or_gt a t with h | h
    · rw [hAp _ _ (le_max_of_le_right (le_min (by linarith) h)), hAp σ t h]
    rcases le_or_gt t (-a) with h' | h'
    · rw [hAm _ _ (max_le (by linarith) ((min_le_right _ _).trans h')), hAm σ t h']
    have : |t| < a := abs_lt.2 ⟨h', h⟩
    simp only [χ]
    rw [min_eq_left (show (1 : ℝ) ≤ b - |t| by linarith), max_eq_right zero_le_one, one_smul,
      min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [← hAp 0 b (by linarith)] at hp
  rw [← hAm 0 (-b) (by linarith)] at hm
  rw [← hrun q, ← hrun q',
    pathIndex_eq_of_limits hsymm hrel heig (hθ q) (hθm q) (hθp q) hp hm hBp hBm hBp' hBm']
  refine (isLocallyConstant_pathIndex_comp hsymm hrel heig hp hm hBp' hBm' hθ hθm hθp
    fun σ₀ ε hε => ?_).apply_eq_of_preconnectedSpace q q'
  filter_upwards [Metric.closedBall_mem_nhds σ₀ hε] with σ hσ t
  simp only [θ, Prod.dist_eq, dist_self]
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le ((mul_le_of_le_one_left dist_nonneg
    (max_le zero_le_one (min_le_left _ _))).trans hσ) hε.le

omit [PseudoMetricSpace Y] in
/-- **The index does not see how the path is run**, between fixed ends. -/
theorem pathIndex_comp_eq {A : ℝ → S →ₗ[ℝ] H} (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
    (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
    (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    {lo hi a : ℝ} (hp : IsEndOperator i (A hi) Bp Gp) (hm : IsEndOperator i (A lo) Bm Gm)
    (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))
    {θ₀ θ₁ : ℝ → ℝ} (h₀ : Continuous θ₀) (h₁ : Continuous θ₁)
    (h₀m : ∀ t, t ≤ -a → θ₀ t = lo) (h₀p : ∀ t, a ≤ t → θ₀ t = hi)
    (h₁m : ∀ t, t ≤ -a → θ₁ t = lo) (h₁p : ∀ t, a ≤ t → θ₁ t = hi) :
    pathIndex i (fun t => A (θ₀ t)) B = pathIndex i (fun t => A (θ₁ t)) B := by
  set θ : ℝ → ℝ → ℝ := fun σ t => θ₀ t + σ * (θ₁ t - θ₀ t)
  have hθ : ∀ σ, Continuous (θ σ) := fun σ => h₀.add (continuous_const.mul (h₁.sub h₀))
  have hθm : ∀ σ t, t ≤ -a → θ σ t = lo := fun σ t ht => by simp [θ, h₀m t ht, h₁m t ht]
  have hθp : ∀ σ t, a ≤ t → θ σ t = hi := fun σ t ht => by simp [θ, h₀p t ht, h₁p t ht]
  have hout : ∀ σ σ' t, |a| ≤ |t| → θ σ' t = θ σ t := fun σ σ' t ht => by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      rw [hθp σ' t ((le_abs_self a).trans ht), hθp σ t ((le_abs_self a).trans ht)]
    · rw [abs_of_nonpos h] at ht
      rw [hθm σ' t (by linarith [le_abs_self a]), hθm σ t (by linarith [le_abs_self a])]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -|a|) (b := |a|)).exists_bound_of_continuousOn
    (h₁.sub h₀).continuousOn
  have hM : ∀ σ σ' t, |θ σ' t - θ σ t| ≤ |σ' - σ| * |M₀| := fun σ σ' t => by
    rcases le_or_gt |a| |t| with ht | ht
    · rw [hout σ σ' t ht, sub_self, abs_zero]
      positivity
    · rw [show θ σ' t - θ σ t = (σ' - σ) * (θ₁ t - θ₀ t) by simp only [θ]; ring, abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM₀ t (abs_le.1 ht.le)).trans (le_abs_self _))
        (abs_nonneg _)
  have hloc := isLocallyConstant_pathIndex_comp hsymm hrel heig hp hm hBp hBm hθ hθm hθp
    fun σ₀ ε hε => by
    have hc : Continuous fun σ : ℝ => |σ - σ₀| * |M₀| := by fun_prop
    exact ((hc.tendsto σ₀).eventually (eventually_le_nhds (by simpa using hε))).mono
      fun σ hσ t => (Real.dist_eq _ _).trans_le ((hM σ₀ σ t).trans hσ)
  simpa [θ] using hloc.apply_eq_of_preconnectedSpace 0 1

end FarTopology.InstantonClosed.Cylinder
