/-
Double covers of a disc with two sheets over the outer ring.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.HolomorphicElimination
import Canon.Lemmas.StableMappingClass.Moduli.Necks.OddPart
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Proper

/-!
# Two discs or an annulus

A proper holomorphic function onto a disc that has two sheets over the outer ring is a double cover.
If a second function tells the sheets apart near the unit circle as a multiple of the coordinate
does, then the cover has no critical points, and it consists of two discs, or it has two critical
points, and it is an annulus with a coordinate `a` in which the function is `m + a - ρ / a`.

## Main result

* `StableMappingClass.Moduli.Necks.exists_discs_or_annulus`
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli.Necks

/-- The square of a number with positive real part has a logarithm. -/
theorem sq_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : w ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im]
  rcases eq_or_ne w.im 0 with h | h
  · exact Or.inl (by rw [h]; nlinarith)
  · refine Or.inr ?_
    rw [mul_comm w.im, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hw.ne' h)

/-- If `B ^ 2` times a polynomial with simple zeros is the square of a function near `c * z` on the
unit circle, the polynomial has no zeros, or it has two and `B` has none. -/
theorem card_eq_zero_or_two {D : Type*} {F : D → ℂ} {P : Finset D} {B d : ℂ → ℂ} {R : ℝ} {c : ℂ}
    (hR : 1 < R) (hB : DifferentiableOn ℂ B (ball 0 R)) (hP : ∀ x ∈ P, ‖F x‖ < 1)
    (hd : ∀ z, ‖z‖ = 1 → d z ^ 2 = B z ^ 2 * branchProd F P z)
    (hdc : ∀ z, ‖z‖ = 1 → ‖d z - c * z‖ < ‖c‖) :
    P.card = 0 ∨ P.card = 2 ∧ ∀ z, ‖z‖ ≤ 1 → B z ≠ 0 := by
  have hc : c ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hdc 1 norm_one))
  have hw : ∀ z, ‖z‖ = 1 → 0 < (d z / (c * z)).re := fun z hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ one_pos)
    have h1 : ‖d z / (c * z) - 1‖ < 1 := by
      rw [div_sub_one (mul_ne_zero hc hz0), norm_div, norm_mul, hz, mul_one,
        div_lt_one (norm_pos_iff.2 hc)]
      exact hdc z hz
    have h2 := (Complex.abs_re_le_norm (d z / (c * z) - 1)).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h2
    linarith [h2.1]
  have hd0 : ∀ z, ‖z‖ = 1 → d z ≠ 0 := fun z hz h => (hw z hz).ne' (by simp [h])
  have hB0 : ∀ z, ‖z‖ = 1 → B z ≠ 0 := fun z hz h => hd0 z hz (by simpa [h] using hd z hz)
  have hQ0 : ∀ z, ‖z‖ = 1 → branchProd F P z ≠ 0 := fun z hz h =>
    hd0 z hz (by simpa [h] using hd z hz)
  obtain ⟨n, b, -, hb, -, harg⟩ := FurtherTheory.exists_fin_zeros one_pos isOpen_ball
    (closedBall_subset_ball hR) hB fun z hz => hB0 z (mem_sphere_zero_iff_norm.1 hz)
  have hBd : ∀ z : ℂ, ‖z‖ = 1 → DifferentiableAt ℂ B z := fun z hz =>
    hB.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hz.trans_lt hR)))
  -- the function `log ((d z / (c z)) ^ 2)` on the circle
  have hlog : ∀ z ∈ sphere (0 : ℂ) 1, HasDerivWithinAt
      (fun z => Complex.log (B z ^ 2 * branchProd F P z / (c * z) ^ 2))
      (2 * (deriv B z / B z) + ∑ x ∈ P, (z - F x)⁻¹ - 2 * (z - 0)⁻¹) (sphere 0 1) z := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hz ▸ one_pos)
    have hcz : (c * z) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero hc hz0)
    have hQd : DifferentiableAt ℂ (branchProd F P) z := differentiable_branchProd F P z
    have hBQ : DifferentiableAt ℂ (fun z => B z ^ 2 * branchProd F P z) z :=
      ((hBd z hz).pow 2).mul hQd
    have hq : DifferentiableAt ℂ (fun z => B z ^ 2 * branchProd F P z / (c * z) ^ 2) z :=
      hBQ.div (by fun_prop) hcz
    have hslit : B z ^ 2 * branchProd F P z / (c * z) ^ 2 ∈ Complex.slitPlane := by
      rw [← hd z hz, ← div_pow]
      exact sq_mem_slitPlane (hw z hz)
    refine (hq.hasDerivAt.clog hslit).hasDerivWithinAt.congr_deriv ?_
    have h1 := logDeriv_div (f := fun z => B z ^ 2 * branchProd F P z)
      (g := fun z => (c * z) ^ 2) z (mul_ne_zero (pow_ne_zero 2 (hB0 z hz)) (hQ0 z hz)) hcz hBQ
      (by fun_prop)
    have h2 := logDeriv_mul (f := fun z => B z ^ 2) z (pow_ne_zero 2 (hB0 z hz)) (hQ0 z hz)
      ((hBd z hz).pow 2) hQd
    have h3 : logDeriv (branchProd F P) z = ∑ x ∈ P, (z - F x)⁻¹ := by
      refine (logDeriv_prod (f := fun x z => z - F x) (fun x hx h => ?_) fun x hx =>
        by fun_prop).trans (Finset.sum_congr rfl fun x _ => by simp [logDeriv_apply])
      exact hQ0 z hz (branchProd_eq_zero_iff.2 ⟨x, hx, (sub_eq_zero.1 h).symm⟩)
    rw [logDeriv_apply] at h1
    rw [h1, h2, h3, logDeriv_fun_pow (hBd z hz), logDeriv_fun_pow (by fun_prop),
      logDeriv_const_mul _ _ hc]
    simp [logDeriv_apply]
  have hint := circleIntegral.integral_eq_zero_of_hasDerivWithinAt zero_le_one hlog
  have hB' : ContinuousOn (fun z => deriv B z / B z) (sphere 0 1) := by
    have hsub : sphere (0 : ℂ) 1 ⊆ ball 0 R :=
      sphere_subset_closedBall.trans (closedBall_subset_ball hR)
    exact ((hB.deriv isOpen_ball).continuousOn.mono hsub).div (hB.continuousOn.mono hsub)
      fun z hz => hB0 z (mem_sphere_zero_iff_norm.1 hz)
  have hinv : ∀ w : ℂ, ‖w‖ < 1 → CircleIntegrable (fun z => (z - w)⁻¹) 0 1 := fun w hw =>
    circleIntegrable_sub_inv_iff.2 (Or.inr (by simpa using hw.ne))
  have h1 : CircleIntegrable (fun z => 2 * (deriv B z / B z)) 0 1 :=
    (continuousOn_const.mul hB').circleIntegrable zero_le_one
  have h2 : CircleIntegrable (fun z => ∑ x ∈ P, (z - F x)⁻¹) 0 1 :=
    CircleIntegrable.fun_sum P fun x hx => hinv _ (hP x hx)
  have h3 : CircleIntegrable (fun z : ℂ => 2 * (z - 0)⁻¹) 0 1 :=
    (hinv 0 (by simp)).const_mul 2
  have h12 : CircleIntegrable (fun z => 2 * (deriv B z / B z) + ∑ x ∈ P, (z - F x)⁻¹) 0 1 :=
    h1.add h2
  have hB1 := harg (fun _ => 1) (differentiableOn_const 1)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hB1
  have hP1 : ∑ x ∈ P, ∮ z in C(0, 1), (z - F x)⁻¹ = P.card * (2 * Real.pi * Complex.I) := by
    rw [Finset.sum_congr rfl fun x hx => circleIntegral.integral_sub_inv_of_mem_ball
      (mem_ball_zero_iff.2 (hP x hx)), Finset.sum_const, nsmul_eq_mul]
  rw [circleIntegral.integral_sub h12 h3, circleIntegral.integral_add h1 h2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul, hB1,
    circleIntegral.integral_fun_sum fun x hx => hinv _ (hP x hx), hP1,
    circleIntegral.integral_sub_center_inv 0 one_ne_zero] at hint
  have hn : 2 * n + P.card = 2 := by
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h := mul_right_cancel₀ hpi (show (2 * n + P.card : ℂ) * (2 * Real.pi * Complex.I) =
      2 * (2 * Real.pi * Complex.I) by linear_combination hint)
    exact_mod_cast h
  rcases n.eq_zero_or_pos with rfl | hn0
  · refine Or.inr ⟨by omega, fun z hz h => ?_⟩
    obtain ⟨i, -⟩ := hb z (mem_closedBall_zero_iff.2 hz) h
    exact i.elim0
  · exact Or.inl (by omega)

/-- If `a` and `τ ^ 2 / a` have the same modulus, their sum lies between `2 τ` and `-2 τ`. -/
theorem norm_add_div_le {m τ a : ℂ} {r : ℝ} (h : ‖a‖ ^ 2 = ‖τ ^ 2‖) (hp : ‖m + 2 * τ‖ ≤ r)
    (hq : ‖m - 2 * τ‖ ≤ r) : ‖m + a + τ ^ 2 / a‖ ≤ r := by
  rcases eq_or_ne τ 0 with rfl | hτ
  · have ha : a = 0 := by simpa using h
    simpa [ha] using hp
  have h1 : ‖a / τ‖ = 1 := by
    rw [norm_pow] at h
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hτ)]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  set v := a / τ with hv
  have ha : a = τ * v := (mul_div_cancel₀ a hτ).symm
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (h1.symm ▸ one_ne_zero)
  have hinv : v⁻¹ = (starRingEnd ℂ) v := Complex.inv_eq_conj h1
  have hsum : v + v⁻¹ = 2 * (v.re : ℂ) := by
    rw [hinv, Complex.add_conj]
    push_cast
    rfl
  have hre := abs_le.1 ((Complex.abs_re_le_norm v).trans_eq h1)
  have hz : m + a + τ ^ 2 / a = ((1 + v.re) / 2 : ℝ) • (m + 2 * τ) +
      ((1 - v.re) / 2 : ℝ) • (m - 2 * τ) := by
    have : m + a + τ ^ 2 / a = m + τ * (v + v⁻¹) := by
      rw [ha]
      field_simp
      ring
    rw [this, hsum, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hc := (convex_closedBall (0 : ℂ) r) (mem_closedBall_zero_iff.2 hp)
    (mem_closedBall_zero_iff.2 hq) (by linarith [hre.1] : 0 ≤ (1 + v.re) / 2)
    (by linarith [hre.2] : 0 ≤ (1 - v.re) / 2) (by ring)
  rw [hz]
  exact mem_closedBall_zero_iff.1 hc

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D] {N : Set D}
  {F W : D → ℂ} {r R : ℝ} {e : Fin 2 → ℂ → D}

/-- Where a function has two different continuous sheets it is locally injective. -/
theorem exists_injOn_of_sheets (hN : IsOpen N) (hF : ContinuousOn F N) {O : Set ℂ} (hO : IsOpen O)
    (hec : ∀ k, ContinuousOn (e k) O) (hne : ∀ z ∈ O, e 0 z ≠ e 1 z)
    (hall : ∀ x ∈ N, F x ∈ O → x = e 0 (F x) ∨ x = e 1 (F x)) {x : D} (hx : x ∈ N)
    (hxO : F x ∈ O) : ∃ V ∈ 𝓝 x, InjOn F V := by
  obtain ⟨V₀, V₁, hV₀, hV₁, h₀, h₁, hd⟩ := t2_separation (hne _ hxO)
  have hFx : ContinuousAt F x := hF.continuousAt (hN.mem_nhds hx)
  have hO' := hO.mem_nhds hxO
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ N ∧ F y ∈ O ∧ e 0 (F y) ∈ V₀ ∧ e 1 (F y) ∈ V₁ :=
    (hN.eventually_mem hx).and <| (hFx.eventually hO').and <|
      (hFx.eventually (((hec 0).continuousAt hO').eventually (hV₀.mem_nhds h₀))).and
        (hFx.eventually (((hec 1).continuousAt hO').eventually (hV₁.mem_nhds h₁)))
  rcases hall x hx hxO with h | h
  · refine ⟨_, h2.and (hV₀.eventually_mem (h ▸ h₀)), fun y hy y' hy' he => ?_⟩
    have key : ∀ y, (y ∈ N ∧ F y ∈ O ∧ e 0 (F y) ∈ V₀ ∧ e 1 (F y) ∈ V₁) ∧ y ∈ V₀ →
        y = e 0 (F y) := fun y hy => (hall y hy.1.1 hy.1.2.1).resolve_right fun h' =>
      disjoint_left.1 hd hy.2 (h' ▸ hy.1.2.2.2)
    rw [key y hy, key y' hy', he]
  · refine ⟨_, h2.and (hV₁.eventually_mem (h ▸ h₁)), fun y hy y' hy' he => ?_⟩
    have key : ∀ y, (y ∈ N ∧ F y ∈ O ∧ e 0 (F y) ∈ V₀ ∧ e 1 (F y) ∈ V₁) ∧ y ∈ V₁ →
        y = e 1 (F y) := fun y hy => (hall y hy.1.1 hy.1.2.1).resolve_left fun h' =>
      disjoint_left.1 hd (h' ▸ hy.1.2.2.1) hy.2
    rw [key y hy, key y' hy', he]

/-- A function with two sheets over the outer ring of a disc is a double cover of the disc. -/
theorem exists_isFiniteCover_of_sheets (hr : 0 ≤ r) (hrR : r < R) (hN : IsOpen N)
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N) (hFm : MapsTo F N (ball 0 R))
    (hFc : ∀ K ⊆ ball 0 R, IsCompact K → IsCompact (N ∩ F ⁻¹' K))
    (hFn : ∀ x ∈ N, ¬∀ᶠ y in 𝓝 x, F y = F x)
    (hec : ∀ k, ContinuousOn (e k) {z | r < ‖z‖ ∧ ‖z‖ < R})
    (he : ∀ k z, r < ‖z‖ → ‖z‖ < R → e k z ∈ N ∧ F (e k z) = z)
    (hne : ∀ z, r < ‖z‖ → ‖z‖ < R → e 0 z ≠ e 1 z)
    (hall : ∀ x ∈ N, r < ‖F x‖ → x = e 0 (F x) ∨ x = e 1 (F x)) :
    ∃ P : Finset D, IsFiniteCover F N (ball 0 R) P 2 ∧ ∀ x ∈ P, ‖F x‖ ≤ r := by
  classical
  have hO : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hR : ∀ x ∈ N, ‖F x‖ < R := fun x hx => mem_ball_zero_iff.1 (hFm hx)
  have hreg : ∀ x ∈ N, r < ‖F x‖ → ∃ V ∈ 𝓝 x, InjOn F V := fun x hx h =>
    exists_injOn_of_sheets hN hF.continuousOn hO hec (fun z hz => hne z hz.1 hz.2)
      (fun x hx h => hall x hx h.1) hx ⟨h, hR x hx⟩
  set C := {x ∈ N | ∀ V ∈ 𝓝 x, ¬InjOn F V}
  have hCr : ∀ x ∈ C, ‖F x‖ ≤ r := fun x hx => not_lt.1 fun h => by
    obtain ⟨V, hV, hinj⟩ := hreg x hx.1 h
    exact hx.2 V hV hinj
  have hC : C.Finite := by
    obtain ⟨T, -, hT⟩ := (hFc (closedBall 0 r) (closedBall_subset_ball hrR)
      (isCompact_closedBall 0 r)).elim_nhds_subcover
      (fun x => {y | y = x ∨ ∃ V ∈ 𝓝 y, InjOn F V}) fun x hx =>
        (eventually_nhdsWithin_iff.1 (eventually_exists_injOn hN hF hx.1 (hFn x hx.1))).mono
          fun y hy => (eq_or_ne y x).imp id hy
    refine T.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 (hT ⟨hy.1, mem_closedBall_zero_iff.2 (hCr y hy)⟩)
    rcases hyx with rfl | ⟨V, hV, hinj⟩
    · exact hxT
    · exact absurd hinj (hy.2 V hV)
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  have hρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg (hr.trans hrρ.le)]
  have hrρ' : r < ‖(ρ : ℂ)‖ := hρ.symm ▸ hrρ
  have hρR' : ‖(ρ : ℂ)‖ < R := hρ.symm ▸ hρR
  refine ⟨hC.toFinset, ⟨hN, hF, hFm, hFc, hFn, fun x hx => ?_, fun x hx hxP => ?_, fun x hx => ?_,
    ρ, mem_ball_zero_iff.2 hρR', ?_, ?_⟩, fun x hx => hCr x ((Finite.mem_toFinset hC).1 hx)⟩
  · exact ((Finite.mem_toFinset hC).1 hx).1
  · by_contra h
    exact hxP ((Finite.mem_toFinset hC).2 ⟨hx, fun V hV hinj => h ⟨V, hV, hinj⟩⟩)
  · exact ((Finite.mem_toFinset hC).1 hx).2
  · rintro ⟨x, hx, h⟩
    exact (hCr x ((Finite.mem_toFinset hC).1 hx)).not_gt (h ▸ hrρ')
  · rw [← ncard_pair (hne ρ hrρ' hρR')]
    congr 1
    ext x
    constructor
    · rintro ⟨hx, h⟩
      have h' := hall x hx (by rwa [show F x = ρ from h])
      rwa [show F x = ρ from h] at h'
    · rintro (rfl | rfl)
      · exact he 0 ρ hrρ' hρR'
      · exact he 1 ρ hrρ' hρR'

/-- A double cover of a disc without critical points has a holomorphic section for each value of
the odd root. -/
theorem IsFiniteCover.exists_section (hR : 0 < R) (hF : IsFiniteCover F N (ball 0 R) ∅ 2)
    (hW : IsOddRoot F N ∅ (ball 0 R) W) {s : ℂ} (hs : s ^ 2 = 1) :
    ∃ f : ℂ → D, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball 0 R) ∧
      ∀ z ∈ ball 0 R, f z ∈ N ∧ F (f z) = z ∧ W (f z) = s := by
  have hmem : ∀ x ∈ N, x ∈ N ∩ F ⁻¹' ball 0 R := fun x hx => ⟨hx, hF.mapsTo hx⟩
  have hval : ∀ x ∈ N, W x = s ∨ W x = -s := fun x hx =>
    sq_eq_sq_iff_eq_or_eq_neg.1 ((hW.sq_eq x (hmem x hx)).trans (by simp [branchProd, hs]))
  have hs1 : ‖s‖ = 1 := by
    have h := congrArg norm hs
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) two_ne_zero).1 h
  have hopen : IsOpen {x ∈ N | W x = s} := by
    have : {x ∈ N | W x = s} = N ∩ W ⁻¹' ball s 1 := by
      ext x
      refine and_congr_right fun hx => ⟨fun h => by simp [h], fun h => ?_⟩
      refine (hval x hx).resolve_right fun h' => ?_
      have h2 : ‖W x - s‖ < 1 := mem_ball_iff_norm.1 h
      rw [h', show -s - s = -(2 * s) by ring, norm_neg, norm_mul, hs1, mul_one,
        Complex.norm_ofNat] at h2
      norm_num at h2
    rw [this]
    exact (hW.mdifferentiableOn.continuousOn.mono hmem).isOpen_inter_preimage hF.isOpen isOpen_ball
  have hsur : ∀ z ∈ ball (0 : ℂ) R, ∃ x ∈ N, F x = z ∧ W x = s := fun z hz =>
    hW.exists_eq hF isOpen_ball (convex_ball _ _) hz (by simp [branchProd, hs])
  obtain ⟨x₀, hx₀, -, hx₀s⟩ := hsur 0 (mem_ball_self hR)
  obtain ⟨ε, hε, hsrc, htgt, hεF⟩ := exists_chart_of_injOn hopen
    (hF.mdifferentiableOn.mono fun x hx => hx.1)
    (fun x hx y hy h => hW.injOn (hmem x hx.1) (hmem y hy.1) (Prod.ext h (hx.2.trans hy.2.symm)))
    ⟨x₀, hx₀, hx₀s⟩
  have htgt' : ε.target = ball 0 R := by
    rw [htgt]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => hF.mapsTo hx.1) fun z hz => ?_
    obtain ⟨x, hx, hxz, hxs⟩ := hsur z hz
    exact ⟨x, ⟨hx, hxs⟩, hxz⟩
  refine ⟨ε.symm, ?_, fun z hz => ?_⟩
  · rw [← htgt']
    exact (contMDiffOn_symm_of_mem_maximalAtlas hε).mdifferentiableOn (by simp)
  · have h := ε.map_target (htgt' ▸ hz)
    rw [hsrc] at h
    exact ⟨h.1, by rw [← hεF, ε.right_inv (htgt' ▸ hz)], h.2⟩

/-- A double cover without critical points consists of two discs. -/
theorem IsFiniteCover.exists_discs (hr : 0 ≤ r) (hrR : r < R)
    (hF : IsFiniteCover F N (ball 0 R) ∅ 2)
    (hec : ∀ k, ContinuousOn (e k) {z | r < ‖z‖ ∧ ‖z‖ < R})
    (he : ∀ k z, r < ‖z‖ → ‖z‖ < R → e k z ∈ N ∧ F (e k z) = z)
    (hne : ∀ z, r < ‖z‖ → ‖z‖ < R → e 0 z ≠ e 1 z) :
    ∃ e' : Fin 2 → ℂ → D, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e' k) (ball 0 R) ∧
        EqOn (e' k) (e k) {z | r < ‖z‖ ∧ ‖z‖ < R} ∧ ∀ z ∈ ball 0 R, e' k z ∈ N ∧ F (e' k z) = z) ∧
      (∀ z ∈ ball 0 R, e' 0 z ≠ e' 1 z) ∧ ∀ x ∈ N, x = e' 0 (F x) ∨ x = e' 1 (F x) := by
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨W, hW⟩ := hF.exists_isOddRoot hR
  have hmem : ∀ x ∈ N, x ∈ N ∩ F ⁻¹' ball 0 R := fun x hx => ⟨hx, hF.mapsTo hx⟩
  have hWc : ContinuousOn W N := hW.mdifferentiableOn.continuousOn.mono hmem
  have hsq : ∀ x ∈ N, W x ^ 2 = 1 := fun x hx =>
    (hW.sq_eq x (hmem x hx)).trans (by simp [branchProd])
  obtain ⟨ρ, hrρ, hρR⟩ := exists_between hrR
  have hρ : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg (hr.trans hrρ.le)]
  have hrρ' : r < ‖(ρ : ℂ)‖ := hρ.symm ▸ hrρ
  have hρR' : ‖(ρ : ℂ)‖ < R := hρ.symm ▸ hρR
  have hring : IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    convert isPreconnected_ring 0 hr R using 1
    ext z
    simp [and_comm]
  -- the root has one value on each sheet
  have hconst : ∀ k z, r < ‖z‖ → ‖z‖ < R → W (e k z) = W (e k ρ) := fun k z hz hzR =>
    hring.constant_of_mapsTo (T := ({1, -1} : Set ℂ)) (Set.toFinite _).isDiscrete
      (hWc.comp (hec k) fun z hz => (he k z hz.1 hz.2).1)
      (fun z hz => by simpa using sq_eq_one_iff.1 (hsq _ (he k z hz.1 hz.2).1)) ⟨hz, hzR⟩
      ⟨hrρ', hρR'⟩
  have h01 : W (e 1 ρ) = -W (e 0 ρ) := hW.eq_neg_of_ne (hmem _ (he 0 ρ hrρ' hρR').1)
    (hmem _ (he 1 ρ hrρ' hρR').1) ((he 0 ρ hrρ' hρR').2.trans (he 1 ρ hrρ' hρR').2.symm)
    (hne ρ hrρ' hρR')
  choose e' he'd he' using fun k =>
    hF.exists_section hR hW (hsq _ (he k ρ hrρ' hρR').1)
  refine ⟨e', fun k => ⟨he'd k, fun z hz => ?_, fun z hz => ⟨(he' k z hz).1, (he' k z hz).2.1⟩⟩,
    fun z hz h => ?_, fun x hx => ?_⟩
  · have hz' : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hz.2
    refine hW.injOn (hmem _ (he' k z hz').1) (hmem _ (he k z hz.1 hz.2).1) (Prod.ext ?_ ?_)
    · exact (he' k z hz').2.1.trans (he k z hz.1 hz.2).2.symm
    · exact (he' k z hz').2.2.trans (hconst k z hz.1 hz.2).symm
  · have h2 := (he' 0 z hz).2.2
    rw [h, (he' 1 z hz).2.2, h01, neg_eq_self] at h2
    simpa [h2] using hsq _ (he 0 ρ hrρ' hρR').1
  · have hFx := hF.mapsTo hx
    have h := sq_eq_sq_iff_eq_or_eq_neg.1 ((hsq x hx).trans (hsq _ (he 0 ρ hrρ' hρR').1).symm)
    rw [← h01] at h
    refine h.imp (fun h => ?_) fun h => ?_
    · exact hW.injOn (hmem x hx) (hmem _ (he' 0 _ hFx).1)
        (Prod.ext (he' 0 _ hFx).2.1.symm (h.trans (he' 0 _ hFx).2.2.symm))
    · exact hW.injOn (hmem x hx) (hmem _ (he' 1 _ hFx).1)
        (Prod.ext (he' 1 _ hFx).2.1.symm (h.trans (he' 1 _ hFx).2.2.symm))

/-- A double cover with two critical points over the inner disc is an annulus. -/
theorem IsFiniteCover.exists_annulus [DecidableEq D] {p q : D} (hpq : p ≠ q) (hr : 0 ≤ r)
    (hrR : r < R) (hF : IsFiniteCover F N (ball 0 R) {p, q} 2) (hp : ‖F p‖ ≤ r) (hq : ‖F q‖ ≤ r)
    (hec : ∀ k, ContinuousOn (e k) {z | r < ‖z‖ ∧ ‖z‖ < R})
    (he : ∀ k z, r < ‖z‖ → ‖z‖ < R → e k z ∈ N ∧ F (e k z) = z)
    (hne : ∀ z, r < ‖z‖ → ‖z‖ < R → e 0 z ≠ e 1 z) :
    ∃ (m ρ : ℂ) (a : D → ℂ), ρ ≠ 0 ∧ (∀ τ : ℂ, τ ^ 2 = -ρ → ‖m + 2 * τ‖ ≤ r) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a N ∧
      BijOn a N {ζ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} ∧ (∀ x ∈ N, F x = m + a x - ρ / a x) ∧
      (∀ z, r < ‖z‖ → ‖z‖ < R → ‖ρ‖ < ‖a (e 0 z)‖ ^ 2 ∧ a (e 1 z) = -ρ / a (e 0 z)) ∧
      IsOddRoot F N {p, q} (ball 0 R) fun x => a x + ρ / a x := by
  obtain ⟨hFpq, u, hu, husrc, hutgt, huF⟩ := hF.exists_plumbing hpq (hr.trans_lt hrR)
  set m := (F p + F q) / 2 with hm
  set τ := (F p - F q) / 4 with hτ
  have hτ0 : τ ≠ 0 := div_ne_zero (sub_ne_zero.2 hFpq) (by norm_num)
  have hring : IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    convert isPreconnected_ring 0 hr R using 1
    ext z
    simp [and_comm]
  -- it is enough to find a coordinate that is large on the first sheet
  suffices h : ∃ a : D → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a N ∧
      BijOn a N {ζ | ζ ≠ 0 ∧ ‖m + ζ + τ ^ 2 / ζ‖ < R} ∧
      (∀ x ∈ N, F x = m + a x + τ ^ 2 / a x) ∧
      ∀ z, r < ‖z‖ → ‖z‖ < R → ‖τ ^ 2‖ < ‖a (e 0 z)‖ ^ 2 by
    obtain ⟨a, had, hab, haF, hae⟩ := h
    have ha0 : ∀ x ∈ N, a x ≠ 0 := fun x hx => (hab.mapsTo hx).1
    refine ⟨m, -τ ^ 2, a, by simpa using hτ0, fun τ' hτ' => ?_, had, ?_, fun x hx => ?_,
      fun z hz hzR => ⟨?_, ?_⟩, ?_⟩
    · rw [neg_neg] at hτ'
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hτ' with rfl | rfl
      · convert hp using 2
        rw [hm, hτ]
        ring
      · convert hq using 2
        rw [hm, hτ]
        ring
    · convert hab using 4 with ζ
      ring_nf
    · rw [haF x hx]
      ring
    · rw [norm_neg]
      exact hae z hz hzR
    · have h0 := haF _ (he 0 z hz hzR).1
      have h1 := haF _ (he 1 z hz hzR).1
      rw [(he 0 z hz hzR).2] at h0
      rw [(he 1 z hz hzR).2] at h1
      have a0 := ha0 _ (he 0 z hz hzR).1
      have a1 := ha0 _ (he 1 z hz hzR).1
      have hne' : a (e 0 z) - a (e 1 z) ≠ 0 := sub_ne_zero.2 fun h =>
        hne z hz hzR (hab.injOn (he 0 z hz hzR).1 (he 1 z hz hzR).1 h)
      rw [neg_neg, eq_div_iff a0]
      have h2 : (a (e 0 z) - a (e 1 z)) * (a (e 1 z) * a (e 0 z) - τ ^ 2) = 0 := by
        have h3 : m + a (e 0 z) + τ ^ 2 / a (e 0 z) = m + a (e 1 z) + τ ^ 2 / a (e 1 z) :=
          h0.symm.trans h1
        field_simp at h3
        linear_combination h3
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne')
    · refine ⟨?_, fun x hx => ?_, fun x hx y hy h => ?_⟩
      · have hd : DifferentiableOn ℂ (fun ζ => ζ + -τ ^ 2 / ζ) {0}ᶜ :=
          differentiableOn_id.add
            ((differentiableOn_const _).div differentiableOn_id fun z hz => hz)
        exact (mdifferentiableOn_iff_differentiableOn.2 hd).comp (had.mono fun x hx => hx.1)
          fun x hx => ha0 x hx.1
      · have a0 := ha0 x hx.1
        rw [branchProd, Finset.prod_pair hpq, haF x hx.1]
        have h1 : F p = m + 2 * τ := by rw [hm, hτ]; ring
        have h2 : F q = m - 2 * τ := by rw [hm, hτ]; ring
        rw [h1, h2]
        field_simp
        ring
      · simp only [Prod.mk.injEq] at h
        refine hab.injOn hx.1 hy.1 ?_
        linear_combination (h.1 - haF x hx.1 + haF y hy.1 + h.2) / 2
  have hbij : BijOn u N {ζ | ζ ≠ 0 ∧ ‖m + ζ + τ ^ 2 / ζ‖ < R} := by
    have h := u.bijOn
    rw [husrc, hutgt] at h
    simpa only [mem_ball_zero_iff] using h
  have hud : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u N := by
    rw [← husrc]
    exact (contMDiffOn_of_mem_maximalAtlas hu).mdifferentiableOn (by simp)
  have hu0 : ∀ x ∈ N, u x ≠ 0 := fun x hx => (hbij.mapsTo hx).1
  have huc : ContinuousOn (fun z => ‖u (e 0 z)‖ ^ 2) {z | r < ‖z‖ ∧ ‖z‖ < R} :=
    (hud.continuousOn.comp (hec 0) fun z hz => (he 0 z hz.1 hz.2).1).norm.pow 2
  have hune : ∀ z, r < ‖z‖ → ‖z‖ < R → ‖u (e 0 z)‖ ^ 2 ≠ ‖τ ^ 2‖ := fun z hz hzR h => by
    refine absurd (norm_add_div_le (m := m) (r := r) h ?_ ?_) (not_le.2 ?_)
    · convert hp using 2
      rw [hm, hτ]
      ring
    · convert hq using 2
      rw [hm, hτ]
      ring
    · rw [← huF _ (he 0 z hz hzR).1, (he 0 z hz hzR).2]
      exact hz
  have key : (∀ z, r < ‖z‖ → ‖z‖ < R → ‖τ ^ 2‖ < ‖u (e 0 z)‖ ^ 2) ∨
      ∀ z, r < ‖z‖ → ‖z‖ < R → ‖u (e 0 z)‖ ^ 2 < ‖τ ^ 2‖ := by
    by_contra! h
    obtain ⟨⟨z₁, h₁, h₁R, h₁'⟩, z₂, h₂, h₂R, h₂'⟩ := h
    obtain ⟨z, hz, h⟩ := hring.intermediate_value₂ ⟨h₁, h₁R⟩ ⟨h₂, h₂R⟩ huc continuousOn_const
      h₁' h₂'
    exact hune z hz.1 hz.2 h
  rcases key with key | key
  · exact ⟨u, hud, hbij, huF, key⟩
  -- otherwise take the other solution
  have hinv : BijOn (fun ζ : ℂ => τ ^ 2 / ζ) {ζ | ζ ≠ 0 ∧ ‖m + ζ + τ ^ 2 / ζ‖ < R}
      {ζ | ζ ≠ 0 ∧ ‖m + ζ + τ ^ 2 / ζ‖ < R} := by
    have hm' : MapsTo (fun ζ : ℂ => τ ^ 2 / ζ) {ζ | ζ ≠ 0 ∧ ‖m + ζ + τ ^ 2 / ζ‖ < R}
        {ζ | ζ ≠ 0 ∧ ‖m + ζ + τ ^ 2 / ζ‖ < R} := fun ζ hζ =>
      ⟨div_ne_zero (pow_ne_zero 2 hτ0) hζ.1, by
        rw [div_div_cancel₀ (pow_ne_zero 2 hτ0), add_right_comm]
        exact hζ.2⟩
    exact InvOn.bijOn (f' := fun ζ => τ ^ 2 / ζ)
      ⟨fun ζ hζ => div_div_cancel₀ (pow_ne_zero 2 hτ0),
        fun ζ hζ => div_div_cancel₀ (pow_ne_zero 2 hτ0)⟩ hm' hm'
  refine ⟨fun x => τ ^ 2 / u x, ?_, hinv.comp hbij, fun x hx => ?_, fun z hz hzR => ?_⟩
  · have hd : DifferentiableOn ℂ (fun ζ => τ ^ 2 / ζ) {0}ᶜ :=
      (differentiableOn_const _).div differentiableOn_id fun z hz => hz
    exact (mdifferentiableOn_iff_differentiableOn.2 hd).comp hud hu0
  · rw [div_div_cancel₀ (pow_ne_zero 2 hτ0), huF x hx]
    ring
  · have h0 : 0 < ‖u (e 0 z)‖ ^ 2 := pow_pos (norm_pos_iff.2 (hu0 _ (he 0 z hz hzR).1)) 2
    rw [norm_div, div_pow ‖τ ^ 2‖, lt_div_iff₀ h0, sq ‖τ ^ 2‖]
    exact mul_lt_mul_of_pos_left (key z hz hzR) (norm_pos_iff.2 (pow_ne_zero 2 hτ0))

/-- **Two discs or an annulus.** A double cover of a disc that has two sheets over the outer ring,
told apart by a function near `c * z`, consists of two discs, or it is an annulus. -/
theorem exists_discs_or_annulus {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [RiemannSurface D] {N : Set D} {F g : D → ℂ} {r R : ℝ} {c : ℂ} {e : Fin 2 → ℂ → D}
    (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) (hN : IsOpen N)
    (hF : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F N) (hFm : MapsTo F N (ball 0 R))
    (hFc : ∀ K ⊆ ball 0 R, IsCompact K → IsCompact (N ∩ F ⁻¹' K))
    (hFn : ∀ x ∈ N, ¬∀ᶠ y in 𝓝 x, F y = F x)
    (hec : ∀ k, ContinuousOn (e k) {z | r < ‖z‖ ∧ ‖z‖ < R})
    (he : ∀ k z, r < ‖z‖ → ‖z‖ < R → e k z ∈ N ∧ F (e k z) = z)
    (hne : ∀ z, r < ‖z‖ → ‖z‖ < R → e 0 z ≠ e 1 z)
    (hall : ∀ x ∈ N, r < ‖F x‖ → x = e 0 (F x) ∨ x = e 1 (F x))
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g N)
    (hgc : ∀ z, ‖z‖ = 1 → ‖(g (e 0 z) - g (e 1 z)) / 2 - c * z‖ < ‖c‖) :
    (∃ e' : Fin 2 → ℂ → D, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (e' k) (ball 0 R) ∧
        EqOn (e' k) (e k) {z | r < ‖z‖ ∧ ‖z‖ < R} ∧ ∀ z ∈ ball 0 R, e' k z ∈ N ∧ F (e' k z) = z) ∧
      (∀ z ∈ ball 0 R, e' 0 z ≠ e' 1 z) ∧ ∀ x ∈ N, x = e' 0 (F x) ∨ x = e' 1 (F x)) ∨
    ∃ (m ρ : ℂ) (a : D → ℂ), ρ ≠ 0 ∧ (∀ τ : ℂ, τ ^ 2 = -ρ → ‖m + 2 * τ‖ ≤ r) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) a N ∧
      BijOn a N {ζ | ζ ≠ 0 ∧ ‖m + ζ - ρ / ζ‖ < R} ∧ (∀ x ∈ N, F x = m + a x - ρ / a x) ∧
      (∀ z, r < ‖z‖ → ‖z‖ < R → ‖ρ‖ < ‖a (e 0 z)‖ ^ 2 ∧ a (e 1 z) = -ρ / a (e 0 z)) ∧
      (∀ f : D → ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f N → ∃ A B : ℂ → ℂ,
        DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ B (ball 0 R) ∧
          ∀ x ∈ N, f x = A (F x) + B (F x) * (a x + ρ / a x)) ∧
      ∃ A V : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 R) ∧ DifferentiableOn ℂ V (ball 0 R) ∧
        (∀ z, ‖z‖ ≤ 1 → V z ≠ 0) ∧ ∀ x ∈ N, g x = A (F x) + V (F x) * (a x + ρ / a x) := by
  classical
  have hrR : r < R := hr1.trans hR
  obtain ⟨P, hP, hPr⟩ := exists_isFiniteCover_of_sheets hr.le hrR hN hF hFm hFc hFn hec he hne hall
  -- the count of the critical points
  have hcount : ∀ W, IsOddRoot F N P (ball 0 R) W → ∀ A B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 R) →
      (∀ x ∈ N, g x = A (F x) + B (F x) * W x) →
      P.card = 0 ∨ P.card = 2 ∧ ∀ z, ‖z‖ ≤ 1 → B z ≠ 0 := by
    intro W hW A B hB hgW
    refine card_eq_zero_or_two hR hB (fun x hx => (hPr x hx).trans_lt hr1) (fun z hz => ?_) hgc
    have hz1 : r < ‖z‖ := hz.symm ▸ hr1
    have hz2 : ‖z‖ < R := hz.symm ▸ hR
    have h0 := he 0 z hz1 hz2
    have h1 := he 1 z hz1 hz2
    have hW1 := hW.eq_neg_of_ne ⟨h0.1, hFm h0.1⟩ ⟨h1.1, hFm h1.1⟩ (h0.2.trans h1.2.symm)
      (hne z hz1 hz2)
    have hW0 := hW.sq_eq _ ⟨h0.1, hFm h0.1⟩
    rw [hgW _ h0.1, hgW _ h1.1, h0.2, h1.2, hW1]
    rw [h0.2] at hW0
    linear_combination B z ^ 2 * hW0
  obtain ⟨W, hW⟩ := hP.exists_isOddRoot (hr.trans hrR)
  obtain ⟨A, B, -, hB, hgW⟩ := hP.exists_eq_add_mul (hr.trans hrR) hW hg
  rcases hcount W hW A B hB hgW with h0 | ⟨h2, -⟩
  · obtain rfl := Finset.card_eq_zero.1 h0
    exact Or.inl (hP.exists_discs hr.le hrR hec he hne)
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 h2
    obtain ⟨m, ρ, a, hρ, hm, had, hab, haF, hae, hW'⟩ := hP.exists_annulus hpq hr.le hrR
      (hPr p (by simp)) (hPr q (by simp)) hec he hne
    refine Or.inr ⟨m, ρ, a, hρ, hm, had, hab, haF, hae,
      fun f hf => hP.exists_eq_add_mul (hr.trans hrR) hW' hf, ?_⟩
    obtain ⟨A', V, hA', hV, hgV⟩ := hP.exists_eq_add_mul (hr.trans hrR) hW' hg
    exact ⟨A', V, hA', hV, ((hcount _ hW' A' V hV hgV).resolve_left (by simp [h2])).2, hgV⟩

end StableMappingClass.Moduli.Necks
