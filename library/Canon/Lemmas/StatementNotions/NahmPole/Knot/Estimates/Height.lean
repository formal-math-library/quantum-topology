/-
The graph norm on three coordinates bounds the quotient by the height.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Pairing
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.WeakLimit
import Mathlib.Data.Int.Log

/-!
# The quotient by the height

The bound on one annulus, scaled to the dyadic annuli, bounds `∫ R y⁻² ‖u‖²` by the graph norm and
`∫ R⁻¹ ‖u‖²`.

## Main results

* `KapustinWitten.KnotEstimate.System.exists_height_bound`: the bound.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A dilation of a test function is a test function. -/
theorem IsTest.comp_smul {u : (Fin 3 → ℝ) → F} (hu : IsTest u) {s : ℝ} (hs : 0 < s) :
    IsTest fun x => u (s • x) := by
  refine ⟨hu.1.comp (contDiff_const_smul s),
    hu.2.1.comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne'), fun x hx => ?_⟩
  have hx' : x ∈ (fun y : Fin 3 → ℝ => s • y) ⁻¹' tsupport u :=
    closure_minimal (t := (fun y : Fin 3 → ℝ => s • y) ⁻¹' tsupport u)
      (fun _ hy => subset_tsupport u hy)
      ((isClosed_tsupport u).preimage (continuous_const_smul s)) hx
  exact pos_of_mul_pos_right (hu.2.2 hx') hs.le

/-- The integral after a dilation. -/
theorem integral_comp_smul_three {s : ℝ} (hs : 0 < s) (g : (Fin 3 → ℝ) → ℝ) :
    ∫ x, g (s • x) = (s ^ 3)⁻¹ * ∫ x, g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g s (hR := hs.le),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul]

/-- At most three dyadic annuli `2 ^ k ≤ R ≤ 5 · 2 ^ k` meet a point. -/
theorem sum_dyadic_le {I : Finset ℤ} {g : ℤ → ℝ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (h0 : ∀ k, r / (2 : ℝ) ^ k ∉ Icc (1 : ℝ) 5 → g k = 0) (hb : ∀ k, g k ≤ B) :
    ∑ k ∈ I, g k ≤ 3 * B := by
  set m := Int.log 2 r
  have hm1 : (2 : ℝ) ^ m ≤ r := by simpa using Int.zpow_log_le_self (b := 2) one_lt_two hr
  have hm2 : r < (2 : ℝ) ^ (m + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) one_lt_two r
  refine (Finset.sum_le_sum (g := fun k => if k ∈ Finset.Icc (m - 2) m then B else 0)
    fun k _ => ?_).trans ?_
  · split_ifs with hk
    · exact hb k
    · refine le_of_eq (h0 k fun hI => hk ?_)
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      have hl := (one_le_div h2).1 hI.1
      have hu := (div_le_iff₀ h2).1 hI.2
      refine Finset.mem_Icc.2 ⟨?_, Int.lt_add_one_iff.1
        ((zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 (hl.trans_lt hm2))⟩
      have h3 : (2 : ℝ) ^ m < 2 ^ (k + 3) := by
        rw [zpow_add₀ two_ne_zero]
        norm_num
        linarith
      have := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).1 h3
      omega
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB
    have h : (I.filter fun k => k ∈ Finset.Icc (m - 2) m).card ≤ 3 :=
      (Finset.card_le_card fun k hk => (Finset.mem_filter.1 hk).2).trans (by simp)
    exact_mod_cast h

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The symbol of the radius keeps norms up to the radius. -/
theorem norm_radialSymbol (x : Fin 3 → ℝ) (p : F) : ‖S.radialSymbol x p‖ = radius x * ‖p‖ := by
  have hn : (0 : ℝ) ≤ radius x * ‖p‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine (pow_left_inj₀ (norm_nonneg _) hn two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← S.inner_radialAdj, S.radialAdj_radialSymbol,
    real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow, radius_sq]

/-- The system on a cut-off dilation. -/
theorem norm_sq_opThree_piece_le {u : (Fin 3 → ℝ) → F} (hu : Differentiable ℝ u) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) {s : ℝ} (hs : 0 < s) {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    ‖S.opThree (radialPiece χ fun y => u (s • y)) x‖ ^ 2 ≤
      2 * (χ (radius x) ^ 2 * (s ^ 2 * ‖S.opThree u (s • x)‖ ^ 2)) +
        2 * (deriv χ (radius x) ^ 2 * ‖u (s • x)‖ ^ 2) := by
  have hw : HasFDerivAt (fun y => u (s • y))
      ((fderiv ℝ u (s • x)).comp (s • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) x :=
    (hu (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
  have hp : HasFDerivAt (fun y => χ (radius y) • u (s • y)) _ x :=
    (((hχ (radius x)).hasDerivAt).comp_hasFDerivAt x (hasFDerivAt_radius hx)).smul hw
  have hz : S.zero x = s • S.zero (s • x) := by
    rw [S.zero_smul s hs x hx, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have e : S.opThree (radialPiece χ fun y => u (s • y)) x =
      (χ (radius x) * s) • S.opThree u (s • x) +
        (deriv χ (radius x) / radius x) • S.radialSymbol x (u (s • x)) := by
    simp only [opThree, radialSymbol, radialPiece,
      show fderiv ℝ (radialPiece χ fun y => u (s • y)) x = _ from hp.fderiv, hz]
    simp only [Function.comp_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, map_add, sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_add_distrib, Finset.smul_sum,
      smul_add, smul_smul]
    have e1 : ∀ b : Fin 3, deriv χ (radius x) * (x b / radius x) =
        deriv χ (radius x) / radius x * x b := fun b => by ring
    simp only [e1]
    abel
  rw [e]
  refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le).trans_eq ?_
  have hR : 0 < radius x := radius_pos hx
  simp only [norm_smul, norm_radialSymbol, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  field_simp

/-- **The bound of the quotient by the height.** -/
theorem exists_height_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, IsTest u →
      ∫ x, radius x * ((x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2) ≤
        C * ((∫ x, radius x * ‖S.opThree u x‖ ^ 2) + mass u) := by
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_cutoff (a := 2) (b := 4) two_pos (by norm_num)
  obtain ⟨C, hC, hann⟩ := S.exists_annulus_bound (a := 1) (b := 5) one_pos
  obtain ⟨M, hM⟩ := h1.continuous.bounded_above_of_compact_support h2
  obtain ⟨M', hM'⟩ := (h1.continuous_deriv (by simp)).bounded_above_of_compact_support h2.deriv
  set P := 10 * C * M ^ 2 + 25 * C * (2 * M' ^ 2 + M ^ 2) with hP
  have hP0 : 0 ≤ P := by positivity
  refine ⟨3 * P, by positivity, fun u hu => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  rcases (tsupport u).eq_empty_or_nonempty with he | hne
  · have hz : ∀ x, u x = 0 := fun x => image_eq_zero_of_notMem_tsupport (by simp [he])
    have hz' : ∀ x, S.opThree u x = 0 := fun x => S.opThree_eq_zero (by simp [he])
    simp [hz, hz', mass]
  obtain ⟨x₀, hx₀, hmin⟩ := hu.2.1.isCompact.exists_isMinOn hne continuous_radius.continuousOn
  obtain ⟨x₁, hx₁, hmax⟩ := hu.2.1.isCompact.exists_isMaxOn hne continuous_radius.continuousOn
  set I := Finset.Icc (Int.log 2 (radius x₀) - 1) (Int.log 2 (radius x₁) - 1)
  set s : ℤ → ℝ := fun k => (2 : ℝ) ^ k
  have hs : ∀ k, 0 < s k := fun k => by positivity
  set A : ℤ → (Fin 3 → ℝ) → ℝ := fun k x =>
    χ (radius x / s k) ^ 2 * (radius x * ((x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2))
  set Bf : ℤ → (Fin 3 → ℝ) → ℝ := fun k x =>
    10 * C * (χ (radius x / s k) ^ 2 * (radius x * ‖S.opThree u x‖ ^ 2)) +
      25 * C * ((2 * deriv χ (radius x / s k) ^ 2 + χ (radius x / s k) ^ 2) *
        ((radius x)⁻¹ * ‖u x‖ ^ 2))
  have hc1 : ∀ x ∈ upperThree, ContinuousAt (fun x => (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2) x := fun x hx =>
    (((continuous_apply 2).continuousAt.pow 2).inv₀
      (pow_ne_zero 2 (show 0 < x 2 from hx).ne')).mul (hu1.continuous.continuousAt.norm.pow 2)
  have hc2 : ∀ x ∈ upperThree, ContinuousAt (fun x => ‖S.opThree u x‖ ^ 2) x := fun x hx =>
    ((S.continuousOn_opThree hu1.contDiffOn).continuousAt
      (isOpen_upperThree.mem_nhds hx)).norm.pow 2
  have hci : ∀ x ∈ upperThree, ContinuousAt (fun x => (radius x)⁻¹ * ‖u x‖ ^ 2) x := fun x hx =>
    (continuousAt_inv_radius hx).mul (hu1.continuous.continuousAt.norm.pow 2)
  have hz : ∀ x ∉ tsupport u, u x = 0 ∧ S.opThree u x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, S.opThree_eq_zero hx⟩
  have hcχ : ∀ k, Continuous fun x : Fin 3 → ℝ => χ (radius x / s k) := fun k =>
    h1.continuous.comp (continuous_radius.div_const _)
  have hcχ' : ∀ k, Continuous fun x : Fin 3 → ℝ => deriv χ (radius x / s k) := fun k =>
    (h1.continuous_deriv (by simp)).comp (continuous_radius.div_const _)
  have iA : ∀ k, Integrable (A k) := fun k => integrable_of_upperThree hu.2.1 hu.2.2
    (fun x hx => ((hcχ k).continuousAt.pow 2).mul (continuous_radius.continuousAt.mul (hc1 x hx)))
    fun x hx => by simp [A, (hz x hx).1]
  have iB : ∀ k, Integrable (Bf k) := fun k => integrable_of_upperThree hu.2.1 hu.2.2
    (fun x hx => (((((hcχ k).continuousAt.pow 2).mul
      (continuous_radius.continuousAt.mul (hc2 x hx)))).const_mul _).add
      (((((hcχ' k).continuousAt.pow 2).const_mul 2).add ((hcχ k).continuousAt.pow 2)).mul
        (hci x hx) |>.const_mul _))
    fun x hx => by simp [Bf, hz x hx]
  -- one annulus
  have hk : ∀ k, ∫ x, A k x ≤ ∫ x, Bf k x := fun k => by
    set sk := s k
    have hsk : 0 < sk := hs k
    set w : (Fin 3 → ℝ) → F := radialPiece χ fun y => u (sk • y)
    have hw' : IsTest fun y => u (sk • y) := hu.comp_smul hsk
    have hw : IsTest w := isTest_of_support hw' (fun x hx =>
      ((h1.contDiffAt.comp x (contDiffAt_radius hx)).smul hw'.1.contDiffAt).contDiffWithinAt)
      fun x hx => by simp [w, radialPiece, hx]
    have hwR : ∀ x ∈ tsupport w, 1 ≤ radius x ∧ radius x ≤ 5 := fun x hx => by
      have := h3 (closure_minimal (fun y (hy : w y ≠ 0) => subset_tsupport χ fun h =>
        hy (by simp [w, radialPiece, h])) ((isClosed_tsupport χ).preimage continuous_radius) hx)
      exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩
    set a : (Fin 3 → ℝ) → ℝ := fun x => χ (radius x / sk) ^ 2 * ((x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2)
    set l : (Fin 3 → ℝ) → ℝ := fun x => χ (radius x / sk) ^ 2 * ‖S.opThree u x‖ ^ 2
    set m : (Fin 3 → ℝ) → ℝ := fun x =>
      (2 * deriv χ (radius x / sk) ^ 2 + χ (radius x / sk) ^ 2) * ‖u x‖ ^ 2
    have il : Integrable l := integrable_of_upperThree hu.2.1 hu.2.2
      (fun x hx => ((hcχ k).continuousAt.pow 2).mul (hc2 x hx)) fun x hx => by simp [l, hz x hx]
    have im : Integrable m := integrable_of_upperThree hu.2.1 hu.2.2
      (fun x hx => ((((hcχ' k).continuousAt.pow 2).const_mul 2).add
        ((hcχ k).continuousAt.pow 2)).mul (hu1.continuous.continuousAt.norm.pow 2))
      fun x hx => by simp [m, hz x hx]
    have ia : Integrable a := integrable_of_upperThree hu.2.1 hu.2.2
      (fun x hx => ((hcχ k).continuousAt.pow 2).mul (hc1 x hx)) fun x hx => by simp [a, hz x hx]
    have hR : ∀ x, radius (sk • x) / sk = radius x := fun x => by
      rw [radius_smul hsk.le, mul_div_cancel_left₀ _ hsk.ne']
    have ea : ∫ x, (x 2 ^ 2)⁻¹ * ‖w x‖ ^ 2 = sk⁻¹ * ∫ x, a x := by
      rw [show (fun x => (x 2 ^ 2)⁻¹ * ‖w x‖ ^ 2) = fun x => sk ^ 2 * a (sk • x) from
        funext fun x => by
          simp only [w, a, radialPiece, hR, Pi.smul_apply, smul_eq_mul, norm_smul, mul_pow,
            Real.norm_eq_abs, sq_abs, mul_inv]
          field_simp,
        integral_const_mul, integral_comp_smul_three hsk]
      field_simp
    have h := hann w hw.1 hw.2.1 hw.2.2 hwR
    have hd0 : 0 ≤ ∑ j, ∫ x, ‖fderiv ℝ w x (Pi.single j 1)‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
    have hrhs : (∫ x, ‖S.opThree w x‖ ^ 2) + ∫ x, ‖w x‖ ^ 2 ≤
        2 * sk⁻¹ * (∫ x, l x) + (sk ^ 3)⁻¹ * ∫ x, m x := by
      have i1 : Integrable fun x => ‖S.opThree w x‖ ^ 2 := integrable_of_upperThree hw.2.1 hw.2.2
        (fun x hx => ((S.continuousOn_opThree (hw.1.of_le (by simp)).contDiffOn).continuousAt
          (isOpen_upperThree.mem_nhds hx)).norm.pow 2) fun x hx => by simp [S.opThree_eq_zero hx]
      have i2 : Integrable fun x => ‖w x‖ ^ 2 := (hw.1.continuous.norm.pow 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.intro hw.2.1 fun x hx => by
          simp [image_eq_zero_of_notMem_tsupport hx])
      have j1 : Integrable fun x => 2 * sk ^ 2 * l (sk • x) := (il.comp_smul hsk.ne').const_mul _
      have j2 : Integrable fun x => m (sk • x) := im.comp_smul hsk.ne'
      rw [← integral_add i1 i2]
      refine (integral_mono (g := fun x => 2 * sk ^ 2 * l (sk • x) + m (sk • x)) (i1.add i2)
        (j1.add j2) fun x => ?_).trans_eq ?_
      · by_cases hx : x ∈ upperThree
        · have hb : ‖S.opThree w x‖ ^ 2 ≤ _ :=
            S.norm_sq_opThree_piece_le (hu1.differentiable one_ne_zero)
              (h1.differentiable (by simp)) hsk hx
          have hw2 : ‖w x‖ ^ 2 = χ (radius x) ^ 2 * ‖u (sk • x)‖ ^ 2 := by
            simp [w, radialPiece, norm_smul, mul_pow]
          simp only [l, m, hR, hw2, Pi.add_apply]
          linarith
        · have h0 : x ∉ tsupport w := fun h => hx (hw.2.2 h)
          simp only [S.opThree_eq_zero h0, image_eq_zero_of_notMem_tsupport h0, norm_zero, l, m,
            Pi.add_apply, zero_pow two_ne_zero, add_zero]
          positivity
      · rw [integral_add j1 j2, integral_const_mul, integral_comp_smul_three hsk,
          integral_comp_smul_three hsk]
        field_simp
    rw [ea] at h
    have hmain : sk⁻¹ * (∫ x, a x) ≤ C * (2 * sk⁻¹ * (∫ x, l x) + (sk ^ 3)⁻¹ * ∫ x, m x) :=
      (le_trans (le_add_of_nonneg_right hd0) h).trans (mul_le_mul_of_nonneg_left hrhs hC)
    have hsupp : ∀ x : Fin 3 → ℝ, radius x / sk ∉ Icc (1 : ℝ) 5 →
        χ (radius x / sk) = 0 ∧ deriv χ (radius x / sk) = 0 := fun x hx => by
      have hn : radius x / sk ∉ tsupport χ := fun h => hx (by
        have := h3 h
        exact ⟨le_trans (by norm_num) this.1, this.2.trans (by norm_num)⟩)
      exact ⟨image_eq_zero_of_notMem_tsupport hn,
        by simp [(notMem_tsupport_iff_eventuallyEq.1 hn).deriv_eq]⟩
    have hA : ∫ x, A k x ≤ 5 * sk * ∫ x, a x := by
      rw [← integral_const_mul]
      refine integral_mono (iA k) (ia.const_mul _) fun x => ?_
      by_cases hx : radius x / sk ∈ Icc (1 : ℝ) 5
      · have := (div_le_iff₀ hsk).1 hx.2
        have h0 : 0 ≤ (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2 := by positivity
        simp only [A, a]
        nlinarith [mul_le_mul_of_nonneg_right this h0, sq_nonneg (χ (radius x / sk))]
      · simp [A, a, show s k = sk from rfl, (hsupp x hx).1]
    have hB : 10 * C * sk * (∫ x, l x) + 5 * C * sk⁻¹ * ∫ x, m x ≤ ∫ x, Bf k x := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (il.const_mul _)
        (im.const_mul _)]
      refine integral_mono ((il.const_mul _).add (im.const_mul _)) (iB k) fun x => ?_
      by_cases hx : radius x / sk ∈ Icc (1 : ℝ) 5
      · have hlo := (one_le_div hsk).1 hx.1
        have hR0 : 0 < radius x := hsk.trans_le hlo
        have hhi : sk⁻¹ ≤ 5 * (radius x)⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hsk hR0, one_mul]
          exact (div_le_iff₀ hsk).1 hx.2
        have hl0 : 0 ≤ 10 * C * l x := by positivity
        have hm0 : 0 ≤ 5 * C * m x := by positivity
        have e1 := mul_le_mul_of_nonneg_right hlo hl0
        have e2 := mul_le_mul_of_nonneg_right hhi hm0
        simp only [Bf, l, m] at e1 e2 ⊢
        show 10 * C * sk * _ + 5 * C * sk⁻¹ * _ ≤ _
        linarith
      · simp [Bf, l, m, show s k = sk from rfl, (hsupp x hx).1, (hsupp x hx).2]
    refine hA.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hmain
      (show 0 ≤ 5 * sk ^ 2 by positivity)).trans (le_trans (le_of_eq ?_) hB)))
    · field_simp
    · field_simp
      ring
  -- the annuli together
  have hL : ∫ x, radius x * ((x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2) ≤ ∫ x, ∑ k ∈ I, A k x := by
    refine integral_mono (integrable_of_upperThree hu.2.1 hu.2.2
      (fun x hx => continuous_radius.continuousAt.mul (hc1 x hx))
      fun x hx => by simp [(hz x hx).1]) (integrable_finsetSum _ fun k _ => iA k) fun x => ?_
    by_cases hx : x ∈ tsupport u
    · have hR := radius_pos (hu.2.2 hx)
      set k := Int.log 2 (radius x) - 1
      have hkI : k ∈ I := Finset.mem_Icc.2
        ⟨sub_le_sub_right (Int.log_mono_right (radius_pos (hu.2.2 hx₀)) (hmin hx)) _,
          sub_le_sub_right (Int.log_mono_right hR (hmax hx)) _⟩
      have h1' : (2 : ℝ) ^ Int.log 2 (radius x) ≤ radius x := by
        simpa using Int.zpow_log_le_self (b := 2) one_lt_two hR
      have h2' : radius x < (2 : ℝ) ^ (Int.log 2 (radius x) + 1) := by
        simpa using Int.lt_zpow_succ_log_self (b := 2) one_lt_two (radius x)
      have hone : χ (radius x / s k) = 1 := h4 _ (by
        have e : (2 : ℝ) ^ Int.log 2 (radius x) = 2 * s k := by
          rw [← zpow_one_add₀ two_ne_zero, add_sub_cancel]
        have e' : (2 : ℝ) ^ (Int.log 2 (radius x) + 1) = 4 * s k := by
          rw [zpow_add_one₀ two_ne_zero, e]; ring
        exact ⟨(le_div_iff₀ (hs k)).2 (e ▸ h1'), (div_le_iff₀ (hs k)).2 (e' ▸ h2'.le)⟩)
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => A k x) (fun j _ => ?_) hkI)
      · simp [A, hone]
      · exact mul_nonneg (sq_nonneg _) (mul_nonneg hR.le (by positivity))
    · simp [A, (hz x hx).1]
  have iR : Integrable fun x => radius x * ‖S.opThree u x‖ ^ 2 :=
    integrable_of_upperThree hu.2.1 hu.2.2
      (fun x hx => continuous_radius.continuousAt.mul (hc2 x hx)) fun x hx => by simp [(hz x hx).2]
  have iM := integrable_mass hu1.continuous hu.2.1 hu.2.2
  refine hL.trans ?_
  rw [integral_finsetSum _ fun k _ => iA k]
  refine (Finset.sum_le_sum fun k _ => hk k).trans ?_
  rw [← integral_finsetSum _ fun k _ => iB k, mass, ← integral_add iR iM, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => iB k) ((iR.add iM).const_mul _)
    fun x => ?_
  by_cases hx : x ∈ tsupport u
  · have hR := radius_pos (hu.2.2 hx)
    set p := radius x * ‖S.opThree u x‖ ^ 2
    set q := (radius x)⁻¹ * ‖u x‖ ^ 2
    have hp : 0 ≤ p := by positivity
    have hq : 0 ≤ q := by positivity
    refine (sum_dyadic_le hR (B := P * (p + q)) (by positivity) (fun k hk' => ?_)
      fun k => ?_).trans_eq (by ring)
    · have hn : radius x / (2 : ℝ) ^ k ∉ tsupport χ := fun h => hk'
        ⟨le_trans (by norm_num) (h3 h).1, (h3 h).2.trans (by norm_num)⟩
      simp [Bf, s, image_eq_zero_of_notMem_tsupport hn,
        (notMem_tsupport_iff_eventuallyEq.1 hn).deriv_eq]
    · have b1 : χ (radius x / s k) ^ 2 ≤ M ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM _) 2)
      have b2 : deriv χ (radius x / s k) ^ 2 ≤ M' ^ 2 :=
        (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM' _) 2)
      have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b1 hp)
        (show 0 ≤ 10 * C by positivity)
      have c2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left b2 zero_le_two) b1) hq)
        (show 0 ≤ 25 * C by positivity)
      have c3 : 0 ≤ 10 * C * M ^ 2 * q + 25 * C * (2 * M' ^ 2 + M ^ 2) * p := by positivity
      simp only [Bf, hP]
      linarith
  · simp [Bf, hz x hx]

end KapustinWitten.KnotEstimate.System

end
