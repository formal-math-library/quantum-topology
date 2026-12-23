/-
Normal cones of convex bodies shrinking to a convex hull, in the Klein ball.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Normal cones in the Klein ball of bodies shrinking to a hull

At a point `x` of the open unit ball the unit ball of the hyperbolic tangent space is, in normal
vectors, the set `dualBall x`, whose volume is that of the unit ball divided by `√(1 - ‖x‖²)`.
When bodies `P j` shrink to the convex hull of a compact set `G`, almost every normal has all its
supporting points on the hull at one point of `G`, as the support function is differentiable
almost everywhere.  So the normal cones at finitely many points of a compact part `F` of the ball
have in the limit at most the measure of the whole unit ball for each point of `G` in `F`.

## Main results

* `LowDimensionalTopology.Lerf.sqrt_mul_volume_dualBall`
* `LowDimensionalTopology.Lerf.ae_forall_supporting_eq`: almost every normal has one supporting point.
* `LowDimensionalTopology.Lerf.eventually_sum_normalVolume_le`
-/

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Lerf

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normals at `x` of the unit tangent ball of the Klein model. -/
def dualBall (x : V) : Set V := {n | ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 < 1}

/-- The vectors `n` whose height is maximal on `P` at `x`. -/
def normalCone (P : Set V) (x : V) : Set V := {n | ∀ p ∈ P, ⟪n, p⟫ ≤ ⟪n, x⟫}

/-- A normal cone is closed. -/
theorem isClosed_normalCone (P : Set V) (x : V) : IsClosed (normalCone P x) := by
  rw [normalCone, ← Set.iInter_ofPred]
  refine isClosed_iInter fun p => ?_
  rw [← Set.iInter_ofPred]
  exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

/-- A set of unit tangent normals is open. -/
theorem isOpen_dualBall (x : V) : IsOpen (dualBall x) :=
  isOpen_lt (by fun_prop) (by fun_prop)

/-- The linear map that carries the quadratic form of the tangent space at `x` to the norm. -/
def dualMap (x : V) : V →ₗ[ℝ] V :=
  LinearMap.transvection ((-(1 + √(1 - ‖x‖ ^ 2))⁻¹) • (innerₗ V x : V →ₗ[ℝ] ℝ)) x

/-- The norm of the image of a normal under `dualMap`. -/
theorem norm_dualMap_sq {x : V} (hx : ‖x‖ < 1) (n : V) :
    ‖dualMap x n‖ ^ 2 = ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 := by
  have h0 : (0 : ℝ) ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s := √(1 - ‖x‖ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : ‖x‖ ^ 2 = 1 - s ^ 2 := by rw [hs, Real.sq_sqrt h0]; ring
  have happ : dualMap x n = n + (-((1 + s)⁻¹ * ⟪n, x⟫)) • x := by
    simp [dualMap, LinearMap.transvection.apply, ← hs, real_inner_comm n x]
  rw [happ, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, hss, Real.norm_eq_abs,
    sq_abs]
  field_simp
  ring

/-- The determinant of `dualMap`. -/
theorem det_dualMap [FiniteDimensional ℝ V] {x : V} (hx : ‖x‖ < 1) :
    LinearMap.det (dualMap x) = √(1 - ‖x‖ ^ 2) := by
  have h0 : (0 : ℝ) ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set s := √(1 - ‖x‖ ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : ‖x‖ ^ 2 = 1 - s ^ 2 := by rw [hs, Real.sq_sqrt h0]; ring
  have happ : ((-(1 + s)⁻¹) • (innerₗ V x : V →ₗ[ℝ] ℝ)) x = -(1 + s)⁻¹ * ‖x‖ ^ 2 := by
    simp
  rw [dualMap, LinearMap.transvection.det, ← hs, happ, hss]
  field_simp
  ring

/-- The supporting height of the set `G` in the direction `n`. -/
def supportHeight (G : Set V) (n : V) : ℝ := sSup ((⟪n, ·⟫) '' G)

/-- The supporting height bounds the heights. -/
theorem inner_le_supportHeight {G : Set V} (hG : IsCompact G) (n : V) {g : V} (hg : g ∈ G) :
    ⟪n, g⟫ ≤ supportHeight G n :=
  le_csSup (hG.image (by fun_prop)).bddAbove (mem_image_of_mem _ hg)

/-- The supporting height is attained. -/
theorem exists_inner_eq_supportHeight {G : Set V} (hG : IsCompact G) (hne : G.Nonempty) (n : V) :
    ∃ g ∈ G, ⟪n, g⟫ = supportHeight G n :=
  (hG.image (by fun_prop : Continuous fun g : V => ⟪n, g⟫)).sSup_mem (hne.image _)

/-- The supporting height of a compact set is Lipschitz. -/
theorem exists_lipschitzWith_supportHeight {G : Set V} (hG : IsCompact G) (hne : G.Nonempty) :
    ∃ C, LipschitzWith C (supportHeight G) := by
  obtain ⟨R, hR⟩ := hG.isBounded.exists_norm_le
  refine ⟨R.toNNReal, LipschitzWith.of_le_add_mul _ fun m n => ?_⟩
  obtain ⟨g, hg, hgm⟩ := exists_inner_eq_supportHeight hG hne m
  have h1 := inner_le_supportHeight hG n hg
  have h2 : ⟪m - n, g⟫ ≤ ‖m - n‖ * ‖g‖ := real_inner_le_norm _ _
  rw [inner_sub_left] at h2
  have h3 : ‖m - n‖ * ‖g‖ ≤ R.toNNReal * dist m n := by
    rw [dist_eq_norm, mul_comm ((R.toNNReal : ℝ)) _]
    exact mul_le_mul_of_nonneg_left ((hR g hg).trans (Real.le_coe_toNNReal R)) (norm_nonneg _)
  linarith

/-- The unit tangent normals at points of a compact part of the ball are uniformly bounded. -/
theorem exists_dualBall_subset_ball {F : Set V} (hF : IsCompact F) (hF1 : F ⊆ ball 0 1) :
    ∃ R, ∀ x ∈ F, {n : V | ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 ≤ 1} ⊆ closedBall 0 R := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
  obtain ⟨y, hy, hmax⟩ := hF.exists_isMaxOn hne (f := fun x : V => ‖x‖) continuous_norm.continuousOn
  have hy1 : ‖y‖ < 1 := by simpa using hF1 hy
  have hpos : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  refine ⟨√(1 / (1 - ‖y‖ ^ 2)), fun x hx n hn => ?_⟩
  have hxy : ‖x‖ ≤ ‖y‖ := hmax hx
  have h1 : ⟪n, x⟫ ^ 2 ≤ ‖n‖ ^ 2 * ‖y‖ ^ 2 := by
    have h := abs_real_inner_le_norm n x
    have h' : |⟪n, x⟫| ≤ ‖n‖ * ‖y‖ := h.trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ hpos]
  have h2 : ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 ≤ 1 := hn
  nlinarith

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The unit tangent normals have the volume of the unit ball in the measure of the tangent
space. -/
theorem sqrt_mul_volume_dualBall {x : V} (hx : ‖x‖ < 1) :
    ENNReal.ofReal √(1 - ‖x‖ ^ 2) * volume (dualBall x) = volume (ball (0 : V) 1) := by
  have hs : 0 < √(1 - ‖x‖ ^ 2) := Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])
  have heq : dualBall x = dualMap x ⁻¹' ball 0 1 := by
    ext n
    simp [dualBall, ← norm_dualMap_sq hx]
  rw [heq, Measure.addHaar_preimage_linearMap volume (by rw [det_dualMap hx]; positivity),
    det_dualMap hx, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, abs_inv, abs_of_pos hs,
    mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

/-- The unit tangent normals at a point of the ball are null at their boundary. -/
theorem volume_closedDualBall_eq {x : V} (hx : ‖x‖ < 1) :
    volume {n : V | ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 ≤ 1} = volume (dualBall x) := by
  rcases subsingleton_or_nontrivial V with h | h
  · congr 1
    ext n
    simp [dualBall, Subsingleton.elim n 0]
  have hdet : LinearMap.det (dualMap x) ≠ 0 := by
    rw [det_dualMap hx]
    exact (Real.sqrt_pos.2 (by nlinarith [norm_nonneg x])).ne'
  have h1 : {n : V | ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 ≤ 1} = dualMap x ⁻¹' closedBall 0 1 := by
    ext n
    simp [← norm_dualMap_sq hx]
  have h2 : dualBall x = dualMap x ⁻¹' ball 0 1 := by
    ext n
    simp [dualBall, ← norm_dualMap_sq hx]
  rw [h1, h2, Measure.addHaar_preimage_linearMap volume hdet,
    Measure.addHaar_preimage_linearMap volume hdet, Measure.addHaar_closedBall_eq_addHaar_ball]

/-- **Almost every normal has one supporting point.**  Two points below all supporting planes
of a compact set that have maximal height in a given direction agree, and lie in the set. -/
theorem ae_forall_supporting_eq {G : Set V} (hG : IsCompact G) (hne : G.Nonempty) :
    ∀ᵐ n : V, ∀ p, (∀ m, ⟪m, p⟫ ≤ supportHeight G m) → ⟪n, p⟫ = supportHeight G n →
      p ∈ G ∧ ∀ q, (∀ m, ⟪m, q⟫ ≤ supportHeight G m) → ⟪n, q⟫ = supportHeight G n → q = p := by
  obtain ⟨C, hC⟩ := exists_lipschitzWith_supportHeight hG hne
  filter_upwards [hC.ae_differentiableAt] with n hn
  have key : ∀ p, (∀ m, ⟪m, p⟫ ≤ supportHeight G m) → ⟪n, p⟫ = supportHeight G n →
      fderiv ℝ (supportHeight G) n = innerSL ℝ p := by
    intro p hp hpn
    have hmin : IsLocalMin (fun m => supportHeight G m - innerSL ℝ p m) n := by
      refine Filter.Eventually.of_forall fun m => ?_
      simp only [innerSL_apply_apply, real_inner_comm m p, real_inner_comm n p]
      linarith [hp m]
    exact sub_eq_zero.1 (hmin.hasFDerivAt_eq_zero (hn.hasFDerivAt.sub (innerSL ℝ p).hasFDerivAt))
  have uniq : ∀ p q, (∀ m, ⟪m, p⟫ ≤ supportHeight G m) → ⟪n, p⟫ = supportHeight G n →
      (∀ m, ⟪m, q⟫ ≤ supportHeight G m) → ⟪n, q⟫ = supportHeight G n → q = p := by
    intro p q hp hpn hq hqn
    refine ext_inner_right ℝ fun v => ?_
    simpa using DFunLike.congr_fun ((key q hq hqn).symm.trans (key p hp hpn)) v
  intro p hp hpn
  obtain ⟨g, hg, hgn⟩ := exists_inner_eq_supportHeight hG hne n
  exact ⟨uniq p g hp hpn (fun m => inner_le_supportHeight hG m hg) hgn ▸ hg,
    fun q => uniq p q hp hpn⟩

/-- Two distinct points are seldom both supporting. -/
theorem ae_normalCone_subsingleton {P : Set V} (X : Finset V) (hX : ∀ x ∈ X, x ∈ P) :
    ∀ᵐ n : V, ∀ x ∈ X, ∀ y ∈ X, n ∈ normalCone P x → n ∈ normalCone P y → x = y := by
  refine (MeasureTheory.ae_ball_iff X.countable_toSet).2 fun x hx => ?_
  refine (MeasureTheory.ae_ball_iff X.countable_toSet).2 fun y hy => ?_
  by_cases hxy : x = y
  · exact Filter.Eventually.of_forall fun _ _ _ => hxy
  have hne : LinearMap.ker (innerₗ V (x - y)) ≠ ⊤ := fun h =>
    sub_ne_zero.2 hxy (inner_self_eq_zero.1 (LinearMap.mem_ker.1
      (h ▸ Submodule.mem_top : x - y ∈ LinearMap.ker (innerₗ V (x - y)))))
  filter_upwards [compl_mem_ae_iff.2 (Measure.addHaar_submodule volume _ hne)] with n hn hnx hny
  refine absurd ?_ hn
  show (innerₗ V (x - y)) n = 0
  simp only [innerₗ_apply_apply, inner_sub_left, real_inner_comm n x, real_inner_comm n y]
  linarith [hnx y (hX y hy), hny x (hX x hx)]

/-- The measure of the normals of `P` at `x` in the unit tangent ball. -/
def normalVolume (P : Set V) (x : V) : ℝ :=
  √(1 - ‖x‖ ^ 2) * volume.real (normalCone P x ∩ dualBall x)

/-- **Limit of the normal volumes.**  If every point of `P j` is within `ε j` of the hull of a
compact set `G ⊆ P j` and `ε` tends to zero, then the normal volumes of `P j` at finitely many of
its points in a compact part `F` of the ball are eventually at most, up to `δ`, the volume of the
unit ball for each point of `S ⊇ G ∩ F`. -/
theorem eventually_sum_normalVolume_le {G F : Set V} (hG : IsCompact G) (hne : G.Nonempty)
    (hF : IsCompact F) (hF1 : F ⊆ ball 0 1) (S : Finset V) (hS : G ∩ F ⊆ S)
    (P : ℕ → Set V) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (hGP : ∀ j, G ⊆ P j)
    (hP : ∀ j, ∀ p ∈ P j, ∃ q ∈ convexHull ℝ G, dist p q ≤ ε j)
    (X : ℕ → Finset V) (hX : ∀ j, ∀ x ∈ X j, x ∈ F ∧ x ∈ P j) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop,
      ∑ x ∈ X j, normalVolume (P j) x ≤ S.card * volume.real (ball (0 : V) 1) + δ := by
  classical
  obtain ⟨R, hR⟩ := exists_dualBall_subset_ball hF hF1
  set s : V → ℝ := fun x => √(1 - ‖x‖ ^ 2)
  have hs0 : ∀ x, 0 ≤ s x := fun x => Real.sqrt_nonneg _
  have hs1 : ∀ x, s x ≤ 1 := fun x => Real.sqrt_le_one.2 (by nlinarith [sq_nonneg ‖x‖])
  set S' := S.filter (· ∈ F)
  let g : V → ℝ := fun n =>
    ∑ e ∈ S', {m : V | ‖m‖ ^ 2 - ⟪m, e⟫ ^ 2 ≤ 1}.indicator (fun _ => s e) n
  let f : ℕ → V → ℝ := fun j n =>
    ∑ x ∈ X j, (normalCone (P j) x ∩ dualBall x).indicator (fun _ => s x) n
  have hg0 : ∀ n, 0 ≤ g n := fun n =>
    Finset.sum_nonneg fun e _ => indicator_nonneg (fun _ _ => hs0 e) n
  have hmeasN : ∀ j x, MeasurableSet (normalCone (P j) x ∩ dualBall x) := fun j x =>
    (isClosed_normalCone _ _).measurableSet.inter (isOpen_dualBall x).measurableSet
  have hsub : ∀ j, ∀ x ∈ X j, normalCone (P j) x ∩ dualBall x ⊆ closedBall 0 R :=
    fun j x hx n hn => hR x (hX j x hx).1 (le_of_lt hn.2 : ‖n‖ ^ 2 - ⟪n, x⟫ ^ 2 ≤ 1)
  have hintf : ∀ j, Integrable (f j) := fun j => integrable_finsetSum _ fun x hx =>
    (integrable_indicator_iff (hmeasN j x)).2 (integrableOn_const
      ((measure_mono (hsub j x hx)).trans_lt measure_closedBall_lt_top).ne)
  have hS' : ∀ e ∈ S', e ∈ F := fun e he => (Finset.mem_filter.1 he).2
  have hintg : Integrable g := integrable_finsetSum _ fun e he =>
    (integrable_indicator_iff (isClosed_le (by fun_prop) continuous_const).measurableSet).2
      (integrableOn_const
        ((measure_mono (hR e (hS' e he))).trans_lt measure_closedBall_lt_top).ne)
  have hfsum : ∀ j, ∫ n, f j n = ∑ x ∈ X j, normalVolume (P j) x := fun j => by
    rw [integral_finsetSum _ fun x hx => (integrable_indicator_iff (hmeasN j x)).2
      (integrableOn_const ((measure_mono (hsub j x hx)).trans_lt measure_closedBall_lt_top).ne)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (hmeasN j x), normalVolume, smul_eq_mul, mul_comm]
  have hgint : ∫ n, g n ≤ S.card * volume.real (ball (0 : V) 1) := by
    rw [integral_finsetSum _ fun e he =>
      (integrable_indicator_iff (isClosed_le (by fun_prop) continuous_const).measurableSet).2
      (integrableOn_const
        ((measure_mono (hR e (hS' e he))).trans_lt measure_closedBall_lt_top).ne)]
    have hle : ∀ e ∈ S', (∫ n, {m : V | ‖m‖ ^ 2 - ⟪m, e⟫ ^ 2 ≤ 1}.indicator (fun _ => s e) n) ≤
        volume.real (ball (0 : V) 1) := fun e he => by
      have he1 : ‖e‖ < 1 := by simpa using hF1 (hS' e he)
      rw [integral_indicator_const _ (isClosed_le (by fun_prop) continuous_const).measurableSet,
        smul_eq_mul, measureReal_def, measureReal_def, volume_closedDualBall_eq he1,
        ← sqrt_mul_volume_dualBall he1, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _), mul_comm]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _)) measureReal_nonneg
  -- the positive part of the difference tends to zero
  have hae : ∀ᵐ n : V, (∀ j, ∀ x ∈ X j, ∀ y ∈ X j,
      n ∈ normalCone (P j) x → n ∈ normalCone (P j) y → x = y) ∧
      ∀ p, (∀ m, ⟪m, p⟫ ≤ supportHeight G m) → ⟪n, p⟫ = supportHeight G n → p ∈ G := by
    filter_upwards [ae_all_iff.2 fun j =>
        ae_normalCone_subsingleton (P := P j) (X j) fun x hx => (hX j x hx).2,
      ae_forall_supporting_eq hG hne] with n h1 h2
    exact ⟨h1, fun p hp hpn => (h2 p hp hpn).1⟩
  -- at one normal, at most one point of `X j` counts
  have hf1 : ∀ j n, (∀ x ∈ X j, ∀ y ∈ X j,
      n ∈ normalCone (P j) x → n ∈ normalCone (P j) y → x = y) →
      f j n = 0 ∨ ∃ x ∈ X j, n ∈ normalCone (P j) x ∧ n ∈ dualBall x ∧ f j n = s x := by
    intro j n hn
    by_cases h : ∃ x ∈ X j, n ∈ normalCone (P j) x ∩ dualBall x
    · obtain ⟨x, hx, hnx⟩ := h
      refine Or.inr ⟨x, hx, hnx.1, hnx.2,
          (Finset.sum_eq_single_of_mem x hx fun y hy hyx => ?_).trans
        (indicator_of_mem hnx _)⟩
      exact indicator_of_notMem (fun hny => hyx (hn y hy x hx hny.1 hnx.1)) _
    · exact Or.inl (Finset.sum_eq_zero fun x hx =>
        indicator_of_notMem (fun hnx => h ⟨x, hx, hnx⟩) _)
  let d : ℕ → V → ℝ := fun j n => max (f j n - g n) 0
  have hd : Tendsto (fun j => ∫ n, d j n) atTop (𝓝 0) := by
    rw [← integral_zero V ℝ]
    refine tendsto_integral_of_dominated_convergence ((closedBall (0 : V) R).indicator 1)
      (fun j => (((hintf j).sub hintg).pos_part).aestronglyMeasurable)
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)) (fun j => ?_) ?_
    · filter_upwards [hae] with n hn
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      have hind : (0 : ℝ) ≤ (closedBall (0 : V) R).indicator 1 n :=
        indicator_nonneg (fun _ _ => zero_le_one) n
      refine max_le ?_ hind
      rcases hf1 j n (hn.1 j) with h | ⟨x, hx, hN, hQ, h⟩
      · rw [h]; linarith [hg0 n]
      · rw [h, indicator_of_mem (hsub j x hx ⟨hN, hQ⟩), Pi.one_apply]
        linarith [hg0 n, hs1 x]
    · filter_upwards [hae] with n hn
      refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
        ha.trans_le (le_max_right _ _), fun a ha => ?_⟩
      by_contra hcon
      obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
      have hx : ∀ k, ∃ x ∈ X (φ k), n ∈ normalCone (P (φ k)) x ∧ n ∈ dualBall x ∧
          g n + a ≤ s x := by
        intro k
        have hk : a ≤ max (f (φ k) n - g n) 0 := not_lt.1 (hbad k)
        have hk' : a ≤ f (φ k) n - g n :=
          (le_max_iff.1 hk).resolve_right fun h => absurd h (not_le.2 ha)
        rcases hf1 (φ k) n (hn.1 _) with h | ⟨x, hx, hN, hQ, h⟩
        · linarith [hg0 n]
        · exact ⟨x, hx, hN, hQ, by linarith⟩
      choose x hxX hxN hxQ hxs using hx
      obtain ⟨p, hpF, ψ, hψ, hlim⟩ := hF.tendsto_subseq fun k => (hX _ _ (hxX k)).1
      have hεψ : Tendsto (fun k => ε (φ (ψ k))) atTop (𝓝 0) :=
        hε.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
      have hpm : ∀ m, ⟪m, p⟫ ≤ supportHeight G m := by
        intro m
        refine le_of_tendsto_of_tendsto' (Tendsto.inner tendsto_const_nhds hlim)
          (by simpa using (hεψ.const_mul ‖m‖).const_add (supportHeight G m)) fun k => ?_
        obtain ⟨q, hq, hdist⟩ := hP _ _ (hX _ _ (hxX (ψ k))).2
        have hqm : ⟪m, q⟫ ≤ supportHeight G m :=
          convexHull_min (fun z hz => inner_le_supportHeight hG m hz)
            (convex_halfSpace_le (innerₗ V m).isLinear _) hq
        have h1 : ⟪m, x (ψ k) - q⟫ ≤ ‖m‖ * ‖x (ψ k) - q‖ := real_inner_le_norm _ _
        rw [inner_sub_right] at h1
        have h2 : ‖m‖ * ‖x (ψ k) - q‖ ≤ ‖m‖ * ε (φ (ψ k)) := by
          rw [← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
        simp only [Function.comp]
        linarith
      have hpn : ⟪n, p⟫ = supportHeight G n := by
        refine le_antisymm (hpm n) ?_
        obtain ⟨q, hq, hqn⟩ := exists_inner_eq_supportHeight hG hne n
        rw [← hqn]
        exact ge_of_tendsto' (Tendsto.inner tendsto_const_nhds hlim) fun k =>
          hxN (ψ k) q (hGP _ hq)
      have hpS : p ∈ S' := Finset.mem_filter.2 ⟨hS ⟨hn.2 p hpm hpn, hpF⟩, hpF⟩
      have hpQ : ‖n‖ ^ 2 - ⟪n, p⟫ ^ 2 ≤ 1 :=
        le_of_tendsto' (((Tendsto.inner tendsto_const_nhds hlim).pow 2).const_sub (‖n‖ ^ 2))
          fun k => (hxQ (ψ k)).le
      have hge : s p ≤ g n := by
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum
          (fun e _ => indicator_nonneg (fun _ _ => hs0 e) n) hpS)
        rw [indicator_of_mem (show n ∈ {m : V | ‖m‖ ^ 2 - ⟪m, p⟫ ^ 2 ≤ 1} from hpQ)]
      have hlims : Tendsto (fun k => s (x (ψ k))) atTop (𝓝 (s p)) :=
        ((by fun_prop : Continuous s).tendsto p).comp hlim
      have := ge_of_tendsto' hlims fun k => hxs (ψ k)
      linarith
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with j hj
  rw [← hfsum j]
  have h1 : ∫ n, f j n ≤ ∫ n, g n + d j n :=
    integral_mono (hintf j) (hintg.add ((hintf j).sub hintg).pos_part) fun n => by
      simp only [d]
      linarith [le_max_left (f j n - g n) 0]
  have hdint : Integrable (d j) := ((hintf j).sub hintg).pos_part
  rw [integral_add hintg hdint] at h1
  linarith

end LowDimensionalTopology.Lerf
