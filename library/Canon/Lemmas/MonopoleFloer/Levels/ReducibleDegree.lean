/-
The degrees of reducible zeros for large perturbations.
-/
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Levels.FlatFunctional
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Levels.SlowPath
import Canon.Lemmas.MonopoleFloer.Levels.ZerosValue
import Canon.Lemmas.MonopoleFloer.Reducible.ClassList
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks
import Canon.Lemmas.SeibergWitten.LargeField.FamilyBounds
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Levels.Slow
import Canon.Lemmas.SeibergWitten.Invariance.Sign.Blocks.Core

/-!
# The degrees of reducible zeros

Let the perturbation be `r` times the exterior derivative of a form which is negative on it, off the
zeros.  At a stationary pair with a small spinor the Chern-Simons functional is a negative multiple
of `r ^ 2`, up to errors of smaller order, if the class of the spin-c structure is torsion, and the
degree is a positive one.  So below the degree `r` there are no reducible zeros, not even after
small changes of the perturbation.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasHighReducibles D m`: the degrees are above `m`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.HasHighReducibles.lt_of_hasDegree`: the reducible zeros
  of near perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasHighReducibles_of_zeros`: large perturbations
  along fields with zeros.
* `FurtherProofs.MonopoleKnot.DataPath.exists_hasHighReducibles`: unit fields.
* `FurtherProofs.MonopoleKnot.DataPath.IsSlow.eventually_hasHighReducibles`: slow paths.
-/

open scoped ContDiff Manifold Matrix Quaternion
open FarTopology.InstantonClosed Filter Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten SeibergWitten.LargeField

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] (P : DataPath Y)

/-- The functional is bounded by the curvature, with one constant for the times in a compact set. -/
theorem exists_abs_chernSimonsDirac_le (hf : HasFlatConnection (P.isLocalFrameOn 0)
    (P.datum 0).field) {M : Set ℝ} (hM : IsCompact M) (K : ℝ) :
    ∃ C, ∀ t ∈ M, ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      (∀ y k, |starCurvature (P.isLocalFrameOn t) (P.datum t).field a y k| ≤ K) →
        |chernSimonsDirac (P.isLocalFrameOn t) (P.datum t).field (a, 0)| ≤ C := by
  obtain ⟨L, hL⟩ := P.exists_isComparable hM
  obtain ⟨C, hC⟩ := SeibergWitten.exists_abs_chernSimonsDirac_le (he := P.isLocalFrameOn 0)
    (SeibergWitten.contMDiff_direction _ _ (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero)
    hf (9 * L ^ 2 * K)
  refine ⟨C, fun t ht a ha hK => ?_⟩
  obtain ⟨o, e, he⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn 0)
  obtain ⟨E, hE, hpos⟩ := e
  obtain rfl : E = P.frame 0 := he
  have hdir : SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field =
      SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field :=
    funext fun y => (direction_datum 0 y).trans (direction_datum t y).symm
  rw [← FlowAsymptotics.chernSimonsDirac_mulVec ⟨_, P.isLocalFrameOn t, fun y =>
    (orientation_eq_of_det_frameMatrix_pos _ hE _ (P.det_frameMatrix_pos t 0 y)).trans (hpos y)⟩
      ⟨_, hE, hpos⟩ hdir ha]
  exact hC _ (FlowAsymptotics.contMDiff_mulVec _ hE ha) fun y k =>
    FlowAsymptotics.abs_starCurvature_mulVec_le _ hE hdir ((hL t ht).matrix_symm_le y) ha (hK y) k

/-- The volumes are bounded below. -/
private theorem exists_le_frameVolume {M : Set ℝ} (hM : IsCompact M) :
    ∃ V > 0, ∀ t ∈ M, V ≤ (frameVolume (P.frame t)).real univ := by
  have he := P.isLocalFrameOn 0
  have := isFiniteMeasure_frameVolume he
  have h1 : Continuous fun p : ℝ × Y => (frameMatrix he (P.frame p.1) p.2).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (P.contMDiff_frameMatrix 0 i j).continuous)
  obtain ⟨C, hC⟩ := (hM.prod isCompact_univ).exists_bound_of_continuousOn h1.continuousOn
  have hV := frameVolume_real_univ_pos he
  refine ⟨(|C| + 1)⁻¹ * (frameVolume (P.frame 0)).real univ, by positivity, fun t ht => ?_⟩
  have h2 (y : Y) : (|C| + 1)⁻¹ ≤ frameRatio he (P.frame t) y :=
    inv_anti₀ (abs_pos.2 (isUnit_det_frameMatrix he (P.isLocalFrameOn t) y).ne_zero)
      ((hC (t, y) ⟨ht, mem_univ y⟩).trans ((le_abs_self C).trans
        (le_add_of_nonneg_right zero_le_one)))
  have h3 := integral_frameVolume_eq_integral_frameRatio_smul he (P.isLocalFrameOn t)
    fun _ => (1 : ℝ)
  simp only [integral_const, smul_eq_mul, mul_one] at h3
  rw [h3, mul_comm, ← smul_eq_mul, ← integral_const]
  exact integral_mono (integrable_const _) (integrable_frameVolume he
    (contMDiff_frameRatio he (P.isLocalFrameOn t)).continuous) h2

/-- The constants. -/
private theorem pow_lt_of_le {s κ A Z m : ℝ} (hs : 1 ≤ s) (hκ : 0 < κ)
    (hsA : 8 * (2 * A + 20) / κ ≤ s) (hZ : Z ≤ A * s ^ 47 - (s ^ 24) ^ 2 / 8 * κ)
    (h : -(Z + 2 * Real.pi ^ 2 * m) ≤ A * s ^ 47) : s ^ 24 < m := by
  rw [div_le_iff₀ hκ] at hsA
  have h0 : 0 < s ^ 47 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsA h0.le
  have h2 : 20 * s ^ 47 ≤ 2 * Real.pi ^ 2 * m := by linarith
  have h3 : s ^ 24 ≤ s ^ 47 := pow_le_pow_right₀ hs (by norm_num)
  have h4 : 2 * Real.pi ^ 2 < 20 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  by_contra! h5
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h3) (by positivity : 0 ≤ 2 * Real.pi ^ 2)
  linarith [mul_lt_mul_of_pos_right h4 h0]

/-- **Stationary pairs with small spinors have large degrees**, for large perturbations and a
torsion class. -/
theorem exists_lt_of_norm_spinor_le (hf : HasFlatConnection (P.isLocalFrameOn 0)
    (P.datum 0).field) {v l : ℝ → Y → Fin 3 → ℝ} (hvs : IsSmoothFunctionFamily v)
    (hl : IsSmoothFunctionFamily l)
    (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = v t y k)
    {M : Set ℝ} (hM : IsCompact M) (hvol : ∃ C, ∀ t ∈ M, ∀ ε > 0,
      (frameVolume (P.frame t)).real {y | √(v t y ⬝ᵥ v t y) ≤ ε} ≤ C * ε ^ 2) {κ : ℝ} (hκ : 0 < κ)
    (hlv : ∀ t ∈ M, ∫ y, l t y ⬝ᵥ v t y ∂frameVolume (P.frame t) ≤ -κ) :
    ∃ C : ℝ, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ,
      P'.frame τ = P.frame t → P'.direction = P.direction → P'.form τ = r • v t → ∀ x,
      IsStationary (P'.datum τ).isLocalFrameOn (P'.datum τ).field (P'.datum τ).perturbation x →
      (∀ y, ‖x.2 y‖ ≤ 1) → ∀ T ∈ symmOps _, ‖T - (P'.datum τ).zeroPart x‖ ≤ 1 →
      ∀ m, (P'.datum τ).HasFlow T m → r < m := by
  borelize Y
  obtain ⟨D, hD0, hD⟩ := P.exists_abs_chernSimonsDirac_add_le_of_zeros hM hvs
    (b := fun _ _ => 0) contMDiff_const hvol
  obtain ⟨B, hB⟩ := P.exists_abs_chernSimonsDirac_le hf hM 1
  obtain ⟨W, hW0, hW⟩ := IsFrameFamily.exists_frameVolume_le
    ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩ P.isLocalFrameOn hM
  obtain ⟨L, hL0, hL⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hl
  obtain ⟨V, hV0, hV⟩ := exists_norm_le_of_isCompact hM fun _ : Unit => hvs
  set A := |B| + L * W + D * ((1 + V) * W + 1) with hAdef
  have hA : 0 ≤ A := by positivity
  obtain ⟨E, hE⟩ : ∃ E, E = 8 * (2 * A + 20) / κ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hE1 := pow_nonneg hE0 24
  refine ⟨1 + D + E ^ 24,
    fun t ht r hr P' τ hfr hd hform (x : MonopoleFloer.Field Y) hx hx1 T hT hTZ m hm => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  -- the root of the parameter
  obtain ⟨s, hs, hsr⟩ : ∃ s : ℝ, 1 ≤ s ∧ s ^ 24 = r :=
    ⟨r ^ (1 / 24 : ℝ), Real.one_le_rpow hr1 (by norm_num), by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num⟩
  have hs0 : 0 < s := by linarith
  have hsr' : r ^ (23 / 24 : ℝ) = s ^ 23 := by
    rw [← hsr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]
    norm_num
  have hu : (P'.datum τ).field = (P.datum t).field := by
    change (fun y => ∑ k, P'.direction y k • P'.frame τ k y) = _
    rw [hfr, hd]
    rfl
  have hq : (P'.datum τ).perturbation = LargeField.perturbation (v t) 0 r := funext fun _ =>
    Prod.ext (hform.trans (funext fun y => funext fun k => (sub_zero (r * v t y k)).symm)) rfl
  have hx' := isPath_of_isStationary hr0 (hq ▸ hx)
  have h1 := hD t ht r (by linarith) P' τ hfr hd x hx.smooth hx' T hT hTZ m hm
  have key (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      (u : (y : Y) → TangentSpace (𝓡 3) y) (h2 : e = P.frame t) (h3 : u = (P.datum t).field) :
      (∀ k y, frameCurl he (fun k y => l t y k) k y = v t y k) ∧
        (∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
          (∀ y k, |starCurvature he u a y k| ≤ 1) → |chernSimonsDirac he u (a, 0)| ≤ B) ∧
        ∫ y, l t y ⬝ᵥ v t y ∂frameVolume e ≤ -κ ∧ (frameVolume e).real univ ≤ W := by
    subst h2 h3
    exact ⟨hdl t, hB t ht, hlv t ht, hW t ht⟩
  obtain ⟨hdl', hB', hlv', hW'⟩ := key _ (P'.isLocalFrameOn τ) _ hfr hu
  have hn (y : Y) := SeibergWitten.dotProduct_direction_self (P'.isLocalFrameOn τ) _
    ((P'.datum τ).field_ne_zero y)
  obtain ⟨a, ha, hF, h2⟩ := SeibergWitten.exists_chernSimonsDirac_le
    (he := P'.isLocalFrameOn τ) (u := (P'.datum τ).field)
    (SeibergWitten.contMDiff_direction _ _ (P'.datum τ).contMDiff_field (P'.datum τ).field_ne_zero)
    hn (hl.contMDiff t) hdl' (L := L) (fun y k => (norm_le_pi_norm _ k).trans (hL () t ht y)) hr0
    hx' hx1
  have h4 := (abs_le.1 (hB' a ha hF)).2
  set U := (frameVolume (P'.frame τ)).real univ
  have hU0 : 0 ≤ U := measureReal_nonneg
  -- the integral of the field of the spinor
  have h5 : ∫ y, r * ‖LargeField.spinorVector (SeibergWitten.direction (P'.isLocalFrameOn τ)
      (P'.datum τ).field y) (((√r)⁻¹ • x.2) y) - v t y‖ ∂frameVolume (P'.frame τ) ≤
        (1 + r * V) * U := by
    have := isFiniteMeasure_frameVolume (P'.isLocalFrameOn τ)
    refine (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const (ae_of_all _ fun y => ?_))
    rw [norm_mul, norm_norm, Real.norm_of_nonneg hr0.le]
    have h6 : r * ‖LargeField.spinorVector (SeibergWitten.direction (P'.isLocalFrameOn τ)
        (P'.datum τ).field y) (((√r)⁻¹ • x.2) y)‖ ≤ 1 := by
      rw [← le_div_iff₀' hr0]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      refine (abs_spinorVector_le (hn y) _ k).trans ?_
      rw [Pi.smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg r),
        inv_pow, Real.sq_sqrt hr0.le, ← one_div]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (hx1 y))
    have h7 := mul_le_mul_of_nonneg_left (norm_sub_le (LargeField.spinorVector
      (SeibergWitten.direction (P'.isLocalFrameOn τ) (P'.datum τ).field y) (((√r)⁻¹ • x.2) y))
        (v t y)) hr0.le
    have h8 := mul_le_mul_of_nonneg_left (hV () t ht y) hr0.le
    linarith
  rw [hsr'] at h1
  have h6 : r ≤ s ^ 47 := by
    rw [← hsr]
    exact pow_le_pow_right₀ hs (by norm_num)
  have h7 : 1 ≤ s ^ 47 := hr1.trans h6
  rw [← hsr]
  refine pow_lt_of_le (A := A) (Z := chernSimonsDirac (P'.isLocalFrameOn τ) (P'.datum τ).field
    (x.1, 0)) hs hκ (hE ▸ (pow_le_pow_iff_left₀ hE0 hs0.le (by norm_num : 24 ≠ 0)).1
      (by rw [hsr]; linarith)) (h2.trans ?_) ((neg_le_abs _).trans (h1.trans ?_))
  · have h8 : |B| ≤ |B| * s ^ 47 := le_mul_of_one_le_right (abs_nonneg B) h7
    have h9 : r / 4 * (3 * L * U) ≤ L * W * s ^ 47 := by
      have : r * L * U ≤ s ^ 47 * L * W :=
        mul_le_mul (mul_le_mul_of_nonneg_right h6 hL0) hW' hU0
          (mul_nonneg (pow_nonneg hs0.le 47) hL0)
      have : 0 ≤ r * L * U := by positivity
      linarith
    have h10 : 0 ≤ D * ((1 + V) * W + 1) * s ^ 47 := by positivity
    have h11 := mul_le_mul_of_nonneg_left hlv' (by positivity : 0 ≤ r ^ 2 / 8)
    rw [hsr, hAdef, add_mul, add_mul]
    linarith [le_abs_self B]
  · have h8 : (1 + r * V) * U + 1 ≤ r * ((1 + V) * W + 1) := by
      have h9 : (1 + r * V) * U ≤ r * (1 + V) * W := by
        refine mul_le_mul ?_ hW' hU0 (by positivity)
        linarith
      linarith
    have h9 : s ^ 23 * r = s ^ 47 := by
      rw [← hsr]
      ring
    have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((add_le_add_left h5 1).trans h8) (pow_nonneg hs0.le 23)) hD0.le
    refine h10.trans ?_
    rw [← mul_assoc (s ^ 23), h9, mul_left_comm, mul_comm (s ^ 47)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hAdef]
    exact le_add_of_nonneg_left (by positivity)

end FurtherProofs.MonopoleKnot.DataPath

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {m : ℤ}

variable (D m) in
/-- Stationary pairs with small spinors have degrees above `m`, if the class is torsion. -/
def HasHighReducibles : Prop :=
  HasFlatConnection D.isLocalFrameOn D.field → ∀ x,
    IsStationary D.isLocalFrameOn D.field D.perturbation x → (∀ y, ‖x.2 y‖ ≤ 1) →
    ∀ T ∈ symmOps _, ‖T - D.zeroPart x‖ ≤ 1 → ∀ k, D.HasFlow T k → m < k

theorem HasHighReducibles.mono {n : ℤ} (h : D.HasHighReducibles m) (hn : n ≤ m) :
    D.HasHighReducibles n :=
  fun hf x hx h1 T hT hTx k hk => hn.trans_lt (h hf x hx h1 T hT hTx k hk)

/-- **Reducible zeros of near perturbations have large degrees.** -/
theorem HasHighReducibles.lt_of_hasDegree (h : D.HasHighReducibles m) {c : D.Slice → Fin 3 → ℝ}
    (hc : D.perturbation = fun _ => (c, 0))
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (hch : D.IsSmallChange (3 + ‖imQCLM‖)⁻¹ q)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field q) {x : MonopoleFloer.Field D.Slice}
    (hx : IsStationary D.isLocalFrameOn D.field q x) (hx0 : x.2 = 0) {k : ℤ}
    (hk : (D.perturb hq).HasDegree x k) : m < k := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  by_cases hf : HasFlatConnection D.isLocalFrameOn D.field
  swap
  · obtain ⟨φ, hφ, -⟩ := exists_forall_isCriticalPoint hu hu0 hq ha.1 (a := x.1)
      ⟨hx.smooth.1, by rw [← hx0]; exact hx.gradient_eq_zero⟩
    exact absurd rfl (ha.2.2 hf _ (hφ 0))
  have hdir := contMDiff_direction D.isLocalFrameOn D.field hu hu0
  obtain ⟨x₁, hx₁, g, hg, hgx⟩ := hch.exists_isStationary hx
  obtain ⟨l, hl, hv⟩ := hk.gaugeField hx.smooth hg
  set z := gaugeField D.isLocalFrameOn D.field g x
  have hz : IsStationary D.isLocalFrameOn D.field q z :=
    ⟨isSmoothField_gaugeField hdir hg hx.smooth,
      (gradient_gaugeField_eq_zero_iff hu hu0 hq hg hx.smooth).2 hx.gradient_eq_zero⟩
  have hlk : l = k := by
    have h1 : (D.perturb hq).functional z = (D.perturb hq).functional x :=
      congrArg₂ (· + ·) (chernSimonsDirac_gaugeField_of_hasFlatConnection hu hu0 hf hg hx.smooth)
        (hq.exists_gradient.choose_spec.1 g hg x hx.smooth)
    have h2 : 2 * Real.pi ^ 2 * (l : ℝ) = 2 * Real.pi ^ 2 * k := by
      simp only [value] at hv
      linarith
    exact_mod_cast mul_left_cancel₀ (by positivity) h2
  have h1 : (3 + ‖imQCLM‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg imQCLM])
  subst hlk
  refine h hf x₁ hx₁ (fun y => ?_) _ (zeroPart_mem_symmOps (D := D.perturb hq) hz.smooth) ?_ l hl
  · have h2 := (hgx y).2.le.trans h1
    have h3 : z.2 y = 0 := by
      change spinorSMul _ (g y) (x.2 y) = 0
      rw [hx0]
      simp [spinorSMul]
    rwa [Prod.snd_sub, Pi.sub_apply, h3, zero_sub, norm_neg] at h2
  · exact (hch.norm_zeroPart_sub_le hc hz hx₁.smooth (by positivity) fun p =>
      ⟨(hgx p).1.le, (hgx p).2.le⟩).trans_eq (mul_inv_cancel₀ (by positivity))

end FurtherProofs.MonopoleKnot.SliceDatum

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P P' : DataPath Y}

/-- Torsion classes at different times of two paths. -/
theorem hasFlatConnection_of_eq {s t : ℝ} (hd : P'.direction = P.direction)
    (h : HasFlatConnection (P'.datum s).isLocalFrameOn (P'.datum s).field) :
    HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field := by
  obtain ⟨a, ha, h0⟩ := h
  have h1 : SeibergWitten.direction (P.isLocalFrameOn t) (P.datum t).field =
      SeibergWitten.direction (P'.isLocalFrameOn s) (P'.datum s).field := by
    simp only [funext (direction_datum (P := P) t), funext (direction_datum (P := P') s), hd]
  refine ⟨fun y => frameMatrix (P'.isLocalFrameOn s) (P.frame t) y *ᵥ a y,
    FlowAsymptotics.contMDiff_mulVec _ (P.isLocalFrameOn t) ha, funext fun y => funext fun k => ?_⟩
  have h2 := FlowAsymptotics.abs_starCurvature_mulVec_le (P'.isLocalFrameOn s) (P.isLocalFrameOn t)
    h1 (y := y) (R := 0) (K := ∑ i, ∑ j, |frameMatrix (P'.isLocalFrameOn s) (P.frame t) y i j|)
    (fun i j => (Finset.single_le_sum (f := fun j =>
      |frameMatrix (P'.isLocalFrameOn s) (P.frame t) y i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j,
          |frameMatrix (P'.isLocalFrameOn s) (P.frame t) y i j|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))) ha
    (fun k => (congrArg abs (congrFun (congrFun h0 y) k)).le.trans_eq abs_zero) k
  exact abs_nonpos_iff.1 (h2.trans_eq (mul_zero _))

/-- **Reducible zeros have large degrees**, for large perturbations along fields which are small on
small sets only. -/
theorem exists_hasHighReducibles_of_zeros [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y)
    {v l : ℝ → Y → Fin 3 → ℝ} (hvs : IsSmoothFunctionFamily v) (hl : IsSmoothFunctionFamily l)
    (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = v t y k) {M : Set ℝ}
    (hM : IsCompact M) (hvol : ∃ C, ∀ t ∈ M, ∀ ε > 0,
      (frameVolume (P.frame t)).real {y | √(v t y ⬝ᵥ v t y) ≤ ε} ≤ C * ε ^ 2) {κ : ℝ} (hκ : 0 < κ)
    (hlv : ∀ t ∈ M, ∫ y, l t y ⬝ᵥ v t y ∂frameVolume (P.frame t) ≤ -κ) :
    ∃ C : ℝ, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ, P'.frame τ = P.frame t →
      P'.direction = P.direction → P'.form τ = r • v t → (P'.datum τ).HasHighReducibles ⌊r⌋ := by
  by_cases hf : HasFlatConnection (P.datum 0).isLocalFrameOn (P.datum 0).field
  · obtain ⟨C, hC⟩ := P.exists_lt_of_norm_spinor_le hf hvs hl hdl hM hvol hκ hlv
    exact ⟨C, fun t ht r hr P' τ h1 h2 h3 _ x hx hx1 T hT hTx k hk => by
      exact_mod_cast (Int.floor_le r).trans_lt (hC t ht r hr P' τ h1 h2 h3 x hx hx1 T hT hTx k hk)⟩
  · exact ⟨0, fun t ht r hr P' τ h1 h2 h3 h4 => absurd (hasFlatConnection_of_eq h2 h4) hf⟩

/-- Reducible zeros have large degrees, for large perturbations along unit fields. -/
theorem exists_hasHighReducibles (P : DataPath Y) {v l : ℝ → Y → Fin 3 → ℝ}
    (hvs : IsSmoothFunctionFamily v) (hl : IsSmoothFunctionFamily l)
    (hdl : ∀ t k y, frameCurl (P.isLocalFrameOn t) (fun k y => l t y k) k y = v t y k)
    (hv : ∀ t y, v t y ⬝ᵥ v t y = 1) (hlv : ∀ t y, l t y ⬝ᵥ v t y = -1) {M : Set ℝ}
    (hM : IsCompact M) : ∃ C : ℝ, ∀ t ∈ M, ∀ r ≥ C, ∀ (P' : DataPath Y) τ,
      P'.frame τ = P.frame t → P'.direction = P.direction → P'.form τ = r • v t →
        (P'.datum τ).HasHighReducibles ⌊r⌋ := by
  borelize Y
  obtain ⟨V, hV0, hV⟩ := P.exists_le_frameVolume hM
  obtain ⟨W, hW0, hW⟩ := IsFrameFamily.exists_frameVolume_le
    ⟨_, P.isLocalFrameOn 0, P.contMDiff_frameMatrix 0⟩ P.isLocalFrameOn hM
  refine P.exists_hasHighReducibles_of_zeros hvs hl hdl hM ⟨W, fun t ht ε hε => ?_⟩ hV0
    fun t ht => ?_
  · simp only [hv, Real.sqrt_one]
    by_cases h : 1 ≤ ε
    · simpa [h] using (hW t ht).trans (le_mul_of_one_le_right hW0 (one_le_pow₀ h))
    · simp only [h, setOf_false, measureReal_empty]
      positivity
  · simp only [hlv, integral_const, smul_eq_mul, mul_neg, mul_one]
    exact neg_le_neg (hV t ht)

/-- Reducible zeros along a slow path. -/
theorem IsSlow.eventually_hasHighReducibles [MeasurableSpace Y] [BorelSpace Y]
    {l : ℝ → Y → Fin 3 → ℝ} {K c : ℝ} (h : P.IsSlow l K c) {M : Set ℝ} (hM : IsCompact M) :
    ∀ᶠ r in atTop, ∀ t ∈ M, ((P.scale r).datum t).HasHighReducibles ⌊r⌋ := by
  borelize Y
  obtain ⟨C, hC⟩ := P.exists_hasHighReducibles P.contMDiff_form h.contMDiff h.frameCurl_eq
    (fun t y => (h.hasFrameBounds t).dotProduct_self y) h.dotProduct_form hM
  filter_upwards [eventually_ge_atTop C] with r hr t ht
  exact hC t ht r hr (P.scale r) t rfl rfl rfl

end FurtherProofs.MonopoleKnot.DataPath
