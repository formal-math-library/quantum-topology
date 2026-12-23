/-
Frames of the space of smooth forms on a closed manifold.
-/
import Canon.Lemmas.Analysis.KernelTheorem.WaveGrowth
import Canon.Lemmas.Manifold.SmoothFormTopology.CubeRetract
import Canon.Lemmas.Manifold.SmoothFormTopology.FormSpace

/-!
# Frames of the space of forms

On a closed manifold that is a smooth retract in the unit cube the waves of the cube times constant
forms are a frame: every smooth form is the sum of a series of them with rapidly decreasing
coefficients.

## Main definitions

* `Manifold.CubeRetract.frame R q`: the frame of the forms of degree `q`.
* `Manifold.CubeRetract.coefficient R q α`: the coefficients of a form.

## Main results

* `Manifold.CubeRetract.tendsto_frame`: the frame grows at most polynomially.
* `Manifold.CubeRetract.exists_abs_coefficient_le`: the coefficients decay rapidly.
* `Manifold.CubeRetract.hasSum_frame`: a form is the sum of its series.
-/

open Set Filter EllipticTorus KernelTheorem MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.CubeRetract

/-- Alternating forms are linear combinations with their values on basis vectors. -/
theorem exists_dual (D q : ℕ) : ∃ b : (Fin q → Fin D) → (Fin D → ℝ) [⋀^Fin q]→L[ℝ] ℝ,
    ∀ w : (Fin D → ℝ) [⋀^Fin q]→L[ℝ] ℝ, ∑ J, w (fun i => Pi.single (J i) 1) • b J = w := by
  let L : ((Fin D → ℝ) [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] (Fin q → Fin D) → ℝ :=
    { toFun := fun w J => w fun i => Pi.single (J i) 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      (Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin D)) fun J _ => ?_)
    simpa [L] using congrFun hw J
  obtain ⟨M, hM⟩ := L.exists_leftInverse_of_injective hL
  refine ⟨fun J => M (Pi.single J 1), fun w => ?_⟩
  have h1 : M (L w) = w := DFunLike.congr_fun hM w
  conv_rhs => rw [← h1, LinearMap.pi_apply_eq_sum_univ M (L w)]
  refine Finset.sum_congr rfl fun J _ => congrArg (fun x => L w J • M x) (funext fun J' => ?_)
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X] (R : CubeRetract n X) (q : ℕ)

/-- The constant forms of the frame. -/
def dual : (Fin q → Fin R.dim) → (Fin R.dim → ℝ) [⋀^Fin q]→L[ℝ] ℝ := (exists_dual R.dim q).choose

omit [IsManifold (𝓡 n) ∞ X] in
/-- The values of a form from its values on basis vectors. -/
theorem sum_mul_dual (w : (Fin R.dim → ℝ) [⋀^Fin q]→L[ℝ] ℝ) (u : Fin q → Fin R.dim → ℝ) :
    ∑ J, w (fun i => Pi.single (J i) 1) * R.dual q J u = w u := by
  have h := DFunLike.congr_fun ((exists_dual R.dim q).choose_spec w) u
  rwa [ContinuousAlternatingMap.sum_apply] at h

/-- The indices of the frame. -/
abbrev Index : Type := (Fin q → Fin R.dim) × ((Fin R.dim → ℤ) × Bool)

/-- The constant forms, pulled back to the manifold. -/
def constForm (J : Fin q → Fin R.dim) : FormSpace (𝓡 n) X q :=
  ⟨pullback (𝓡 n) 𝓘(ℝ, Fin R.dim → ℝ) R.emb fun _ => R.dual q J,
    ((isSmoothForm_self_iff fun _ => R.dual q J).2 contDiff_const).pullback R.contMDiff_emb⟩

/-- The **frame**: a wave times a constant form. -/
def frame (l : R.Index q) : FormSpace (𝓡 n) X q :=
  ⟨pullback (𝓡 n) 𝓘(ℝ, Fin R.dim → ℝ) R.emb fun y => wave l.2 y • R.dual q l.1,
    ((isSmoothForm_self_iff fun y => wave l.2 y • R.dual q l.1).2
      ((contDiff_wave l.2).smul contDiff_const)).pullback R.contMDiff_emb⟩

/-- The weight of an index, which is at least two. -/
def indexWeight (l : R.Index q) : ℝ := 2 * weight l.2.1

/-- The coefficients of a form in the frame. -/
def coefficient (α : FormSpace (𝓡 n) X q) (l : R.Index q) : ℝ :=
  ∫ y, R.cut y * R.value α.1 (fun i => Pi.single (l.1 i) 1) y * wave l.2 y

variable {R q}

/-- The frame in a chart. -/
theorem formInChartB_frame (l : R.Index q) (x₀ : X) (z : EuclideanSpace ℝ (Fin n)) :
    formInChartB (𝓡 n) x₀ (R.frame q l).1 z = wave l.2 (R.emb ((extChartAt (𝓡 n) x₀).symm z)) •
      formInChartB (𝓡 n) x₀ (R.constForm q l.1).1 z :=
  rfl

/-- The frame grows at most polynomially. -/
theorem exists_norm_chartDeriv_frame_le (x₀ : X) (r : ℕ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKs : K ⊆ (extChartAt (𝓡 n) x₀).target) : ∃ C, ∀ l : R.Index q, ∀ p ∈ K,
      ‖SmoothForms.chartDeriv (R.frame q l).1 x₀ r p‖ ≤ C * weight l.2.1 ^ r := by
  have hj : ContDiffOn ℝ ∞ (fun z => R.emb ((extChartAt (𝓡 n) x₀).symm z))
      (extChartAt (𝓡 n) x₀).target :=
    contMDiffOn_iff_contDiffOn.1 (R.contMDiff_emb.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  choose C hC using fun J : Fin q → Fin R.dim => exists_norm_iteratedFDerivWithin_wave_le
    (isOpen_extChartAt_target x₀) hK hKs hj ((R.constForm q J).2 x₀) r
  refine ⟨∑ J, |C J|, fun l p hp => (hC l.1 l.2 p hp).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun J => |C J|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l.1)))
    (pow_nonneg (weight_pos _).le r)

omit [IsManifold (𝓡 n) ∞ X] in
/-- Indices have weight at least two. -/
theorem two_le_indexWeight (l : R.Index q) : 2 ≤ R.indexWeight q l := by
  have := one_le_weight l.2.1
  rw [indexWeight]
  linarith

/-- The frame tends to zero when divided by high powers of the weight. -/
theorem tendsto_frame (l : ℕ → R.Index q) :
    Tendsto (fun N => (R.indexWeight q (l N) ^ N)⁻¹ • R.frame q (l N)) atTop (𝓝 0) := by
  refine FormSpace.tendsto_zero fun x₀ r K hK hKs => ?_
  obtain ⟨C, hC⟩ := exists_norm_chartDeriv_frame_le (R := R) (q := q) x₀ r hK hKs
  have hw : ∀ N, 0 < R.indexWeight q (l N) := fun N => two_pos.trans_le (two_le_indexWeight _)
  refine ⟨fun N => (R.indexWeight q (l N) ^ N)⁻¹ * (|C| * R.indexWeight q (l N) ^ r), ?_,
    fun N p hp => ?_⟩
  · have h2 : Tendsto (fun N : ℕ => |C| * (2 ^ r * (1 / 2 : ℝ) ^ N)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 ^ r)).const_mul |C|
    refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ h2
    · exact mul_nonneg (inv_nonneg.2 (pow_nonneg (hw N).le N))
        (mul_nonneg (abs_nonneg C) (pow_nonneg (hw N).le r))
    · filter_upwards [eventually_ge_atTop r] with N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
      have h3 : (R.indexWeight q (l (r + k)) ^ (r + k))⁻¹ *
          (|C| * R.indexWeight q (l (r + k)) ^ r) = |C| * (R.indexWeight q (l (r + k)) ^ k)⁻¹ := by
        have := (hw (r + k)).ne'
        rw [pow_add]
        field_simp
      have h4 : (2 : ℝ) ^ r * (1 / 2) ^ (r + k) = (2 ^ k)⁻¹ := by
        rw [pow_add, ← mul_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero, one_pow, one_mul,
          one_div, inv_pow]
      rw [h3, h4]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ two_pos.le (two_le_indexWeight _) k)) (abs_nonneg C)
  · have h1 := SmoothForms.chartDeriv_smul (R.indexWeight q (l N) ^ N)⁻¹ (R.frame q (l N)).2 x₀ r
      (hKs hp)
    refine (congrArg norm h1).trans_le ((norm_smul_le _ _).trans ?_)
    rw [norm_inv, norm_pow, Real.norm_of_nonneg (hw N).le]
    refine mul_le_mul_of_nonneg_left ((hC _ p hp).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_left₀ (weight_pos _).le ?_ r) (pow_nonneg (weight_pos _).le r) (abs_nonneg C)))
      (inv_nonneg.2 (pow_nonneg (hw N).le N))
    rw [indexWeight]
    linarith [weight_pos (l N).2.1]

/-- The coefficients decay rapidly. -/
theorem exists_abs_coefficient_le (α : FormSpace (𝓡 n) X q) (r : ℕ) :
    ∃ B, ∀ l, |R.coefficient q α l| ≤ B * (weight l.2.1 ^ r)⁻¹ := by
  choose B hB using fun J : Fin q → Fin R.dim => exists_abs_integral_wave_le
    (R.contDiff_cut_mul α.2 fun i => Pi.single (J i) 1).2
    (R.contDiff_cut_mul α.2 fun i => Pi.single (J i) 1).1 r
  refine ⟨∑ J, |B J|, fun l => (hB l.1 l.2).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun J => |B J|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l.1)))
    (inv_nonneg.2 (pow_nonneg (weight_pos _).le r))

variable (R q) in
omit [IsManifold (𝓡 n) ∞ X] in
/-- High negative powers of the weights are summable. -/
theorem summable_inv_weight : Summable fun l : R.Index q => (weight l.2.1 ^ (2 * R.dim))⁻¹ := by
  have h := summable_inv_weight_pow (ι := Fin R.dim) (p := 2 * R.dim) (by simp)
  have h1 : Summable fun l : (Fin R.dim → ℤ) × Bool => (weight l.1 ^ (2 * R.dim))⁻¹ := by
    refine (summable_prod_of_nonneg fun l => inv_nonneg.2 (pow_nonneg (weight_pos _).le _)).2
      ⟨fun k => Summable.of_finite, ?_⟩
    simpa using h.mul_left 2
  exact (summable_prod_of_nonneg fun l => inv_nonneg.2 (pow_nonneg (weight_pos _).le _)).2
    ⟨fun J => h1, Summable.of_finite⟩

/-- **The frame represents every form.** -/
theorem hasSum_frame [CompactSpace X] (α : FormSpace (𝓡 n) X q) :
    HasSum (fun l => R.coefficient q α l • R.frame q l) α := by
  have hbound : ∀ (x₀ : X) (r : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))), IsCompact K →
      K ⊆ (extChartAt (𝓡 n) x₀).target → ∃ b : R.Index q → ℝ, Summable b ∧ ∀ l, ∀ p ∈ K,
        ‖SmoothForms.chartDeriv (R.coefficient q α l • R.frame q l).1 x₀ r p‖ ≤ b l := by
    intro x₀ r K hK hKs
    obtain ⟨C, hC⟩ := exists_norm_chartDeriv_frame_le (R := R) (q := q) x₀ r hK hKs
    obtain ⟨B, hB⟩ := exists_abs_coefficient_le (R := R) α (r + 2 * R.dim)
    refine ⟨_, (summable_inv_weight R q).mul_left (|B| * |C|), fun l p hp => ?_⟩
    refine (congrArg norm (SmoothForms.chartDeriv_smul (R.coefficient q α l) (R.frame q l).2 x₀ r
      (hKs hp))).trans_le ((norm_smul_le _ _).trans ?_)
    have hw := weight_pos l.2.1
    refine (mul_le_mul ((hB l).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
      ((hC l p hp).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  refine FormSpace.hasSum hbound fun x v => ?_
  let g : (Fin q → Fin R.dim) → ℝ := fun J => (R.constForm q J).1 x v
  have hF : ∀ l : R.Index q, (R.coefficient q α l • R.frame q l).1 x v =
      R.coefficient q α l * wave l.2 (R.emb x) * g l.1 := fun l => (mul_assoc _ _ _).symm
  have hx : R.emb x ∈ openCube (Fin R.dim) :=
    (R.tsupport_cut (subset_tsupport _ (by simp [R.cut_emb]))).2
  have hJ : ∀ J, HasSum (fun l => R.coefficient q α (J, l) * wave l (R.emb x) * g J)
      (R.value α.1 (fun i => Pi.single (J i) 1) (R.emb x) * g J) := fun J => by
    have h := hasSum_wave (R.contDiff_cut_mul α.2 fun i => Pi.single (J i) 1).2
      (R.contDiff_cut_mul α.2 fun i => Pi.single (J i) 1).1 hx
    rw [R.cut_emb, one_mul] at h
    exact h.mul_right (g J)
  have hS : Summable fun l : R.Index q => R.coefficient q α l * wave l.2 (R.emb x) * g l.1 := by
    obtain ⟨B, hB⟩ := exists_abs_coefficient_le (R := R) α (2 * R.dim)
    refine Summable.of_norm_bounded ((summable_inv_weight R q).mul_left (|B| * ∑ J, |g J|))
      fun l => ?_
    have hw := weight_pos l.2.1
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |R.coefficient q α l| * |wave l.2 (R.emb x)| ≤ |B| * (weight l.2.1 ^ (2 * R.dim))⁻¹ :=
      (mul_le_of_le_one_right (abs_nonneg _) (abs_wave_le _ _)).trans
        ((hB l).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
    refine (mul_le_mul h1 (Finset.single_le_sum (f := fun J => |g J|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l.1)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  simp only [hF]
  have h1 := (hS.hasSum.prod_fiberwise hJ).unique (hasSum_fintype _)
  have h2 : ∑ J, R.value α.1 (fun i => Pi.single (J i) 1) (R.emb x) * g J = α.1 x v :=
    (R.sum_mul_dual q (pullback 𝓘(ℝ, Fin R.dim → ℝ) (𝓡 n) R.proj α.1 (R.emb x))
      fun i => mfderiv (𝓡 n) 𝓘(ℝ, Fin R.dim → ℝ) R.emb x (v i)).trans (R.pullback_value x v)
  rw [← h2, ← h1]
  exact hS.hasSum

end Manifold.CubeRetract
