/-
Pairs near a given one are moved into the global gauge of its spinor.
-/
import Canon.Lemmas.MonopoleFloer.Push.CoclosedForms
import Canon.Lemmas.MonopoleFloer.Push.PairLimits
import Canon.Lemmas.MonopoleFloer.Reducible.FixedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Inverse
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.SmallGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ConstantPhases

/-!
# Pairs near a given one

Pairs that tend to a pair `(a, φ)` with a spinor are brought into the global gauge of `φ` by gauge
transformations, and still tend to `(a, φ)`.  If `(a, 0)` is a non-degenerate reducible zero of the
gradient and the equation of the connection holds for a pair near `(a, 0)` in this gauge, then the
distance of its connection from `a` is small compared to its spinor.

## Main results

* `MonopoleFloer.exists_fieldNorm_fst_le`: the distance of the connection.
* `MonopoleFloer.exists_gaugeField_fixed`: the gauge transformations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open SeibergWitten (direction spinorSMul contMDiff_direction direction_sq_add_sq_add_sq)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ} {k : ℕ}

/-- The product of a rotated spinor with an infinitesimal rotation. -/
theorem integral_inner_spinorSMul (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hu0 : ∀ x, u x ≠ 0) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {φ ψ : Y → ℍ[ℝ]}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (θ : ℂ) :
    ∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), spinorSMul (direction he u z) θ (ψ z)⟫
      ∂frameVolume e =
    θ.re * ∫ z, ⟪spinorSMul (direction he u z) Complex.I (φ z), ψ z⟫ ∂frameVolume e +
      θ.im * ∫ z, ⟪φ z, ψ z⟫ ∂frameVolume e := by
  have hI := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hφ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_frameVolume he (hI.continuous.inner hψ.continuous)).const_mul _)
    ((integrable_frameVolume he (hφ.continuous.inner hψ.continuous)).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  beta_reduce
  rw [spinorSMul_re_add_im _ θ, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 z)) Complex.norm_I]

variable [T2Space Y] [ConnectedSpace Y]

section Gauge

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x : Field Y}
  (hx : IsSmoothField x) (hk : 2 ≤ k)

include hn hx hk

/-- Small functions give small variations along the gauge orbit. -/
theorem exists_fieldNorm_orbitDirection_le : ∃ C : ℝ, ∀ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
    fieldNorm e k (orbitDirection he u x f) ≤ C * jetNorm e (k + 1) f := by
  obtain ⟨P, hP0, hP⟩ := exists_jetNorm_bilin_le he finrank_euclideanSpace_fin
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ]) k hk
  have hI := contMDiff_spinorSMul hn (contMDiff_const (c := Complex.I)) hx.2
  set X := jetNorm e k fun y => spinorSMul (direction he u y) Complex.I (x.2 y)
  refine ⟨(k + 1) * (P * X + 6), fun f hf => ?_⟩
  set N := jetNorm e (k + 1) f
  have h1 := hP f hf _ hI
  have h2 (i : Fin 3) : jetNorm e k (fun y => (orbitDirection he u x f).1 y i) ≤ 2 * N := by
    have h3 := jetNorm_clm_le he ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) k
      (contMDiff_frameDeriv' he i hf)
    have h4 : ‖(-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ = 2 := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_neg, Real.norm_two]
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le k f i) two_pos.le)
  have h3 : jetNorm e k (orbitDirection he u x f).2 ≤ P * (N * X) :=
    h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (jetNorm_mono k.le_succ f)
      (jetNorm_nonneg _ _)) hP0)
  refine (fieldNorm_le_jetNorm he (isSmoothField_orbitDirection hf hn hx) k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h4
  linarith

/-- **Small gauge transformations** of pairs that tend to a pair tend to it. -/
theorem tendsto_gaugeField_exp {p : ℕ → Field Y} (hp : ∀ n, IsSmoothField (p n)) {f : ℕ → Y → ℝ}
    (hf : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n))
    (h : Tendsto (fun n => fieldNorm e k (p n - x)) atTop (𝓝 0))
    (hf0 : Tendsto (fun n => jetNorm e (k + 1) (f n)) atTop (𝓝 0)) : Tendsto (fun n => fieldNorm e k
      (gaugeField he u (fun y => Complex.exp ((-1 * f n y : ℝ) * Complex.I)) (p n) - x))
        atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_fieldNorm_orbitDirection_le (he := he) hn hx hk
  obtain ⟨δ, hδ, B, -, hB⟩ := exists_fieldNorm_gaugeField_sub_le (he := he) hn hx hk
  have h1 := (((hf0.const_mul B).mul (hf0.add h)).add h).add (hf0.const_mul C)
  refine squeeze_zero' (.of_forall fun n => Real.sqrt_nonneg _) ?_ (by simpa using h1)
  filter_upwards [hf0.eventually_le_const hδ] with n hn'
  set o := orbitDirection he u x (f n)
  have ho : IsSmoothField o := isSmoothField_orbitDirection (hf n) hn hx
  have hpx := isSmoothField_sub (hp n) hx
  have hv := isSmoothField_sub hpx ho
  have h2 := hB (p n - x - o) (f n) hv (hf n) hn'
  rw [add_sub_cancel, add_sub_cancel] at h2
  set P := gaugeField he u (fun y => Complex.exp ((-1 * f n y : ℝ) * Complex.I)) (p n)
  have hP : IsSmoothField P := isSmoothField_gaugeField hn (exp_mem_gaugeGroup (hf n) (-1)) (hp n)
  have h3 := fieldNorm_add_le he k (isSmoothField_sub (isSmoothField_sub hP hx) hv) hv
  have h4 := fieldNorm_add_le he k hpx (isSmoothField_smul ho (-1))
  rw [sub_add_cancel] at h3
  rw [fieldNorm_smul he k ho, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h4
  linarith [hC (f n) (hf n)]

/-- **Small rotations** of pairs that tend to a pair tend to it. -/
theorem tendsto_gaugeField_const {p : ℕ → Field Y} (hp : ∀ n, IsSmoothField (p n)) {θ : ℕ → ℂ}
    (h : Tendsto (fun n => fieldNorm e k (p n - x)) atTop (𝓝 0)) (hθ : ∀ n, ‖θ n‖ = 1)
    (hθ1 : Tendsto θ atTop (𝓝 1)) : Tendsto (fun n => fieldNorm e k
      (gaugeField he u (fun _ => θ n) (p n) - x)) atTop (𝓝 0) := by
  have h1 := ((Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hθ1).abs
  rw [Complex.arg_one, abs_zero] at h1
  refine (tendsto_gaugeField_exp (he := he) hn hx hk hp (f := fun n _ => -(θ n).arg)
    (fun n => contMDiff_const) h (squeeze_zero (fun n => jetNorm_nonneg _ _) (fun n => ?_)
      (by simpa using h1.mul_const (jetNorm e (k + 1) fun _ : Y => (1 : ℝ))))).congr fun n => ?_
  · have h2 := jetNorm_clm_le he (-(θ n).arg • ContinuousLinearMap.id ℝ ℝ) (k + 1)
      (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)) (M := Y) (n := ∞) (c := (1 : ℝ)))
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, norm_neg, Real.norm_eq_abs] at h2
    simpa using h2
  · have h2 := Complex.norm_mul_exp_arg_mul_I (θ n)
    rw [hθ n, Complex.ofReal_one, one_mul] at h2
    simp only [neg_one_mul, neg_neg, h2]

end Gauge

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
  (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

section Fixed

variable {x : Field Y} (hx : IsSmoothField x) (hk : 2 ≤ k) {p : ℕ → Field Y}
  (hp : ∀ n, IsSmoothField (p n)) (h : Tendsto (fun n => fieldNorm e k (p n - x)) atTop (𝓝 0))

include hx hk hp h

/-- **Pairs near a given one** get a co-closed difference by small gauge transformations. -/
theorem exists_coclosed_seq : ∃ f : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f n)) ∧
    Tendsto (fun n => jetNorm e (k + 1) (f n)) atTop (𝓝 0) ∧
      ∀ n, orbitAdjoint he u 0 ((p n).1 - x.1 - (orbitDirection he u 0 (f n)).1, 0) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hk)
  obtain ⟨C, hC⟩ := exists_coclosed_le (he := he) hu hu0 k
  choose f hf hfp hfn using fun n => hC _ ((hp n).1.sub hx.1)
  refine ⟨f, hf, squeeze_zero (fun n => jetNorm_nonneg _ _) (fun n => ?_)
    (by simpa using h.const_mul |C|), hfp⟩
  exact (hfn n).trans (mul_le_mul (le_abs_self C)
    (fieldNorm_fst_le he (isSmoothField_sub (hp n) hx)) (Real.sqrt_nonneg _) (abs_nonneg C))

/-- **Pairs near a given one** are brought into the global gauge of its spinor by gauge
transformations, and still tend to this pair. -/
theorem exists_gaugeField_fixed (hx1 : 0 < ∫ z, ‖x.2 z‖ ^ 2 ∂frameVolume e) :
    ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) (p n) - x)) atTop (𝓝 0) ∧
      ∀ n, orbitAdjoint he u 0 ((gaugeField he u (g n) (p n)).1 - x.1, 0) = 0 ∧
        ∫ z, ⟪spinorSMul (direction he u z) Complex.I (x.2 z), (gaugeField he u (g n) (p n)).2 z⟫
          ∂frameVolume e = 0 := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨f, hf, hf0, hfix⟩ := exists_coclosed_seq (he := he) hu hu0 hx hk hp h
  have hg (n : ℕ) := exp_mem_gaugeGroup (hf n) (-1)
  have hP (n : ℕ) := isSmoothField_gaugeField (he := he) hn (hg n) (hp n)
  have h1 := tendsto_gaugeField_exp (he := he) hn hx hk hp hf h hf0
  have h2 := squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => fieldNorm_mono k.zero_le _) h1
  have h3 := tendsto_integral_inner he hP hx h2 hx.2
  have h4 := tendsto_integral_inner he hP hx h2 (contMDiff_spinorSMul hn contMDiff_const hx.2)
    (χ := fun z => spinorSMul (direction he u z) Complex.I (x.2 z))
  simp only [real_inner_self_eq_norm_sq] at h3
  have h5 (z : Y) : ⟪spinorSMul (direction he u z) Complex.I (x.2 z), x.2 z⟫ = 0 := by
    rw [real_inner_comm, inner_spinorSMul_I]
  simp only [h5, integral_zero] at h4
  obtain ⟨θ, hθ, hθ', hθ1⟩ := exists_phase_seq hx1 h3 h4
  refine ⟨fun n y => Complex.exp ((-1 * f n y : ℝ) * Complex.I) * θ n,
    fun n => mul_mem_gaugeGroup (hg n) (const_mem_gaugeGroup (hθ n)), ?_⟩
  simp only [← gaugeField_gaugeField hu0 (const_mem_gaugeGroup (hθ _)) (hg _)]
  refine ⟨tendsto_gaugeField_const hn hx hk hP h1 hθ hθ1, fun n => ?_⟩
  rw [gaugeField_const (θ n)]
  refine ⟨?_, (integral_inner_spinorSMul he hu0 hn hx.2 (hP n).2 (θ n)).trans (hθ' n)⟩
  rw [← hfix n, gaugeField_exp (hf n)]
  congr 2
  funext y i
  simp [orbitPath, orbitDirection]
  ring

end Fixed

variable (hq : IsTame he u q) (hx : IsMorseAt he u q (a, 0))

include hq hx

/-- **The connection is close to a reducible zero** if its equation holds: the distance is small
compared to the spinor. -/
theorem exists_fieldNorm_fst_le (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ y,
    IsSmoothField y → orbitAdjoint he u 0 (y.1, 0) = 0 → (gradient he u q ((a, 0) + y)).1 = 0 →
      fieldNorm e k y ≤ ε → fieldNorm e k (y.1, 0) ≤ η * fieldNorm e k (0, y.2) := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨C, -, hC⟩ := hx.exists_orbitDirection_add hu hu0 hq k
  obtain ⟨ε, hε, hG⟩ := exists_fieldNorm_gradient_sub_le hn hq hx.smooth hk
    (η := min 1 η / (2 * (|C| + 1))) (by positivity)
  refine ⟨ε, hε, fun y hy hy0 hy1 hyε => ?_⟩
  have hb : IsSmoothField ((y.1, 0) : Field Y) := ⟨hy.1, contMDiff_const⟩
  have hψ : IsSmoothField ((0, y.2) : Field Y) := ⟨contMDiff_const, hy.2⟩
  have hD := isSmoothField_fieldDerivative (isSmoothMap_gradient hn hq.smooth) hx.smooth hy
  have h1 := hG y hy hyε
  rw [hx.gradient_eq_zero, sub_zero] at h1
  set R := gradient he u q ((a, 0) + y) - fieldDerivative (gradient he u q) ![y] (a, 0)
  have hR : IsSmoothField R := isSmoothField_sub (isSmoothField_apply (isSmoothMap_gradient hn
    hq.smooth) ⟨hx.smooth.1.add hy.1, hx.smooth.2.add hy.2⟩) hD
  have h2 : fieldDerivative (gradient he u q) ![(y.1, 0)] (a, 0) = (-1 : ℝ) • (R.1, 0) := by
    have h3 := fieldDerivative_reducible hu hu0 hq hx.smooth.1 hy.1 hy.2
    have h4 := fieldDerivative_reducible hu hu0 hq hx.smooth.1 hy.1 (φ := 0) contMDiff_const
    have h5 := reducibleDirac_smul hu hu0 hq hx.smooth.1 (φ := 0) contMDiff_const 0
    rw [zero_smul, zero_smul] at h5
    rw [h4, h5]
    refine Prod.ext ?_ (by simp)
    have h6 : R.1 = -(fieldDerivative (gradient he u q) ![(y.1, 0)] (a, 0)).1 := by
      rw [Prod.fst_sub, hy1, zero_sub]
      exact congrArg (fun z => -z.1) h3
    simp [h6]
  have h3 := hC _ hb hy0
  rw [h2, fieldNorm_smul he k (x := (R.1, 0)) ⟨hR.1, contMDiff_const⟩, abs_neg, abs_one,
    one_mul] at h3
  have h4 := fieldNorm_fst_le (k := k) he hR
  have h5 := fieldNorm_add_le he k hb hψ
  rw [Prod.mk_add_mk, add_zero, zero_add] at h5
  have h6 := fieldNorm_mono (e := e) k.le_succ (y.1, 0)
  have h7 (x : Field Y) : 0 ≤ fieldNorm e k x := Real.sqrt_nonneg _
  set b := fieldNorm e k (y.1, 0)
  set p := fieldNorm e k (0, y.2)
  have h8 : b ≤ min 1 η / 2 * (b + p) := by
    have h9 : |C| * (min 1 η / (2 * (|C| + 1))) ≤ min 1 η / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg C, lt_min one_pos hη]
    calc b ≤ |C| * fieldNorm e k (R.1, 0) :=
          (h6.trans h3).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (h7 _))
      _ ≤ |C| * (min 1 η / (2 * (|C| + 1)) * (b + p)) := mul_le_mul_of_nonneg_left (h4.trans
          (h1.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))) (abs_nonneg C)
      _ = |C| * (min 1 η / (2 * (|C| + 1))) * (b + p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h9 (add_nonneg (h7 _) (h7 _))
  nlinarith [min_le_left 1 η, min_le_right 1 η, h7 (y.1, 0), h7 (0, y.2)]

end MonopoleFloer
