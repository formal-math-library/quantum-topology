/-
Solutions of the linearised equation of holomorphic curves as normal fields.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartField
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator

/-!
# Solutions are normal fields

The zeros of a normal section are a holomorphic curve. A solution of the linearised equation of
holomorphic curves along it, multiplied by a cut-off function, is a normal field of the curve. The
linearised equation at this field contains only the derivatives of the cut-off function.

## Main result

* `SeibergWitten.MovingPath.IsNormalSolutionOver.exists_isTestField`
-/

open Complex Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open StableMappingClass.Moduli (wirtingerBar)
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- **Multiples of a solution** in coordinates along a surface. -/
private theorem planeOperator_smul {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {z : ℂ}
    (hJ : ∀ x, J (z, 0) x = I • x) {g : ℂ → ℂ} (hg : DifferentiableAt ℝ g z)
    (hg' : wirtingerBar g z = I / 2 * (fderiv ℝ J (z, 0) (0, g z) (1, 0)).2) {f : ℂ → ℝ}
    (hf : DifferentiableAt ℝ f z) :
    planeOperator (curveLead J) (curveTurn J) (curveTerm J) (fun x => f x • g x) z =
      (I * fderiv ℝ f z 1 - fderiv ℝ f z I) * g z := by
  have h1 (b : ℂ) : curveLead J z b = I * b := by simp [curveLead, hJ]
  have h2 (b : ℂ) : curveTurn J z b = -b := by simp [curveTurn, hJ]
  have h3 (b : ℂ) : curveTerm J z b = (fderiv ℝ J (z, 0) (0, b) (1, 0)).2 := rfl
  have h4 : curveTerm J z (f z • g z) = f z * (fderiv ℝ J (z, 0) (0, g z) (1, 0)).2 := by
    rw [map_smul, h3, real_smul]
  have h5 (a : ℂ) : fderiv ℝ (fun x => f x • g x) z a =
      f z * fderiv ℝ g z a + fderiv ℝ f z a * g z := by
    rw [fderiv_fun_smul hf hg]
    simp
  rw [wirtingerBar] at hg'
  rw [planeOperator, h1, h2, h4, h5, h5]
  linear_combination (2 * I * f z) * hg' + f z * (fderiv ℝ J (z, 0) (0, g z) (1, 0)).2 * I_mul_I
    - f z * fderiv ℝ g z I * I_mul_I

/-- Norms on a complex line of quaternions. -/
private theorem norm_smul_add_smul {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (c : ℂ) (q : ℍ[ℝ]) :
    ‖c.re • q + c.im • (imQ v * q)‖ = ‖c‖ * ‖q‖ := by
  have h1 : ⟪q, imQ v * q⟫ = 0 := by
    have h2 := inner_imQ_mul v q q
    rw [real_inner_comm] at h2
    linarith
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h1, norm_smul, norm_smul,
    norm_mul, norm_imQ hv, mul_pow, mul_pow, mul_pow, mul_pow, Complex.sq_norm, normSq_apply,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- The differential of a real function on a complex line. -/
private theorem norm_sub_le_sum {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {L : ℍ[ℝ] → ℝ}
    (hL : ∀ h, L h = ∑ k, ⟪unit k, h⟫ • L (unit k)) (h : ℍ[ℝ]) :
    ‖I * L h - L (imQ v * h)‖ ≤ (∑ k, |L (unit k)|) * ‖h‖ := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = L h + L (imQ v * h) * I := ⟨_, rfl⟩
  have h1 : I * L h - L (imQ v * h) = I * c := by
    rw [hc]
    linear_combination -(L (imQ v * h)) * I_mul_I
  have h2 : L (c.re • h + c.im • (imQ v * h)) = ‖c‖ ^ 2 := by
    have h3 : L (c.re • h + c.im • (imQ v * h)) = c.re * L h + c.im * L (imQ v * h) := by
      rw [hL, hL h, hL (imQ v * h), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
      ring
    rw [h3, Complex.sq_norm, normSq_apply, hc]
    simp
  have h3 (w : ℍ[ℝ]) : |L w| ≤ (∑ k, |L (unit k)|) * ‖w‖ := by
    rw [hL, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [smul_eq_mul, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq ?_) (abs_nonneg _)
    rw [norm_unit, one_mul]
  rw [h1, norm_mul, norm_I, one_mul]
  have h4 := (le_abs_self _).trans (h3 (c.re • h + c.im • (imQ v * h)))
  rw [h2, norm_smul_add_smul hv] at h4
  rcases (norm_nonneg c).eq_or_lt with h5 | h5
  · rw [← h5]
    positivity
  · exact le_of_mul_le_mul_left (by linarith) h5

/-- The conormal spinor of a multiple of a normal vector. -/
private theorem norm_conormal_le {v n : Fin 3 → ℝ} {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {M : ℂ × ℂ →L[ℝ] ℍ[ℝ]}
    {K : ℝ} (h : IsCurvePoint v n D M K) (h1 : ∀ a, M (I • a) = imQ v * M a) {L : ℍ[ℝ] → ℝ}
    (hL : ∀ h, L h = ∑ k, ⟪unit k, h⟫ • L (unit k)) {b : ℂ} {w : ℍ[ℝ]}
    (hw : M (1, 0) * w = imQ v * D (M (0, (I * L (M (1, 0)) - L (M (I, 0))) * b))) :
    ‖w‖ ≤ (∑ k, |L (unit k)|) * ‖D (M (0, b))‖ := by
  have hv := h.dotProduct_self
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = I * L (M (1, 0)) - L (M (I, 0)) := ⟨_, rfl⟩
  have h2 : D (M (0, c * b)) =
      (conj c).re • D (M (0, b)) + (conj c).im • (imQ v * D (M (0, b))) := by
    have h3 : ((0 : ℂ), c * b) = c.re • (0, b) + c.im • (I • ((0 : ℂ), b)) := by
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add, Prod.smul_snd, real_smul, smul_eq_mul]
      linear_combination -b * re_add_im c
    rw [h3, map_add, map_smul, map_smul, h1, map_add, map_smul, map_smul, h.apply_imQ_mul]
    simp
  have h3 : ‖c‖ ≤ (∑ k, |L (unit k)|) * ‖M (1, 0)‖ := by
    have h4 := norm_sub_le_sum hv hL (M (1, 0))
    rw [← h1] at h4
    simpa [hc] using h4
  have h4 := congrArg norm hw
  rw [← hc, norm_mul, norm_mul, norm_imQ hv, one_mul, h2, norm_smul_add_smul hv, norm_conj] at h4
  refine le_of_mul_le_mul_left (h4.trans_le ?_) (norm_pos_iff.2 h.apply_one_ne_zero)
  calc _ ≤ (∑ k, |L (unit k)|) * ‖M (1, 0)‖ * ‖D (M (0, b))‖ := by gcongr
    _ = _ := by ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y] {v v' : ℝ → Y → Fin 3 → ℝ}
  {Ω Z : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsCurveSetting he u v Ω σ P B d foot R)
include hS

/-- **Coordinates on a part of the curve** in which a solution is a function. -/
private theorem exists_isCurveChart [MeasurableSpace Y] [BorelSpace Y] {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V : ℝ × Y → ℍ[ℝ]} {g : ℂ → ℂ}
    (hΨ : IsAxisChart he v' K Z Ψ J) (hg : IsNormalFunction he Ψ J V g)
    (hp : ∀ᶠ q in 𝓝 (Ψ 0), q ∈ interior Ω ∧ v q.1 q.2 = v' q.1 q.2 ∧
      (q ∈ Z ↔ σ q.1 q.2 = 0)) : ∃ (ε K' : ℝ) (k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]), 0 < ε ∧ ε ≤ 1 ∧
      IsCurveChart he u v σ P B d foot K' (ball 0 ε) (fun z => Ψ (z, 0)) k k' (curveLead J)
        (curveTurn J) (curveTerm J) ∧
      (∀ x ∈ ball (0 : ℂ × ℂ) ε, σ (Ψ x).1 (Ψ x).2 = 0 ↔ x.2 = 0) ∧
      ∀ z ∈ ball (0 : ℂ) ε, derivMap e σ (Ψ (z, 0)) (V (Ψ (z, 0))) = k z (g z) ∧
        ∀ χ : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => χ p.1 p.2) →
          ‖k' z (planeOperator (curveLead J) (curveTurn J) (curveTerm J)
            (fun x => χ (Ψ (x, 0)).1 (Ψ (x, 0)).2 • g x) z)‖ ≤
              (∑ i, |pathDeriv e χ (Ψ (z, 0)).1 (Ψ (z, 0)).2 (unit i)|) *
                ‖derivMap e σ (Ψ (z, 0)) (V (Ψ (z, 0)))‖ := by
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.eventually_nhds_iff.1 hp
  have hN := hΨ.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball hWo
  obtain ⟨ε₁, hε₁, hεN⟩ := Metric.isOpen_iff.1 hN 0 ⟨mem_ball_self two_pos, h0W⟩
  obtain ⟨ε, hε, hε1, hεε⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ ε₁ :=
    ⟨min 1 ε₁, lt_min one_pos hε₁, min_le_left _ _, min_le_right _ _⟩
  replace hεN := (ball_subset_ball hεε).trans hεN
  have hb {z : ℂ} (hz : z ∈ ball (0 : ℂ) ε) : (z, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) ε := by
    simpa using hz
  have hmd {x : ℂ × ℂ} (hx : x ∈ ball (0 : ℂ × ℂ) 2) :
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ x :=
    (hΨ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have hG : IsComplexChart he v (ball 0 2 ∩ Ψ ⁻¹' W) Ψ J := by
    refine ⟨hN, hΨ.contMDiffOn.mono inter_subset_left, hΨ.contDiffOn.mono inter_subset_left,
      fun x hx a => ?_⟩
    rw [← boxDeriv_eq_mfderiv (hmd hx.1), ← boxDeriv_eq_mfderiv (hmd hx.1),
      ← tangentVector_boxQuaternion (he := he), ← tangentVector_boxQuaternion (he := he),
      leftMul_tangentVector, hΨ.boxQuaternion_apply x hx.1, (hW _ hx.2).2.1]
  have hGK (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) (a : ℂ × ℂ) :
      ‖a‖ ≤ max K 1 * ‖boxQuaternion he Ψ (z, 0) a‖ ∧
        ‖boxQuaternion he Ψ (z, 0) a‖ ≤ max K 1 * ‖a‖ := by
    have h1 := (hεN (hb hz)).1
    have h2 := hΨ.norm_iteratedFDeriv_le _ h1 0 zero_le_two
    rw [norm_iteratedFDeriv_zero] at h2
    exact ⟨(hΨ.norm_le _ h1 a).trans (by gcongr; exact le_max_left K 1),
      (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact h2.trans (le_max_left K 1))⟩
  have h0 (z : ℂ) (hz : z ∈ ball (0 : ℂ) ε) :
      Ψ (z, 0) ∈ interior Ω ∧ σ (Ψ (z, 0)).1 (Ψ (z, 0)).2 = 0 := by
    obtain ⟨h1, h2⟩ := hεN (hb hz)
    exact ⟨(hW _ h2).1, (hW _ h2).2.2.1 ((hΨ.mem_iff _ h1).2 rfl)⟩
  have hF := hG.isSurfaceChart (K := max K 1) isOpen_ball (fun z hz => hεN (hb hz))
    (fun z hz w hw h => congrArg Prod.fst (hΨ.injOn (hεN (hb hz)).1 (hεN (hb hw)).1 h)) hGK
  obtain ⟨k', hk, hk'⟩ := hF.exists_isCurveChart hS.contMDiff_field hS.field_ne_zero hS.contMDiff
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le (le_max_right K 1) h0
  refine ⟨ε, _, _, k', hε, hε1, hk, fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hεN hx
    rw [← (hW _ h2).2.2, hΨ.mem_iff _ h1]
  obtain ⟨hz2, hzW⟩ := hεN (hb hz)
  have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hε1 hz
  have hc := hG.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection (hεN (hb hz)) (hGK z hz)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) h0)
  obtain ⟨a, ha⟩ := hg.exists_eq z hz1
  have h1 : derivMap e σ (Ψ (z, 0)) (V (Ψ (z, 0))) =
      derivMap e σ (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (0, g z)) := by
    rw [← ha]
    exact hc.apply_eq _
  refine ⟨h1, fun χ hχ => ?_⟩
  -- derivatives in the coordinates
  have hFz (a : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => Ψ (x, 0)) z a =
      tangentVector e (Ψ (z, 0)) (boxQuaternion he Ψ (z, 0) (a, 0)) := by
    have h2 := (hmd hz2).hasMFDerivAt.comp z (f := fun x => (x, (0 : ℂ)))
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv (hmd hz2)]
    exact DFunLike.congr_fun h2.mfderiv a
  have hχΨ := hχ.mdifferentiableAt (x := Ψ (z, 0)) (by simp)
  have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x => Ψ (x, 0)) z :=
    (hmd hz2).comp z (f := fun x => (x, (0 : ℂ)))
      (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))).mdifferentiableAt
  have hχz (a : ℂ) : fderiv ℝ (fun x => χ (Ψ (x, 0)).1 (Ψ (x, 0)).2) z a =
      pathDeriv e χ (Ψ (z, 0)).1 (Ψ (z, 0)).2 (boxQuaternion he Ψ (z, 0) (a, 0)) := by
    rw [pathDeriv_eq_mfderiv_apply hχΨ, ← hFz, ← mfderiv_eq_fderiv]
    exact DFunLike.congr_fun (mfderiv_comp z hχΨ hFd) a
  have hJz := hΨ.apply_eq z ((mem_ball_zero_iff.1 hz1).trans one_lt_two)
  rw [h1, planeOperator_smul hJz
    ((hg.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz1)).differentiableAt (by simp))
    (hg.wirtingerBar_eq z hz1) (f := fun x => χ (Ψ (x, 0)).1 (Ψ (x, 0)).2)
    (MDifferentiableAt.comp z (g := fun p : ℝ × Y => χ p.1 p.2) hχΨ hFd).differentiableAt]
  refine norm_conormal_le hc (fun a => ?_) (fun h => pathDeriv_eq_sum _ _ _ h) ?_
  · rw [← hJz, hΨ.boxQuaternion_apply _ hz2, (hW _ hzW).2.1]
  · rw [← hχz, ← hχz]
    exact hk' z hz _ _ (hFz 1)

/-- **Solutions of the linearised equation**, cut off, are normal fields of a curve. -/
theorem IsNormalSolutionOver.exists_isTestField {O : Set Y} {V : ℝ × Y → ℍ[ℝ]}
    (hV : IsNormalSolutionOver he v' Z O V) {χ : ℝ → Y → ℝ} (hχ : IsTestField univ χ)
    (h : ∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → p ∈ interior Ω ∧ p.2 ∈ O ∧
      ∀ᶠ q in 𝓝 p, v q.1 q.2 = v' q.1 q.2 ∧ (q ∈ Z ↔ σ q.1 q.2 = 0)) :
    ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
        foot p ∈ tsupport (fun p : ℝ × Y => χ p.1 p.2) → p ∈ Ω') →
          IsTestField Ω' (spread σ d foot η)) ∧
      ∀ t y, σ t y = 0 → η t y = χ t y • derivMap e σ (t, y) (V (t, y)) ∧
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y ∧
        ‖w t y‖ ≤ (∑ i, |pathDeriv e χ t y (unit i)|) * ‖derivMap e σ (t, y) (V (t, y))‖ := by
  borelize Y
  have hσ := hS.isNormalSection.contMDiff
  obtain ⟨Q, hQc, hQ⟩ : ∃ Q : Set (ℝ × Y), IsCompact Q ∧
      ∀ p, p ∈ Q ↔ p ∈ tsupport (fun p : ℝ × Y => χ p.1 p.2) ∧ σ p.1 p.2 = 0 :=
    ⟨_, hχ.2.1.isCompact.inter_right (isClosed_eq hσ.continuous continuous_const), fun _ => .rfl⟩
  -- coordinates
  have h1 (p : Q) : ∃ K Ψ J g, Ψ 0 = p.1 ∧ IsAxisChart he v' K Z Ψ J ∧
      IsNormalFunction he Ψ J V g := by
    have h2 := (hQ _).1 p.2
    obtain ⟨-, h3, h4⟩ := h _ h2.1 h2.2
    exact hV _ (h4.self_of_nhds.2.2 h2.2) h3
  choose K Ψ J g h0 hΨ hg using h1
  have h1 (p : Q) := exists_isCurveChart hS (hΨ p) (hg p) (by
    have h2 := (hQ _).1 p.2
    obtain ⟨h3, -, h4⟩ := h _ h2.1 h2.2
    rw [h0]
    exact (isOpen_interior.eventually_mem h3).and h4)
  choose ε K' k k' hε hε1 hk hσΨ hkV using h1
  -- a partition of unity
  have hW (p : Q) : IsOpen (Ψ p '' ball 0 (ε p / 2)) :=
    (hΨ p).isBox.isOpen_image isOpen_ball isOpen_ball (ball_subset_ball (by linarith [hε1 p]))
  obtain ⟨s, hs⟩ := hQc.elim_finite_subcover _ hW fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, 0, mem_ball_self (half_pos (hε _)), h0 _⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod (𝓡 3)) hQc.isClosed
    (fun p : s => Ψ p '' ball 0 (ε p / 2)) (fun p => hW p) (by simpa [iUnion_subtype] using hs)
  have hb {p : Q} {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ε p)) :
      (z, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (ε p) ∧ (z, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) 2 := by
    have h2 : (z, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) (ε p) := by simpa using hz
    exact ⟨h2, ball_subset_ball (by linarith [hε1 p]) h2⟩
  have hfW {p : s} {x : ℝ × Y} (hx : f p x ≠ 0) (h2 : σ x.1 x.2 = 0) :
      ∃ z ∈ ball (0 : ℂ) (ε p / 2), Ψ p (z, 0) = x := by
    obtain ⟨y, hy, rfl⟩ := hf p (subset_tsupport _ hx)
    have h3 := (hσΨ p y (ball_subset_ball (half_le_self (hε p).le) hy)).1 h2
    exact ⟨y.1, mem_ball_zero_iff.2 ((norm_fst_le y).trans_lt (mem_ball_zero_iff.1 hy)),
      congrArg (Ψ p) (Prod.ext rfl h3.symm)⟩
  have hF {p : Q} {z : ℂ} (hz : z ∈ ball (0 : ℂ) (ε p)) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun z => Ψ p (z, 0)) z :=
    ((hΨ p).contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hb hz).2)).comp z
      (f := fun z => (z, (0 : ℂ))) (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
  classical
  let r (p : s) (z : ℂ) : ℝ := if z ∈ ball (0 : ℂ) (ε p) then f p (Ψ p (z, 0)) else 0
  have hr0 {p : s} {z : ℂ} (hz : z ∉ closedBall (0 : ℂ) (ε p / 2)) : r p z = 0 := by
    by_contra h2
    obtain ⟨h3, h4⟩ := ite_ne_right_iff.1 h2
    obtain ⟨z', h5, h6⟩ := hfW h4 ((hσΨ p _ (hb h3).1).2 rfl)
    have h7 : z' = z := congrArg Prod.fst
      ((hΨ p).injOn (hb (ball_subset_ball (half_le_self (hε p).le) h5)).2 (hb h3).2 h6)
    exact hz (ball_subset_closedBall (h7 ▸ h5))
  have hr (p : s) : IsPlaneTest (ball (0 : ℂ) (ε p)) (r p) := by
    have h2 : tsupport (r p) ⊆ closedBall 0 (ε p / 2) :=
      closure_minimal (fun z hz => by_contra fun h3 => hz (hr0 h3)) isClosed_closedBall
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, .intro (isCompact_closedBall 0 (ε p / 2))
      fun z => hr0, h2.trans (closedBall_subset_ball (half_lt_self (hε p)))⟩
    by_cases hz : z ∈ ball (0 : ℂ) (ε p)
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (f := fun z => f p (Ψ p (z, 0)))
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun x hx => if_pos hx)
      exact ((f p).contMDiff.contMDiffAt.comp z (hF hz)).contDiffAt
    · refine contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
        (isClosed_closedBall.isOpen_compl.mem_nhds fun h2 => hz ?_) fun x => hr0)
      exact closedBall_subset_ball (half_lt_self (hε p)) h2
  obtain ⟨η, w, h1, h2, h3, h4, h5, h6, h7⟩ := exists_normalField_of_charts
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero) hS.contMDiff
    (fun _ => isOpen_ball) (fun p : s => hk p) (fun p z hz => (hσΨ p (z, 0) (hb hz).1).2 rfl)
    (X := fun t y => χ t y • derivMap e σ (t, y) (V (t, y))) (χ := fun p t y => f p (t, y)) hr
    (fun p z hz => (if_pos hz).symm) (fun p t y h2 h3 => by
      by_contra h4
      obtain ⟨z, hz, h5⟩ := hfW h4 h2
      exact h3 ⟨z, ball_subset_ball (half_le_self (hε p).le) hz, h5⟩)
    (fun t y h2 h3 => f.sum_eq_one ((hQ _).2 ⟨subset_tsupport (fun p : ℝ × Y => χ p.1 p.2)
      (show χ t y ≠ 0 from fun h4 => h3 (by simp only [h4, zero_smul])), h2⟩))
    (g := fun p z => χ (Ψ p (z, 0)).1 (Ψ p (z, 0)).2 • g p z) (fun p z hz => by
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => χ (Ψ p (z, 0)).1 (Ψ p (z, 0)).2) z :=
        ContMDiffAt.comp z (g := fun p : ℝ × Y => χ p.1 p.2) hχ.1.contMDiffAt (hF hz)
      exact (h2.contDiffAt.smul ((hg p).contDiffOn.contDiffAt
        (isOpen_ball.mem_nhds (ball_subset_ball (hε1 p) hz)))).contDiffWithinAt)
    (fun p z hz => by rw [map_smul, ← (hkV p z hz).1])
  refine ⟨η, w, h1, h3, h2, fun Ω' hΩ' => h7 Ω' fun p hp hpj => hΩ' p hp ?_, fun t y h8 =>
    ⟨(h4 t y h8).1, (h4 t y h8).2, ?_⟩⟩
  · obtain ⟨i, z, hz, h8⟩ := hpj
    have hzi := (hr i).tsupport_subset (tsupport_smul_subset_left _ _ hz)
    rw [← h8]
    refine mem_closure_of_frequently_of_tendsto ((mem_closure_iff_frequently.1 hz).mono
      fun x hx (h9 : χ (Ψ i (x, 0)).1 (Ψ i (x, 0)).2 = 0) => hx ?_) (hF hzi).continuousAt.tendsto
    simp only [h9, zero_smul, smul_zero]
  · by_cases h9 : ∃ p : s, (t, y) ∈ (fun z => Ψ p (z, 0)) '' ball 0 (ε p)
    · obtain ⟨p, z, hz, h10⟩ := h9
      have h11 := (hkV p z hz).2 χ hχ.1
      rw [← h5 p z hz] at h11
      simpa only [h10] using h11
    · rw [h6 t y h8 fun p hp => h9 ⟨p, image_mono
        ((tsupport_smul_subset_left _ _).trans (hr p).tsupport_subset) hp⟩, norm_zero]
      positivity

end SeibergWitten.MovingPath
