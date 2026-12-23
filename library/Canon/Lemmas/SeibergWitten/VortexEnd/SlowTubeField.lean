/-
Slow fields along the sheets of a curve in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowValue
import Canon.Lemmas.SeibergWitten.VortexEnd.SobolevWindow
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate
import Canon.Lemmas.SeibergWitten.VortexSurface.Norms
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowPart

/-!
# Slow fields along the sheets

In a tube about a periodic orbit, a test field that is slow along the sheets of a holomorphic curve
is a pair of functions of the flat coordinates. The slow values of the linearised Seiberg-Witten
equations bound the derivatives of these functions along the sheets.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.continuousAt_tube`: the planes along the sheets are continuous.
* `SeibergWitten.VortexEnd.exists_isEndField_of_slow`: slow fields in flat coordinates.
* `SeibergWitten.VortexEnd.IsSheets.exists_density_le`: the derivatives of the two functions.
* `SeibergWitten.VortexEnd.IsSheets.isCompactPath_slowValue`: slow values are continuous.
-/

open Complex Filter Manifold MeasureTheory MonopoleFloer Polynomial FurtherProofs.MonopoleKnot
open SeibergWitten.VortexLine SeibergWitten.VortexSurface SeibergWitten.LargeField Topology
open scoped ComplexConjugate ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {ν ς S d s ρ K τ φ : ℝ} {p : ℝ × ℂ} {m : ℕ} {a : Fin m → ℂ → ℂ} {V : ℝ → Y → SpinorPair}
  {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- Continuity near a point of a tube. -/
theorem continuousAt_path {W : Type*} [TopologicalSpace W] {F : ℝ → Y → W}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (hp : ‖p.2‖ < T.radius)
    (hF : ContinuousAt (fun q : ℝ × ℝ × ℂ => F q.1 (T q.2)) (s, p)) :
    ContinuousAt (fun q : ℝ × Y => F q.1 q.2) (s, T p) := by
  obtain ⟨Φ, h1, h2⟩ := LinearTube.isLocalDiffeomorphAt he hp
  have h3 : T p ∈ Φ.target := h2 h1 ▸ Φ.map_source h1
  have h4 : ContinuousAt Φ.invFun (T p) :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h3)).continuousAt
  have h5 : Φ.invFun (T p) = p := by
    rw [h2 h1]
    exact Φ.left_inv h1
  have h6 : ContinuousAt (fun q : ℝ × Y => (q.1, Φ.invFun q.2)) (s, T p) :=
    continuousAt_fst.prodMk (h4.comp (f := Prod.snd) continuousAt_snd)
  rw [← h5] at hF
  refine (ContinuousAt.comp (f := fun q : ℝ × Y => (q.1, Φ.invFun q.2)) hF h6).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (Φ.open_target.mem_nhds h3)] with q hq
  exact congrArg (F q.1) ((h2 (Φ.map_target hq)).trans (Φ.right_inv hq))

/-- Continuous functions with the support of a test field in a tube. -/
theorem isCompactPath_of_tube {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (hd : d ≤ T.radius) {V : ℝ → Y → W}
    (hV : IsTestField {q | S < ς * q.1 ∧ q.2 ∈ T.image d} V) {F : ℝ → Y → W'}
    (h0 : ∀ s y, V s y = 0 → F s y = 0) (hF : ∀ s p, S < ς * s → ‖p.2‖ < d →
      ContinuousAt (fun q : ℝ × ℝ × ℂ => F q.1 (T q.2)) (s, p)) : IsCompactPath F := by
  refine ⟨continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_, hV.2.1.mono fun q hq hq' =>
    hq (h0 q.1 q.2 hq')⟩
  by_cases h : (s, y) ∈ tsupport fun q : ℝ × Y => V q.1 q.2
  · obtain ⟨h1, p, hp, rfl⟩ := hV.2.2 h
    exact continuousAt_path he (lt_of_lt_of_le hp hd) (hF s p h1 hp)
  · refine (continuousAt_const (y := (0 : W'))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with q hq using (h0 _ _ hq).symm

/-- The slopes at the other end of the line. -/
theorem sheetSlope_comp_mul (ς : ℝ) (b z : ℂ) : sheetSlope ρ (fun i b => a i (ς * b)) b z =
    ς * sheetSlope ρ a (ς * b) z := by
  have h (i : Fin m) : deriv (fun b => a i (ς * b)) b = ς * deriv (a i) (ς * b) := by
    simpa using deriv_comp_mul_left (ς : ℂ) (a i) b
  rw [sheetSlope, sheetSlope, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, mul_left_comm]
  rfl

/-- The planes along the sheets and the distance to the sheets are continuous in a tube. -/
theorem IsSheets.continuousAt_tube (ha : IsSheets τ φ S a) (hρ : 0 < ρ) (hs : S < ς * s) :
    ContinuousAt (fun q : ℝ × ℝ × ℂ => tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2) (s, p) ∧
      ContinuousAt (fun q : ℝ × ℝ × ℂ =>
        sheetDistance ρ a (ς * ⟨q.1, q.2.1⟩) (exp (-(ν * q.2.1 * I)) * q.2.2)) (s, p) := by
  have s1 := ha.contDiffOn_sheetSlope hρ
  have s2 := (ha.contDiffOn_sheetDistance hρ).1
  set j : ℝ × ℝ × ℂ → ℂ × ℂ := fun q => (ς * ⟨q.1, q.2.1⟩, exp (-(ν * q.2.1 * I)) * q.2.2) with hj
  have h1 : Continuous j := by
    have h2 : Continuous fun q : ℝ × ℝ × ℂ => (⟨q.1, q.2.1⟩ : ℂ) :=
      equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ =>
        (q.1, q.2.1))
    fun_prop
  have h2 : {q : ℂ × ℂ | S < q.1.re} ∈ 𝓝 (j (s, p)) := (isOpen_end S).mem_nhds (by simpa [hj])
  refine ⟨?_, (s2.continuousOn.continuousAt h2).comp h1.continuousAt⟩
  have h3 := (s1.continuousOn.continuousAt h2).comp h1.continuousAt
  have h4 : Continuous slopePlane := by
    have h5 : Continuous fun w : ℂ => (1 + ‖w‖ ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun w => by positivity
    refine h5.smul (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  simp only [tubePlane, sheetSlope_comp_mul]
  exact h4.continuousAt.comp (ContinuousAt.mul (by fun_prop) (continuousAt_const.mul h3))

/-- **Slow fields along the sheets** in flat coordinates. -/
theorem exists_isEndField_of_slow (hT : T.IsAdapted he u v b₀) (hς : ς = 1 ∨ ς = -1)
    (hd : d ≤ T.radius) {n : ℝ → Y → Fin 3 → ℝ} {V : ℝ → Y → SpinorPair}
    (hn : ∀ s p, S < ς * s → ‖p.2‖ < d →
      n s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p)
    (hV : IsTestField {q | S < ς * q.1 ∧ q.2 ∈ T.image d} V)
    (hslow : ∀ t y, slowPart (v y) (n t y) (direction he u y) (V t y) = V t y) :
    ∃ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)) (d' : ℝ), d' < d ∧
      IsEndField T.period (ς * ν * T.period) S 1 0 x ∧
      IsEndField T.period (ς * ν * T.period) S 0 1 y ∧
      (∀ b z, d' ≤ ‖z‖ → x b z = 0 ∧ y b z = 0) ∧ (∀ b z, S < b.re →
        y b z 0 = -(conj (sheetSlope ρ a b z) * x b z 0) ∧ y b z 1 = 0) ∧
      ∀ s p, ‖p.2‖ < T.radius → V s (T p) =
        tubeField ν 0 1 (fun b => x (ς * b)) (fun b z => (ς : ℂ) • y (ς * b) z) s p := by
  obtain ⟨x, y, d₁, hd₁, h0, hx, hy, hxy, hF⟩ := exists_isEndField (k := 0) (m := 0) (ν := ν) he hς
    one_pos hd (by simp) hV.1 hV.2.1 hV.2.2
  obtain ⟨S', R, d', hS', hd', h1⟩ := exists_support he hd hV.2.1 hV.2.2
  have hς2 : (ς : ℂ) * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hς1 : ‖(ς : ℂ)‖ = 1 := by rcases hς with rfl | rfl <;> simp
  have h2 (b z : ℂ) : flatPoint ν 1 (ς * b.re) (ς * b.im, exp (ν * (ς * b.im : ℝ) * I) * z) =
      (ς * b, z) := by
    refine Prod.ext (Complex.ext (by simp [flatPoint]) (by simp [flatPoint])) ?_
    simp only [flatPoint, ofReal_one, one_mul, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
  have h3 (b z : ℂ) : ‖exp (ν * (ς * b.im : ℝ) * I) * z‖ = ‖z‖ := by
    rw [norm_mul, ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
  have h4 (b z : ℂ) (hz : ‖z‖ < T.radius)
      (h : V (ς * b.re) (T (ς * b.im, exp (ν * (ς * b.im : ℝ) * I) * z)) = 0) :
      x b z = 0 ∧ y b z = 0 := by
    have h5 := congrArg (‖·‖ ^ 2) ((hF _ _ (by rwa [h3])).symm.trans h)
    simp only [norm_tubeField_sq, h2, ← mul_assoc, hς2, one_mul, norm_smul, hς1, norm_zero] at h5
    have h6 : ‖x b z‖ = 0 ∧ ‖y b z‖ = 0 := by
      constructor <;> nlinarith [sq_nonneg ‖x b z‖, sq_nonneg ‖y b z‖]
    exact ⟨norm_eq_zero.1 h6.1, norm_eq_zero.1 h6.2⟩
  have h5 (b z : ℂ) (hz : d' ≤ ‖z‖) : x b z = 0 ∧ y b z = 0 := by
    by_cases h6 : ‖z‖ < T.radius
    · refine h4 b z h6 (h1 _ _ (.inr (.inr fun h7 => ?_)))
      have h8 := (T.apply_mem_image (by rwa [h3]) (hd'.le.trans hd)).1 h7
      rw [h3] at h8
      exact not_le.2 h8 hz
    · exact hxy b z (by linarith)
  refine ⟨x, y, d', hd', by simpa using hx, by simpa using hy, h5, fun b z hb => ?_, hF⟩
  by_cases hz : d' ≤ ‖z‖
  · simp [h5 b z hz]
  · set p : ℝ × ℂ := (ς * b.im, exp (ν * (ς * b.im : ℝ) * I) * z) with hp
    have h6 : ‖p.2‖ < d := (h3 b z).trans_lt ((not_le.1 hz).trans hd')
    have h7 : S < ς * (ς * b.re) := by
      have h8 : ς * ς = 1 := by exact_mod_cast hς2
      rwa [← mul_assoc, h8, one_mul]
    have h8 := hslow (ς * b.re) (T p)
    have h9 : flatPoint ν 1 (ς * b.re) p = (ς * b, z) := h2 b z
    have h10 : (⟨ς * b.re, p.1⟩ : ℂ) = ς * b ∧ exp (-(ν * p.1 * I)) * p.2 = z := by
      have := congrArg Prod.fst h9
      have h11 := congrArg Prod.snd h9
      simp only [flatPoint, ofReal_one, one_mul] at this h11
      exact ⟨this, h11⟩
    rw [hT.field_eq p (h6.trans_le hd), hT.direction_eq p (h6.trans_le hd), hn _ _ h7 h6,
      hF _ _ (h6.trans_le hd), tubePlane, tubeField, h9, h10.1, h10.2, sheetSlope_comp_mul] at h8
    obtain ⟨h11, h12⟩ := eq_of_slowPart h8
    have hE : conj (exp (ν * p.1 * I)) * exp (ν * p.1 * I) = 1 := by
      rw [conj_mul', ← ofReal_mul, norm_exp_ofReal_mul_I]
      simp
    simp [← mul_assoc, hς2] at h11 h12
    refine ⟨?_, h12.resolve_left fun h => by simp [h] at hς2⟩
    linear_combination ς * h11 - y b z 0 * hς2 -
      conj (sheetSlope ρ a b z) * x b z 0 * (ς * ς * hE + hς2)

/-- The derivatives of a function at the other end of the line. -/
theorem fderiv_comp_reflect {g : ℂ × ℂ → ℂ} {c : ℂ × ℂ} (hg : DifferentiableAt ℝ g (ς * c.1, c.2)) :
    DifferentiableAt ℝ (fun c : ℂ × ℂ => g (ς * c.1, c.2)) c ∧
      ∀ v, fderiv ℝ (fun c : ℂ × ℂ => g (ς * c.1, c.2)) c v =
        fderiv ℝ g (ς * c.1, c.2) (ς * v.1, v.2) := by
  have h1 : HasFDerivAt (fun c : ℂ × ℂ => ((ς * c.1, c.2) : ℂ × ℂ))
      (((ς : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) c :=
    (hasFDerivAt_fst.const_mul (ς : ℂ)).prodMk hasFDerivAt_snd
  have h2 := hg.hasFDerivAt.comp c h1
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L v) h2.fderiv

/-- The derivatives along the sheets of a slow field in a tube. -/
theorem norm_density_le (hT : T.IsAdapted he u v b₀)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hν : ∀ t, T.rotation t = ν)
    (hμ : ∀ t, T.shear t = 0) (hς : ς = 1 ∨ ς = -1) (hp : ‖p.2‖ < T.radius) (hs : S < ς * s)
    (hx : ContDiff ℝ ∞ fun c : ℂ × ℂ => x c.1 c.2) (hy : ContDiff ℝ ∞ fun c : ℂ × ℂ => y c.1 c.2)
    (hxy : ∀ b z, S < b.re → y b z 0 = -(conj (sheetSlope ρ a b z) * x b z 0) ∧ y b z 1 = 0)
    (hV : ∀ s p, ‖p.2‖ < T.radius →
      V s (T p) = tubeField ν 0 1 (fun b => x (ς * b)) (fun b z => (ς : ℂ) • y (ς * b) z) s p)
    (hσ : DifferentiableAt ℝ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2)
      (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2))
    (hσ1 : ‖sheetSlope ρ a (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2‖ ≤ 1)
    (hK : ‖fderiv ℝ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2)
      (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ≤ K) (i : Fin 2) :
    ‖alongDeriv (fun q => sheetSlope ρ a q.1 q.2) (fun c => x c.1 c.2 i) 1
        (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) +
        I * alongDeriv (fun q => sheetSlope ρ a q.1 q.2) (fun c => x c.1 c.2 i) I
          (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ≤
      2 * ‖slowValue ![1, 0, 0] (tubePlane ρ (fun i b => a i (ς * b)) ν s p) ![-1, 0, 0]
        (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V s (T p))‖ +
        (2 * K + |ν|) * ‖V s (T p)‖ ∧
    ‖fibreDeriv (fun c => x c.1 c.2 i) (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ≤
      ‖VortexSurface.pathDeriv e V s (T p) (unit 2)‖ +
        ‖VortexSurface.pathDeriv e V s (T p) (unit 3)‖ := by
  have hς2 : (ς : ℂ) * ς = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hς1 : ‖(ς : ℂ)‖ = 1 := by rcases hς with rfl | rfl <;> simp
  have hV' : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), V q.1 (T q.2) =
      tubeField ν 0 1 (fun b => x (ς * b)) (fun b z => (ς : ℂ) • y (ς * b) z) q.1 q.2 := by
    have h1 : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ := by fun_prop
    filter_upwards [h1.continuousAt.eventually_lt_const (show ‖(s, p).2.2‖ < T.radius from hp)]
      with q hq using hV q.1 q.2 hq
  have h1 {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ fun c : ℂ × ℂ => x c.1 c.2) :
      ContDiff ℝ ∞ fun c : ℂ × ℂ => x (ς * c.1) c.2 :=
    hx.comp (f := fun c : ℂ × ℂ => (ς * c.1, c.2))
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have hx' := (h1 hx).differentiable (by simp) (flatPoint ν 1 s p)
  have hy' := ((h1 hy).const_smul (ς : ℂ)).differentiable (by simp) (flatPoint ν 1 s p)
  have hxi : DifferentiableAt ℝ (fun c : ℂ × ℂ => x c.1 c.2 i)
      (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).differentiableAt.comp _
      (hx.differentiable (by simp) _)
  obtain ⟨-, h2⟩ := fderiv_comp_reflect (c := flatPoint ν 1 s p) hxi
  obtain ⟨h3, h4⟩ := fderiv_comp_reflect (c := flatPoint ν 1 s p) hσ
  have hre : (flatPoint ν 1 s p).1.re = s := rfl
  set c := flatPoint ν 1 s p with hc
  constructor
  · have h5 := norm_alongDeriv_le_slowValue (σ := fun c => ς * sheetSlope ρ a (ς * c.1) c.2)
      (K := K) hT hn hν hμ hp hV' hx' hy' (h3.const_mul (ς : ℂ)) (by rwa [norm_mul, hς1, one_mul])
      ?_ ?_ i
    · have h6 (v : ℂ) : alongDeriv (fun c => ς * sheetSlope ρ a (ς * c.1) c.2)
          (fun c => x (ς * c.1) c.2 i) v c = ς * alongDeriv (fun q => sheetSlope ρ a q.1 q.2)
            (fun c => x c.1 c.2 i) v (ς * c.1, c.2) := by
        have h7 : ((ς * v, v * (ς * sheetSlope ρ a (ς * c.1) c.2)) : ℂ × ℂ) =
            ς • (v, v * sheetSlope ρ a (ς * c.1) c.2) :=
          Prod.ext (by simp) (by simp; ring)
        rw [alongDeriv, h2, alongDeriv, h7, map_smul, real_smul]
      rw [h6, h6, mul_left_comm, ← mul_add, norm_mul, hς1, one_mul] at h5
      have h7 : tubePlane ρ (fun i b => a i (ς * b)) ν s p =
          slopePlane (exp (ν * p.1 * I) * (ς * sheetSlope ρ a (ς * c.1) c.2)) := by
        rw [tubePlane, sheetSlope_comp_mul, hc, flatPoint, ofReal_one, one_mul]
      rw [h7]
      exact h5
    · refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hK) fun v => ?_
      rw [(h3.hasFDerivAt.const_mul (ς : ℂ)).fderiv]
      change ‖(ς : ℂ) * fderiv ℝ (fun c : ℂ × ℂ => sheetSlope ρ a (ς * c.1) c.2) c v‖ ≤ _
      rw [h4, norm_mul, hς1, one_mul]
      refine (ContinuousLinearMap.le_of_opNorm_le _ hK _).trans_eq ?_
      rw [Prod.norm_def, Prod.norm_def, norm_mul, hς1, one_mul]
    · have h6 : Continuous fun c : ℂ × ℂ => ς * c.1.re := by fun_prop
      filter_upwards [h6.continuousAt.eventually_const_lt (show S < ς * c.1.re from hs)] with c hc
      obtain ⟨h7, h8⟩ := hxy (ς * c.1) c.2 (by simpa using hc)
      constructor
      · simp [h7]
        ring
      · simp [h8]
  · have h5 := norm_fibreDeriv_le_pathDeriv he hp hV' hx' hy' i
    refine le_trans (le_of_eq ?_) h5
    congr 1
    ext1 w
    simp only [fibreDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [h2, mul_zero]

private theorem sq_add_le {P Q x u v M a b r : ℝ} (hP : 0 ≤ P) (h1 : P ≤ 2 * u + M * v)
    (hQ : 0 ≤ Q) (h2 : Q ≤ a + b) (hx : 0 ≤ x) (h3 : x ≤ v) (h4 : a ^ 2 + b ^ 2 ≤ r) :
    P ^ 2 + Q ^ 2 + x ^ 2 ≤ 8 * u ^ 2 + 2 * r + (2 * M ^ 2 + 1) * v ^ 2 := by
  have h5 := pow_le_pow_left₀ hP h1 2
  have h6 := pow_le_pow_left₀ hQ h2 2
  have h7 := pow_le_pow_left₀ hx h3 2
  nlinarith [sq_nonneg (2 * u - M * v), sq_nonneg (a - b)]

/-- **Slow fields along the sheets**, as two functions of the flat coordinates. -/
theorem IsSheets.exists_density_le (ha : IsSheets T.period (ς * ν * T.period) S a)
    (hT : T.IsAdapted he u v b₀) (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hς : ς = 1 ∨ ς = -1) (hd : d ≤ T.radius)
    (hρ : 0 < ρ) (hK : ∀ q : ℂ × ℂ, S < q.1.re → ‖sheetSlope ρ a q.1 q.2‖ ≤ 1 ∧
      ‖fderiv ℝ (fun q : ℂ × ℂ => sheetSlope ρ a q.1 q.2) q‖ ≤ K)
    {n : ℝ → Y → Fin 3 → ℝ} {w : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
    (hn : ∀ s p, S < ς * s → ‖p.2‖ < d → n s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p ∧
      w s (T p) = sheetDistance ρ a (ς * ⟨s, p.1⟩) (exp (-(ν * p.1 * I)) * p.2))
    (hV : IsTestField {q | S < ς * q.1 ∧ q.2 ∈ T.image d} V)
    (hslow : ∀ t y, slowPart (v y) (n t y) (direction he u y) (V t y) = V t y) :
    ∃ (f : Fin 2 → ℂ × ℂ → ℂ) (c : Fin 2 → ℂ) (d' : ℝ), d' < T.radius ∧
      (∀ i, ContDiff ℝ ∞ (f i) ∧ HasEndSupport S (f i) ∧ ‖c i‖ = 1 ∧
        (∀ b z, f i (b + T.period * I, exp (-((ς * ν * T.period : ℝ) * I)) * z) =
          c i * f i (b, z)) ∧ ∀ b z, d' ≤ ‖z‖ → f i =ᶠ[𝓝 (b, z)] 0) ∧
      ∀ s p, ‖p.2‖ < T.radius →
        ‖V s (T p)‖ ^ 2 ≤
          2 * ∑ i, ‖f i (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ^ 2 ∧
        ∀ i, slowDensity (fun q => sheetSlope ρ a q.1 q.2) (fun q => sheetDistance ρ a q.1 q.2)
            (f i) (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) ≤
          8 * ‖slowValue (v (T p)) (n s (T p)) (direction he u (T p))
            (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V s (T p))‖ ^ 2 +
            2 * (∑ j, ‖w s (T p) • VortexSurface.pathDeriv e V s (T p) (unit j)‖ ^ 2) +
              (2 * (2 * K + |ν|) ^ 2 + 1) * ‖V s (T p)‖ ^ 2 ∧
          acrossDensity ρ (f i) (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) ≤
            2 * (∑ j, ‖VortexSurface.pathDeriv e V s (T p) (unit j)‖ ^ 2) +
              ρ ^ 2 * ‖V s (T p)‖ ^ 2 := by
  have s1 := ha.contDiffOn_sheetSlope hρ
  have s2 := (ha.contDiffOn_sheetDistance hρ).1
  obtain ⟨x, y, d', hd', hx, hy, h0, hxy, hF⟩ := exists_isEndField_of_slow hT hς hd
    (fun s p hs hp => (hn s p hs hp).1) hV hslow
  have hς1 : ‖(ς : ℂ)‖ = 1 := by rcases hς with rfl | rfl <;> simp
  obtain ⟨d₂, hd₂, hd₂'⟩ := exists_between hd'
  set f : Fin 2 → ℂ × ℂ → ℂ := fun i q => x q.1 q.2 i with hf
  have f2 (i : Fin 2) : HasEndSupport S (f i) := hx.hasEndSupport.of_eventuallyEq fun p hp => by
    simp [hf, show x p.1 p.2 = 0 from hp.self_of_nhds]
  have f5 (i : Fin 2) (b z : ℂ) (hz : d₂ ≤ ‖z‖) : f i =ᶠ[𝓝 (b, z)] 0 := by
    have h3 : Continuous fun q : ℂ × ℂ => ‖q.2‖ := by fun_prop
    filter_upwards [(h3.continuousAt (x := (b, z))).eventually_const_lt (hd₂.trans_le hz)] with q hq
    simp [hf, (h0 q.1 q.2 (le_of_lt hq)).1]
  refine ⟨f, ![exp (-((1 : ℤ) * (ς * ν * T.period : ℝ) * I)),
    exp (-((0 : ℤ) * (ς * ν * T.period : ℝ) * I))], d₂, hd₂'.trans_le hd, fun i =>
      ⟨contDiff_component hx.contDiff i, f2 i, ?_, fun b z => ?_, f5 i⟩,
    fun s p hp => ⟨?_, fun i => ?_⟩⟩
  · have h3 (k : ℤ) (φ : ℝ) : ‖exp (-(k * φ * I))‖ = 1 := by
      rw [← ofReal_intCast, ← ofReal_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
    fin_cases i <;> exact h3 _ _
  · fin_cases i
    · exact (hx.component_apply_add b z).1
    · exact (hx.component_apply_add b z).2
  · rw [hF s p hp, norm_tubeField_sq, norm_smul, hς1, one_mul, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    by_cases hs : S < (ς * (flatPoint ν 1 s p).1).re
    · obtain ⟨h3, h4⟩ := hxy _ (flatPoint ν 1 s p).2 hs
      rw [h3, h4, norm_neg, norm_mul, RCLike.norm_conj, norm_zero]
      have h5 := (hK (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) hs).1
      have h6 := mul_le_of_le_one_left (norm_nonneg
        (x (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2 0)) h5
      have h7 := pow_le_pow_left₀ (by positivity) h6 2
      nlinarith [sq_nonneg ‖x (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2 1‖]
    · have h3 : y (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2 = 0 :=
        (hy.hasEndSupport.eventuallyEq (p := (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2))
          hs).self_of_nhds
      rw [h3]
      simp only [PiLp.zero_apply, norm_zero]
      nlinarith [sq_nonneg ‖x (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2 1‖,
        sq_nonneg ‖x (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2 0‖]
  · by_cases h3 : S < ς * s ∧ ‖p.2‖ < d
    · have hre : S < (ς * (flatPoint ν 1 s p).1).re := by simpa [flatPoint] using h3.1
      obtain ⟨b1, b2⟩ := hK (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2) hre
      obtain ⟨h4, h5⟩ := norm_density_le hT hdir (fun t => (hν t).1) (fun t => (hν t).2) hς hp h3.1
        hx.contDiff hy.contDiff hxy hF ((s1.contDiffAt ((isOpen_end S).mem_nhds
          (x := (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)) hre)).differentiableAt
            (by simp)) b1 b2 i
      have h6 : sheetDistance ρ a (ς * (flatPoint ν 1 s p).1) (flatPoint ν 1 s p).2 =
          w s (T p) := by
        rw [(hn _ _ h3.1 h3.2).2, flatPoint, ofReal_one, one_mul]
      have h7 : 0 ≤ w s (T p) := h6 ▸ inv_nonneg.2 (Real.sqrt_nonneg _)
      have h8 : ‖f i (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)‖ ≤ ‖V s (T p)‖ := by
        refine (PiLp.norm_apply_le _ i).trans (le_of_sq_le_sq ?_ (norm_nonneg _))
        rw [hF s p hp, norm_tubeField_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
      rw [hT.field_eq _ hp, hT.direction_eq _ hp, (hn _ _ h3.1 h3.2).1, slowDensity, acrossDensity]
      have h9 (g : Fin 4 → SpinorPair) : ‖g 2‖ ^ 2 + ‖g 3‖ ^ 2 ≤ ∑ j, ‖g j‖ ^ 2 := by
        rw [Fin.sum_univ_four]
        nlinarith [sq_nonneg ‖g 0‖, sq_nonneg ‖g 1‖]
      constructor
      · refine sq_add_le (norm_nonneg _) h4 (mul_nonneg (h6 ▸ h7) (norm_nonneg _)) ?_
          (norm_nonneg _) h8 (h9 fun j => w s (T p) • VortexSurface.pathDeriv e V s (T p) (unit j))
        rw [h6, norm_smul, norm_smul, Real.norm_of_nonneg h7, ← mul_add]
        exact mul_le_mul_of_nonneg_left h5 h7
      · have h10 := sq_add_le (P := 0) (u := 0) (v := 0) (M := 0) (x := 0) le_rfl (by simp)
          (norm_nonneg _) h5 le_rfl le_rfl (h9 fun j =>
            VortexSurface.pathDeriv e V s (T p) (unit j))
        have h11 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h8 2) (sq_nonneg ρ)
        rw [mul_pow]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          zero_add] at h10
        exact add_le_add h10 h11
    · have h4 : f i =ᶠ[𝓝 (ς * (flatPoint ν 1 s p).1, (flatPoint ν 1 s p).2)] 0 := by
        by_cases h4 : S < ς * s
        · refine f5 i _ _ (hd₂'.le.trans ((not_lt.1 fun h5 => h3 ⟨h4, h5⟩).trans_eq ?_))
          rw [flatPoint, ofReal_one, one_mul, norm_mul, ← neg_mul, ← neg_mul, ← ofReal_neg,
            ← ofReal_mul, norm_exp_ofReal_mul_I, one_mul]
        · exact (f2 i).eventuallyEq (by simpa [flatPoint] using h4)
      simp only [slowDensity, acrossDensity, alongDeriv, h4.fderiv_eq, fibreDeriv_eq_zero h4,
        h4.self_of_nhds]
      constructor <;> simp <;> positivity

/-- Slow values and weighted derivatives of a test field are continuous. -/
theorem IsSheets.isCompactPath_slowValue (ha : IsSheets T.period (ς * ν * T.period) S a)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hT : T.IsAdapted he u v b₀) (hd : d ≤ T.radius) (hρ : 0 < ρ)
    {n : ℝ → Y → Fin 3 → ℝ} {w : ℝ → Y → ℝ} {V : ℝ → Y → SpinorPair}
    (hn : ∀ s p, S < ς * s → ‖p.2‖ < d → n s (T p) = tubePlane ρ (fun i b => a i (ς * b)) ν s p ∧
      w s (T p) = sheetDistance ρ a (ς * ⟨s, p.1⟩) (exp (-(ν * p.1 * I)) * p.2))
    (hV : IsTestField {q | S < ς * q.1 ∧ q.2 ∈ T.image d} V) :
    IsCompactPath (fun t y => slowValue (v y) (n t y) (direction he u y)
      (pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V t y)) ∧
      ∀ j, IsCompactPath fun t y => w t y • VortexSurface.pathDeriv e V t y (unit j) := by
  have hL := IsTestField.pathHessian (he := he) hu hu0 (A := fun _ _ => 0) (φ := fun _ _ => 0)
    contMDiff_const contMDiff_const hV 1
  have hreg (s : ℝ) (p : ℝ × ℂ) (hs : S < ς * s) (hp : ‖p.2‖ < d) :
      ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), S < ς * q.1 ∧ ‖q.2.2‖ < d := by
    have h3 : Continuous fun q : ℝ × ℝ × ℂ => ς * q.1 := by fun_prop
    have h4 : Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ := by fun_prop
    exact ((h3.continuousAt (x := (s, p))).eventually_const_lt hs).and
      ((h4.continuousAt (x := (s, p))).eventually_lt_const hp)
  have hTc {F : ℝ → Y → SpinorPair} (hF : Continuous fun q : ℝ × Y => F q.1 q.2) (s : ℝ)
      {p : ℝ × ℂ} (hp : ‖p.2‖ < d) : ContinuousAt (fun q : ℝ × ℝ × ℂ => F q.1 (T q.2)) (s, p) :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ × ℂ => (q.1, T q.2)) hF.continuousAt
      (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) ((T.contMDiffOn.contMDiffAt
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hp.trans_le hd))).continuousAt)
          continuousAt_snd))
  refine ⟨isCompactPath_of_tube he hd hL (fun s y h => ?_) fun s p hs hp => ?_, fun j =>
    isCompactPath_of_tube he hd (hV.pathDeriv he (unit j)) (fun s y h => by rw [h, smul_zero])
      fun s p hs hp => ?_⟩
  · rw [h]
    exact (isLinearMap_slowValue ..).map_zero
  · refine (ContinuousAt.comp (f := fun q : ℝ × ℝ × ℂ =>
      (tubePlane ρ (fun i b => a i (ς * b)) ν q.1 q.2,
        pathHessian he u 1 (fun _ _ => 0) (fun _ _ => 0) V q.1 (T q.2)))
      (continuous_slowValue (v := fun _ => ![1, 0, 0]) (n := fun _ => ![-1, 0, 0])
        continuous_const continuous_fst continuous_const continuous_snd).continuousAt
        ((ha.continuousAt_tube hρ hs).1.prodMk (hTc hL.1.continuous s hp))).congr ?_
    filter_upwards [hreg s p hs hp] with q hq
    rw [hT.field_eq _ (hq.2.trans_le hd), hT.direction_eq _ (hq.2.trans_le hd),
      (hn _ _ hq.1 hq.2).1]
    rfl
  · refine ((ha.continuousAt_tube (ν := ν) hρ hs).2.smul
      (hTc (F := fun t y => VortexSurface.pathDeriv e V t y (unit j))
        (hV.pathDeriv he (unit j)).1.continuous s hp)).congr ?_
    filter_upwards [hreg s p hs hp] with q hq
    rw [(hn _ _ hq.1 hq.2).2]
    rfl

end SeibergWitten.VortexEnd
