/-
The normal vectors of framed tangles of the plane.
-/
import Canon.Lemmas.PlaneTangle.Movie
import Canon.Lemmas.PlaneTangle.Sides
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The normal vectors of plane tangles

The normal vectors of a curve in the plane are determined by the curve up to their length and their
side.

-/

open Set Filter Topology HigherBord FurtherTheorems FurtherTheorems.FramedCurves
open FurtherNotions.PlanarIsotopy (IsRegularAt)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace PlaneTangle

variable {a b c d : List Bool} {T : Set (ℂ × ℝ)} {n : ℂ × ℝ → ℂ}

/-- A linear function on the plane that vanishes only at vectors orthogonal to `n`. -/
theorem mul_norm_sq {L : ℂ →L[ℝ] ℝ} {n : ℂ} (h : ∀ v, L v = 0 → ⟪n, v⟫ = 0) (v : ℂ) :
    L v * ‖n‖ ^ 2 = L n * ⟪n, v⟫ := by
  obtain ⟨p, q, hL⟩ : ∃ p q : ℝ, ∀ w : ℂ, L w = w.re * p + w.im * q := by
    refine ⟨L 1, L Complex.I, fun w => ?_⟩
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have h1 := h ⟨q, -p⟩ (by rw [hL]; ring)
  have h2 : ∀ v : ℂ, ⟪n, v⟫ = n.re * v.re + n.im * v.im := fun v => by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h2] at h1
  rw [← real_inner_self_eq_norm_sq, h2, h2, hL, hL]
  linear_combination (n.re * v.im - n.im * v.re) * h1

/-- **Equations of families of plane curves**, which grow in the direction of the normal vectors. -/
theorem exists_equation (hT : ∀ y ∈ T, IsFramedAt T (fun y (_ : Fin (0 + 1)) => n y) y) {y : ℂ × ℝ}
    (hy : y ∈ T) : ∃ G : ℂ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ᶠ z in 𝓝 y, z ∈ T ↔ G z = 0) ∧
      ∀ᶠ z in 𝓝[T] y, ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ G z (v, 0) = c * ⟪n z, v⟫ := by
  obtain ⟨x, u⟩ := y
  obtain ⟨c, F, hc, hF, -, -⟩ := (hT _ hy).exists_localEquation
  simp only [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self] at hc
  obtain rfl : c = 1 := by omega
  obtain ⟨hFs, hFsurj, U, hU, hxU, hFU⟩ := id hF
  have hd : ∀ z v, fderiv ℝ (fun z => F z 0) z v = fderiv ℝ F z v 0 := fun z v => by
    have h1 := hasFDerivAt_pi'.1 (hFs.differentiable (by simp) z).hasFDerivAt 0
    rw [h1.fderiv]
    rfl
  have hG : ContDiff ℝ ∞ fun z => F z 0 := contDiff_pi.1 hFs 0
  -- the kernel of the derivative is tangent
  have hker : ∀ᶠ z in 𝓝[T] (x, u), Function.Surjective (fderiv ℝ F z) → ∀ v : ℂ,
      fderiv ℝ (fun z => F z 0) z (v, 0) = 0 → ⟪n z, v⟫ = 0 := by
    filter_upwards [nhdsWithin_le_nhds hF.eventually_isLocalEquation, self_mem_nhdsWithin]
      with z h1 hz hs v hv
    refine (hT z hz).inner_eq_zero 0 ((h1 hs).isTangent hz (funext fun i => ?_))
    rw [Subsingleton.elim i 0, ← hd, hv]
    rfl
  have hn : ∀ z ∈ T, n z ≠ 0 := fun z hz => ne_zero_of_isFramedAt (hT z hz)
  have h0 : fderiv ℝ (fun z => F z 0) (x, u) (n (x, u), 0) ≠ 0 := fun h =>
    hn _ hy (inner_self_eq_zero.1 (hker.self_of_nhdsWithin hy hFsurj _ h))
  obtain ⟨d, hd0⟩ : ∃ d, d = fderiv ℝ (fun z => F z 0) (x, u) (n (x, u), 0) := ⟨_, rfl⟩
  rw [← hd0] at h0
  have hdG : ∀ z v, fderiv ℝ (fun z => d * F z 0) z v = d * fderiv ℝ (fun z => F z 0) z v :=
    fun z v => by
      rw [fderiv_const_mul (hG.differentiable (by simp) z)]
      rfl
  refine ⟨fun z => d * F z 0, contDiff_const.mul hG, ?_, ?_⟩
  · filter_upwards [hU.mem_nhds hxU] with z hz
    have h1 := Set.ext_iff.1 hFU z
    simp only [mem_inter_iff, hz, and_true, mem_preimage, mem_singleton_iff] at h1
    rw [h1, mul_eq_zero, or_iff_right h0]
    exact ⟨fun h => congrFun h 0, fun h => funext fun i => Subsingleton.elim i 0 ▸ h⟩
  · have h1 : ContinuousWithinAt (fun z => d * fderiv ℝ (fun z => F z 0) z (n z, 0)) T (x, u) := by
      refine continuousWithinAt_const.mul (ContinuousWithinAt.clm_apply
        (hG.continuous_fderiv (by simp)).continuousWithinAt ?_)
      exact (continuousWithinAt_pi.1 (hT _ hy).continuousWithinAt 0).prodMk continuousWithinAt_const
    have h2 : 0 < d * fderiv ℝ (fun z => F z 0) (x, u) (n (x, u), 0) := by
      rw [← hd0]
      exact mul_self_pos.2 h0
    filter_upwards [hker, h1.eventually_const_lt h2, self_mem_nhdsWithin] with z h3 h4 hz
    have h5 : fderiv ℝ (fun z => F z 0) z (n z, 0) ≠ 0 := fun h => by simp [h] at h4
    have h6 : Function.Surjective (fderiv ℝ F z) := fun α => by
      refine ⟨(α 0 / fderiv ℝ (fun z => F z 0) z (n z, 0)) • (n z, 0), funext fun i => ?_⟩
      rw [Subsingleton.elim i 0, ← hd, map_smul, smul_eq_mul, div_mul_cancel₀ _ h5]
    have h7 := norm_pos_iff.2 (hn z hz)
    refine ⟨d * fderiv ℝ (fun z => F z 0) z (n z, 0) / ‖n z‖ ^ 2, by positivity, fun v => ?_⟩
    have h8 := mul_norm_sq (L := (fderiv ℝ (fun z => F z 0) z).comp (.inl ℝ ℂ ℝ)) (n := n z)
      (fun v hv => h3 h6 v (by simpa using hv)) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h8
    rw [hdG, div_mul_eq_mul_div, eq_div_iff (by positivity)]
    linear_combination d * h8

variable {M : FramedCurves 0 a b} {N : FramedCurves 0 c d} {S : Set ℂ} {G : ℂ → ℝ} {q : ℂ}

/-- A function with non-zero derivative whose set of zeros is `S` is an equation of `S`. -/
theorem isLocalEquation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {q : E}
    {G : E → ℝ} (hG : ContDiff ℝ ∞ G) (hS : ∀ᶠ z in 𝓝 q, z ∈ S ↔ G z = 0)
    (h0 : fderiv ℝ G q ≠ 0) : IsLocalEquation S q fun z (_ : Fin 1) => G z := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
  obtain ⟨U, hUS, hU, hqU⟩ := eventually_nhds_iff.1 hS
  have hd : HasFDerivAt (fun z (_ : Fin 1) => G z) (.pi fun _ => fderiv ℝ G q) q :=
    hasFDerivAt_pi.2 fun _ => (hG.differentiable (by simp) q).hasFDerivAt
  refine ⟨contDiff_pi.2 fun _ => hG, fun α => ⟨(α 0 / fderiv ℝ G q v) • v, funext fun i => ?_⟩, U,
    hU, hqU, ?_⟩
  · rw [hd.fderiv, Subsingleton.elim i 0]
    change fderiv ℝ G q (_ • v) = α 0
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  · ext z
    exact and_congr_left fun hz => (hUS z hz).trans
      ⟨fun h => funext fun _ => h, fun h => congrFun h 0⟩

/-- Normal vectors are orthogonal to the kernel of the derivative of any equation. -/
theorem inner_nor_eq_zero (hq : q ∈ pic M) (hG : ContDiff ℝ ∞ G)
    (hS : ∀ᶠ z in 𝓝 q, z ∈ pic M ↔ G z = 0) (h0 : fderiv ℝ G q ≠ 0) {v : ℂ}
    (hv : fderiv ℝ G q v = 0) : ⟪nor M q, v⟫ = 0 := by
  have h1 := (isMovie_still M).framed (q, 0) hq
  have h2 : IsTangent {y : ℂ × ℝ | y.1 ∈ pic M} (q, 0) (v, 0) := by
    rw [← h1.mem_tangentSpace_iff]
    change v ∈ tangentSpace (pic M) q
    rw [tangentSpace_eq_ker (isLocalEquation hG hS h0) hq]
    have hd : HasFDerivAt (fun z (_ : Fin 1) => G z) (.pi fun _ => fderiv ℝ G q) q :=
      hasFDerivAt_pi.2 fun _ => (hG.differentiable (by simp) q).hasFDerivAt
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hd.fderiv]
    exact funext fun _ => hv
  have h3 := h1.inner_eq_zero 0 h2
  rw [← norm_smul_dir (nor_ne_zero hq), real_inner_smul_left, h3, mul_zero]

theorem continuousWithinAt_mk : ContinuousWithinAt (fun z : ℂ => (z, (0 : ℝ))) (pic M) q :=
  (continuous_id.prodMk continuous_const).continuousWithinAt

/-- The directions of the normal vectors are continuous. -/
theorem continuousWithinAt_dir_nor (hq : q ∈ pic M) :
    ContinuousWithinAt (fun z => dir (nor M z)) (pic M) q := by
  have h : ContinuousWithinAt (fun y : ℂ × ℝ => dir (nor M y.1)) {y | y.1 ∈ pic M} (q, 0) :=
    continuousWithinAt_pi.1 ((isMovie_still M).framed (q, 0) hq).continuousWithinAt 0
  exact ContinuousWithinAt.comp (f := fun z : ℂ => (z, (0 : ℝ))) (x := q) h continuousWithinAt_mk
    fun _ h => h

/-- **An equation of the curve** that grows in the direction of the normal vectors. -/
theorem exists_equation_nor (hq : q ∈ pic M) : ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧
    (∀ᶠ z in 𝓝 q, z ∈ pic M ↔ G z = 0) ∧
      ∀ᶠ z in 𝓝[pic M] q, ∃ c : ℝ, 0 < c ∧ ∀ v, fderiv ℝ G z v = c * ⟪nor M z, v⟫ := by
  obtain ⟨G, hG, h1, h2⟩ := exists_equation (isMovie_still M).framed (y := (q, 0)) hq
  refine ⟨fun z => G (z, 0), hG.comp (contDiff_id.prodMk contDiff_const),
    (continuous_id.prodMk continuous_const).continuousAt.eventually h1, ?_⟩
  filter_upwards [(continuousWithinAt_mk.tendsto_nhdsWithin fun _ h => h).eventually h2,
    self_mem_nhdsWithin] with z h3 hz
  obtain ⟨c, hc, h3⟩ := h3
  have h4 := norm_pos_iff.2 (nor_ne_zero hz)
  refine ⟨c * ‖nor M z‖⁻¹, by positivity, fun v => ?_⟩
  have h5 : HasFDerivAt (fun z => G (z, 0)) _ z :=
    (hG.differentiable (by simp) (z, 0)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : ℝ))
  rw [h5.fderiv]
  refine (h3 v).trans ?_
  rw [dir, real_inner_smul_left, mul_assoc]

/-- A curve has no isolated points. -/
theorem frequently_notMem (hq : q ∈ pic M) {E : Set ℂ} (hE : E.Finite) :
    ∃ᶠ z in 𝓝[pic M] q, z ∉ E := by
  obtain ⟨G, hG, h1, h2⟩ := exists_equation_nor hq
  obtain ⟨c, hc, h2⟩ := h2.self_of_nhdsWithin hq
  have h0 : fderiv ℝ G q ≠ 0 := fun h => by
    have h3 := h2 (nor M q)
    rw [h, real_inner_self_eq_norm_sq] at h3
    have h4 := norm_pos_iff.2 (nor_ne_zero hq)
    exact (by positivity : c * ‖nor M q‖ ^ 2 ≠ 0) h3.symm
  have h3 : fderiv ℝ (fun z (_ : Fin 1) => G z) q (Complex.I * nor M q) = 0 := by
    have hd : HasFDerivAt (fun z (_ : Fin 1) => G z) (.pi fun _ => fderiv ℝ G q) q :=
      hasFDerivAt_pi.2 fun _ => (hG.differentiable (by simp) q).hasFDerivAt
    rw [hd.fderiv]
    funext
    change fderiv ℝ G q _ = 0
    rw [h2]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.I_re, Complex.I_im]
    ring
  obtain ⟨γ, hγ, hγ0, hγS⟩ := (isLocalEquation hG h1 h0).exists_curve hq h3
  have h4 : Complex.I * nor M q ≠ 0 := mul_ne_zero Complex.I_ne_zero (nor_ne_zero hq)
  have h5 : Tendsto γ (𝓝[≠] 0) (𝓝[pic M] q) := tendsto_nhdsWithin_iff.2
    ⟨(hγ0 ▸ hγ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, nhdsWithin_le_nhds hγS⟩
  have h6 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), γ t ∉ E := by
    have h7 : (E \ {q})ᶜ ∈ 𝓝 q :=
      (hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [h5.mono_right nhdsWithin_le_nhds h7, hγ.eventually_ne h4 (c := q)]
      with t h8 h9 hE using h8 ⟨hE, h9⟩
  exact h5.frequently h6.frequently

/-- At a regular point the normal vector is not vertical. -/
theorem re_nor_ne_zero (hq : q ∈ pic M) (h : IsRegularAt (pic M) q) : (nor M q).re ≠ 0 := by
  obtain ⟨g, hg, h⟩ := h
  have hd : HasFDerivAt (fun z : ℂ => z.re - g z.im)
      (Complex.reCLM - deriv g q.im • Complex.imCLM) q := by
    have h1 := (hg.differentiable (by simp) q.im).hasDerivAt.comp_hasFDerivAt q
      Complex.imCLM.hasFDerivAt
    exact Complex.reCLM.hasFDerivAt.sub h1
  have h1 := inner_nor_eq_zero (G := fun z => z.re - g z.im) hq
    (Complex.reCLM.contDiff.sub (hg.comp Complex.imCLM.contDiff))
    (h.mono fun w hw => hw.trans sub_eq_zero.symm) (fun h0 => by
      have h2 := DFunLike.congr_fun (hd.fderiv.symm.trans h0) 1
      simp at h2) (v := ⟨deriv g q.im, 1⟩) (by rw [hd.fderiv]; simp)
  intro h2
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, h2] at h1
  exact nor_ne_zero hq (Complex.ext h2 (by simpa using h1))

/-- **Comparison of directions.**  Two framed tangles with the same curves in an open set, which
point in the same directions at almost all points there, do so at all points there. -/
theorem exists_nor_eq_smul {U E : Set ℂ} (hU : IsOpen U) (h : ∀ z ∈ U, z ∈ pic M ↔ z ∈ pic N)
    (hE : E.Finite) (hs : ∀ z ∈ U ∩ pic M, z ∉ E → 0 < (nor M z).re * (nor N z).re) :
    ∀ z ∈ U ∩ pic M, ∃ c : ℝ, 0 < c ∧ nor N z = c • nor M z := by
  -- the normal vectors are multiples of each other
  have h1 : ∀ z ∈ U ∩ pic M, ‖nor N z‖ ^ 2 • nor M z = ⟪nor M z, nor N z⟫ • nor N z := by
    intro z hz
    obtain ⟨G, hG, h1, h2⟩ := exists_equation_nor hz.2
    obtain ⟨c, hc, h2⟩ := h2.self_of_nhdsWithin hz.2
    have h0 : fderiv ℝ G z ≠ 0 := fun h => by
      have h3 := h2 (nor M z)
      rw [h, real_inner_self_eq_norm_sq] at h3
      have h4 := norm_pos_iff.2 (nor_ne_zero hz.2)
      exact (by positivity : c * ‖nor M z‖ ^ 2 ≠ 0) h3.symm
    have h3 := fun v => mul_norm_sq (fun v => inner_nor_eq_zero ((h z hz.1).1 hz.2) hG
      (by filter_upwards [h1, hU.mem_nhds hz.1] with w h3 h4 using (h w h4).symm.trans h3) h0) v
    refine ext_inner_right ℝ fun v => ?_
    have h4 := h3 v
    rw [h2, h2] at h4
    rw [real_inner_smul_left, real_inner_smul_left]
    exact mul_left_cancel₀ hc.ne' (by linear_combination h4)
  intro z hz
  have hzN := (h z hz.1).1 hz.2
  have h2 : ∀ w, ⟪dir (nor M w), dir (nor N w)⟫ = ‖nor M w‖⁻¹ * ‖nor N w‖⁻¹ * ⟪nor M w, nor N w⟫ :=
    fun w => by rw [dir, dir, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have h3 : 0 ≤ ⟪dir (nor M z), dir (nor N z)⟫ := by
    by_contra h3
    have h4 : ContinuousWithinAt (fun w => ⟪dir (nor M w), dir (nor N w)⟫) (pic M) z := by
      refine (continuousWithinAt_dir_nor hz.2).inner ?_
      have h5 : pic N =ᶠ[𝓝 z] pic M := by
        filter_upwards [hU.mem_nhds hz.1] with w hw using propext (h w hw).symm
      have h6 := continuousWithinAt_dir_nor hzN
      rwa [ContinuousWithinAt, nhdsWithin_eq_iff_eventuallyEq.2 h5] at h6
    have h5 : ∀ᶠ w in 𝓝[pic M] z, w ∈ U ∧ w ∈ pic M :=
      (eventually_nhdsWithin_of_eventually_nhds (hU.eventually_mem hz.1)).and self_mem_nhdsWithin
    obtain ⟨w, hwE, hw, hwU, hwM⟩ := ((frequently_notMem hz.2 hE).and_eventually
      ((h4.eventually_lt_const (not_le.1 h3)).and h5)).exists
    have h5 := congrArg Complex.re (h1 w ⟨hwU, hwM⟩)
    simp only [Complex.smul_re, smul_eq_mul] at h5
    have h6 := hs w ⟨hwU, hwM⟩ hwE
    have h7 := norm_pos_iff.2 (nor_ne_zero ((h w hwU).1 hwM))
    have h8 := norm_pos_iff.2 (nor_ne_zero hwM)
    rw [h2] at hw
    have h9 : 0 < ⟪nor M w, nor N w⟫ * (nor N w).re ^ 2 := by
      have h9 : 0 < ‖nor N w‖ ^ 2 * ((nor M w).re * (nor N w).re) := by positivity
      exact h9.trans_eq (by linear_combination (nor N w).re * h5)
    exact hw.not_ge (mul_nonneg (by positivity) (pos_of_mul_pos_left h9 (sq_nonneg _)).le)
  have h7 := norm_pos_iff.2 (nor_ne_zero hzN)
  have h8 := norm_pos_iff.2 (nor_ne_zero hz.2)
  have h4 : 0 ≤ ⟪nor M z, nor N z⟫ := by
    rw [h2] at h3
    exact nonneg_of_mul_nonneg_right h3 (by positivity)
  have h5 : ⟪nor M z, nor N z⟫ ≠ 0 := fun h5 => by
    have h6 := h1 z hz
    rw [h5, zero_smul, smul_eq_zero] at h6
    exact h6.elim (by positivity) (nor_ne_zero hz.2)
  refine ⟨‖nor N z‖ ^ 2 / ⟪nor M z, nor N z⟫, div_pos (by positivity) (h4.lt_of_ne h5.symm), ?_⟩
  rw [div_eq_inv_mul, mul_smul, h1 z hz, smul_smul, inv_mul_cancel₀ h5, one_smul]

end PlaneTangle
