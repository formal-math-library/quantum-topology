/-
The volume of an aligned field, if it is made faster.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.Manifold.FrameComparison.Volume
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierGrowth
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FasterField

/-!
# Small volumes

If an exact field is made faster, then its lines become shorter, and the volume of the manifold
becomes smaller. The handles of an aligned field and the strips of lines behind the pages have a
small volume, too, although the metric cannot be changed there.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.HasSmallVolume N`: the volume is at most that of the plug
  and one.

## Main results

* `Manifold.frameVolume_closure_congr`: frames that agree on a set.
* `SeibergWitten.HeegaardPlug.ExactField.exists_faster_volume_le`: the volume of faster fields.
* `SeibergWitten.HeegaardPlug.AlignedField.frameVolume_le`: the volume of the handles and strips.
* `SeibergWitten.HeegaardPlug.Handle.eventually_volume_lt`: it is small for small handles.
-/

open Complex Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Matrix

noncomputable section

namespace Manifold

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [Fintype ι] {e e' : ι → (x : M) → TangentSpace I x}

/-- The density of the volume of a frame that is given by a matrix. -/
theorem frameRatio_eq [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ) {x : M}
    {B : Matrix ι ι ℝ} (h : ∀ i, e' i x = ∑ j, B i j • e j x) :
    frameRatio he e' x = |B.det|⁻¹ := by
  have h1 : frameMatrix he e' x = B := by
    ext i j
    rw [frameMatrix, Matrix.of_apply, h, he.coeff_sum_smul (mem_univ x)]
  rw [frameRatio, h1]

/-- Two frames that agree on a set have the same volume on its closure. -/
theorem frameVolume_closure_congr [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) {s : Set M}
    (h : ∀ x ∈ s, ∀ i, e' i x = e i x) :
    frameVolume e' (closure s) = frameVolume e (closure s) := by
  classical
  have h1 : closure s ⊆ {x | frameRatio he e' x = 1} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_eq (contMDiff_frameRatio he he').continuous continuous_const)
    refine (frameRatio_eq he (B := 1) fun i => ?_).trans (by simp)
    simp [h x hx, Matrix.one_apply, ite_smul]
  rw [frameVolume_eq_withDensity_frameRatio he he',
    withDensity_apply _ isClosed_closure.measurableSet, ← setLIntegral_one]
  refine setLIntegral_congr_fun isClosed_closure.measurableSet fun x hx => ?_
  rw [h1 hx, ENNReal.ofReal_one]

end Manifold

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The volume of a faster frame. -/
private theorem frameRatio_faster (N : ExactField o) {l : ℝ} {x : M} (hl : 0 ≤ l)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : ∀ k, e k x = N.frame k x + (l * N.field x k) • N.vector (N.field x) x) :
    frameRatio N.isFrame e x = (1 + l * (N.field x ⬝ᵥ N.field x))⁻¹ := by
  have h0 := mul_nonneg hl (show 0 ≤ N.field x ⬝ᵥ N.field x from
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have h1 : (1 + l • Matrix.vecMulVec (N.field x) (N.field x)).det =
      1 + l * (N.field x ⬝ᵥ N.field x) := by
    simp [Matrix.det_fin_three, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [frameRatio_eq N.isFrame (B := 1 + l • Matrix.vecMulVec (N.field x) (N.field x)), h1,
    abs_of_pos (by linarith)]
  intro i
  rw [he, ExactField.vector]
  simp [Matrix.vecMulVec_apply, add_smul, Finset.sum_add_distrib, Matrix.one_apply, ite_smul,
    Finset.smul_sum, smul_smul, mul_assoc]

/-- **The volume of faster fields** is small, except where they have not been changed. -/
theorem ExactField.exists_faster_volume_le [CompactSpace M] [T2Space M] [MeasurableSpace M]
    [BorelSpace M] (N : ExactField o) {D : Set M} (hD : IsClosed D) (h0 : ∀ x ∉ D, N.field x ≠ 0)
    {Λ : M → ℝ} (hΛ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Λ) (hΛ1 : ∀ x, 1 ≤ Λ x) (hΛD : ∀ x ∈ D, Λ x = 1)
    {r : ℝ≥0∞} (hr : r ≠ 0) : ∃ Λ' : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Λ' ∧ (∀ x, Λ x ≤ Λ' x) ∧
      (∀ x ∈ D, Λ' x = 1) ∧ ∀ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → (∀ k x, e k x =
          N.frame k x + ((Λ' x - 1) * N.field x k) • N.vector (N.field x) x) →
        frameVolume e univ ≤ frameVolume N.frame D + r := by
  have := isFiniteMeasure_frameVolume N.isFrame
  obtain ⟨h, hD', hh, hh0⟩ := hD.isOpen_compl.exists_contMDiff_support_eq (𝓡 3) (n := ⊤)
  have hx0 (x : M) : x ∉ D ↔ h x ≠ 0 := by rw [← Function.mem_support, hD', mem_compl_iff]
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  have hN0 (x : M) : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hl (m : ℕ) (x : M) : 0 ≤ Λ x - 1 + m * h x :=
    add_nonneg (sub_nonneg.2 (hΛ1 x)) (mul_nonneg m.cast_nonneg (hh0 x))
  let f (m : ℕ) (x : M) : ℝ≥0∞ :=
    ENNReal.ofReal (1 + (Λ x - 1 + m * h x) * (N.field x ⬝ᵥ N.field x))⁻¹
  have h1 : Tendsto (fun m => ∫⁻ x, f m x ∂frameVolume N.frame) atTop
      (𝓝 (∫⁻ x, D.indicator 1 x ∂frameVolume N.frame)) := by
    have h2 (m : ℕ) (x : M) := mul_nonneg (hl m x) (hN0 x)
    refine tendsto_lintegral_of_dominated_convergence 1 (fun m => ?_)
      (fun m => .of_forall fun x => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀
        (le_add_of_nonneg_right (h2 m x)))) (by simp) (.of_forall fun x => ?_)
    · exact ENNReal.measurable_ofReal.comp ((continuous_const.add (((hΛ.continuous.sub
        continuous_const).add (continuous_const.mul hh.continuous)).mul hN)).inv₀ fun x =>
          (add_pos_of_pos_of_nonneg one_pos (h2 m x)).ne').measurable
    · by_cases hx : x ∈ D
      · have h3 : h x = 0 := not_not.1 (mt (hx0 x).2 (not_not.2 hx))
        simp [f, h3, hx, hΛD x hx]
      · have h3 : 0 < h x * (N.field x ⬝ᵥ N.field x) :=
          mul_pos ((hh0 x).lt_of_ne' ((hx0 x).1 hx)) ((hN0 x).lt_of_ne' fun h3 =>
            h0 x hx (dotProduct_self_eq_zero.1 h3))
        have h4 : Tendsto (fun m : ℕ => 1 + (Λ x - 1 + m * h x) * (N.field x ⬝ᵥ N.field x))
            atTop atTop := by
          simp only [add_mul, mul_assoc]
          exact tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_left _ _
            (tendsto_natCast_atTop_atTop.atTop_mul_const h3))
        simpa [f, hx] using ENNReal.tendsto_ofReal h4.inv_tendsto_atTop
  rw [lintegral_indicator_one hD.measurableSet] at h1
  obtain ⟨m, hm⟩ := (h1.eventually_le_const (ENNReal.lt_add_right (measure_ne_top _ D) hr)).exists
  refine ⟨fun x => Λ x + m * h x, hΛ.add (contMDiff_const.mul hh),
    fun x => le_add_of_nonneg_right (mul_nonneg m.cast_nonneg (hh0 x)), fun x hx => ?_,
    fun e he h2 => ?_⟩
  · simp [not_not.1 (mt (hx0 x).2 (not_not.2 hx)), hΛD x hx]
  · refine le_trans (le_of_eq ?_) hm
    rw [frameVolume_eq_withDensity_frameRatio N.isFrame he, withDensity_apply _ .univ,
      setLIntegral_univ]
    refine lintegral_congr fun x => congrArg ENNReal.ofReal ?_
    exact frameRatio_faster N (hl m x) fun k => by simpa only [add_sub_right_comm] using h2 k x

/-- The volume of a handle. -/
theorem ExactField.IsScaled.frameVolume_target [MeasurableSpace M] [BorelSpace M] {N : ExactField o}
    {H : ExactField (Manifold.Orientation.euclidean 3)} {σ μ B : ℝ}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M} (h : N.IsScaled H σ μ B φ)
    (hμ : 0 < μ) :
    frameVolume N.frame φ.target = ENNReal.ofReal (μ ^ 3) * frameVolume H.frame (ball 0 B) := by
  have h1 : IsFrameIdentification (fun i x => ∑ j, (μ⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j •
      H.frame j x) N.frame φ := by
    refine ⟨h.isSmoothChart.contMDiffOn, h.isSmoothChart.contMDiffOn_symm, fun x hx i => ?_⟩
    have h2 := h.mfderiv_frame x (h.source_eq ▸ hx) i
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine (map_smul (mfderiv (𝓡 3) (𝓡 3) φ x) μ⁻¹ (H.frame i x)).trans ?_
    rw [h2, inv_smul_smul₀ hμ.ne']
  have h2 : (μ⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = (μ ^ 3)⁻¹ := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, inv_pow]
  have h3 := h1.frameVolume_image measurableSet_ball (s := ball 0 B) h.source_eq.ge
  rw [← h.source_eq, φ.image_source_eq_target, h.source_eq] at h3
  rw [h3, frameVolume_matrix_smul H.isFrame (h2 ▸ (inv_pos.2 (pow_pos hμ 3)).ne'.isUnit), h2,
    abs_of_pos (inv_pos.2 (pow_pos hμ 3)), ENNReal.ofReal_inv_of_pos (pow_pos hμ 3), inv_inv]
  rfl

/-- The volume of a part of the strip behind a page. -/
private theorem volume_lineDomain_le {w δ μ L : ℝ} (hw : 0 < w) (hδ : 0 < δ) (hμ : 0 < μ) (x : ℝ) :
    volume {y : Fin 3 → ℝ | y 0 ∈ Ioo x (x + w) ∧
      ((⟨y 0, y 1⟩, y 2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) L} ≤
        ENNReal.ofReal (2 * w * δ ^ 2 + 4 * w * δ * μ) := by
  let a (k : ℕ) : ℝ := δ * Real.exp (-2) ^ k
  let C (k : ℕ) : Set (Fin 3 → ℝ) := Icc ![x, -a k, k * μ] ![x + w, a k, (k + 1) * μ]
  have h1 : {y : Fin 3 → ℝ | y 0 ∈ Ioo x (x + w) ∧
      ((⟨y 0, y 1⟩, y 2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) L} ⊆
        Icc ![x, -δ, -δ] ![x + w, δ, 0] ∪ ⋃ k, C k := by
    rintro y ⟨h1, h2, h3⟩
    replace h3 : |y 1| < δ * Real.exp (-2 * max (y 2) 0 / μ) := h3
    obtain h4 | h4 := le_or_gt (y 2) 0
    · rw [max_eq_right h4, mul_zero, zero_div, Real.exp_zero, mul_one, abs_lt] at h3
      refine .inl ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
      exacts [h1.1.le, h3.1.le, h2.1.le, h1.2.le, h3.2.le, h4]
    · have h5 := Nat.floor_le (div_nonneg h4.le hμ.le)
      have h6 := (Nat.lt_floor_add_one (y 2 / μ)).le
      rw [le_div_iff₀ hμ] at h5
      rw [div_le_iff₀ hμ] at h6
      have h7 : |y 1| ≤ a ⌊y 2 / μ⌋₊ := by
        refine h3.le.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)
        rw [max_eq_left h4.le, ← Real.exp_nat_mul, Real.exp_le_exp, div_le_iff₀ hμ]
        linarith
      rw [abs_le] at h7
      refine .inr (mem_iUnion.2 ⟨⌊y 2 / μ⌋₊, fun i => ?_, fun i => ?_⟩) <;> fin_cases i
      exacts [h1.1.le, h7.1, h5, h1.2.le, h7.2, h6]
  have h2 (k : ℕ) : volume (C k) =
      ENNReal.ofReal (2 * w * δ * μ) * ENNReal.ofReal (Real.exp (-2)) ^ k := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => ?_]
    · congr 1
      simp [Fin.prod_univ_three, a]
      ring
    · have h3 : 0 < a k := by positivity
      fin_cases i <;> simp <;> nlinarith
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  · rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => ?_]
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      simp [Fin.prod_univ_three]
      ring
    · fin_cases i <;> simp <;> linarith
  · refine (measure_iUnion_le _).trans ?_
    simp only [h2]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have h3 : Real.exp (-2) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp 2])
    calc _ ≤ ENNReal.ofReal (2 * w * δ * μ) * ENNReal.ofReal 2 := by
          gcongr
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
            ← ENNReal.ofReal_inv_of_pos (by linarith)]
          refine ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ two_pos ?_)
          linarith
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring

/-- The volume of a part of a strip of lines. -/
private theorem ExactField.IsLineStrip.frameVolume_image_eq [T2Space M] [MeasurableSpace M]
    [BorelSpace M] {N : ExactField o} {τ w : ℝ} {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M}
    (h : N.IsLineStrip τ w D n) (hτ : τ = 1 ∨ τ = -1) (hw : 0 < w) {ν : ℂ × ℝ → ℂ}
    (hν : ∀ p ∈ D, N.IsLineMap τ (ν p) n p) (x : ℝ) :
    frameVolume N.frame (n '' {p ∈ D | p.1.re ∈ Ioo x (x + w)}) =
      volume {y : Fin 3 → ℝ | y 0 ∈ Ioo x (x + w) ∧ ((⟨y 0, y 1⟩, y 2) : ℂ × ℝ) ∈ D} := by
  classical
  let T : (Fin 3 → ℝ) →L[ℝ] ℂ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y => (⟨y 0, y 1⟩, y 2)
      map_add' := fun y z => Prod.ext (Complex.ext rfl rfl) rfl
      map_smul' := fun c y => Prod.ext (Complex.ext (by simp) (by simp)) rfl }
  set O : Set (Fin 3 → ℝ) := {y | y 0 ∈ Ioo x (x + w) ∧ ((⟨y 0, y 1⟩, y 2) : ℂ × ℝ) ∈ D}
  have hO : IsOpen O := (isOpen_Ioo.preimage (continuous_apply 0)).inter
    (h.isOpen.preimage T.continuous)
  let Φ (y : Fin 3 → ℝ) : M := n (T y)
  have hinj : InjOn Φ O := fun y hy z hz hyz => by
    obtain ⟨k, hk⟩ := (h.eq_iff _ _ hy.2 hz.2).1 hyz
    have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) hk
    have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) hk
    have h3 := congrArg Prod.snd hk
    simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, ofReal_re, ofReal_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h1 h2 h3
    have h4 : (k : ℝ) < 1 := by nlinarith [hy.1.1, hz.1.2]
    have h5 : (-1 : ℝ) < k := by nlinarith [hy.1.2, hz.1.1]
    obtain rfl : k = 0 := by
      have h6 : k < 1 := by exact_mod_cast h4
      have h7 : -1 < k := by exact_mod_cast h5
      omega
    funext i
    fin_cases i
    exacts [by simpa using h1.symm, h2.symm, h3.symm]
  let Q (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i =>
    N.coord (Φ y) (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (T y) (T (Pi.single i 1)))
  have hQ (y) (hy : y ∈ O) : |(Q y).det| = 1 := by
    obtain ⟨K, h1, h2⟩ := (hν _ hy.2).exists_coord_eq (hν _ hy.2).im_pos
    have h3 : K 1 ⨯₃ K I = N.field (Φ y) :=
      (h2 1 I).2.2.trans (by rw [map_one, one_mul, I_im, one_smul]; rfl)
    have h4 : N.field (Φ y) ⬝ᵥ N.field (Φ y) = 1 := (hν _ hy.2).dotProduct_self
    have h5 : (Q y).det = (K 1 ⨯₃ K I) ⬝ᵥ (τ • N.field (Φ y)) := by
      have h6 (i) : Q y i = K (T (Pi.single i 1)).1 + (τ * (T (Pi.single i 1)).2) • N.field (Φ y) :=
        h1 _
      have h7 (i) : T (Pi.single i 1) = ![(1, 0), (I, 0), (0, 1)] i := by
        fin_cases i <;> exact Prod.ext (Complex.ext (by simp [T]) (by simp [T])) (by simp [T])
      have h8 : Q y 0 = K 1 := by simpa [h7] using h6 0
      have h9 : Q y 1 = K I := by simpa [h7] using h6 1
      have h10 : Q y 2 = τ • N.field (Φ y) := by simpa [h7] using h6 2
      rw [Matrix.det_fin_three, ← h8, ← h9, ← h10]
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
      ring
    rw [h5, h3, dotProduct_smul, h4]
    rcases hτ with rfl | rfl <;> simp
  let A (x : M) : Matrix (Fin 3) (Fin 3) ℝ := if x ∈ Φ '' O then Q (Function.invFunOn Φ O x) else 1
  have h1 : n '' {p ∈ D | p.1.re ∈ Ioo x (x + w)} = Φ '' O := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      exact ⟨![p.1.re, p.1.im, p.2], ⟨hp', hp⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact ⟨_, ⟨hy', hy⟩, rfl⟩
  have hΦ (y) (hy : y ∈ O) : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y
      ((mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (T y)).comp T) :=
    ((h.contMDiffAt _ hy.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      T.hasFDerivAt.hasMFDerivAt
  rw [h1]
  refine frameVolume_image_of_coordinateMap N.isFrame hO (fun y hy => (hΦ y hy).mdifferentiableAt)
    (A := A) (fun x => ?_) (fun y hy i => ?_) hO.measurableSet subset_rfl hinj
  · by_cases hx : x ∈ Φ '' O
    · simp only [A, if_pos hx]
      exact hQ _ (Function.invFunOn_mem hx)
    · simp only [A, if_neg hx]
      simp
  · have h2 : A (Φ y) = Q y := by
      simp only [A, if_pos (mem_image_of_mem Φ hy)]
      rw [hinj.leftInvOn_invFunOn hy]
    rw [h2, (hΦ y hy).mfderiv]
    exact (N.vector_coord _ _).symm

/-- The volume of a strip of lines behind a page. -/
theorem ExactField.IsLineStrip.frameVolume_image_le [T2Space M] [MeasurableSpace M] [BorelSpace M]
    {N : ExactField o} {τ w δ μ L : ℝ} {n : ℂ × ℝ → M}
    (h : N.IsLineStrip τ w (lineDomain δ μ (-δ) L) n) (hτ : τ = 1 ∨ τ = -1) (hw : 0 < w)
    (hδ : 0 < δ) (hμ : 0 < μ) {ν : ℂ × ℝ → ℂ}
    (hν : ∀ p ∈ lineDomain δ μ (-δ) L, N.IsLineMap τ (ν p) n p) :
    frameVolume N.frame (n '' lineDomain δ μ (-δ) L) ≤
      ENNReal.ofReal (4 * w * δ ^ 2 + 8 * w * δ * μ) := by
  let E (x : ℝ) : Set M := n '' {p ∈ lineDomain δ μ (-δ) L | p.1.re ∈ Ioo x (x + w)}
  have h1 (x : ℝ) : frameVolume N.frame (E x) ≤ ENNReal.ofReal (2 * w * δ ^ 2 + 4 * w * δ * μ) :=
    (h.frameVolume_image_eq hτ hw hν x).trans_le (volume_lineDomain_le hw hδ hμ x)
  have h2 : n '' lineDomain δ μ (-δ) L ⊆ E 0 ∪ E (-w / 2) := by
    rintro _ ⟨p, hp, rfl⟩
    let q : ℂ × ℝ := (p.1 + (-⌊p.1.re / w⌋ : ℤ) * w, p.2)
    have h3 : q.1.re = p.1.re - ⌊p.1.re / w⌋ * w := by simp [q, sub_eq_add_neg]
    have h4 : q.1.im = p.1.im := by simp [q]
    have hq : q ∈ lineDomain δ μ (-δ) L := ⟨hp.1, h4 ▸ hp.2⟩
    rw [(h.eq_iff p q hp hq).2 ⟨_, rfl⟩]
    have h5 := (le_div_iff₀ hw).1 (Int.floor_le (p.1.re / w))
    have h6 := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (p.1.re / w))
    obtain h7 | h7 := (sub_nonneg.2 h5).eq_or_lt
    · exact .inr ⟨q, ⟨hq, by rw [h3]; linarith, by rw [h3]; linarith⟩, rfl⟩
    · exact .inl ⟨q, ⟨hq, by rwa [h3], by rw [h3]; linarith⟩, rfl⟩
  refine (measure_mono h2).trans ((measure_union_le _ _).trans
    ((add_le_add (h1 _) (h1 _)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- In the metric of the aligned field the manifold is hardly larger than in that of the plug. -/
def AlignedField.HasSmallVolume (N : AlignedField F A H P ν ε δ μ B) : Prop :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  frameVolume N.frame univ ≤ frameVolume F.frame univ + 1

/-- The volume of the sets where the metric of an aligned field is given. -/
theorem AlignedField.frameVolume_le [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    (N : AlignedField F A H P ν ε δ μ B) (hw : 0 < w) (hδ : 0 < δ) (hμ : 0 < μ)
    (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B) {D : Set M}
    (hD : D ⊆ (interior A)ᶜ ∪ ((⋃ j, N.line j '' lineDomain δ μ (-δ) (N.delay j)) ∪
      ⋃ j, (N.handle j).target)) :
    frameVolume N.frame D ≤ frameVolume F.frame univ + 2 * g *
      (ENNReal.ofReal (4 * w * δ ^ 2 + 8 * w * δ * μ) +
        ENNReal.ofReal (μ ^ 3) * frameVolume H.frame (ball 0 B)) := by
  have h0 {f : Fin g ⊕ Fin g → Set M} {r : ℝ≥0∞} (h : ∀ j, frameVolume N.frame (f j) ≤ r) :
      frameVolume N.frame (⋃ j, f j) ≤ 2 * g * r := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
    simp [two_mul]
  refine (measure_mono hD).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [← closure_compl, frameVolume_closure_congr F.isFrame N.isFrame (s := Aᶜ) N.frame_eq]
    exact measure_mono (subset_univ _)
  · refine (measure_union_le _ _).trans ?_
    rw [mul_add]
    refine add_le_add (h0 fun j => ?_) (h0 fun j => ((N.isScaled j).frameVolume_target hμ).le)
    exact (N.isLineStrip j).frameVolume_image_le (by cases j <;> simp [zeroSign]) hw hδ hμ
      fun p hp => N.isLineMap_turn hμ hδ hneck hp

/-- Small handles and thin strips have a small volume. -/
theorem Handle.eventually_volume_lt (H : Handle w d) {δ : ℝ} (hδ : 8 * g * w * δ ^ 2 < 1) (B : ℝ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), 2 * g * (ENNReal.ofReal (4 * w * δ ^ 2 + 8 * w * δ * μ) +
      ENNReal.ofReal (μ ^ 3) * frameVolume H.frame (ball 0 B)) < 1 := by
  have := isLocallyFiniteMeasure_frameVolume H.isFrame
  have h1 : frameVolume H.frame (ball (0 : EuclideanSpace ℝ (Fin 3)) B) ≠ ⊤ :=
    ((measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall 0 B).measure_lt_top).ne
  have h2 : Tendsto (fun μ : ℝ => 2 * g * (ENNReal.ofReal (4 * w * δ ^ 2 + 8 * w * δ * μ) +
      ENNReal.ofReal (μ ^ 3) * frameVolume H.frame (ball 0 B))) (𝓝 0)
      (𝓝 (2 * g * (ENNReal.ofReal (4 * w * δ ^ 2 + 8 * w * δ * 0) +
        ENNReal.ofReal (0 ^ 3) * frameVolume H.frame (ball 0 B)))) := by
    refine ENNReal.Tendsto.const_mul (.add (ENNReal.tendsto_ofReal ?_)
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (.inr h1))) (.inr (by finiteness))
    · exact Continuous.tendsto (by fun_prop) 0
    · exact Continuous.tendsto (by fun_prop) 0
  refine (h2.mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
  rw [mul_zero, add_zero, zero_pow three_ne_zero, ENNReal.ofReal_zero, zero_mul, add_zero]
  have h3 : (2 * g : ℝ≥0∞) = ENNReal.ofReal (2 * g) := by
    rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rw [h3, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
  linarith

end

end SeibergWitten.HeegaardPlug

