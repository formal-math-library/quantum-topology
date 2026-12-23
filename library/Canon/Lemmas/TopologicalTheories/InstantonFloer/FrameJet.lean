/-
Sums of square mean norms of iterated derivatives along a frame of a closed manifold.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.Manifold.FrameSobolevJetsClosed
import Canon.Lemmas.Manifold.SobolevEmbedding.Smooth
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Jet norms along a frame

On a closed manifold with a frame the order `m` norm of a smooth function is the sum of the square
mean norms of its derivatives along the words of length at most `m` in the frame.  Fields of
linear maps are bounded in every order, first order operators lose one order, systems of Dirac
type gain one, and a sequence that is Cauchy in every order has a smooth limit.

## Main results

* `FarTopology.InstantonClosed.jetNorm_succ_le_of_diracType`: the elliptic estimate in every order.
* `FarTopology.InstantonClosed.exists_contMDiff_tendsto_of_cauchy`: all orders give smoothness.
-/

open Set Module MeasureTheory Filter Topology Function
open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The square mean norm for the volume of the frame. -/
def meanNorm (e : ι → (x : M) → TangentSpace I x) (u : M → F) : ℝ :=
  (eLpNorm u 2 (Manifold.frameVolume e)).toReal

/-- The sum of the square mean norms of the derivatives along the words of length at most `m`. -/
def jetNorm (e : ι → (x : M) → TangentSpace I x) : ℕ → (M → F) → ℝ
  | 0, u => meanNorm e u
  | m + 1, u => meanNorm e u + ∑ i, jetNorm e m (Manifold.frameDeriv e i u)

omit [BoundarylessManifold I M] in
/-- A jet norm is not negative. -/
theorem jetNorm_nonneg (m : ℕ) (u : M → F) : 0 ≤ jetNorm e m u := by
  induction m generalizing u with
  | zero => exact ENNReal.toReal_nonneg
  | succ m ih => exact add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun i _ => ih _)

omit [BoundarylessManifold I M] in
/-- The derivative along a field is bounded by the next order. -/
theorem jetNorm_frameDeriv_le (m : ℕ) (u : M → F) (i : ι) :
    jetNorm e m (Manifold.frameDeriv e i u) ≤ jetNorm e (m + 1) u :=
  (Finset.single_le_sum (f := fun j => jetNorm e m (Manifold.frameDeriv e j u))
    (fun _ _ => jetNorm_nonneg m _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)

omit [BoundarylessManifold I M] in
/-- The square mean is bounded by every order. -/
theorem meanNorm_le_jetNorm (m : ℕ) (u : M → F) : meanNorm e u ≤ jetNorm e m u := by
  cases m with
  | zero => exact le_rfl
  | succ m => exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => jetNorm_nonneg m _)

omit [BoundarylessManifold I M] in
/-- The jet norms increase with the order. -/
theorem jetNorm_mono {m n : ℕ} (h : m ≤ n) (u : M → F) : jetNorm e m u ≤ jetNorm e n u := by
  induction m generalizing n u with
  | zero => exact meanNorm_le_jetNorm n u
  | succ m ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => ih (Nat.le_of_succ_le_succ h) _)

omit [BoundarylessManifold I M] [NormedSpace ℝ F] in
/-- The norm of the function zero. -/
theorem meanNorm_zero : meanNorm e (0 : M → F) = 0 := by simp [meanNorm]

variable (he : IsLocalFrameOn I E ∞ e univ)

include he

omit [BoundarylessManifold I M] [NormedSpace ℝ F] in
/-- A continuous function of compact support is square integrable. -/
theorem memLp_two_of_continuous [CompactSpace M] {u : M → F} (hu : Continuous u) :
    MemLp u 2 (Manifold.frameVolume e) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume he
  exact hu.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [BoundarylessManifold I M] [NormedSpace ℝ F] in
/-- The square of the mean norm is the integral of the square. -/
theorem meanNorm_sq [CompactSpace M] {u : M → F} (hu : Continuous u) :
    meanNorm e u ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂Manifold.frameVolume e := by
  have h := memLp_two_of_continuous he hu
  rw [meanNorm, h.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul
    (integral_nonneg fun x => sq_nonneg _)]
  norm_num

omit [BoundarylessManifold I M] [NormedSpace ℝ F] in
/-- The triangle inequality in square mean. -/
theorem meanNorm_add_le [CompactSpace M] {u v : M → F} (hu : Continuous u) (hv : Continuous v) :
    meanNorm e (u + v) ≤ meanNorm e u + meanNorm e v := by
  have h1 := memLp_two_of_continuous he hu
  have h2 := memLp_two_of_continuous he hv
  rw [meanNorm, meanNorm, meanNorm, ← ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩)
    (eLpNorm_add_le h1.1 h2.1 one_le_two)

omit [BoundarylessManifold I M] in
/-- A bounded field of linear maps is bounded in square mean. -/
theorem meanNorm_clm_le [CompactSpace M] {Z : M → F →L[ℝ] G} (hZ : Continuous Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → F, Continuous u →
      meanNorm e (fun x => Z x (u x)) ≤ C * meanNorm e u := by
  obtain ⟨C, hC⟩ := (isCompact_range hZ.norm).bddAbove
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := Manifold.frameVolume e)
    (f := fun x => Z x (u x)) (g := u) (c := max C 0)
    (ae_of_all _ fun x => ((Z x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hC ⟨x, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))) 2
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (memLp_two_of_continuous he hu).eLpNorm_ne_top) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_max_right _ _)]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [Fintype ι] he in
/-- The derivative along a field of a sum of smooth functions. -/
theorem frameDeriv_add' (i : ι) {u v : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ, F) ∞ v) :
    Manifold.frameDeriv e i (u + v) = Manifold.frameDeriv e i u + Manifold.frameDeriv e i v :=
  funext fun _ => Manifold.frameDeriv_fun_add e i (hu.mdifferentiableAt (by simp))
    (hv.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [Fintype ι] in
/-- The derivatives along the fields of smooth functions are smooth. -/
theorem contMDiff_frameDeriv' (i : ι) {u : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) :
    ContMDiff I 𝓘(ℝ, F) ∞ (Manifold.frameDeriv e i u) :=
  Manifold.contMDiff_frameDeriv (Manifold.contMDiff_totalSpace_of_isLocalFrameOn he i) hu

omit [BoundarylessManifold I M] in
/-- The triangle inequality in every order. -/
theorem jetNorm_add_le [CompactSpace M] (m : ℕ) {u v : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ, F) ∞ v) : jetNorm e m (u + v) ≤ jetNorm e m u + jetNorm e m v := by
  induction m generalizing u v with
  | zero => exact meanNorm_add_le he hu.continuous hv.continuous
  | succ m ih =>
    simp only [jetNorm, frameDeriv_add' _ hu hv]
    have h1 := meanNorm_add_le he hu.continuous hv.continuous
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      ih (contMDiff_frameDeriv' he i hu) (contMDiff_frameDeriv' he i hv)
    rw [Finset.sum_add_distrib] at h2
    linarith

omit [BoundarylessManifold I M] in
/-- The triangle inequality for finite sums. -/
theorem jetNorm_sum_le [CompactSpace M] (m : ℕ) {κ : Type*} (s : Finset κ) {f : κ → M → F}
    (hf : ∀ k, ContMDiff I 𝓘(ℝ, F) ∞ (f k)) :
    jetNorm e m (∑ k ∈ s, f k) ≤ ∑ k ∈ s, jetNorm e m (f k) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    clear hf
    induction m with
    | zero => exact meanNorm_zero.le
    | succ m ih =>
      have h0 : ∀ i, Manifold.frameDeriv e i (0 : M → F) = 0 := fun i =>
        funext fun x => Manifold.frameDeriv_fun_const e i (0 : F) x
      simp only [jetNorm, meanNorm_zero, h0, zero_add]
      exact Finset.sum_nonpos fun i _ => ih
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (jetNorm_add_le he m (hf a) ?_).trans (add_le_add le_rfl ih)
    have hsm : ContMDiff I 𝓘(ℝ, F) ∞ (fun x => ∑ k ∈ s, f k x) :=
      contMDiff_finsetSum fun k _ => hf k
    simpa [Finset.sum_fn] using hsm

omit [BoundarylessManifold I M] in
/-- **A smooth field of linear maps is bounded in every order.** -/
theorem exists_jetNorm_clm_le [CompactSpace M] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (m : ℕ) {Z : M → F →L[ℝ] G} (hZ : ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ Z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e m (fun x => Z x (u x)) ≤ C * jetNorm e m u := by
  induction m generalizing Z with
  | zero =>
    obtain ⟨C, hC, h⟩ := meanNorm_clm_le he hZ.continuous
    exact ⟨C, hC, fun u hu => h u hu.continuous⟩
  | succ m ih =>
    obtain ⟨C₀, hC₀, h0⟩ := meanNorm_clm_le he hZ.continuous
    obtain ⟨C₁, hC₁, h1⟩ := ih hZ
    choose C hC hC' using fun i => ih (contMDiff_frameDeriv' he i hZ)
    refine ⟨C₀ + ∑ i, (C i + C₁),
      add_nonneg hC₀ (Finset.sum_nonneg fun i _ => add_nonneg (hC i) hC₁), fun u hu => ?_⟩
    have hd : ∀ i, Manifold.frameDeriv e i (fun x => Z x (u x)) =
        (fun x => Manifold.frameDeriv e i Z x (u x)) +
          fun x => Z x (Manifold.frameDeriv e i u x) := fun i => funext fun x => by
      have h := Manifold.frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
        (hZ.mdifferentiableAt (by simp) (x := x)) (hu.mdifferentiableAt (by simp) (x := x))
      rw [Pi.add_apply]
      exact h
    have hlow : meanNorm e u ≤ jetNorm e (m + 1) u := meanNorm_le_jetNorm _ _
    have hmid : jetNorm e m u ≤ jetNorm e (m + 1) u := jetNorm_mono m.le_succ u
    simp only [jetNorm, hd]
    refine (add_le_add ((h0 u hu.continuous).trans (mul_le_mul_of_nonneg_left hlow hC₀))
      (Finset.sum_le_sum (g := fun i => (C i + C₁) * jetNorm e (m + 1) u) fun i _ => ?_)).trans_eq
      (by rw [add_mul, Finset.sum_mul]; rfl)
    refine (jetNorm_add_le he m
      (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
        (contMDiff_frameDeriv' he i hZ) hu)
      (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hZ
        (contMDiff_frameDeriv' he i hu))).trans ?_
    rw [add_mul]
    exact add_le_add ((hC' i u hu).trans (mul_le_mul_of_nonneg_left hmid (hC i)))
      ((h1 _ (contMDiff_frameDeriv' he i hu)).trans
        (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le m u i) hC₁))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A first order operator with smooth coefficients gives a smooth function. -/
theorem contMDiff_firstOrder {Z : ι → M → F →L[ℝ] G} (hZ : ∀ i, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ (Z i))
    {Y : M → F →L[ℝ] G} (hY : ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ Y) {u : M → F}
    (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) :
    ContMDiff I 𝓘(ℝ, G) ∞ fun x => (∑ i, Z i x (Manifold.frameDeriv e i u x)) + Y x (u x) :=
  (contMDiff_finsetSum fun i _ => Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G))
    (hZ i) (Manifold.contMDiff_frameDeriv (Manifold.contMDiff_totalSpace_of_isLocalFrameOn he i)
      hu)).add (Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hY hu)

omit [BoundarylessManifold I M] in
/-- **A first order operator with smooth coefficients loses one order.** -/
theorem exists_jetNorm_firstOrder_le [CompactSpace M] [FiniteDimensional ℝ F]
    [FiniteDimensional ℝ G] (m : ℕ) {Z : ι → M → F →L[ℝ] G}
    (hZ : ∀ i, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ (Z i)) {Y : M → F →L[ℝ] G}
    (hY : ContMDiff I 𝓘(ℝ, F →L[ℝ] G) ∞ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
      jetNorm e m (fun x => (∑ i, Z i x (Manifold.frameDeriv e i u x)) + Y x (u x)) ≤
        C * jetNorm e (m + 1) u := by
  choose C hC hC' using fun i => exists_jetNorm_clm_le he m (hZ i)
  obtain ⟨D, hD, hD'⟩ := exists_jetNorm_clm_le he m hY
  refine ⟨(∑ i, C i) + D, add_nonneg (Finset.sum_nonneg fun i _ => hC i) hD, fun u hu => ?_⟩
  have hs : ∀ i, ContMDiff I 𝓘(ℝ, G) ∞ fun x => Z i x (Manifold.frameDeriv e i u x) := fun i =>
    Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) (hZ i)
      (contMDiff_frameDeriv' he i hu)
  have hY' : ContMDiff I 𝓘(ℝ, G) ∞ fun x => Y x (u x) :=
    Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hY hu
  have he1 : (fun x => (∑ i, Z i x (Manifold.frameDeriv e i u x)) + Y x (u x)) =
      (∑ i, fun x => Z i x (Manifold.frameDeriv e i u x)) + fun x => Y x (u x) := by
    funext x; simp
  rw [he1]
  refine (jetNorm_add_le he m ?_ hY').trans ?_
  · simpa [Finset.sum_fn] using contMDiff_finsetSum (t := Finset.univ) fun i _ => hs i
  · rw [add_mul, Finset.sum_mul]
    exact add_le_add ((jetNorm_sum_le he m _ hs).trans (Finset.sum_le_sum fun i _ =>
        (hC' i _ (contMDiff_frameDeriv' he i hu)).trans
          (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le m u i) (hC i))))
      ((hD' u hu).trans (mul_le_mul_of_nonneg_left (jetNorm_mono m.le_succ u) hD))

omit he in
/-- A system with constant symbol plus a term of order zero. -/
def systemApply (σ : ι → F →L[ℝ] F) (Y : M → F →L[ℝ] F)
    (e : ι → (x : M) → TangentSpace I x) (u : M → F) : M → F :=
  fun x => (∑ i, σ i (Manifold.frameDeriv e i u x)) + Y x (u x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] in
/-- A system maps smooth functions to smooth functions. -/
theorem contMDiff_systemApply {σ : ι → F →L[ℝ] F} {Y : M → F →L[ℝ] F}
    (hY : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ Y) {u : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) :
    ContMDiff I 𝓘(ℝ, F) ∞ (systemApply σ Y e u) :=
  contMDiff_firstOrder he (Z := fun i _ => σ i) (fun _ => contMDiff_const) hY hu

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The commutator of a system with a field of the frame is of first order.** -/
theorem exists_firstOrder_commutator [DecidableEq ι] {σ : ι → F →L[ℝ] F} {Y : M → F →L[ℝ] F}
    (hY : ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ Y) (j : ι) :
    ∃ (Z : ι → M → F →L[ℝ] F) (Y' : M → F →L[ℝ] F),
      (∀ i, ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ (Z i)) ∧ ContMDiff I 𝓘(ℝ, F →L[ℝ] F) ∞ Y' ∧
      ∀ u : M → F, ContMDiff I 𝓘(ℝ, F) ∞ u →
        systemApply σ Y e (Manifold.frameDeriv e j u) =
          Manifold.frameDeriv e j (systemApply σ Y e u) +
            fun x => (∑ i, Z i x (Manifold.frameDeriv e i u x)) + Y' x (u x) := by
  have hj := contMDiff_frameDeriv' he j hY
  refine ⟨fun k x => ∑ i, Manifold.structureFunction he i j k x • σ i,
    fun x => -Manifold.frameDeriv e j Y x,
    fun k => contMDiff_finsetSum fun i _ =>
      (Manifold.contMDiff_structureFunction he i j k).smul contMDiff_const, hj.neg,
    fun u hu => funext fun x => ?_⟩
  have hdu : ∀ i, ContMDiff I 𝓘(ℝ, F) ∞ (Manifold.frameDeriv e i u) := fun i =>
    contMDiff_frameDeriv' he i hu
  have hsi : ∀ i, ContMDiff I 𝓘(ℝ, F) ∞ fun y => σ i (Manifold.frameDeriv e i u y) := fun i =>
    (σ i).contMDiff.comp (hdu i)
  have hsum : Manifold.frameDeriv e j (fun y => ∑ i, σ i (Manifold.frameDeriv e i u y)) x =
      ∑ i, Manifold.frameDeriv e j (fun y => σ i (Manifold.frameDeriv e i u y)) x := by
    classical
    have key : ∀ s : Finset ι,
        Manifold.frameDeriv e j (fun y => ∑ i ∈ s, σ i (Manifold.frameDeriv e i u y)) x =
          ∑ i ∈ s, Manifold.frameDeriv e j (fun y => σ i (Manifold.frameDeriv e i u y)) x := by
      intro s
      induction s using Finset.induction with
      | empty => simpa using Manifold.frameDeriv_fun_const e j (0 : F) x
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [Manifold.frameDeriv_fun_add e j ((hsi a).mdifferentiableAt (by simp))
          ((contMDiff_finsetSum fun i _ => hsi i).mdifferentiableAt (by simp)), ih]
    exact key Finset.univ
  have hlin : ∀ i, Manifold.frameDeriv e j (fun y => σ i (Manifold.frameDeriv e i u y)) x =
      σ i (Manifold.frameDeriv e j (Manifold.frameDeriv e i u) x) := fun i =>
    Manifold.frameDeriv_clm_apply e j (σ i) ((hdu i).mdifferentiableAt (by simp))
  have hYu : Manifold.frameDeriv e j (fun y => Y y (u y)) x =
      Manifold.frameDeriv e j Y x (u x) + Y x (Manifold.frameDeriv e j u x) :=
    Manifold.frameDeriv_fun_bilin e j (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
      (hY.mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
  have hcomm : ∀ i, Manifold.frameDeriv e i (Manifold.frameDeriv e j u) x =
      Manifold.frameDeriv e j (Manifold.frameDeriv e i u) x +
        ∑ k, Manifold.structureFunction he i j k x • Manifold.frameDeriv e k u x := fun i => by
    rw [← Manifold.frameDeriv_frameDeriv_sub he i j hu x]
    abel
  have hadd : Manifold.frameDeriv e j (systemApply σ Y e u) x =
      Manifold.frameDeriv e j (fun y => ∑ i, σ i (Manifold.frameDeriv e i u y)) x +
        Manifold.frameDeriv e j (fun y => Y y (u y)) x :=
    Manifold.frameDeriv_fun_add e j ((contMDiff_finsetSum fun i _ => hsi i).mdifferentiableAt
      (by simp)) ((Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) hY
        hu).mdifferentiableAt (by simp))
  rw [Pi.add_apply, hadd, hsum, hYu]
  simp only [hlin, systemApply, hcomm, map_add, map_sum, map_smul, Finset.sum_add_distrib,
    _root_.sum_apply, _root_.smul_apply, _root_.neg_apply]
  rw [Finset.sum_comm (f := fun i k =>
    Manifold.structureFunction he i j k x • σ i (Manifold.frameDeriv e k u x))]
  abel

section Hilbert

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The elliptic estimate in every order.** -/
theorem jetNorm_succ_le_of_diracType [DecidableEq ι] [T2Space M] [CompactSpace M]
    {σ : ι → P →L[ℝ] P} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {Y : M → P →L[ℝ] P} (hY : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Y) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → P, ContMDiff I 𝓘(ℝ, P) ∞ u →
      jetNorm e (m + 1) u ≤ C * (jetNorm e m (systemApply σ Y e u) + jetNorm e m u) := by
  induction m with
  | zero =>
    obtain ⟨D, hD, hgard⟩ := Manifold.FrameDiracType.exists_integral_sq_frameDeriv_le he hskew hcl
    obtain ⟨B, hB, hYb⟩ := meanNorm_clm_le he hY.continuous
    refine ⟨1 + Fintype.card ι * (2 + D + (2 + D) * B), by positivity, fun u hu => ?_⟩
    have hsys := contMDiff_systemApply he (σ := σ) hY hu
    set f : M → P := fun x => ∑ i, σ i (Manifold.frameDeriv e i u x) with hf
    have hfs : ContMDiff I 𝓘(ℝ, P) ∞ f :=
      contMDiff_finsetSum fun i _ => (σ i).contMDiff.comp (contMDiff_frameDeriv' he i hu)
    have hY' : ContMDiff I 𝓘(ℝ, P) ∞ fun x => Y x (u x) :=
      Manifold.contMDiff_bilin (ContinuousLinearMap.id ℝ (P →L[ℝ] P)) hY hu
    have hf1 : meanNorm e f ≤ meanNorm e (systemApply σ Y e u) + B * meanNorm e u := by
      have hfe : f = systemApply σ Y e u + fun x => (-1 : ℝ) • Y x (u x) := by
        funext x; simp [hf, systemApply]
      conv_lhs => rw [hfe]
      refine (meanNorm_add_le he hsys.continuous (hY'.continuous.fun_const_smul _)).trans
        (add_le_add le_rfl ?_)
      rw [show (fun x => (-1 : ℝ) • Y x (u x)) = (-1 : ℝ) • fun x => Y x (u x) from rfl, meanNorm,
        eLpNorm_const_smul]
      simpa [meanNorm] using hYb u hu.continuous
    have hn : ∀ v : M → P, 0 ≤ meanNorm e v := fun _ => ENNReal.toReal_nonneg
    have hder : ∀ i, meanNorm e (Manifold.frameDeriv e i u) ≤
        (2 + D) * (meanNorm e f + meanNorm e u) := fun i => by
      have hdc := fun k => (contMDiff_frameDeriv' he k hu).continuous
      have hint : ∀ {g : M → ℝ}, Continuous g → Integrable g (Manifold.frameVolume e) :=
        fun hg => by
        have := Manifold.isLocallyFiniteMeasure_frameVolume he
        exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h1 : meanNorm e (Manifold.frameDeriv e i u) ^ 2 ≤
          ∫ x, ∑ k, ‖Manifold.frameDeriv e k u x‖ ^ 2 ∂Manifold.frameVolume e := by
        rw [meanNorm_sq he (hdc i)]
        exact integral_mono (hint ((hdc i).norm.pow 2))
          (hint (continuous_finsetSum _ fun k _ => (hdc k).norm.pow 2)) fun x =>
          Finset.single_le_sum (f := fun k => ‖Manifold.frameDeriv e k u x‖ ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      have h2 := hgard u hu
      rw [← meanNorm_sq he hfs.continuous, ← meanNorm_sq he hu.continuous] at h2
      have h3 := h1.trans h2
      refine le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (by positivity) (add_nonneg (hn f) (hn u))) (h3.trans ?_)
      nlinarith [hn f, hn u, mul_nonneg (hn f) (hn u), sq_nonneg (meanNorm e f),
        mul_nonneg hD (sq_nonneg (meanNorm e f)), mul_nonneg hD (mul_nonneg (hn f) (hn u)),
        mul_nonneg (mul_nonneg hD hD) (sq_nonneg (meanNorm e u)),
        mul_nonneg (mul_nonneg hD hD) (sq_nonneg (meanNorm e f)),
        mul_nonneg hD (sq_nonneg (meanNorm e u)),
        mul_nonneg (mul_nonneg hD hD) (mul_nonneg (hn f) (hn u)), sq_nonneg (meanNorm e u)]
    simp only [jetNorm]
    refine (add_le_add le_rfl (Finset.sum_le_sum fun i _ => hder i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hk : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * (2 + D) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hf1 hk, hn u, hn (systemApply σ Y e u),
      mul_nonneg hk (hn (systemApply σ Y e u)), mul_nonneg hk (hn u),
      mul_nonneg (mul_nonneg hk hB) (hn (systemApply σ Y e u))]
  | succ m ih =>
    obtain ⟨C, hC, hC'⟩ := ih
    choose Z Y' hZ hY' hcomm using fun j => exists_firstOrder_commutator he (σ := σ) hY j
    choose B hB hB' using fun j => exists_jetNorm_firstOrder_le he m (hZ j) (hY' j)
    refine ⟨1 + ∑ j, C * (1 + B j + 1) * (C + 1), add_nonneg zero_le_one (Finset.sum_nonneg
      fun j _ => mul_nonneg (mul_nonneg hC (by linarith [hB j])) (by linarith)), fun u hu => ?_⟩
    set a := jetNorm e (m + 1) (systemApply σ Y e u) with ha
    set b := jetNorm e (m + 1) u with hb
    have ha0 : 0 ≤ a := jetNorm_nonneg _ _
    have hb0 : 0 ≤ b := jetNorm_nonneg _ _
    have hj : ∀ j, jetNorm e (m + 1) (Manifold.frameDeriv e j u) ≤
        C * (1 + B j + 1) * (C + 1) * (a + b) := fun j => by
      refine (hC' _ (contMDiff_frameDeriv' he j hu)).trans ?_
      rw [hcomm j u hu]
      have h1 := (jetNorm_add_le he m
        (contMDiff_frameDeriv' he j (contMDiff_systemApply he (σ := σ) hY hu))
        (contMDiff_firstOrder he (hZ j) (hY' j) hu)).trans
          (add_le_add (jetNorm_frameDeriv_le m _ j) (hB' j u hu))
      have h2 := jetNorm_frameDeriv_le (e := e) m u j
      have hBj := hB j
      refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC).trans ?_
      have h3 : a + B j * b + b ≤ (1 + B j + 1) * (a + b) := by nlinarith [mul_nonneg hBj ha0]
      have h4 : 0 ≤ C * (1 + B j + 1) * (a + b) := by positivity
      calc C * (a + B j * b + b) ≤ C * ((1 + B j + 1) * (a + b)) :=
            mul_le_mul_of_nonneg_left h3 hC
        _ = C * (1 + B j + 1) * 1 * (a + b) := by ring
        _ ≤ C * (1 + B j + 1) * (C + 1) * (a + b) := by
            gcongr
            linarith
    show meanNorm e u + _ ≤ _
    refine (add_le_add ((meanNorm_le_jetNorm (m + 1) u).trans (le_add_of_nonneg_left ha0))
      (Finset.sum_le_sum fun j _ => hj j)).trans_eq ?_
    rw [add_mul, one_mul, Finset.sum_mul]

end Hilbert

section Complete

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A sequence bounded in order one has a subsequence that is Cauchy in square mean. -/
theorem exists_subseq_cauchy_meanNorm [T2Space M] [CompactSpace M] {u : ℕ → M → P}
    (hu : ∀ n, ContMDiff I 𝓘(ℝ, P) ∞ (u n)) {C : ℝ} (hC : ∀ n, jetNorm e 1 (u n) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j →
      meanNorm e (u (φ i) - u (φ j)) < ε := by
  have hne : ∀ {v : M → P}, Continuous v → eLpNorm v 2 (Manifold.frameVolume e) ≠ ⊤ := fun hv =>
    (memLp_two_of_continuous he hv).eLpNorm_ne_top
  have hdc : ∀ n i, Continuous (Manifold.frameDeriv e i (u n)) := fun n i =>
    (contMDiff_frameDeriv' he i (hu n)).continuous
  obtain ⟨φ, L, hφ, hL, hlim⟩ := Manifold.SobolevEmbedding.exists_subseq_tendsto_eLpNorm he
    (f := u) (g := fun n i => Manifold.frameDeriv e i (u n))
    (fun n => memLp_two_of_continuous he (hu n).continuous)
    (fun n i => memLp_two_of_continuous he (hdc n i))
    (fun n i => Manifold.isWeakFrameDeriv_frameDeriv he i ((hu n).of_le (by simp)))
    (A := C.toNNReal) fun n => by
      have h := ENNReal.ofReal_le_ofReal (hC n)
      simp only [jetNorm, meanNorm] at h
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
        (Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg),
        ENNReal.ofReal_sum_of_nonneg fun i _ => ENNReal.toReal_nonneg] at h
      rw [ENNReal.ofReal_toReal (hne (hu n).continuous)] at h
      simp only [ENNReal.ofReal_toReal (hne (hdc n _))] at h
      exact h
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds
    (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) by simpa using half_pos hε)))
  refine ⟨N, fun i hi j hj => ?_⟩
  have hm : ∀ k, AEStronglyMeasurable (u (φ k) - L) (Manifold.frameVolume e) := fun k =>
    ((memLp_two_of_continuous he (hu _).continuous).sub hL).1
  have h : eLpNorm (u (φ i) - u (φ j)) 2 (Manifold.frameVolume e) < ENNReal.ofReal ε := by
    rw [← sub_sub_sub_cancel_right (u (φ i)) (u (φ j)) L]
    refine (eLpNorm_sub_le (hm i) (hm j) one_le_two).trans_lt ?_
    refine (ENNReal.add_lt_add (hN i hi) (hN j hj)).trans_eq ?_
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact ENNReal.toReal_lt_of_lt_ofReal h

/-- The limit in square mean of a sequence that is Cauchy in every order is of every Sobolev
class. -/
theorem memFrameL2Sobolev_of_tendsto [T2Space M] [CompactSpace M] (k : ℕ) {u : ℕ → M → P}
    (hu : ∀ n, ContMDiff I 𝓘(ℝ, P) ∞ (u n))
    (hC : ∀ m, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → jetNorm e m (u i - u j) < ε)
    {f : Lp P 2 (Manifold.frameVolume e)}
    (hf : Tendsto (fun n => (memLp_two_of_continuous he (hu n).continuous).toLp (u n)) atTop
      (𝓝 f)) : Manifold.MemFrameL2Sobolev he k f := by
  induction k generalizing u f with
  | zero => exact Lp.memLp f
  | succ k ih =>
    have := Manifold.isLocallyFiniteMeasure_frameVolume he
    have hdu : ∀ i n, ContMDiff I 𝓘(ℝ, P) ∞ (Manifold.frameDeriv e i (u n)) := fun i n =>
      contMDiff_frameDeriv' he i (hu n)
    have hsub : ∀ i a b, Manifold.frameDeriv e i (u a) - Manifold.frameDeriv e i (u b) =
        Manifold.frameDeriv e i (u a - u b) := fun i a b => by
      have hab : ContMDiff I 𝓘(ℝ, P) ∞ (u a - u b) := (hu a).sub (hu b)
      conv_lhs => rw [← sub_add_cancel (u a) (u b), frameDeriv_add' i hab (hu b)]
      rw [add_sub_cancel_right]
    have hd : ∀ i m, ∀ ε > 0, ∃ N, ∀ a, N ≤ a → ∀ b, N ≤ b →
        jetNorm e m (Manifold.frameDeriv e i (u a) - Manifold.frameDeriv e i (u b)) < ε :=
      fun i m ε hε => by
      obtain ⟨N, hN⟩ := hC (m + 1) ε hε
      exact ⟨N, fun a ha b hb => (hsub i a b ▸ jetNorm_frameDeriv_le m (u a - u b) i).trans_lt
        (hN a ha b hb)⟩
    have hlim : ∀ i, ∃ g : Lp P 2 (Manifold.frameVolume e), Tendsto (fun n =>
        (memLp_two_of_continuous he (hdu i n).continuous).toLp (Manifold.frameDeriv e i (u n)))
          atTop (𝓝 g) := fun i => by
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
      obtain ⟨N, hN⟩ := hd i 0 ε hε
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      exact hN a ha b hb
    choose g hg using hlim
    refine ⟨Lp.memLp f, fun i => g i, fun i => ⟨fun w hw hwc => ?_, ih (hdu i) (hd i) (hg i)⟩⟩
    set θ : M → ℝ := fun x => Manifold.frameDeriv e i w x + Manifold.frameDivergence he i x * w x
    have hθ : Continuous θ :=
      (Manifold.continuous_frameDeriv
        (Manifold.contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hw (by simp)).add
          ((Manifold.continuous_frameDivergence he i).mul hw.continuous)
    have hθc : HasCompactSupport θ := HasCompactSupport.of_compactSpace _
    refine ⟨Lp.integrable_smul_comp hw.continuous hwc (ContinuousLinearMap.id ℝ P) (g i),
      Lp.integrable_smul_comp hθ hθc (ContinuousLinearMap.id ℝ P) f, ?_⟩
    refine tendsto_nhds_unique
      (((Lp.continuous_integral_smul_comp hw.continuous hwc (ContinuousLinearMap.id ℝ P)).tendsto
        (g i)).comp (hg i)) ?_
    refine ((((Lp.continuous_integral_smul_comp hθ hθc (ContinuousLinearMap.id ℝ P)).tendsto
      f).comp hf).neg).congr fun n => ?_
    simp only [comp_apply, ContinuousLinearMap.id_apply]
    have e1 := MemLp.coeFn_toLp (memLp_two_of_continuous he (hdu i n).continuous)
    have e2 := MemLp.coeFn_toLp (memLp_two_of_continuous he (hu n).continuous)
    refine (congrArg Neg.neg (integral_congr_ae (g := fun x => θ x • u n x)
      (e2.mono fun x hx => by simp only [hx]))).trans (Eq.trans ?_ (integral_congr_ae
        (f := fun x => w x • Manifold.frameDeriv e i (u n) x)
        (e1.mono fun x hx => by simp only [hx])))
    exact ((Manifold.isWeakFrameDeriv_frameDeriv he i ((hu n).of_le (by simp)) w hw hwc).2.2).symm

/-- **A sequence that is Cauchy in every order has a smooth limit.** -/
theorem exists_contMDiff_tendsto_of_cauchy [T2Space M] [CompactSpace M] {u : ℕ → M → P}
    (hu : ∀ n, ContMDiff I 𝓘(ℝ, P) ∞ (u n))
    (hC : ∀ m, ∀ ε > 0, ∃ N, ∀ i, N ≤ i → ∀ j, N ≤ j → jetNorm e m (u i - u j) < ε) :
    ∃ v : M → P, ContMDiff I 𝓘(ℝ, P) ∞ v ∧ Tendsto (fun n => meanNorm e (u n - v)) atTop (𝓝 0) := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete
    (u := fun n => (memLp_two_of_continuous he (hu n).continuous).toLp (u n))
    (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hC 0 ε hε
      refine ⟨N, fun a ha b hb => ?_⟩
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      exact hN a ha b hb)
  obtain ⟨v, hv, hfv⟩ :=
    Manifold.SobolevEmbedding.exists_contMDiff_ae_eq_of_forall_memFrameL2Sobolev he
      fun k => memFrameL2Sobolev_of_tendsto he k hu hC hf
  refine ⟨v, hv, (tendsto_iff_norm_sub_tendsto_zero.mp hf).congr fun n => ?_⟩
  rw [Lp.norm_def, meanNorm]
  refine congrArg _ (eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans ?_))
  exact (MemLp.coeFn_toLp _).sub hfv

end Complete

end FarTopology.InstantonClosed
