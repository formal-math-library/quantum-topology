/-
The kernel and the range of an elliptic operator on a closed manifold.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.Manifold.EllipticGlobal.Estimate
import Canon.Lemmas.Manifold.EllipticPatch.Synth

/-!
# Kernel and range

The elliptic estimate with the interpolation between the sizes bounds the size of order
`k + m` by that of order `k` of the image and the size of order zero of the section.  With the
selection theorem of Rellich this makes the kernel finite dimensional and the range closed.

## Main results

* `EllipticPatch.Atlas.size_smul`, `EllipticPatch.Atlas.eq_zero_of_size`: the sizes are norms.
* `EllipticPatch.Atlas.exists_size_le_interpolate`: interpolation.
* `EllipticPatch.Atlas.IsAdapted.exists_estimate_zero`: the estimate with order zero.
* `EllipticPatch.Atlas.IsAdapted.finiteDimensional_ker`: the kernel.
* `EllipticPatch.Atlas.IsAdapted.exists_cauchy_preimage`: the closed range.
-/

open Bundle Set Function Filter EllipticTorus Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A Sobolev norm is homogeneous. -/
theorem sobNorm_const_smul (s : ℤ) (a : ℂ) (c : (ι → ℤ) → V) :
    sobNorm s (a • c) = ‖a‖ₑ * sobNorm s c := by
  rw [sobNorm, sobNorm, ← ellTwo_const_mul]
  exact congrArg ellTwo (funext fun n => by rw [Pi.smul_apply, enorm_smul]; ring)

omit [NormedSpace ℂ V] in
/-- A norm is bounded by a little of the next one and a multiple of the norm of order zero. -/
theorem exists_sobNorm_le_interpolate {R : ℝ} (hR : 0 < R) (s : ℤ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c : (ι → ℤ) → V,
      sobNorm s c ≤ C * sobNorm 0 c + ENNReal.ofReal R⁻¹ * sobNorm (s + 1) c := by
  classical
  refine ⟨∑ n ∈ (finite_setOf_weight_le (ι := ι) R).toFinset, ENNReal.ofReal (weight n ^ s),
    ENNReal.sum_ne_top.2 fun n _ => ENNReal.ofReal_ne_top, fun c => ?_⟩
  refine (sobNorm_le_indicator_add hR s c).trans (add_le_add ?_ le_rfl)
  refine (sobNorm_indicator_le (finite_setOf_weight_le R) s c).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => mul_le_mul' le_rfl ?_
  simpa using enorm_mul_le_sobNorm 0 c n

end EllipticTorus

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

variable {A : Atlas n M}

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- The coefficients of a scalar multiple of a piece. -/
theorem Atlas.pieceCoeffs_smul (hA : A.Fits F V) (i : Fin A.card) (c : 𝕜)
    (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.pieceCoeffs i (c • s) = toC 𝕜 c • A.pieceCoeffs i s := by
  set P := A.patch i
  set e := trivializationAt F V (A.center i)
  have hread : P.cread 𝕜 e (c • A.piece i s).1 = fun y => toC 𝕜 c • P.cread 𝕜 e (A.piece i s).1 y := by
    funext y
    rw [Patch.cread, Patch.cread, ← cplx_smul]
    congr 1
    by_cases hy : y ∈ P.chart.target
    · rw [P.read_of_mem _ hy, P.read_of_mem _ hy]
      exact (e.linear 𝕜 (hA i (P.chart.map_target hy))).map_smul c _
    · simp [Patch.read, hy]
  rw [Atlas.pieceCoeffs, Atlas.piece, map_smul, Patch.coeffs]
  funext m
  rw [Pi.smul_apply]
  show coeff (P.cread 𝕜 e (c • A.piece i s).1) m = _
  simp only [hread, coeff, smul_comm (character (-m) _) (toC 𝕜 c),
    MeasureTheory.integral_smul]
  rfl

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- The sizes are homogeneous. -/
theorem Atlas.size_smul (hA : A.Fits F V) (k : ℤ) (c : 𝕜) (s : contMDiffSections (𝓡 n) 𝕜 F V) :
    A.size k (c • s) = ‖c‖ₑ * A.size k s := by
  have hc : ‖toC 𝕜 c‖ₑ = ‖c‖ₑ := by rw [← ofReal_norm, norm_toC, ofReal_norm]
  simp only [Atlas.size, Atlas.pieceCoeffs_smul hA, sobNorm_const_smul, hc, Finset.mul_sum]

/-- A section of vanishing size is zero. -/
theorem Atlas.eq_zero_of_size (hA : A.Fits F V) {k : ℤ} {s : contMDiffSections (𝓡 n) 𝕜 F V}
    (h : A.size k s = 0) : s = 0 := by
  rw [← Atlas.sum_piece A s]
  refine Finset.sum_eq_zero fun i _ => Subtype.ext ?_
  have hzero : A.pieceCoeffs i s = 0 := by
    funext m
    have h1 := (enorm_mul_le_sobNorm k (A.pieceCoeffs i s) m).trans_eq
      (Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i))
    rcases mul_eq_zero.1 (le_antisymm h1 bot_le) with h2 | h2
    · exact absurd (ENNReal.ofReal_eq_zero.1 h2) (not_le.2 (zpow_pos (weight_pos m) _))
    · simpa using h2
  obtain ⟨θ, hθ1, hθ⟩ := exists_cutoff_eq_one (n := n) (isClosed_tsupport (A.weight i))
    (A.patch i).chart.open_source (A.tsupport_subset i)
  have hsupp : (A.patch i).SupportedIn (A.piece i s).1 :=
    supportedIn_smulFun _ _ (A.tsupport_subset i) s
  rw [← (A.patch i).synth_coeffs (hA i) (θ := θ) hsupp fun x => by
    by_cases hx : x ∈ tsupport (A.weight i)
    exacts [Or.inl (hθ1 x hx), Or.inr (by simp [Atlas.piece, image_eq_zero_of_notMem_tsupport hx])]]
  funext x
  change (A.patch i).synth 𝕜 _ θ (A.pieceCoeffs i s) x = 0
  rw [hzero]
  by_cases hx : x ∈ (A.patch i).chart.source
  · rw [Patch.synth, (A.patch i).unread_of_mem _ hx,
      show fourierSeries (0 : (Fin n → ℤ) → CoordSpace 𝕜 F) = 0 from
        funext fun y => by simp [fourierSeries],
      Pi.zero_apply, map_zero, smul_zero,
      ← (trivializationAt F V (A.center i)).symmL_apply (R := ℝ) (hA i hx), map_zero]
  · exact (A.patch i).unread_of_notMem _ hx

omit [IsManifold (𝓡 n) ∞ M] [CompactSpace M] [T2Space M] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- A size is bounded by a little of the next one and a multiple of the size of order zero. -/
theorem Atlas.exists_size_le_interpolate (A : Atlas n M) {R : ℝ} (hR : 0 < R) (k : ℤ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s : contMDiffSections (𝓡 n) 𝕜 F V,
      A.size k s ≤ C * A.size 0 s + ENNReal.ofReal R⁻¹ * A.size (k + 1) s := by
  obtain ⟨C, hC, h⟩ := exists_sobNorm_le_interpolate (ι := Fin n) (V := CoordSpace 𝕜 F) hR k
  refine ⟨C, hC, fun s => ?_⟩
  simp only [Atlas.size, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h _

variable {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}

/-- The elliptic estimate with the size of order zero. -/
theorem Atlas.IsAdapted.exists_estimate_zero (h : A.IsAdapted (m + 1) D) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ s,
      A.size ((k + (m + 1) : ℕ) : ℤ) s ≤ C * (A.size k (D s) + A.size 0 s) := by
  obtain ⟨C, hC, hest⟩ := h.exists_estimate k
  set R : ℝ := 2 * C.toReal + 1
  have hR : 0 < R := by positivity
  obtain ⟨C₁, hC₁, hint⟩ :=
    A.exists_size_le_interpolate (𝕜 := 𝕜) (F := F) (V := V) hR ((k + m : ℕ) : ℤ)
  have hhalf : C * ENNReal.ofReal R⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_inv_le_iff₀ hR]
    simp only [R]
    linarith
  refine ⟨2 * (C * (1 + C₁)), ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top hC
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC₁⟩)), fun s => ?_⟩
  set X := A.size ((k + (m + 1) : ℕ) : ℤ) s
  set Y := C * (1 + C₁) * (A.size k (D s) + A.size 0 s)
  have hX : X ≠ ⊤ := Atlas.size_ne_top h.fits _ s
  have key : X ≤ Y + 2⁻¹ * X := by
    refine (hest s).trans ((mul_le_mul' le_rfl (add_le_add le_rfl (hint s))).trans ?_)
    rw [show ((k + m : ℕ) : ℤ) + 1 = ((k + (m + 1) : ℕ) : ℤ) by push_cast; ring]
    calc C * (A.size k (D s) + (C₁ * A.size 0 s + ENNReal.ofReal R⁻¹ * X))
        = C * (A.size k (D s) + C₁ * A.size 0 s) + C * ENNReal.ofReal R⁻¹ * X := by ring
      _ ≤ _ := by
        refine add_le_add ?_ (mul_le_mul' hhalf le_rfl)
        simp only [Y, mul_assoc]
        refine mul_le_mul' le_rfl ?_
        rw [mul_add (1 + C₁)]
        exact add_le_add (le_mul_of_one_le_left bot_le le_self_add)
          (mul_le_mul' le_add_self le_rfl)
  have h2 : 2 * X ≤ 2 * Y + X := by
    refine (mul_le_mul' le_rfl key).trans_eq ?_
    rw [mul_add, ← mul_assoc (2 : ℝ≥0∞) 2⁻¹, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  rw [two_mul X] at h2
  rw [mul_assoc]
  exact (ENNReal.add_le_add_iff_right hX).1 h2

variable (𝕜) in
/-- The size as a seminorm. -/
def Atlas.sizeSeminorm (hA : A.Fits F V) (k : ℤ) : Seminorm 𝕜 (contMDiffSections (𝓡 n) 𝕜 F V) :=
  Seminorm.of (fun s => (A.size k s).toReal)
    (fun s t => (ENNReal.toReal_mono (ENNReal.add_ne_top.2
      ⟨Atlas.size_ne_top hA k s, Atlas.size_ne_top hA k t⟩) (Atlas.size_add_le hA k s t)).trans
        ENNReal.toReal_add_le)
    (fun c s => by rw [Atlas.size_smul hA, ENNReal.toReal_mul, toReal_enorm])

omit [IsManifold (𝓡 n) ∞ M] in
/-- An inequality between sizes, for the seminorms. -/
theorem Atlas.sizeSeminorm_le (hA : A.Fits F V) (hA' : A.Fits F' W) {k l : ℤ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {t : contMDiffSections (𝓡 n) 𝕜 F' W} {s : contMDiffSections (𝓡 n) 𝕜 F V}
    (h : A.size k t ≤ C * A.size l s) :
    Atlas.sizeSeminorm 𝕜 hA' k t ≤ C.toReal * Atlas.sizeSeminorm 𝕜 hA l s :=
  (ENNReal.toReal_mono (ENNReal.mul_ne_top hC (Atlas.size_ne_top hA l s)) h).trans_eq
    ENNReal.toReal_mul

omit [IsManifold (𝓡 n) ∞ M] in
/-- A sequence Cauchy for a size is Cauchy for the seminorm, and conversely. -/
theorem Atlas.cauchy_sizeSeminorm_iff (hA : A.Fits F V) (k : ℤ)
    (s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V) :
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, Atlas.sizeSeminorm 𝕜 hA k (s a - s b) ≤ ε) ↔
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (s a - s b) ≤ ε := by
  constructor
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | hεt
    · exact ⟨0, fun a _ b _ => le_top⟩
    · obtain ⟨N, hN⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' hεt)
      exact ⟨N, fun a ha b hb =>
        (ENNReal.toReal_le_toReal (Atlas.size_ne_top hA k _) hεt).1 (hN a ha b hb)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨N, fun a ha b hb => ENNReal.toReal_le_of_le_ofReal hε.le (hN a ha b hb)⟩

/-- The hypotheses of the estimate for the seminorms. -/
theorem Atlas.IsAdapted.seminorm_data (h : A.IsAdapted (m + 1) D) :
    ∃ C₁ C : ℝ, (∀ s, Atlas.sizeSeminorm 𝕜 h.fits' 0 (D s) ≤
        C₁ * Atlas.sizeSeminorm 𝕜 h.fits ((m + 1 : ℕ) : ℤ) s) ∧
      (∀ s, Atlas.sizeSeminorm 𝕜 h.fits 0 s ≤
        1 * Atlas.sizeSeminorm 𝕜 h.fits ((m + 1 : ℕ) : ℤ) s) ∧
      (∀ s, Atlas.sizeSeminorm 𝕜 h.fits ((m + 1 : ℕ) : ℤ) s ≤
        C * (Atlas.sizeSeminorm 𝕜 h.fits' 0 (D s) + Atlas.sizeSeminorm 𝕜 h.fits 0 s)) ∧
      ∀ s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
        (∀ j, Atlas.sizeSeminorm 𝕜 h.fits ((m + 1 : ℕ) : ℤ) (s j) ≤ 2) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
          Atlas.sizeSeminorm 𝕜 h.fits 0 (s (φ a) - s (φ b)) ≤ ε := by
  obtain ⟨C₁, hC₁, hb⟩ := h.bounded (m + 1) D h.isDifferentialOperator 0
  obtain ⟨C, hC, hest⟩ := h.exists_estimate_zero 0
  simp only [zero_add, Nat.cast_zero] at hb hest
  refine ⟨C₁.toReal, C.toReal, fun s => Atlas.sizeSeminorm_le h.fits h.fits' hC₁ (hb s),
    fun s => ?_, fun s => ?_, fun s hs => ?_⟩
  · rw [one_mul]
    exact ENNReal.toReal_mono (Atlas.size_ne_top h.fits _ s)
      (Atlas.size_mono (Int.natCast_nonneg _) s)
  · refine (ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2
      ⟨Atlas.size_ne_top h.fits' _ _, Atlas.size_ne_top h.fits _ _⟩)) (hest s)).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (Atlas.size_ne_top h.fits' _ _)
      (Atlas.size_ne_top h.fits _ _)]
    rfl
  · obtain ⟨φ, hφ, hc⟩ := Atlas.exists_subseq_cauchy h.fits 0 (C := 2) (by simp) (s := s) fun j =>
      (Atlas.size_mono (show (0 : ℤ) + 1 ≤ ((m + 1 : ℕ) : ℤ) by push_cast; omega) _).trans
        ((ENNReal.toReal_le_toReal (Atlas.size_ne_top h.fits _ _) (by simp)).1
          ((hs j).trans_eq (by norm_num)))
    exact ⟨φ, hφ, (Atlas.cauchy_sizeSeminorm_iff h.fits 0 fun j => s (φ j)).2 hc⟩

/-- The kernel of an elliptic operator is finite dimensional. -/
theorem Atlas.IsAdapted.finiteDimensional_ker (h : A.IsAdapted (m + 1) D) :
    FiniteDimensional 𝕜 (LinearMap.ker D) := by
  obtain ⟨C₁, C, h1, h2, h3, h4⟩ := h.seminorm_data
  refine EllipticFredholm.finiteDimensional_ker_of_seminorm h1 h2 h3 h4 fun s _ hs => ?_
  exact Atlas.eq_zero_of_size h.fits
    ((ENNReal.toReal_eq_zero_iff _).1 hs |>.resolve_right (Atlas.size_ne_top h.fits _ s))

/-- The range of an elliptic operator is closed: a sequence of sections Cauchy in the size of
order zero which is, up to a null sequence, a sequence of images is one of images of a sequence
Cauchy in the size of the order of the operator. -/
theorem Atlas.IsAdapted.exists_cauchy_preimage (h : A.IsAdapted (m + 1) D)
    {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V} {g : ℕ → contMDiffSections (𝓡 n) 𝕜 F' W}
    (hg : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size 0 (g a - g b) ≤ ε)
    (hsg : Tendsto (fun j => A.size 0 (D (s j) - g j)) atTop (𝓝 0)) :
    ∃ s' : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N,
        A.size ((m + 1 : ℕ) : ℤ) (s' a - s' b) ≤ ε) ∧
      Tendsto (fun j => A.size 0 (D (s' j) - g j)) atTop (𝓝 0) := by
  obtain ⟨C₁, C, h1, h2, h3, h4⟩ := h.seminorm_data
  set r := Atlas.sizeSeminorm 𝕜 (A := A) h.fits' 0
  have hnull : Tendsto (fun j => r (D (s j) - g j)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsg
    rwa [ENNReal.toReal_zero] at this
  have hDs : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, r (D (s a) - D (s b)) ≤ ε := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := (Atlas.cauchy_sizeSeminorm_iff h.fits' 0 g).2 hg (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hnull.eventually_le_const (show 0 < ε / 3 by positivity))
    refine ⟨max N₁ N₂, fun a ha b hb => ?_⟩
    have e : D (s a) - D (s b) = (D (s a) - g a) + (g a - g b) - (D (s b) - g b) := by abel
    rw [e]
    have t1 := map_sub_le_add r ((D (s a) - g a) + (g a - g b)) (D (s b) - g b)
    have t2 := map_add_le_add r (D (s a) - g a) (g a - g b)
    have ha' := hN₂ a (le_of_max_le_right ha)
    have hb' := hN₂ b (le_of_max_le_right hb)
    have hab := hN₁ a (le_of_max_le_left ha) b (le_of_max_le_left hb)
    linarith
  obtain ⟨s', hs', hlim⟩ :=
    EllipticFredholm.exists_cauchy_preimage_of_seminorm h1 h2 h3 h4 hDs
  refine ⟨s', (Atlas.cauchy_sizeSeminorm_iff h.fits _ s').1 hs', ?_⟩
  have hr : Tendsto (fun j => r (D (s' j) - g j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => apply_nonneg r _) (fun j => ?_) (by simpa using hlim.add hnull)
    have := map_add_le_add r (D (s' j) - D (s j)) (D (s j) - g j)
    rwa [sub_add_sub_cancel] at this
  have := ENNReal.tendsto_ofReal hr
  rw [ENNReal.ofReal_zero] at this
  exact this.congr fun j => ENNReal.ofReal_toReal (Atlas.size_ne_top h.fits' 0 _)

end EllipticPatch
