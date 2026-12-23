import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthFlatCoord
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthHandle
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthInsertion
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stabilisation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A birth of different signs is a stabilisation

In the coordinates in which the function without critical points is linear the old side is a
half-space, and the level with the birth carries the boundaries of the two discs of the model.

## Main results

* `exists_boundaryCurve`: the boundary of an embedded disc as a curve;
* `IsBirth.exists_levelChart`, `IsBirth.exists_levelDisc`: the chart and the discs of a
  stabilisation;
* `IsBirth.isStabilisationSet`: the stabilisation.
-/

noncomputable section

open Set Filter Metric Function Real
open scoped Manifold ContDiff Topology

namespace Canon

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The boundary of an immersed injective disc is a simple closed curve, passing the image of `-1`
at the parameter `1 / 2` with the image of `-2 π i` as velocity. -/
theorem exists_boundaryCurve {d : ℂ → M} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d z))
    (hinj : InjOn d (closedBall 0 1)) :
    ∃ γ : SimpleClosedCurve (𝓡 3) M, γ.range = d '' sphere 0 1 ∧ γ (1 / 2) = d (-1) ∧
      γ.velocity (1 / 2) = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d (-1) (-(2 * π : ℝ) • Complex.I) := by
  set c : ℝ → ℂ := fun t => Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I)
  have hcn : ∀ t, ‖c t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => ((2 * π * t : ℝ) : ℂ) * Complex.I)
      (((2 * π : ℝ) : ℂ) * Complex.I) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
    simpa using h
  have hcd : ∀ t, HasDerivAt c (c t * (((2 * π : ℝ) : ℂ) * Complex.I)) t := fun t => (hlin t).cexp
  have hcs : ContDiff ℝ ∞ c :=
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)).cexp
  have hcf : ∀ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) c t (1 : ℝ) =
      c t * (((2 * π : ℝ) : ℂ) * Complex.I) := fun t => by
    rw [mfderiv_eq_fderiv]
    show (fderiv ℝ c t : ℝ →L[ℝ] ℂ) 1 = _
    rw [(hcd t).hasFDerivAt.fderiv]
    simp
  have hvel : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (d ∘ c) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d (c t) (c t * (((2 * π : ℝ) : ℂ) * Complex.I)) := fun t => by
    rw [mfderiv_comp t (hd.mdifferentiableAt (by simp))
      (hcs.contMDiff.mdifferentiableAt (by simp)), ← hcf t]
    rfl
  refine ⟨⟨d ∘ c, hd.comp hcs.contMDiff, fun t => congrArg d ?_, fun s t hst => ?_,
    fun t h0 => ?_⟩, ?_, congrArg d ?_, ?_⟩
  · simp only [c]
    rw [show ((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hinj
      (mem_closedBall_zero_iff.2 (hcn s).le) (mem_closedBall_zero_iff.2 (hcn t).le) hst)
    refine ⟨-n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    push_cast
    nlinarith [Real.pi_pos]
  · rw [hvel] at h0
    have := himm (c t) (hcn t).le (h0.trans (map_zero _).symm)
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero) this
  · ext x
    refine ⟨fun ⟨t, ht⟩ => ⟨c t, mem_sphere_zero_iff_norm.2 (hcn t), ht⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    refine ⟨Complex.arg z / (2 * π), congrArg d ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at this
    simp only [c]
    rw [mul_div_cancel₀ _ two_pi_pos.ne']
    exact this
  · show c (1 / 2) = -1
    simp only [c]
    rw [show (2 * π * (1 / 2) : ℝ) = π by ring, Complex.exp_pi_mul_I]
  · show mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (d ∘ c) (1 / 2) (1 : ℝ) = _
    have e : c (1 / 2) = -1 := by
      simp only [c]
      rw [show (2 * π * (1 / 2) : ℝ) = π by ring, Complex.exp_pi_mul_I]
    rw [hvel, e]
    congr 1
    simp
    rfl

/-- Along the vertical through `-1` the disc runs along its second axis. -/
theorem fderiv_ovalDisc_neg_one (σ : ℝ) (i : Fin 3) :
    ovalDisc σ i (-1) = 0 ∧ fderiv ℝ (ovalDisc σ i) (-1) Complex.I =
      √(ovalWidth (-1)) • EuclideanSpace.single i (1 : ℝ) := by
  have hline : ∀ r : ℝ, r ^ 2 ≤ 1 → ovalDisc σ i (-1 + r • Complex.I) =
      r • (√(ovalWidth (-1)) • EuclideanSpace.single i (1 : ℝ)) := fun r hr => by
    have hn : ‖(-1 : ℂ) + r • Complex.I‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      nlinarith
    rw [ovalDisc, squash_eq_self hn]
    simp [smul_smul]
  refine ⟨by simpa using hline 0 (by norm_num), ?_⟩
  have h1 : HasDerivAt (fun r : ℝ => ovalDisc σ i (-1 + r • Complex.I))
      (√(ovalWidth (-1)) • EuclideanSpace.single i (1 : ℝ)) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq (f := fun r : ℝ =>
      r • (√(ovalWidth (-1)) • EuclideanSpace.single i (1 : ℝ))) ?_ ?_
    · simpa using (hasDerivAt_id (0 : ℝ)).smul_const
        (√(ovalWidth (-1)) • EuclideanSpace.single i (1 : ℝ))
    · filter_upwards [((continuous_id.pow 2).tendsto (0 : ℝ)).eventually
        (eventually_le_nhds (show (id (0 : ℝ)) ^ 2 < 1 by norm_num))] with r hr
      exact hline r hr
  have h2 := ((contDiff_ovalDisc σ i).differentiable (by simp) (-1)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add (-1 : ℂ)) (by simp)
  simpa using (h1.unique h2).symm

/-- Two discs of opposite signs meet on their boundaries only in the origin. -/
theorem ovalDisc_eq_iff {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) {z w : ℂ} (hz : ‖z‖ = 1)
    (hw : ‖w‖ = 1) (h : ovalDisc 1 i z = ovalDisc (-1) j w) : z = -1 := by
  have h0 := congrArg (fun p : Space => p 0) h
  simp only [ovalDisc_apply_zero hi, ovalDisc_apply_zero hj,
    squash_eq_self (show ‖z‖ ^ 2 ≤ 2 by rw [hz]; norm_num),
    squash_eq_self (show ‖w‖ ^ 2 ≤ 2 by rw [hw]; norm_num)] at h0
  have hzre := abs_le.1 ((Complex.abs_re_le_norm z).trans_eq hz)
  have hwre := abs_le.1 ((Complex.abs_re_le_norm w).trans_eq hw)
  have hre : z.re = -1 := by nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have him : z.im = 0 := (pow_eq_zero_iff two_ne_zero).1 (show z.im ^ 2 = 0 by
    rw [hre] at hn; linarith)
  exact Complex.ext (by simpa using hre) (by simpa using him)

variable {s s' : ℝ}

/-- The ball of radius `60` in the flattened coordinates scaled down by `1000` lies in the ball
of radius `128` of the coordinates. -/
theorem norm_le_of_scaled_flat_lt (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) {w : Space}
    (h60 : (flat s s' w / 1000) ^ 2 + w 1 ^ 2 + w 2 ^ 2 < 3600) : ‖w‖ ≤ 128 := by
  have hs1 : |s| = 1 := by rcases sq_eq_one_iff.1 hs with h | h <;> simp [h]
  have hs1' : |s'| = 1 := by rcases sq_eq_one_iff.1 hs' with h | h <;> simp [h]
  have hq' := abs_le.1 ((abs_add_le (s * w 1 ^ 2) (s' * w 2 ^ 2)).trans
    (le_of_eq (by simp [abs_mul, hs1, hs1'] : _ = w 1 ^ 2 + w 2 ^ 2)))
  have hf := abs_le.1 (abs_le_of_sq_le_sq
    (show (flat s s' w / 1000) ^ 2 ≤ (60 : ℝ) ^ 2 by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)])
    (by norm_num))
  simp only [flat] at hf
  have hu0 : -80 ≤ w 0 := by
    by_contra! hlt
    have := strictMono_cubic hlt
    norm_num at this
    nlinarith [sq_nonneg (flat s s' w / 1000)]
  have hu1 : w 0 ≤ 80 := by
    by_contra! hlt
    have := strictMono_cubic hlt
    norm_num at this
    nlinarith [sq_nonneg (flat s s' w / 1000)]
  have hn : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg w, sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (flat s s' w / 1000)]

/-- The ball of radius `46` of the coordinates lies in the ball of radius `60` of the flattened
ones scaled down by `1000`. -/
theorem scaled_flat_lt_of_norm_le (hs : s ^ 2 = 1) (hs' : s' ^ 2 = 1) {y : Space}
    (hy : ‖y‖ ≤ 46) : (flat s s' y / 1000) ^ 2 + y 1 ^ 2 + y 2 ^ 2 < 3600 := by
  have hs1 : |s| = 1 := by rcases sq_eq_one_iff.1 hs with h | h <;> simp [h]
  have hs1' : |s'| = 1 := by rcases sq_eq_one_iff.1 hs' with h | h <;> simp [h]
  have hn : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ 2116 := by nlinarith [norm_nonneg y]
  have hu := abs_le.1 (abs_le_of_sq_le_sq
    (show y 0 ^ 2 ≤ (46 : ℝ) ^ 2 by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]) (by norm_num))
  have c1 := strictMono_cubic.monotone hu.1
  have c2 := strictMono_cubic.monotone hu.2
  norm_num at c1 c2
  have hq' := abs_le.1 ((abs_add_le (s * y 1 ^ 2) (s' * y 2 ^ 2)).trans
    (le_of_eq (by simp [abs_mul, hs1, hs1'] : _ = y 1 ^ 2 + y 2 ^ 2)))
  have hf : (flat s s' y / 1000) ^ 2 ≤ 35 ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> simp only [flat] <;> nlinarith [sq_nonneg (y 0)]
  nlinarith [sq_nonneg (y 0)]

/-- The chart contracting Euclidean space onto a ball about the origin keeps the signs of the
coordinates. -/
theorem univBall_zero_symm_apply_neg_iff {r : ℝ} (hr : 0 < r) {y : Space}
    (hy : y ∈ ball (0 : Space) r) (i : Fin 3) :
    (OpenPartialHomeomorph.univBall (0 : Space) r).symm y i < 0 ↔ y i < 0 := by
  set b₀ := OpenPartialHomeomorph.univBall (0 : Space) r
  have hy' := b₀.right_inv ((OpenPartialHomeomorph.univBall_target (0 : Space) hr).symm ▸ hy : y ∈ b₀.target)
  set w := b₀.symm y
  obtain ⟨q, hq, hwy⟩ : ∃ q > (0 : ℝ), b₀ w = q • w := by
    refine ⟨r * (√(1 + ‖w‖ ^ 2))⁻¹, by positivity, ?_⟩
    simp [b₀, OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.trans',
      PartialEquiv.trans', OpenPartialHomeomorph.unitBallBall_apply,
      OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  rw [← hy', hwy, PiLp.smul_apply, smul_eq_mul]
  exact ⟨fun h => mul_neg_of_pos_of_neg hq h, fun h => by
    by_contra! h0
    nlinarith⟩

variable [IsManifold (𝓡 3) ∞ M] {G G' h : M → ℝ} {a c : ℝ}
  {ψ : OpenPartialHomeomorph M Space}

/-- A birth has a chart onto the whole space containing its support, in which the first coordinate
is negative where the function without critical points is below the level of the birth. -/
theorem IsBirth.exists_levelChart (hb : IsBirth G G' s s' a c ψ) :
    ∃ φ : OpenPartialHomeomorph M Space, φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      φ.target = univ ∧ φ.source ⊆ ψ.source ∧
      (∀ x ∈ φ.source, φ x 0 < 0 ↔ flat s s' (ψ x) < 0) ∧
      ∀ x ∈ ψ.source, ψ x ∈ closedBall (0 : Space) 46 → x ∈ φ.source := by
  let S : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0 / 1000, p 1, p 2]
      invFun := fun p => !₂[p 0 * 1000, p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_div_assoc]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }
  set T := (flatCoord s s').trans S.toHomeomorph
  set e := ψ.transHomeomorph T
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff hb.mem_atlas T
      (S.contDiff.comp (contDiff_flatCoord s s'))
      ((contDiff_flatCoord_symm s s').comp S.symm.contDiff)
  have hT : ∀ y : Space, ‖T y‖ ^ 2 = (flat s s' y / 1000) ^ 2 + y 1 ^ 2 + y 2 ^ 2 := fun y => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hball : ball (0 : Space) 60 ⊆ e.target := by
    intro y hy
    refine hb.closedBall_subset (mem_closedBall_zero_iff.2 ?_)
    obtain ⟨w, rfl⟩ := T.surjective y
    rw [mem_ball_zero_iff] at hy
    suffices h128 : ‖w‖ ≤ 128 from (T.symm_apply_apply w).symm ▸ h128
    exact norm_le_of_scaled_flat_lt hb.sq hb.sq' ((hT w).symm ▸ by nlinarith [norm_nonneg (T w)])
  set b₀ := OpenPartialHomeomorph.univBall (0 : Space) 60
  set φ := e.trans b₀.symm
  have hbt : b₀.target = ball 0 60 := OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have hφs : φ.source = e.source ∩ e ⁻¹' ball 0 60 := by simp [φ, hbt]
  have hφt : φ.target = univ := by
    refine eq_univ_of_forall fun y => ⟨by simp [b₀], hball ?_⟩
    rw [← hbt]
    exact b₀.map_source (by simp [b₀])
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
    refine φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn).comp
        ((contMDiffOn_of_mem_maximalAtlas he).mono (hφs ▸ inter_subset_left)) fun x hx =>
          (hφs ▸ hx : x ∈ e.source ∩ e ⁻¹' ball 0 60).2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas he).comp
        (OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn
        fun y hy => hball (hbt ▸ b₀.map_source (by simp [b₀]))
  refine ⟨φ, hφ, hφt, hφs ▸ inter_subset_left, fun x hx => ?_, fun x hx hx46 => ?_⟩
  · rw [hφs] at hx
    refine Iff.trans (univBall_zero_symm_apply_neg_iff (y := e x) (by norm_num) hx.2 0) ?_
    show flat s s' (ψ x) / 1000 < 0 ↔ _
    rw [div_lt_iff₀ (by norm_num), zero_mul]
  · rw [hφs]
    refine ⟨hx, mem_ball_zero_iff.2 ?_⟩
    have := scaled_flat_lt_of_norm_le hb.sq hb.sq' (mem_closedBall_zero_iff.1 hx46)
    show ‖T (ψ x)‖ < 60
    nlinarith [hT (ψ x), norm_nonneg (T (ψ x))]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The disc of a sign on the level of a birth has as boundary a curve in the level of the
function, through the centre along the axis of the disc, and lies in the set of that sign. -/
theorem IsBirth.exists_levelDisc (hb : IsBirth G G' s s' a c ψ) {k : M → ℝ}
    (hk : ∀ x ∈ ψ.source, k x = G' x - c) {σ : ℝ} {i : Fin 3} (hσ : σ ^ 2 = 1) (hi0 : i ≠ 0)
    (hi : i = 1 ∧ s = σ ∨ i = 2 ∧ s' = σ) {W : Set M}
    (hW : ∀ x ∈ ψ.symm '' closedBall (0 : Space) 46, σ * k x < 0 → x ∈ W) :
    ∃ γ : SimpleClosedCurve (𝓡 3) M, γ.range = ψ.symm '' (ovalDisc σ i '' sphere 0 1) ∧
      γ.range ⊆ ψ.symm '' closedBall (0 : Space) 46 ∧ (∀ t, k (γ t) = 0) ∧
      γ (1 / 2) = ψ.symm 0 ∧ γ.velocity (1 / 2) = mfderiv (𝓡 3) (𝓡 3) ψ.symm 0
        ((-(2 * π) * √(ovalWidth (-1))) • EuclideanSpace.single i (1 : ℝ)) ∧
      γ.BoundsSmoothDiscIn W := by
  have ha := hb.scale_pos
  have hKt : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset
  have hψK : ∀ z, ovalDisc σ i z ∈ closedBall (0 : Space) 46 := fun z =>
    mem_closedBall_zero_iff.2 ((norm_ovalDisc_le hσ i z).trans (by norm_num))
  have hkd : ∀ z, k (ψ.symm (ovalDisc σ i z)) =
      a * (σ * ovalWidth (squash z).re * (‖squash z‖ ^ 2 - 1)) := fun z => by
    rw [hk _ (ψ.map_target (hKt (hψK z))), hb.eq_height _ (ψ.map_target (hKt (hψK z))),
      ψ.right_inv (hKt (hψK z)), height_ovalDisc hσ hi z]
    ring
  have ht : ∀ z, ovalDisc σ i z ∈ ψ.target := fun z => hKt (hψK z)
  have hψs : ∀ y ∈ ψ.target, MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm y := fun y hy =>
    (contMDiffAt_symm_of_mem_maximalAtlas hb.mem_atlas hy).mdifferentiableAt (by simp)
  have hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (ψ.symm ∘ ovalDisc σ i) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).comp_contMDiff
      (contDiff_ovalDisc σ i).contMDiff ht
  have hmf : ∀ z, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ.symm ∘ ovalDisc σ i) z =
      (mfderiv (𝓡 3) (𝓡 3) ψ.symm (ovalDisc σ i z)).comp (fderiv ℝ (ovalDisc σ i) z) := fun z => by
    rw [mfderiv_comp z (hψs _ (ht z))
      ((contDiff_ovalDisc σ i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  have hψmd : ψ.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp)⟩
  have himm : ∀ z, ‖z‖ ≤ 1 → Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (ψ.symm ∘ ovalDisc σ i) z) :=
    fun z hz => by
      rw [hmf]
      exact ((hψmd.symm.mfderiv_injective (ht z)).comp (fderiv_ovalDisc_injective hσ hi0 hz) :)
  have hinj : InjOn (ψ.symm ∘ ovalDisc σ i) (closedBall 0 1) :=
    ψ.symm.injOn.comp (injOn_ovalDisc hσ hi0) fun z _ => ht z
  obtain ⟨γ, hγr, hγ0, hγv⟩ := exists_boundaryCurve hd himm hinj
  have h0 := fderiv_ovalDisc_neg_one σ i
  refine ⟨γ, by rw [hγr, image_comp], hγr ▸ ?_, fun t => ?_, hγ0.trans (congrArg ψ.symm h0.1), ?_,
    ψ.symm ∘ ovalDisc σ i, hd, himm, hinj, hγr.symm, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨_, hψK z, rfl⟩
  · obtain ⟨z, hz, hzt⟩ : γ t ∈ (ψ.symm ∘ ovalDisc σ i) '' sphere 0 1 := hγr ▸ ⟨t, rfl⟩
    rw [← hzt, Function.comp_apply, hkd, squash_eq_self (by
      rw [mem_sphere_zero_iff_norm.1 hz]; norm_num), mem_sphere_zero_iff_norm.1 hz]
    ring
  · rw [hγv, hmf, h0.1]
    show mfderiv (𝓡 3) (𝓡 3) ψ.symm 0 (fderiv ℝ (ovalDisc σ i) (-1) (-(2 * π : ℝ) • Complex.I)) = _
    rw [map_smul, h0.2, smul_smul]
  · rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    refine hW _ ⟨_, hψK z, rfl⟩ ?_
    rw [Function.comp_apply, hkd, squash_eq_self (by nlinarith [norm_nonneg z])]
    have h1 : ‖z‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg z]
    have h2 := ovalWidth_pos (x := z.re) ((Complex.abs_re_le_norm z).trans (by linarith))
    nlinarith [mul_neg_of_pos_of_neg (mul_pos ha h2) h1]

/-- A birth of different signs on the level of a cut stabilises its lower side. -/
theorem IsBirth.isStabilisationSet (hb : IsBirth G G' s s' a c ψ) (hss : s ≠ s')
    (hlevel : ∀ x ∈ ψ.source, h x = G x - c) {k : M → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hke : ∀ x, k x = h x + (G' x - G x)) (hreg : ∀ x, k x = 0 → ¬IsCriticalPoint (𝓡 3) k x) :
    IsStabilisationSet {x | h x < 0} {x | k x < 0} := by
  classical
  have ha := hb.scale_pos
  obtain ⟨φ, hφ, hφt, hφψ, hsign, hcore⟩ := hb.exists_levelChart
  set K := ψ.symm '' closedBall 0 46
  have hKt : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset
  have hKφ : K ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact hcore _ (ψ.map_target (hKt hy)) (by rwa [ψ.right_inv (hKt hy)])
  obtain ⟨R₀, hR₀⟩ : ∃ R, ∀ x ∈ K, ‖φ x‖ ≤ R :=
    (((isCompact_closedBall (0 : Space) 46).image_of_continuousOn
      (ψ.continuousOn_symm.mono hKt))).exists_bound_of_continuousOn (φ.continuousOn.mono hKφ)
  set R := max R₀ 0 + 1
  have hKR : K ⊆ centredChartBall φ R := fun x hx => ⟨hKφ hx, mem_ball_zero_iff.2
    ((hR₀ x hx).trans_lt (lt_of_le_of_lt (le_max_left R₀ 0) (lt_add_one _)))⟩
  have hkG : ∀ x ∈ ψ.source, k x = G' x - c := fun x hx => by rw [hke, hlevel x hx]; ring
  obtain ⟨i, j, hij, hi0, hj0, hi, hj⟩ : ∃ i j : Fin 3, i ≠ j ∧ i ≠ 0 ∧ j ≠ 0 ∧
      (i = 1 ∧ s = 1 ∨ i = 2 ∧ s' = 1) ∧ (j = 1 ∧ s = -1 ∨ j = 2 ∧ s' = -1) := by
    rcases sq_eq_one_iff.1 hb.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 hb.sq' with rfl | rfl
    · exact absurd rfl hss
    · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num⟩
    · exact ⟨2, 1, by decide, by decide, by decide, by norm_num, by norm_num⟩
    · exact absurd rfl hss
  obtain ⟨α, hαr, hαK, hα, hα0, hαv, hαd⟩ := hb.exists_levelDisc hkG
    (W := {x | k x < 0} ∩ centredChartBall φ R) (one_pow 2) hi0 hi fun x hx hkx => ⟨by simpa using hkx, hKR hx⟩
  obtain ⟨β, hβr, hβK, hβ, hβ0, hβv, hβd⟩ := hb.exists_levelDisc hkG
    (W := (closure {x | k x < 0})ᶜ ∩ centredChartBall φ R) (σ := -1) (by norm_num) hj0 hj fun x hx hkx => ⟨fun hcl => by
      have := closure_lt_subset_le hk.continuous continuous_const hcl
      simp at this hkx
      linarith, hKR hx⟩
  have hψK : ∀ {σ : ℝ} (i : Fin 3), σ ^ 2 = 1 → ∀ z, ovalDisc σ i z ∈ closedBall (0 : Space) 46 :=
    fun i hσ z => mem_closedBall_zero_iff.2 ((norm_ovalDisc_le hσ i z).trans (by norm_num))
  refine ⟨φ, k, R, α, β, hφ, hφt, by positivity, hk, hreg, rfl, fun x hx => ?_, fun x hx => ?_,
    hαK.trans hKR, hβK.trans hKR, hα, hβ, ⟨1 / 2, 1 / 2, hα0.trans hβ0.symm, ?_, ?_⟩, hαd, hβd,
    ψ, s, s', hb.sq, hb.sq', hss, hb.closedBall_subset, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · show h x < 0 ↔ φ x 0 < 0
    rw [hsign x hx, hlevel x (hφψ hx), hb.eq_flat x (hφψ hx), add_sub_cancel_right, mul_neg_iff]
    simp [ha, ha.not_gt]
  · have hxK : x ∉ K := fun hxK => hx.elim (fun h => h (hKφ hxK)) fun h => by
      have := (hKR hxK).2
      rw [Set.mem_preimage, mem_ball_zero_iff] at this
      linarith
    simp [hke, hb.eq_of_notMem fun hx' : x ∈ ψ.source ∩ ψ ⁻¹' ball 0 46 =>
      hxK ⟨ψ x, ball_subset_closedBall hx'.2, ψ.left_inv hx'.1⟩]
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨1 / 2, rfl⟩, ⟨1 / 2, hβ0.trans hα0.symm⟩⟩)
    rintro x ⟨hx, hx'⟩
    rw [hαr] at hx
    rw [hβr] at hx'
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hx
    obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := hx'
    have := ψ.symm.injOn (hKt (hψK j (by norm_num : (-1 : ℝ) ^ 2 = 1) w)) (hKt (hψK i (one_pow (M := ℝ) 2) z)) hwz
    rw [ovalDisc_eq_iff hi0 hj0 (mem_sphere_zero_iff_norm.1 hz) (mem_sphere_zero_iff_norm.1 hw)
      this.symm, (fderiv_ovalDisc_neg_one 1 i).1]
    exact hα0.symm
  · have h0t : (0 : Space) ∈ ψ.target := hKt (mem_closedBall_self (by norm_num))
    have hψmd : ψ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).mdifferentiableOn (by simp)⟩
    rw [hαv, hβv]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have hne : -(2 * π) * √(ovalWidth (-1)) ≠ 0 := mul_ne_zero (by simp [Real.pi_ne_zero])
      (Real.sqrt_pos.2 (ovalWidth_pos (by norm_num))).ne'
    have hzero : x • ((-(2 * π) * √(ovalWidth (-1))) • EuclideanSpace.single i (1 : ℝ)) +
        y • ((-(2 * π) * √(ovalWidth (-1))) • EuclideanSpace.single j (1 : ℝ)) = 0 := by
      refine hψmd.symm.mfderiv_injective h0t ?_
      refine Eq.trans ?_ (hxy.trans (map_zero _).symm)
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ y _))
    generalize -(2 * π) * √(ovalWidth (-1)) = C at hne hzero
    constructor
    · simpa [hij, hne] using congrArg (fun v : Space => v i) hzero
    · simpa [hij.symm, hne] using congrArg (fun v : Space => v j) hzero
  · show h x < 0 ↔ _
    rw [hlevel x hx, hb.eq_flat x hx, add_sub_cancel_right, mul_neg_iff]
    simp [ha, ha.not_gt]
  · show k x < 0 ↔ _
    rw [hkG x hx, hb.eq_height x hx, add_sub_cancel_right, mul_neg_iff]
    simp [ha, ha.not_gt]
  · simp [hke, hb.eq_outside x hx]

end Canon
