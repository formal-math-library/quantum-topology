import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Shifted tubes in logarithmic coordinates

The shift `(t, v) ↦ (t, v + c(‖v‖, t))` by a family which is `3/4`-Lipschitz in the radius is a
homeomorphism of `ℝ × ℂ`, smooth with smooth inverse off the axis, that takes the axis to the graph
of `c(0, ·)`. Read through the logarithm of `v` and a tube it gives coordinates on the punctured
collar of that graph, unique up to the translations by `(n, 2πm, 0)`.

## Main definitions

* `Canon.ShiftedTube`, `Canon.ShiftedTube.shift`, `Canon.ShiftedTube.logTube`.

## Main results

* `Canon.ShiftedTube.isLocalDiffeomorphAt_logTube`;
* `Canon.ShiftedTube.logTube_eq_imp`, `Canon.ShiftedTube.logTube_add_lattice`;
* `Canon.ShiftedTube.norm_sub_ofPolar_le`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon

/-- A tube, a periodic curve in its discs and a periodic family of shifts that starts at the curve,
is `3/4`-Lipschitz in the radius and smooth at positive radius. -/
structure ShiftedTube (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] where
  /-- The tube. -/
  tube : ℝ × ℂ → M
  /-- The curve in its discs. -/
  curve : ℝ → ℂ
  /-- The shifts, by radius and time. -/
  family : ℝ × ℝ → ℂ
  tube_periodic : ∀ t z, tube (t + 1, z) = tube (t, z)
  tube_localDiffeomorph : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ tube p
  tube_eq_imp : ∀ p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → tube p = tube q →
    q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k
  /-- The curve is Lipschitz. -/
  exists_lipschitz : ∃ K : NNReal, LipschitzWith K curve
  norm_curve_le : ∀ t, ‖curve t‖ ≤ 1 / 4
  continuous_family : Continuous family
  family_periodic : ∀ r t, family (r, t + 1) = family (r, t)
  family_zero : ∀ t, family (0, t) = curve t
  family_lipschitz : ∀ r ≥ 0, ∀ r' ≥ 0, ∀ t,
    ‖family (r, t) - family (r', t)‖ ≤ 3 / 4 * |r - r'|
  contDiffOn_family : ContDiffOn ℝ ∞ family {p | 0 < p.1}

namespace ShiftedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (S : ShiftedTube M)

/-- The shift of the discs. -/
def shiftFun (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 + S.family (‖p.2‖, p.1))

theorem contracting (p : ℝ × ℂ) :
    ContractingWith (3 / 4) fun v : ℂ => p.2 - S.family (‖v‖, p.1) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
  rw [dist_eq_norm, dist_eq_norm,
    show p.2 - S.family (‖a‖, p.1) - (p.2 - S.family (‖b‖, p.1)) =
      S.family (‖b‖, p.1) - S.family (‖a‖, p.1) by abel]
  refine (S.family_lipschitz _ (norm_nonneg b) _ (norm_nonneg a) p.1).trans ?_
  rw [abs_sub_comm, NNReal.coe_div]
  push_cast
  gcongr
  exact abs_norm_sub_norm_le a b

/-- The inverse of the shift. -/
def shiftInv (p : ℝ × ℂ) : ℝ × ℂ := (p.1, ContractingWith.fixedPoint _ (S.contracting p))

theorem shiftFun_shiftInv (p : ℝ × ℂ) : S.shiftFun (S.shiftInv p) = p := by
  refine Prod.ext rfl ?_
  have h := (S.contracting p).fixedPoint_isFixedPt
  exact eq_sub_iff_add_eq.1 h.symm

theorem shiftInv_shiftFun (p : ℝ × ℂ) : S.shiftInv (S.shiftFun p) = p :=
  Prod.ext rfl ((S.contracting (S.shiftFun p)).fixedPoint_unique
    (show _ = p.2 by simp [shiftFun])).symm

theorem continuous_shiftInv : Continuous S.shiftInv := by
  refine continuous_fst.prodMk (continuous_iff_continuousAt.2 fun p => ?_)
  set V := fun q => (S.shiftInv q).2
  have hV : ∀ q, V q = q.2 - S.family (‖V q‖, q.1) := fun q =>
    ((S.contracting q).fixedPoint_isFixedPt).symm
  have hb : ∀ q, ‖V q - V p‖ ≤
      4 * (‖q.2 - p.2‖ + ‖S.family (‖V p‖, q.1) - S.family (‖V p‖, p.1)‖) := fun q => by
    have h1 := S.family_lipschitz _ (norm_nonneg (V q)) _ (norm_nonneg (V p)) q.1
    have h2 := abs_norm_sub_norm_le (V q) (V p)
    have h3 : ‖V q - V p‖ ≤ ‖q.2 - p.2‖ + (‖S.family (‖V q‖, q.1) - S.family (‖V p‖, q.1)‖ +
        ‖S.family (‖V p‖, q.1) - S.family (‖V p‖, p.1)‖) := by
      conv_lhs => rw [hV q, hV p]
      rw [show q.2 - S.family (‖V q‖, q.1) - (p.2 - S.family (‖V p‖, p.1)) = (q.2 - p.2) -
        ((S.family (‖V q‖, q.1) - S.family (‖V p‖, q.1)) +
          (S.family (‖V p‖, q.1) - S.family (‖V p‖, p.1))) by abel]
      exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    linarith
  have hc := S.continuous_family
  have ht : Tendsto (fun q : ℝ × ℂ =>
      4 * (‖q.2 - p.2‖ + ‖S.family (‖V p‖, q.1) - S.family (‖V p‖, p.1)‖)) (𝓝 p) (𝓝 0) := by
    have h' : Continuous fun q : ℝ × ℂ =>
        4 * (‖q.2 - p.2‖ + ‖S.family (‖V p‖, q.1) - S.family (‖V p‖, p.1)‖) := by fun_prop
    simpa using h'.tendsto p
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hb ht)

/-- The shift as a homeomorphism. -/
def shift : ℝ × ℂ ≃ₜ ℝ × ℂ where
  toFun := S.shiftFun
  invFun := S.shiftInv
  left_inv := S.shiftInv_shiftFun
  right_inv := S.shiftFun_shiftInv
  continuous_toFun := by
    have := S.continuous_family
    unfold shiftFun
    fun_prop
  continuous_invFun := S.continuous_shiftInv

theorem shift_apply (p : ℝ × ℂ) : S.shift p = (p.1, p.2 + S.family (‖p.2‖, p.1)) := rfl

theorem norm_shift_lt {p : ℝ × ℂ} (h : ‖p.2‖ < 1 / 4) : ‖(S.shift p).2‖ < 1 := by
  have h1 := S.family_lipschitz _ (norm_nonneg p.2) 0 le_rfl p.1
  rw [sub_zero, abs_norm, S.family_zero] at h1
  have h2 := norm_le_norm_add_norm_sub' (S.family (‖p.2‖, p.1)) (S.curve p.1)
  have h3 := norm_add_le p.2 (S.family (‖p.2‖, p.1))
  rw [shift_apply]
  linarith [S.norm_curve_le p.1]

/-- The polar coordinates with the logarithm of the radius. -/
def logPolar (p : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (p.1, (Real.exp p.2.2 : ℂ) * Complex.exp (p.2.1 * Complex.I))

theorem norm_logPolar (p : ℝ × ℝ × ℝ) : ‖(logPolar p).2‖ = Real.exp p.2.2 := by
  simp [logPolar]

/-- The coordinates on the punctured collar. -/
def logTube (p : ℝ × ℝ × ℝ) : M := S.tube (S.shift (logPolar p))

/-- The domain of the coordinates. -/
def logDomain : Set (ℝ × ℝ × ℝ) := {p | Real.exp p.2.2 < 1 / 4}

theorem isOpen_logDomain : IsOpen logDomain :=
  isOpen_lt (by fun_prop) continuous_const

theorem logPolar_add_lattice (p : ℝ × ℝ × ℝ) (n m : ℤ) :
    logPolar (p + ((n : ℝ), 2 * Real.pi * m, 0)) = ((logPolar p).1 + n, (logPolar p).2) := by
  refine Prod.ext (by simp [logPolar]) ?_
  simp only [logPolar, Prod.snd_add, Prod.fst_add, add_zero]
  rw [show ((p.2.1 + 2 * Real.pi * m : ℝ) : ℂ) * Complex.I =
      p.2.1 * Complex.I + m * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The coordinates are unchanged by the translations of the lattice. -/
theorem logTube_add_lattice (p : ℝ × ℝ × ℝ) (n m : ℤ) :
    S.logTube (p + ((n : ℝ), 2 * Real.pi * m, 0)) = S.logTube p := by
  have hf : ∀ r t, S.family (r, t + n) = S.family (r, t) := fun r t => by
    simpa using (show Periodic (fun s => S.family (r, s)) 1 from S.family_periodic r).int_mul n t
  have ht : ∀ t z, S.tube (t + n, z) = S.tube (t, z) := fun t z => by
    simpa using (show Periodic (fun s => S.tube (s, z)) 1 from
      fun s => S.tube_periodic s z).int_mul n t
  simp only [logTube, logPolar_add_lattice, shift_apply, hf, ht]

/-- Equal values come from translates by the lattice. -/
theorem logTube_eq_imp {p q : ℝ × ℝ × ℝ} (hp : p ∈ logDomain) (hq : q ∈ logDomain)
    (h : S.logTube p = S.logTube q) : ∃ n m : ℤ, q = p + ((n : ℝ), 2 * Real.pi * m, 0) := by
  obtain ⟨hw, k, hk⟩ := S.tube_eq_imp _ _ (S.norm_shift_lt (by rw [norm_logPolar]; exact hp))
    (S.norm_shift_lt (by rw [norm_logPolar]; exact hq)) h
  simp only [shift_apply, logPolar, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Complex.norm_exp_ofReal_mul_I, mul_one] at hw hk
  have hper : S.family (Real.exp q.2.2, q.1) = S.family (Real.exp q.2.2, p.1) := by
    rw [hk]
    simpa using (show Periodic (fun s => S.family (Real.exp q.2.2, s)) 1 from
      S.family_periodic _).int_mul k p.1
  rw [hper] at hw
  set a : ℂ := (Real.exp q.2.2 : ℂ) * Complex.exp (q.2.1 * Complex.I)
  set b : ℂ := (Real.exp p.2.2 : ℂ) * Complex.exp (p.2.1 * Complex.I)
  have hρ : |Real.exp q.2.2 - Real.exp p.2.2| ≤ 3 / 4 * |Real.exp q.2.2 - Real.exp p.2.2| :=
    calc |Real.exp q.2.2 - Real.exp p.2.2| = |‖a‖ - ‖b‖| := by simp [a, b]
      _ ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
      _ = ‖S.family (Real.exp p.2.2, p.1) - S.family (Real.exp q.2.2, p.1)‖ := by
          rw [show a - b = S.family (Real.exp p.2.2, p.1) - S.family (Real.exp q.2.2, p.1) by
            linear_combination hw]
      _ ≤ _ := by
          rw [abs_sub_comm (Real.exp q.2.2)]
          exact S.family_lipschitz _ (Real.exp_pos _).le _ (Real.exp_pos _).le _
  have hl : q.2.2 = p.2.2 := Real.exp_injective (by
    linarith [abs_nonneg (Real.exp q.2.2 - Real.exp p.2.2),
      (abs_le.1 (show |Real.exp q.2.2 - Real.exp p.2.2| ≤ 0 by linarith)).1,
      (abs_le.1 (show |Real.exp q.2.2 - Real.exp p.2.2| ≤ 0 by linarith)).2])
  simp only [a, b, hl, add_left_inj, mul_eq_mul_left_iff, Complex.ofReal_eq_zero,
    Real.exp_ne_zero, or_false, Complex.exp_eq_exp_iff_exists_int] at hw
  obtain ⟨m, hm⟩ := hw
  refine ⟨k, m, Prod.ext (by simpa using hk) (Prod.ext ?_ (by simpa using hl))⟩
  have := congrArg Complex.im hm
  simpa [mul_comm] using this

theorem contDiff_logPolar : ContDiff ℝ ∞ logPolar :=
  contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.snd.exp)).mul
    (((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const).cexp))

/-- The derivative of the shifted polar coordinates. -/
theorem hasFDerivAt_shift_logPolar (p : ℝ × ℝ × ℝ) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℂ, HasFDerivAt (fun q => S.shift (logPolar q)) L p ∧
      (∀ v, (L v).1 = v.1) ∧ ∀ v, v.1 = 0 → ∃ d : ℂ, ‖d‖ ≤ 3 / 4 * Real.exp p.2.2 * |v.2.2| ∧
        (L v).2 = (Real.exp p.2.2 : ℂ) * Complex.exp (p.2.1 * Complex.I) *
          (v.2.2 + v.2.1 * Complex.I) + d := by
  set ρ := Real.exp p.2.2
  have hρ : 0 < ρ := Real.exp_pos _
  have hnbhd : {q : ℝ × ℝ | 0 < q.1} ∈ 𝓝 (ρ, p.1) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hρ
  have hd := ((S.contDiffOn_family.contDiffAt hnbhd).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ S.family (ρ, p.1)
  have hz := ((Complex.ofRealCLM.hasFDerivAt.comp p
      ((hasFDerivAt_snd.comp p hasFDerivAt_snd).exp)).mul
    (((Complex.ofRealCLM.hasFDerivAt.comp p
      (hasFDerivAt_fst.comp p hasFDerivAt_snd)).mul_const Complex.I).cexp))
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (Real.exp q.2.2, q.1))
      (((ρ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p :=
    ((hasFDerivAt_snd.comp p hasFDerivAt_snd).exp).prodMk hasFDerivAt_fst
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := p)).prodMk
    (hz.add (hd.comp p hr))
  refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_), fun v => rfl,
    fun v hv => ⟨D (ρ * v.2.2, 0), ?_, ?_⟩⟩
  · simp [shift_apply, logPolar]
  · -- the derivative in the radius is bounded by the constant of the family
    have hline : HasDerivAt (fun r => S.family (r, p.1)) (D (1, 0)) ρ :=
      hd.comp_hasDerivAt ρ ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ p.1))
    have hbound : ‖D (1, 0)‖ ≤ 3 / 4 := by
      refine hline.le_of_lip' (by norm_num) ?_
      filter_upwards [lt_mem_nhds hρ] with r hr'
      simpa [Real.norm_eq_abs] using S.family_lipschitz r hr'.le ρ hρ.le p.1
    rw [show ((ρ * v.2.2, 0) : ℝ × ℝ) = (ρ * v.2.2) • ((1 : ℝ), (0 : ℝ)) by simp, map_smul,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hρ]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)
  · simp [hv, ρ]
    ring

/-- The coordinates are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_logTube (p : ℝ × ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ S.logTube p := by
  refine IsLocalDiffeomorphAt.comp _ _ ?_ (S.tube_localDiffeomorph (S.shift (logPolar p)))
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q => S.shift (logPolar q)) univ := by
    refine ContDiffOn.contMDiffOn (fun q _ => ContDiffAt.contDiffWithinAt ?_)
    simp only [shift_apply, norm_logPolar]
    have hl := contDiff_logPolar.contDiffAt (x := q)
    exact hl.fst.prodMk (hl.snd.add ((S.contDiffOn_family.contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (Real.exp_pos q.2.2))).comp q
        ((contDiffAt_snd.snd.exp).prodMk hl.fst)))
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hsmooth (mem_univ p) ?_
  obtain ⟨L, hL, hL1, hL2⟩ := S.hasFDerivAt_shift_logPolar p
  rw [hL.hasMFDerivAt.mfderiv]
  have hinj : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have h1 : v.1 = 0 := by rw [← hL1, hv]; rfl
    obtain ⟨d, hd, e⟩ := hL2 v h1
    rw [hv] at e
    have hn : Real.exp p.2.2 * ‖(v.2.2 : ℂ) + v.2.1 * Complex.I‖ ≤
        3 / 4 * Real.exp p.2.2 * |v.2.2| := by
      refine le_trans (le_of_eq ?_) hd
      rw [show d = -((Real.exp p.2.2 : ℂ) * Complex.exp (p.2.1 * Complex.I) *
        (v.2.2 + v.2.1 * Complex.I)) from eq_neg_of_add_eq_zero_right (by simpa using e.symm)]
      simp
    have hre := Complex.abs_re_le_norm ((v.2.2 : ℂ) + v.2.1 * Complex.I)
    simp at hre
    have hρ := Real.exp_pos p.2.2
    have h3 : v.2.2 = 0 := abs_eq_zero.1 (le_antisymm (by
      nlinarith [mul_le_mul_of_nonneg_left hre hρ.le]) (abs_nonneg _))
    rw [h3] at hn
    have h2 : v.2.1 = 0 :=
      abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right (by simpa using hn) hρ)
    exact Prod.ext h1 (Prod.ext h2 h3)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj⟩

/-- The tube coordinate of a point of the collar is within three quarters of its radius of the
point over the graph in the direction of its angle. -/
theorem norm_sub_ofPolar_le (p : ℝ × ℝ × ℝ) :
    ‖(S.shift (logPolar p)).2 - S.curve p.1 -
      Real.exp p.2.2 • Complex.exp (p.2.1 * Complex.I)‖ ≤ 3 / 4 * Real.exp p.2.2 := by
  have h := S.family_lipschitz _ (Real.exp_pos p.2.2).le 0 le_rfl p.1
  rw [sub_zero, abs_of_pos (Real.exp_pos _), S.family_zero] at h
  rw [shift_apply, norm_logPolar, Complex.real_smul]
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  simp only [logPolar]
  ring

end ShiftedTube

end Canon

end
