import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Manifold.GaugeTransformation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Transport by skew-Hermitian matrices depending on a parameter

For skew-Hermitian matrices `a x t` of trace zero depending smoothly on a point `x` of a manifold
and on the time, the equation `∂ g / ∂t = -(a g)`, `g x 0 = 1` has a unique solution; it is
special unitary and smooth in point and time together.

The equation is cut off outside a compact set, where it has a flow. The cut does not disturb
unitarity, and unitary matrices stay where nothing has been cut.

## Main results

* `Canon.eqOn_of_skewTransport`: uniqueness;
* `Canon.exists_unitaryTransport`: existence, special unitarity and smoothness.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped Manifold Topology ContDiff

namespace Canon

variable {n : ℕ}

/-- The derivative of a product of matrices, entry by entry. -/
theorem hasDerivAt_entry_mul {u v : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {u' v' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hu : ∀ i j, HasDerivAt (fun s ↦ u s i j) (u' i j) t)
    (hv : ∀ i j, HasDerivAt (fun s ↦ v s i j) (v' i j) t) (i j : Fin n) :
    HasDerivAt (fun s ↦ (u s * v s) i j) ((u' * v t + u t * v') i j) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hu i k).fun_mul (hv k j)
  simpa [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using h

/-- The derivative of a conjugate transpose, entry by entry. -/
theorem hasDerivAt_entry_conjTranspose {u : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {u' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ} (hu : ∀ i j, HasDerivAt (fun s ↦ u s i j) (u' i j) t)
    (i j : Fin n) : HasDerivAt (fun s ↦ (u s)ᴴ i j) (u'ᴴ i j) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hu j i)

/-- Along transports by one skew-Hermitian family the product `uᴴ v` does not change. -/
theorem conjTranspose_mul_eq_of_skewTransport {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {a u v : ℝ → Matrix (Fin n) (Fin n) ℂ} (ha : ∀ t ∈ s, (a t)ᴴ = -a t)
    (hu : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ u r i j) ((-(a t * u t)) i j) t)
    (hv : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ v r i j) ((-(a t * v t)) i j) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) : (u t)ᴴ * v t = (u t₀)ᴴ * v t₀ := by
  ext i j
  have hd : ∀ r ∈ s, HasDerivAt (fun r ↦ ((u r)ᴴ * v r) i j) 0 r := fun r hr ↦ by
    refine (hasDerivAt_entry_mul (hasDerivAt_entry_conjTranspose (hu r hr)) (hv r hr) i j
      ).congr_deriv ?_
    rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, ha r hr]
    simp [mul_assoc]
  exact hs.is_const_of_deriv_eq_zero hsc
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd r hr).deriv) ht ht₀

/-- A unitary transport is the only one with its value at one moment. -/
theorem eqOn_of_skewTransport {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {a u v : ℝ → Matrix (Fin n) (Fin n) ℂ} (ha : ∀ t ∈ s, (a t)ᴴ = -a t)
    (hu : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ u r i j) ((-(a t * u t)) i j) t)
    (hv : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ v r i j) ((-(a t * v t)) i j) t)
    (huu : ∀ t ∈ s, u t ∈ unitaryGroup (Fin n) ℂ) {t₀ : ℝ} (ht₀ : t₀ ∈ s) (he : u t₀ = v t₀) :
    EqOn u v s := fun t ht ↦ by
  have h := conjTranspose_mul_eq_of_skewTransport hs hsc ha hu hv ht₀ ht
  rw [← he, show (u t₀)ᴴ * u t₀ = 1 from mem_unitaryGroup_iff'.1 (huu t₀ ht₀)] at h
  have h' := congrArg (u t * ·) h
  simp only [← mul_assoc, mul_one] at h'
  rw [show u t * (u t)ᴴ = 1 from mem_unitaryGroup_iff.1 (huu t ht), one_mul] at h'
  exact h'.symm

/-- A transport by traceless matrices keeps the determinant. -/
theorem det_eq_of_skewTransport {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {a u : ℝ → Matrix (Fin n) (Fin n) ℂ} (htr : ∀ t ∈ s, Matrix.trace (a t) = 0)
    (hu : ∀ t ∈ s, ∀ i j, HasDerivAt (fun r ↦ u r i j) ((-(a t * u t)) i j) t)
    (huu : ∀ t ∈ s, u t ∈ unitaryGroup (Fin n) ℂ) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    (u t).det = (u t₀).det := by
  set D : (Fin n → Fin n → ℂ) → ℂ := fun Y ↦ Matrix.det (Matrix.of Y)
  have hd : ∀ r ∈ s, HasDerivAt (fun z ↦ (u z).det) 0 r := fun r hr ↦ by
    set K : ℝ → Fin n → Fin n → ℂ := fun z i j ↦ ((u r)ᴴ * u z) i j
    have hK : HasDerivAt K (fun i j ↦ ((u r)ᴴ * -(a r * u r)) i j) r :=
      hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ by
        refine (hasDerivAt_entry_mul (u := fun _ ↦ (u r)ᴴ) (u' := 0)
          (fun _ _ ↦ hasDerivAt_const r _) (hu r hr) i j).congr_deriv ?_
        simp
    have hKr : K r = fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
      funext i j
      simp only [K, show (u r)ᴴ * u r = 1 from mem_unitaryGroup_iff'.1 (huu r hr)]
    have hD : DifferentiableAt ℝ D (K r) := by
      simp only [D, Matrix.det_apply', Matrix.of_apply]
      fun_prop
    have h := hD.hasFDerivAt.comp_hasDerivAt r hK
    rw [hKr] at h
    have he : (fun z ↦ (u z).det) = fun z ↦ (u r).det * D (K z) := funext fun z ↦ by
      show _ = (u r).det * ((u r)ᴴ * u z).det
      rw [← det_mul, ← mul_assoc, show u r * (u r)ᴴ = 1 from mem_unitaryGroup_iff.1 (huu r hr),
        one_mul]
    rw [he]
    refine (h.const_mul _).congr_deriv ?_
    rw [fderiv_det_one]
    show (u r).det * Matrix.trace ((u r)ᴴ * -(a r * u r)) = 0
    rw [mul_neg, Matrix.trace_neg, ← mul_assoc, Matrix.trace_mul_cycle,
      show u r * (u r)ᴴ = 1 from mem_unitaryGroup_iff.1 (huu r hr), one_mul, htr r hr, neg_zero,
      mul_zero]
  exact hs.is_const_of_deriv_eq_zero hsc
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd r hr).deriv) ht ht₀

/-- Near a parameter the transport exists for a given time and is smooth. -/
theorem exists_unitaryTransport_nhds {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} (hU : IsOpen U)
    {a : P → ℝ → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun z : P × ℝ ↦ a z.1 z.2 i j) (U ×ˢ univ))
    (hskew : ∀ p ∈ U, ∀ t, (a p t)ᴴ = -a p t)
    (htr : ∀ p ∈ U, ∀ t, Matrix.trace (a p t) = 0) {p₀ : P} (hp₀ : p₀ ∈ U) {T : ℝ} (hT : 0 < T) :
    ∃ V ⊆ U, IsOpen V ∧ p₀ ∈ V ∧ ∃ g : P → ℝ → Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, ContDiff ℝ ∞ fun z : P × ℝ ↦ g z.1 z.2 i j) ∧ ∀ p ∈ V, g p 0 = 1 ∧
        ∀ t ∈ Ioo (-T) T, g p t ∈ specialUnitaryGroup (Fin n) ℂ ∧
          ∀ i j, HasDerivAt (fun s ↦ g p s i j) ((-(a p t * g p t)) i j) t := by
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp₀)
  let χ : ContDiffBump p₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let β : ContDiffBump ((0, 0) : ℝ × (Fin n → Fin n → ℂ)) :=
    ⟨T + 2, T + 3, by linarith, by linarith⟩
  set R : P × ℝ × (Fin n → Fin n → ℂ) → Fin n → Fin n → ℂ := fun z i j ↦
    -((χ z.1 * β z.2) • (a z.1 z.2.1 * Matrix.of z.2.2) i j) with hR
  have hRs : ContDiff ℝ ∞ R := contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ by
    refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
    by_cases hz : z.1 ∈ U
    · refine (((χ.contDiff.comp contDiff_fst).contDiffAt.mul
        (β.contDiff.comp contDiff_snd).contDiffAt).smul ?_).neg
      simp only [Matrix.mul_apply, Matrix.of_apply]
      refine ContDiffAt.sum fun k _ ↦ ?_
      refine ContDiffAt.mul ?_ (contDiff_apply_apply ℝ ℂ k j |>.comp
        (contDiff_snd.comp contDiff_snd)).contDiffAt
      exact ((ha i k).contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩)).comp z
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ y in 𝓝 z, χ y.1 = 0 := by
        have hz' : z.1 ∉ tsupport χ := fun h ↦ hz (hεU (χ.tsupport_eq ▸ h))
        exact (continuous_fst.tendsto z).eventually (notMem_tsupport_iff_eventuallyEq.1 hz')
      filter_upwards [this] with y hy
      simp [hR, hy]
  have hRc : HasCompactSupport R := by
    refine HasCompactSupport.intro ((isCompact_closedBall p₀ ε).prod
      (isCompact_closedBall ((0, 0) : ℝ × (Fin n → Fin n → ℂ)) (T + 3))) fun z hz ↦ ?_
    rcases not_and_or.1 (fun h ↦ hz (mem_prod.2 h)) with h | h
    · have : χ z.1 = 0 := χ.zero_of_le_dist (le_of_lt (not_le.1 h))
      ext i j
      simp [hR, this]
    · have : β z.2 = 0 := β.zero_of_le_dist (le_of_lt (not_le.1 h))
      ext i j
      simp [hR, this]
  set F : P × ℝ × (Fin n → Fin n → ℂ) → P × ℝ × (Fin n → Fin n → ℂ) :=
    fun z ↦ (0, 1, R z) with hF
  obtain ⟨K, hK⟩ := (hRs.of_le (m := 1)
    (WithTop.coe_le_coe.2 le_top)).lipschitzWith_of_hasCompactSupport hRc one_ne_zero
  obtain ⟨C, hC⟩ := hRs.continuous.bounded_above_of_compact_support hRc
  have hFK : LipschitzWith (max 0 (max 0 K)) F :=
    (LipschitzWith.const (0 : P)).prodMk ((LipschitzWith.const (1 : ℝ)).prodMk hK)
  have hFL : ∀ z, ‖F z‖ ≤ (Real.toNNReal (max C 1) : NNReal) := fun z ↦ by
    rw [Real.coe_toNNReal _ (le_max_of_le_right zero_le_one)]
    simp only [hF, Prod.norm_def, norm_zero, norm_one]
    exact max_le (le_max_of_le_right zero_le_one)
      (max_le (le_max_right _ _) ((hC z).trans (le_max_left _ _)))
  obtain ⟨Φ, hΦs, hΦ0, -, hΦ⟩ := exists_smoothFlow hFK hFL
    (contDiff_const.prodMk (contDiff_const.prodMk hRs))
  let o : Fin n → Fin n → ℂ := fun i j ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j
  set g : P → ℝ → Matrix (Fin n) (Fin n) ℂ := fun p t ↦ Matrix.of (Φ t (p, 0, o)).2.2 with hg
  have hgd : ∀ p t i j, HasDerivAt (fun s ↦ g p s i j)
      (-((χ p * β (t, (g p t : Fin n → Fin n → ℂ))) • (a p t * g p t) i j)) t := by
    intro p t i j
    have h1 : ∀ s, (Φ s (p, 0, o)).1 = p := fun s ↦ by
      have hd : ∀ r, HasDerivAt (fun u ↦ (Φ u (p, 0, o)).1) 0 r := fun r ↦
        (hΦ (p, 0, o) r).fst
      simpa [hΦ0] using is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
        (fun r ↦ (hd r).deriv) s 0
    have h2 : ∀ s, (Φ s (p, 0, o)).2.1 = s := fun s ↦ by
      have hd : ∀ r, HasDerivAt (fun u ↦ (Φ u (p, 0, o)).2.1 - u) 0 r := fun r ↦ by
        refine (((ContinuousLinearMap.fst ℝ ℝ (Fin n → Fin n → ℂ)).hasFDerivAt.comp_hasDerivAt
          r (hΦ (p, 0, o) r).snd).sub (hasDerivAt_id r)).congr_deriv ?_
        simp [hF]
      simpa [hΦ0, sub_eq_zero] using is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt)
        (fun r ↦ (hd r).deriv) s 0
    have hz : Φ t (p, 0, o) = (p, t, (g p t : Fin n → Fin n → ℂ)) :=
      Prod.ext (h1 t) (Prod.ext (h2 t) rfl)
    have h := hasDerivAt_pi.1 (hasDerivAt_pi.1 (hΦ (p, 0, o) t).snd.snd i) j
    rw [hz] at h
    exact h
  have hg0 : ∀ p, g p 0 = 1 := fun p ↦ by
    ext i j
    simp [hg, hΦ0, o]
  refine ⟨ball p₀ (ε / 2), (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (half_le_self hε.le)).trans hεU)), isOpen_ball,
    mem_ball_self (half_pos hε), g, fun i j ↦ ?_, fun p hp ↦ ⟨hg0 p, ?_⟩⟩
  · exact (contDiff_apply_apply ℝ ℂ i j).comp ((contDiff_snd.comp contDiff_snd).comp
      (hΦs.comp (contDiff_snd.prodMk
        (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_const)))))
  · have hpU : p ∈ U := hεU (ball_subset_closedBall (ball_subset_ball (half_le_self hε.le) hp))
    have hsk : ∀ t, ((χ p * β (t, (g p t : Fin n → Fin n → ℂ))) • a p t)ᴴ =
        -((χ p * β (t, (g p t : Fin n → Fin n → ℂ))) • a p t) := fun t ↦ by
      rw [conjTranspose_smul, hskew p hpU t, smul_neg, star_trivial]
    have hd : ∀ t i j, HasDerivAt (fun s ↦ g p s i j)
        ((-(((χ p * β (t, (g p t : Fin n → Fin n → ℂ))) • a p t) * g p t)) i j) t := fun t i j ↦ by
      simpa [smul_mul_assoc] using hgd p t i j
    have hun : ∀ t, g p t ∈ unitaryGroup (Fin n) ℂ := fun t ↦ mem_unitaryGroup_iff'.2 (by
      simpa [hg0, star_eq_conjTranspose] using conjTranspose_mul_eq_of_skewTransport isOpen_univ
        isPreconnected_univ (fun r _ ↦ hsk r) (fun r _ ↦ hd r) (fun r _ ↦ hd r)
        (mem_univ 0) (mem_univ t))
    have hone : ∀ t ∈ Ioo (-T) T, χ p * β (t, (g p t : Fin n → Fin n → ℂ)) = 1 := fun t ht ↦ by
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hp), β.one_of_mem_closedBall, one_mul]
      rw [mem_closedBall, Prod.dist_eq, dist_zero_right, dist_zero_right]
      refine max_le (by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [ht.1, ht.2]) ?_
      refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦
        (pi_norm_le_iff_of_nonneg (by linarith)).2 fun j ↦ ?_
      exact (entry_norm_bound_of_unitary (hun t) i j).trans (by linarith)
    have hd' : ∀ t ∈ Ioo (-T) T, ∀ i j,
        HasDerivAt (fun s ↦ g p s i j) ((-(a p t * g p t)) i j) t := fun t ht i j ↦ by
      simpa [hone t ht] using hd t i j
    refine fun t ht ↦ ⟨mem_specialUnitaryGroup_iff.2 ⟨hun t, ?_⟩, hd' t ht⟩
    rw [det_eq_of_skewTransport isOpen_Ioo isPreconnected_Ioo (fun r _ ↦ htr p hpU r) hd'
      (fun r _ ↦ hun r) (t₀ := 0) ⟨by linarith, hT⟩ ht, hg0, det_one]

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Transport by skew-Hermitian traceless matrices depending smoothly on a point and time.** -/
theorem exists_unitaryTransport {a : N → ℝ → Matrix (Fin n) (Fin n) ℂ}
    (ha : ∀ i j, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun z : N × ℝ ↦ a z.1 z.2 i j)
    (hskew : ∀ x t, (a x t)ᴴ = -a x t) (htr : ∀ x t, Matrix.trace (a x t) = 0) :
    ∃ g : N → ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ x, g x 0 = 1) ∧
      (∀ x t, g x t ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      (∀ x t i j, HasDerivAt (fun s ↦ g x s i j) ((-(a x t * g x t)) i j) t) ∧
      ∀ i j, ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun z : N × ℝ ↦ g z.1 z.2 i j := by
  have hsymm : ∀ x : N, ∀ i j, ContDiffOn ℝ ∞
      (fun z : E × ℝ ↦ a ((extChartAt I x).symm z.1) z.2 i j)
      ((extChartAt I x).target ×ˢ univ) := fun x i j ↦ by
    have h := (ha i j).comp_contMDiffOn ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).prodMap
      (contMDiffOn_id (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞) (s := univ)))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  have hloc : ∀ (x : N) (T : ℝ), 0 < T → ∃ O : Set N, IsOpen O ∧ x ∈ O ∧
      ∃ G : N → ℝ → Matrix (Fin n) (Fin n) ℂ,
        (∀ i j, ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (fun z : N × ℝ ↦ G z.1 z.2 i j)
          (O ×ˢ univ)) ∧
        ∀ y ∈ O, G y 0 = 1 ∧ ∀ t ∈ Ioo (-T) T, G y t ∈ specialUnitaryGroup (Fin n) ℂ ∧
          ∀ i j, HasDerivAt (fun s ↦ G y s i j) ((-(a y t * G y t)) i j) t := by
    intro x T hT
    obtain ⟨V, hV, hVo, hxV, G, hG, hGV⟩ := exists_unitaryTransport_nhds
      (a := fun y t ↦ a ((extChartAt I x).symm y) t) (isOpen_extChartAt_target (I := I) x) (hsymm x)
      (fun _ _ _ ↦ hskew _ _)
      (fun _ _ _ ↦ htr _ _) (mem_extChartAt_target x) hT
    refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' V, ?_,
      ⟨mem_extChartAt_source x, hxV⟩, fun y ↦ G (extChartAt I x y), fun i j ↦ ?_, fun y hy ↦ ?_⟩
    · exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hVo
    · have hc : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞
          (fun z : N × ℝ ↦ (extChartAt I x z.1, z.2))
          (((extChartAt I x).source ∩ extChartAt I x ⁻¹' V) ×ˢ univ) := by
        refine ContMDiffOn.prodMk_space ?_ contMDiffOn_snd
        refine contMDiffOn_extChartAt.comp contMDiffOn_fst fun z hz ↦ ?_
        rw [← extChartAt_source I]
        exact hz.1.1
      exact (hG i j).contMDiff.comp_contMDiffOn hc
    · obtain ⟨h0, h⟩ := hGV _ hy.2
      simpa only [(extChartAt I x).left_inv hy.1] using And.intro h0 h
  choose O hO hxO G hG hGO using hloc
  have hT : ∀ t : ℝ, 0 < |t| + 1 := fun t ↦ by positivity
  set g : N → ℝ → Matrix (Fin n) (Fin n) ℂ := fun x t ↦ G x (|t| + 1) (hT t) x t
  have key : ∀ x T (h : 0 < T) y, y ∈ O x T h → ∀ t ∈ Ioo (-T) T, g y t = G x T h y t := by
    intro x T h y hy t ht
    obtain ⟨h0, hd⟩ := hGO x T h y hy
    obtain ⟨h0', hd'⟩ := hGO y (|t| + 1) (hT t) y (hxO _ _ _)
    have hsub : Ioo (-(min T (|t| + 1))) (min T (|t| + 1)) ⊆
        Ioo (-T) T ∩ Ioo (-(|t| + 1)) (|t| + 1) :=
      fun r hr ↦ ⟨⟨by linarith [hr.1, min_le_left T (|t| + 1)], hr.2.trans_le (min_le_left _ _)⟩,
        ⟨by linarith [hr.1, min_le_right T (|t| + 1)], hr.2.trans_le (min_le_right _ _)⟩⟩
    refine (eqOn_of_skewTransport isOpen_Ioo isPreconnected_Ioo (fun r _ ↦ hskew y r)
      (fun r hr ↦ (hd' r (hsub hr).2).2) (fun r hr ↦ (hd r (hsub hr).1).2)
      (fun r hr ↦ (mem_specialUnitaryGroup_iff.1 (hd' r (hsub hr).2).1).1) (t₀ := 0) ?_
      (h0'.trans h0.symm)) ?_
    · have : 0 < min T (|t| + 1) := lt_min h (hT t)
      exact ⟨by linarith, this⟩
    · have : |t| < min T (|t| + 1) := lt_min (abs_lt.2 ht) (by linarith)
      exact abs_lt.1 this
  have hI : ∀ t : ℝ, t ∈ Ioo (-(|t| + 1)) (|t| + 1) := fun t ↦
    abs_lt.1 (lt_add_one |t|)
  refine ⟨g, fun x ↦ (hGO x _ _ x (hxO _ _ _)).1, fun x t ↦
    ((hGO x _ _ x (hxO _ _ _)).2 t (hI t)).1, fun x t i j ↦ ?_, fun i j ↦ ?_⟩
  · refine (((hGO x _ _ x (hxO _ _ _)).2 t (hI t)).2 i j).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (hI t)] with s hs
    rw [key x _ _ x (hxO x (|t| + 1) (hT t)) s hs]
  · rintro ⟨x, t⟩
    have hn : O x (|t| + 1) (hT t) ×ˢ Ioo (-(|t| + 1)) (|t| + 1) ∈ 𝓝 (x, t) :=
      prod_mem_nhds ((hO _ _ _).mem_nhds (hxO _ _ _)) (isOpen_Ioo.mem_nhds (hI t))
    refine (((hG x _ (hT t) i j).mono (prod_mono_right (subset_univ _))).contMDiffAt hn
      ).congr_of_eventuallyEq ?_
    filter_upwards [hn] with z hz
    rw [key x _ _ z.1 hz.1 z.2 hz.2]

end Canon

end
