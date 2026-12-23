/-
A slowly moving symmetric operator without kernel has a Green operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingInvariance

/-!
# A Green operator of slow motion

Let a relatively continuous path of symmetric operators, with one multiple of the inclusion added,
have no kernel between two parameters, and let it be run slowly from one to the other.  The Green
operators of finitely many windows, glued by a partition of unity whose derivative in time is
small, invert the moving equation up to a small error, so it has a Green operator.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_pathOperator_of_partition`: slow gluing.
* `FarTopology.InstantonClosed.Cylinder.exists_pathOperator_slow`: the Green operator.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H}

/-- **Slow gluing.**  Green operators on the pieces of a partition of unity with small derivative
give one of the whole equation. -/
theorem exists_pathOperator_of_partition {J : Type*} [Fintype J] {A : ℝ → S →ₗ[ℝ] H}
    {Aj : J → ℝ → S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {Gj : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    {ξ d : J → ℝ → ℝ} {ζ C : ℝ} (hG : ∀ j, IsPathOperator i (Aj j) (fun _ => B₀) (Gj j))
    (hξ : ∀ j t, HasDerivAt (ξ j) (d j t) t) (hd : ∀ j, Continuous (d j))
    (hξC : ∀ j t, |ξ j t| ≤ C) (hdζ : ∀ j t, |d j t| ≤ ζ) (hone : ∀ t, ∑ j, ξ j t = 1)
    (hA : ∀ j t, ξ j t ≠ 0 → A t = Aj j t) (hsmall : ζ * ∑ j, ‖Gj j‖ < 1) :
    ∃ G, IsPathOperator i A (fun _ => B₀) G := by
  rcases isEmpty_or_nonempty J with hJ | ⟨⟨j₀⟩⟩
  · exact absurd (hone 0) (by simp)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hξC j₀ 0)
  have hζ0 : 0 ≤ ζ := (abs_nonneg _).trans (hdζ j₀ 0)
  have hξc : ∀ j, Continuous (ξ j) := fun j =>
    continuous_iff_continuousAt.2 fun t => (hξ j t).continuousAt
  let one : ℝ →ᵇ (H →L[ℝ] H) :=
    BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H)
  let X : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fun j =>
    mulOp (scalePath (ξ j) (hξc j) (hξC j) one)
  let D : J → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := fun j =>
    mulOp (scalePath (d j) (hd j) (hdζ j) one)
  set T : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ∑ j, D j ∘L Gj j
  have hD : ∀ j, ‖D j‖ ≤ ζ := fun j => norm_mulOp_le_of_forall hζ0 fun t => by
    rw [scalePath_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hdζ j t)
  have hT : ‖-T‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    refine ((norm_sum_le _ _).trans ?_).trans_lt hsmall
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg (Gj j)))
  set U := Units.oneSub (-T) hT
  set P : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := ∑ j, X j ∘L Gj j
  have hr : ∀ f, (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f + T ((↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f) =
      f := fun f => by
    have h := congrArg (fun L : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => L f) U.mul_inv
    simpa [U, mul_apply_eq_comp] using h
  refine ⟨P ∘L (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), fun f => ?_, fun v hv => ?_, fun δ hδ => ?_⟩
  · set r := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f
    have hsum := IsWeakPath.sum (i := i) (A := A) (B := fun _ => B₀) Finset.univ fun j _ =>
      (((hG j).isWeak r).timeSmul (hξ j)).congr_operator (A := A) fun t =>
        (eq_or_ne (ξ j t) 0).imp (fun h0 => by simp [h0]) (hA j t)
    convert hsum using 1
    · funext t
      have h := congrArg (fun g : ℝ →ᵇ H => g t) (hr f)
      simpa [T, D, one, sum_apply, Finset.sum_add_distrib, ← Finset.sum_smul, hone t] using h.symm
    · funext t
      simp [P, X, one, r, sum_apply]
  · have hj : ∀ j, Gj j (D j v) = X j v := fun j => (hG j).apply_eq (by
      have h := (hv.timeSmul (hξ j)).congr_operator (A := Aj j) fun t =>
        (eq_or_ne (ξ j t) 0).imp (fun h0 => by simp [h0]) fun h0 => (hA j t h0).symm
      convert h using 1
      · funext t
        simp [D, one]
      · funext t
        simp [X, one])
    have hv' : v = ∑ j, Gj j (D j v) := BoundedContinuousFunction.ext fun t => by
      simp [hj, X, one, ← Finset.sum_smul, hone t]
    refine norm_le_zero_iff.1 ?_
    have h1 : ‖v‖ ≤ ζ * (∑ j, ‖Gj j‖) * ‖v‖ := by
      conv_lhs => rw [hv']
      refine (norm_sum_le _ _).trans (le_of_le_of_eq (Finset.sum_le_sum fun j _ =>
        ((Gj j).le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (((D j).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD j) (norm_nonneg v)))
          (norm_nonneg (Gj j)))) ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    nlinarith [norm_nonneg v]
  · set R := ‖(↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H))‖
    set c := δ / ((Fintype.card J + 1) * (C + 1) * (R + 1))
    choose W L G₀ hW hmem hclose hlip using fun j => (hG j).exists_low c (by positivity)
    refine ⟨⨆ j, W j, ∑ j, (C * |L j| + ζ * ‖G₀ j‖) * R,
      (∑ j, X j ∘L G₀ j) ∘L (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      have := hW; inferInstance, fun f t => ?_, ?_, fun f s t => ?_⟩
    · simp only [ContinuousLinearMap.comp_apply, sum_apply, BoundedContinuousFunction.coe_sum,
        Finset.sum_apply, X, one, mulOp_apply, scalePath_apply,
        BoundedContinuousFunction.const_apply, smul_apply, ContinuousLinearMap.id_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem j (hmem j _ _))
    · rw [← ContinuousLinearMap.sub_comp, ← Finset.sum_sub_distrib]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hX : ∀ j, ‖X j ∘L Gj j - X j ∘L G₀ j‖ ≤ C * c := fun j => by
        rw [← ContinuousLinearMap.comp_sub]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_mulOp_le_of_forall hC0 fun t => ?_) (hclose j) (norm_nonneg _) hC0)
        rw [scalePath_apply, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
          (hξC j t)
      refine (mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => hX j)) (norm_nonneg _)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : (Fintype.card J : ℝ) * C * R ≤ (Fintype.card J + 1) * (C + 1) * (R + 1) := by
        gcongr <;> linarith
      calc (Fintype.card J : ℝ) * (C * c) * R = (Fintype.card J : ℝ) * C * R * c := by ring
        _ ≤ (Fintype.card J + 1) * (C + 1) * (R + 1) * c := by gcongr
        _ = δ := mul_div_cancel₀ δ (by positivity)
    · set g := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) f
      have hg : ‖g‖ ≤ R * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
      simp only [ContinuousLinearMap.comp_apply, sum_apply, BoundedContinuousFunction.coe_sum,
        Finset.sum_apply, X, one, mulOp_apply, scalePath_apply,
        BoundedContinuousFunction.const_apply, smul_apply, ContinuousLinearMap.id_apply]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      have hξl : |ξ j t - ξ j s| ≤ ζ * |t - s| := by
        simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ => (hξ j x).hasDerivWithinAt) (fun x _ => hdζ j x) (mem_univ s) (mem_univ t)
      rw [show ξ j t • G₀ j g t - ξ j s • G₀ j g s =
        ξ j t • (G₀ j g t - G₀ j g s) + (ξ j t - ξ j s) • G₀ j g s by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have e1 : ‖G₀ j g t - G₀ j g s‖ ≤ |L j| * (R * ‖f‖) * |t - s| := (hlip j g s t).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_abs_self _) hg (norm_nonneg g) (abs_nonneg _)) (abs_nonneg _))
      have e2 : ‖G₀ j g s‖ ≤ ‖G₀ j‖ * (R * ‖f‖) := ((G₀ j g).norm_coe_le_norm s).trans
        (((G₀ j).le_opNorm g).trans (mul_le_mul_of_nonneg_left hg (norm_nonneg _)))
      refine (add_le_add (mul_le_mul (hξC j t) e1 (norm_nonneg _) hC0)
        (mul_le_mul hξl e2 (norm_nonneg _) (mul_nonneg hζ0 (abs_nonneg _)))).trans_eq ?_
      ring

variable {A : ℝ → S →ₗ[ℝ] H}
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))

include hsymm hrel in
/-- **Slow motion.**  If `A` with the multiple `c` of the inclusion has no kernel between `lo` and
`hi`, some run from `lo` to `hi` has a Green operator. -/
theorem exists_pathOperator_slow {lo hi c : ℝ}
    (heig : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A (lo + (hi - lo) * σ) (e k) = lam k • b k) ∧
        (∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|) ∧ ∀ k, lam k + c ≠ 0) :
    ∃ (θ : ℝ → ℝ) (T : ℝ), 0 ≤ T ∧ Continuous θ ∧ (∀ t, t ≤ -T → θ t = lo) ∧
      (∀ t, T ≤ t → θ t = hi) ∧
      ∃ G, IsPathOperator i (fun t => A (θ t)) (fun _ => c • ContinuousLinearMap.id ℝ H) G := by
  set g : ℝ → ℝ := fun σ => lo + (hi - lo) * σ
  have hgc : Continuous g := by fun_prop
  have hwin : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ η > 0, ∃ C : ℝ, ∀ u : ℝ → ℝ, Continuous u →
      (∀ t, |u t - σ| ≤ η) → ∃ G, IsPathOperator i (fun t => A (g (u t)))
        (fun _ => c • ContinuousLinearMap.id ℝ H) G ∧ ‖G‖ ≤ C := fun σ hσ => by
    obtain ⟨κ, b, e, lam, hie, hAe, hfin, hne⟩ := heig σ hσ
    obtain ⟨μ, hμ, hgap⟩ := exists_gap hne fun N => by
      obtain ⟨F, hF⟩ := hfin (N + |c|)
      refine ⟨F, fun k hk => ?_⟩
      have h := abs_sub (lam k + c) c
      rw [add_sub_cancel_right] at h
      linarith [hF k hk]
    obtain ⟨r, hr, C, hgreen, -⟩ := exists_window_family hsymm hrel hie hAe hfin hμ hgap
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (hgc.continuousAt (x := σ)) r hr
    refine ⟨η / 2, half_pos hη, C, fun u hu hur => hgreen _ (hgc.comp hu) fun t => ?_⟩
    have h := hη' (show dist (u t) σ < η by rw [Real.dist_eq]; linarith [hur t])
    rw [Real.dist_eq] at h
    exact h.le
  choose η hη C hgreen using hwin
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (c := fun σ : Icc (0 : ℝ) 1 => Metric.ball (σ : ℝ) (η σ σ.2)) (fun _ => Metric.isOpen_ball)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hη x hx)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNδ : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN0]
    rw [div_lt_iff₀ hδ] at hN
    linarith
  have hx : ∀ j : Fin (N + 1), ((j : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j => by
    have : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.2
    exact ⟨by positivity, (div_le_one hN0).2 this⟩
  choose w hw using fun j => hleb _ (hx j)
  set φ : Fin (N + 1) → ℝ → ℝ := fun j σ => unitBump (j : ℕ) (σ * N)
  have hφs : ∀ j, ContDiff ℝ ∞ (φ j) := fun j =>
    (contDiff_unitBump _).comp (contDiff_id.mul contDiff_const)
  choose dφ Cφ hdφ hdφc hCφ using fun j : Fin (N + 1) => exists_deriv_bound (hφs j) (a := 2)
    fun σ hσ => unitBump_eq_zero (by
      rw [Int.cast_natCast]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
      have hj : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.2
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.cast_pos.1 hN0
      rw [abs_mul, Nat.abs_cast, Nat.abs_cast]
      nlinarith)
  have hsT : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨Cs, hCs0, hstep⟩ := exists_step
  obtain ⟨χ, dχ, hχ, hdχc, hχ01, hχ0, hχ1, hdχ, -⟩ := hstep 0
  set Cg := ∑ j, |C (w j) (w j).2|
  set Cd := ∑ j, |Cφ j|
  set L := Cd * Cs * Cg + 1
  have hCd : 0 ≤ Cd := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hCg : 0 ≤ Cg := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hL : 0 < L := by positivity
  set u : ℝ → ℝ := fun t => χ (t / L)
  have hu : ∀ t, HasDerivAt u (dχ (t / L) / L) t := fun t => by
    simpa [u, div_eq_mul_inv, Function.comp_def] using
      (hχ (t / L)).comp t ((hasDerivAt_id t).div_const L)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  set cl : Fin (N + 1) → ℝ → ℝ := fun j t =>
    max ((j : ℕ) / N - 1 / N) (min ((j : ℕ) / N + 1 / N) (u t))
  have hclr : ∀ j t, |cl j t - w j| ≤ η (w j) (w j).2 := fun j t => by
    have h1 : (0 : ℝ) < 1 / N := by positivity
    have hmem : cl j t ∈ Metric.ball (((j : ℕ) : ℝ) / N) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_left (((j : ℕ) : ℝ) / N - 1 / N) (min ((j : ℕ) / N + 1 / N) (u t))]
      · linarith [max_le (show ((j : ℕ) : ℝ) / N - 1 / N ≤ (j : ℕ) / N + 1 / N by linarith)
          (min_le_left (((j : ℕ) : ℝ) / N + 1 / N) (u t))]
    have h := hw j hmem
    rw [Metric.mem_ball, Real.dist_eq] at h
    exact h.le
  choose G hG hGle using fun j => hgreen _ (w j).2 (cl j) (by fun_prop) (hclr j)
  refine ⟨fun t => g (u t), L, hL.le, hgc.comp huc, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · simp only [g, u, hχ0 (t / L) (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le), mul_zero,
      add_zero]
  · simp only [g, u, hχ1 (t / L) (by rw [zero_add, le_div_iff₀ hL, one_mul]; exact ht), mul_one]
    ring
  refine exists_pathOperator_of_partition (J := Fin (N + 1))
    (Aj := fun j t => A (g (cl j t))) (ξ := fun j t => φ j (u t))
    (d := fun j t => dφ j (u t) * (dχ (t / L) / L)) (ζ := Cd * (Cs / L)) (C := Cd)
    hG (fun j t => (hdφ j (u t)).comp t (hu t))
    (fun j => ((hdφc j).comp huc).mul ((hdχc.comp (continuous_id.div_const L)).div_const L))
    (fun j t => ((hCφ j (u t)).1.trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |Cφ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
    (fun j t => by
      rw [abs_mul, abs_div, abs_of_pos hL]
      refine mul_le_mul ?_ (div_le_div_of_nonneg_right (hdχ _) hL.le) (by positivity) hCd
      exact ((hCφ j (u t)).2.trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |Cφ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))
    (fun t => ?_) (fun j t hne => ?_) ?_
  · show ∑ j : Fin (N + 1), unitBump ((j : ℕ) : ℤ) (u t * N) = 1
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => unitBump (j : ℤ) (u t * N))]
    rw [show (fun j : ℕ => unitBump (j : ℤ) (u t * N)) =
      fun j : ℕ => unitBump (0 + (j : ℤ)) (u t * N) by simp, sum_range_unitBump]
    obtain ⟨h1, h2⟩ := hχ01 (t / L)
    push_cast
    rw [smoothTransition.one_of_one_le (by nlinarith), smoothTransition.zero_of_nonpos
      (by nlinarith), sub_zero]
  · have hlt : |u t * N - (((j : ℕ) : ℤ) : ℝ)| < 1 :=
      lt_of_not_ge fun hge => hne (unitBump_eq_zero hge)
    rw [Int.cast_natCast] at hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 hlt
    have h3 : ((j : ℕ) : ℝ) / N - 1 / N ≤ u t := by
      rw [← sub_div, div_le_iff₀ hN0]; linarith
    have h4 : u t ≤ ((j : ℕ) : ℝ) / N + 1 / N := by
      rw [← add_div, le_div_iff₀ hN0]; linarith
    simp only [cl, min_eq_right h4, max_eq_right h3]
  · have hsum : ∑ j, ‖G j‖ ≤ Cg := Finset.sum_le_sum fun j _ => (hGle j).trans (le_abs_self _)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (by positivity)) ?_
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_one hL]
    simp only [L]
    linarith

end FarTopology.InstantonClosed.Cylinder
