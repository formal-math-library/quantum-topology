/-
Nearly parallel unit quaternions for a one-form with large curl.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ColourStep

/-!
# Nearly parallel unit quaternions

Let `n` be a field of imaginary unit quaternions on a closed framed three-manifold and `a` a
one-form with curl at most `r²`.  Then there is a map `h` to the unit quaternions with
`∂ₖ h = aₖ h n` up to a multiple of `r` that depends on the manifold, the frame and `n` only.
So the large form `a` is, up to smaller terms, the part of a pure gauge along `n`.  Where a bounded
nearly parallel function is given and not small, `h` can be this function divided by its norm.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_nearlyParallel_of_norm_le`: extensions of a given function.
* `SeibergWitten.FlowAsymptotics.exists_nearlyParallel`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- Right multiplication by a square root of `-1` is a rotation by a right angle. -/
theorem inner_mul_self {n : ℍ[ℝ]} (hn : n * n = -1) (x : ℍ[ℝ]) : ⟪x, x * n⟫ = 0 := by
  rw [Quaternion.inner_def, star_mul, ← mul_assoc]
  have h := re_eq_zero_of_mul_self hn
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, h]
  ring

/-- The derivative of the square of the norm. -/
theorem frameDeriv_norm_sq {n σ : Y → ℍ[ℝ]} (hn1 : ∀ y, n y * n y = -1)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ) (a : Fin 3 → Y → ℝ) (k : Fin 3) (y : Y) :
    frameDeriv e k (fun z => ‖σ z‖ ^ 2) y = 2 * ⟪σ y, twistedDeriv e n a k σ y⟫ := by
  have hd := (hσ y).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h1 : frameDeriv e k (fun z => ‖σ z‖ ^ 2) y =
      ⟪frameDeriv e k σ y, σ y⟫ + ⟪σ y, frameDeriv e k σ y⟫ := by
    simp only [← real_inner_self_eq_norm_sq]
    exact frameDeriv_fun_bilin e k (innerSL ℝ) hd hd
  rw [h1, real_inner_comm, twistedDeriv, inner_sub_right, real_inner_smul_right,
    inner_mul_self (hn1 y)]
  ring

/-- **A nearly parallel function divided by its norm is nearly parallel.** -/
theorem mul_norm_twistedDeriv_le {n h : Y → ℍ[ℝ]} {F : Y → ℝ} (hn1 : ∀ y, n y * n y = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) (hh1 : ∀ y, ‖h y‖ = 1) (hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ F)
    (a : Fin 3 → Y → ℝ) (k : Fin 3) (y : Y) :
    F y * ‖twistedDeriv e n a k h y‖ ≤ ‖twistedDeriv e n a k (fun z => F z • h z) y‖ := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h4 : ⟪h y, twistedDeriv e n a k h y⟫ = 0 := by
    have h1 := frameDeriv_norm_sq (e := e) hn1 hh a k y
    simp only [hh1, one_pow] at h1
    linarith [frameDeriv_fun_const e k (1 : ℝ) y]
  have h5 : twistedDeriv e n a k (fun z => F z • h z) y =
      frameDeriv e k F y • h y + F y • twistedDeriv e n a k h y := by
    have h6 : frameDeriv e k (fun z => F z • h z) y =
        frameDeriv e k F y • h y + F y • frameDeriv e k h y :=
      frameDeriv_fun_bilin e k (ContinuousLinearMap.lsmul ℝ ℝ) ((hF y).mdifferentiableAt h0)
        ((hh y).mdifferentiableAt h0)
    rw [twistedDeriv, twistedDeriv, h6, smul_mul_assoc]
    module
  have h7 : ⟪twistedDeriv e n a k h y, twistedDeriv e n a k (fun z => F z • h z) y⟫ =
      F y * ‖twistedDeriv e n a k h y‖ ^ 2 := by
    rw [h5, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm, h4,
      real_inner_self_eq_norm_sq, mul_zero, zero_add]
  rcases (norm_nonneg (twistedDeriv e n a k h y)).eq_or_lt with h8 | h8
  · rw [← h8, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_left ?_ h8
    calc _ = ⟪twistedDeriv e n a k h y, twistedDeriv e n a k (fun z => F z • h z) y⟫ := by
          rw [h7]
          ring
      _ ≤ _ := real_inner_le_norm _ _

/-- **The direction of a nearly parallel function is nearly parallel**, where the function is not
small. -/
theorem norm_twistedDeriv_le_two_mul {n h σ : Y → ℍ[ℝ]} (hn1 : ∀ y, n y * n y = -1)
    (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h)
    (hh1 : ∀ y, ‖h y‖ = 1) (hσh : ∀ y, 1 / 2 < ‖σ y‖ → h y = ‖σ y‖⁻¹ • σ y) (a : Fin 3 → Y → ℝ)
    (k : Fin 3) {y : Y} (hy : 1 / 2 < ‖σ y‖) :
    ‖twistedDeriv e n a k h y‖ ≤ 2 * ‖twistedDeriv e n a k σ y‖ := by
  have h1 {z : Y} (hz : 1 / 2 < ‖σ z‖) : ⟪h z, σ z⟫ = ‖σ z‖ := by
    rw [hσh z hz, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ (by linarith)]
  have h2 : (fun z => ⟪h z, σ z⟫ • h z) =ᶠ[nhds y] σ := by
    filter_upwards [(isOpen_lt continuous_const hσ.continuous.norm).mem_nhds hy] with z hz
    rw [h1 hz, hσh z hz, smul_inv_smul₀ (by linarith [show 1 / 2 < ‖σ z‖ from hz])]
  have h3 := mul_norm_twistedDeriv_le (e := e) (F := fun z => ⟪h z, σ z⟫) hn1 hh hh1
    (contMDiff_bilin (innerSL ℝ (E := ℍ[ℝ])) hh hσ) a k y
  have h4 : twistedDeriv e n a k (fun z => ⟪h z, σ z⟫ • h z) y = twistedDeriv e n a k σ y := by
    simp only [twistedDeriv, frameDeriv, h2.mfderiv_eq, h2.eq_of_nhds]
    rfl
  rw [h4, h1 hy] at h3
  nlinarith [norm_nonneg (twistedDeriv e n a k h y)]

/-- **A function changed where it is small.**  If `σ'` is close to `σ` and nowhere small, then there
are unit quaternions with the direction of `σ` where `σ` is not small. -/
theorem exists_mem_gaugeGroup_of_norm_sub_le {n : Y → ℍ[ℝ]} (hn1 : ∀ y, n y * n y = -1) (K : ℝ)
    (M : ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, ∀ r ≥ 0, ∀ (a : Fin 3 → Y → ℝ) (σ σ' : Y → ℍ[ℝ]),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ' → (∀ y, ‖σ y‖ ≤ K) →
        (∀ k y, ‖twistedDeriv e n a k σ y‖ ≤ K * r) → (∀ k y, ‖twistedDeriv e n a k σ' y‖ ≤ M * r) →
          (∀ y, ‖σ y - σ' y‖ ≤ 1 / 8) → (∀ y, η ≤ ‖σ' y‖) →
            ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y, (∀ k y, ‖twistedDeriv e n a k h y‖ ≤ C * r) ∧
              ∀ y, 1 / 2 < ‖σ y‖ → h y = ‖σ y‖⁻¹ • σ y := by
  set P : ℝ → ℝ := fun t => Real.smoothTransition ((16 * t - 1) / 3)
  have hP : ContDiff ℝ ∞ P := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := K ^ 2)).exists_bound_of_continuousOn
    (hP.continuous_deriv (by simp)).continuousOn
  set δ := min η (1 / 8)
  have hδ : 0 < δ := lt_min hη (by norm_num)
  refine ⟨(M + K + |D| * (2 * (K * K)) * (1 / 8)) / δ,
    fun r hr a σ σ' hσ hσ' hσK hσd hσd' hσσ hση => ?_⟩
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ‖σ y‖ ^ 2 := (contDiff_norm_sq ℝ).comp_contMDiff hσ
  set ψ : Y → ℝ := fun y => P (‖σ y‖ ^ 2)
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ := hP.comp_contMDiff hN
  have hψI (y : Y) : ψ y ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set τ : Y → ℍ[ℝ] := fun y => σ' y + ψ y • (σ y - σ' y)
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ τ := hσ'.add (hψ.smul (hσ.sub hσ'))
  have hτσ {y : Y} (hy : 1 / 2 < ‖σ y‖) : τ y = σ y := by
    have h1 : ψ y = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
    simp [τ, h1]
  have hτδ (y : Y) : δ ≤ ‖τ y‖ := by
    rcases le_or_gt ‖σ y‖ (1 / 4) with hy | hy
    · have h1 : ψ y = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (σ y)])
      have h2 : τ y = σ' y := by simp [τ, h1]
      exact h2 ▸ (min_le_left _ _).trans (hση y)
    · have h1 : τ y = σ y - (1 - ψ y) • (σ y - σ' y) := by
        simp only [τ]
        module
      have h2 : ‖(1 - ψ y) • (σ y - σ' y)‖ ≤ 1 / 8 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [(hψI y).2])]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hψI y).1])).trans (hσσ y)
      rw [h1]
      refine (min_le_right _ _).trans ?_
      linarith [norm_sub_norm_le (σ y) ((1 - ψ y) • (σ y - σ' y))]
  have hτ0 (y : Y) : τ y ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hτδ y))
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => ‖τ y‖ := fun y =>
    (contDiffAt_norm ℝ (hτ0 y)).comp_contMDiffAt (hτ y)
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => ‖τ y‖⁻¹ • τ y :=
    (hF.inv₀ fun y => norm_ne_zero_iff.2 (hτ0 y)).smul hτ
  have hh1 (y : Y) : ‖‖τ y‖⁻¹ • τ y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hτ0 y))]
  refine ⟨fun y => ‖τ y‖⁻¹ • τ y, ⟨hh, hh1⟩, fun k y => ?_, fun y hy => by simp only [hτσ hy]⟩
  have h1 := mul_norm_twistedDeriv_le (e := e) hn1 hh hh1 hF a k y
  simp only [smul_inv_smul₀ (norm_ne_zero_iff.2 (hτ0 _))] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀' hδ]
  refine (mul_le_mul_of_nonneg_right (hτδ y) (norm_nonneg _)).trans (h1.trans ?_)
  have hK : 0 ≤ K := (norm_nonneg _).trans (hσK y)
  have h2 : ‖frameDeriv e k ψ y‖ ≤ |D| * (2 * (K * K)) * r := by
    rw [frameDeriv_comp_real k ((hN y).mdifferentiableAt h0)
      (hP.differentiable (by simp) _).hasDerivAt, frameDeriv_norm_sq hn1 hσ a, norm_smul, mul_comm,
      norm_mul, Real.norm_ofNat, mul_assoc |D|]
    refine mul_le_mul ((hD _ ⟨by positivity, pow_le_pow_left₀ (norm_nonneg _) (hσK y) 2⟩).trans
      (le_abs_self D)) ?_ (by positivity) (abs_nonneg D)
    rw [mul_assoc 2, mul_assoc K]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) zero_le_two
    exact mul_le_mul (hσK y) (hσd k y) (norm_nonneg _) hK
  have h3 : twistedDeriv e n a k τ y = (1 - ψ y) • twistedDeriv e n a k σ' y +
      ψ y • twistedDeriv e n a k σ y + frameDeriv e k ψ y • (σ y - σ' y) := by
    have h4 : frameDeriv e k τ y = frameDeriv e k σ' y + (frameDeriv e k ψ y • (σ y - σ' y) +
        ψ y • (frameDeriv e k σ y - frameDeriv e k σ' y)) := by
      have h5 : frameDeriv e k (fun y => σ y - σ' y) y = frameDeriv e k σ y - frameDeriv e k σ' y :=
        congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e k y))
          (((hσ y).mdifferentiableAt h0).hasMFDerivAt.sub
            ((hσ' y).mdifferentiableAt h0).hasMFDerivAt).mfderiv
      rw [← h5]
      exact (frameDeriv_fun_add e k ((hσ' y).mdifferentiableAt h0)
        (((hψ.smul (hσ.sub hσ')) y).mdifferentiableAt h0)).trans (congrArg _
          (frameDeriv_fun_bilin e k (ContinuousLinearMap.lsmul ℝ ℝ) ((hψ y).mdifferentiableAt h0)
            (((hσ.sub hσ') y).mdifferentiableAt h0)))
    simp only [twistedDeriv, h4, τ, add_mul, sub_mul, smul_mul_assoc]
    module
  rw [h3]
  refine (norm_add₃_le).trans ?_
  rw [add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [norm_smul, Real.norm_of_nonneg (by linarith [(hψI y).2])]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hψI y).1])).trans (hσd' k y)
  · rw [norm_smul, Real.norm_of_nonneg (hψI y).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψI y).2).trans (hσd k y)
  · rw [norm_smul, mul_right_comm]
    exact mul_le_mul h2 (hσσ y) (norm_nonneg _) (by positivity)

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- **Nearly parallel unit quaternions that extend a given function**, for a one-form with large
curl. -/
theorem exists_nearlyParallel_of_norm_le {n : Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hn1 : ∀ y, n y * n y = -1) (K : ℝ) : ∃ C : ℝ, ∀ r ≥ 1, ∀ a : Fin 3 → Y → ℝ,
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a k)) → (∀ k y, |frameCurl he a k y| ≤ K * r ^ 2) →
      ∀ σ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ → (∀ y, ‖σ y‖ ≤ K) →
        (∀ k y, ‖twistedDeriv e n a k σ y‖ ≤ K * r) →
        ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y, (∀ k y, ‖twistedDeriv e n a k h y‖ ≤ C * r) ∧
          ∀ y, 1 / 2 < ‖σ y‖ → h y = ‖σ y‖⁻¹ • σ y := by
  have hs (x₀ : Y) : ∃ s > 0, Metric.closedBall (extChartAt (𝓡 3) x₀ x₀) (3 * s) ⊆
      (extChartAt (𝓡 3) x₀).target := by
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₀))
    exact ⟨ε / 3, by positivity, by rwa [mul_div_cancel₀ _ three_ne_zero]⟩
  choose s hs0 hs3 using hs
  set p : Y → EuclideanSpace ℝ (Fin 3) := fun x₀ => extChartAt (𝓡 3) x₀ x₀
  set L := |K| + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (abs_nonneg K)
  have hKL : K ≤ L := (le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)
  -- small changes away from zero on finitely many colours
  have key (T : Finset (Y × (Fin 3 → ZMod 4))) : ∃ M η : ℝ, 0 ≤ M ∧ 0 < η ∧ ∀ r ≥ 1,
      ∀ a : Fin 3 → Y → ℝ, (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (a k)) →
        (∀ k y, |frameCurl he a k y| ≤ r ^ 2) → ∀ σ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ →
          (∀ y, ‖σ y‖ ≤ L) → (∀ k y, ‖twistedDeriv e n a k σ y‖ ≤ L * r) →
            ∃ σ' : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ' ∧ (∀ y, ‖σ y - σ' y‖ ≤ 1 / 8 - η) ∧
              (∀ k y, ‖twistedDeriv e n a k σ' y‖ ≤ M * r) ∧
                ∀ c ∈ T, ∀ y ∈ gridCore c.1 (p c.1) (s c.1) c.2 r, η ≤ ‖σ' y‖ := by
    classical
    induction T using Finset.induction_on with
    | empty => exact ⟨L, 1 / 8, by positivity, by norm_num, fun r _ a _ _ σ hσ _ hσd =>
        ⟨σ, hσ, by simp, hσd, by simp⟩⟩
    | insert c T _ ih =>
      obtain ⟨M, η, hM, hη, h⟩ := ih
      obtain ⟨M', η', hM', hη', h'⟩ := exists_colour_correction he hn hn1 c.1 (hs0 c.1) (hs3 c.1)
        c.2 (M := M + L + 1) (by positivity) (half_pos hη)
      refine ⟨M', min (η / 2) η', hM', lt_min (half_pos hη) hη',
        fun r hr a ha hcurl σ hσ hσL hσd => ?_⟩
      obtain ⟨σ₁, hσ₁, hσσ₁, hσd₁, hση⟩ := h r hr a ha hcurl σ hσ hσL hσd
      obtain ⟨σ', hσ', hσσ', hσd', hc⟩ := h' r hr a ha hcurl σ₁ hσ₁ (fun y => by
        linarith [norm_sub_norm_le (σ₁ y) (σ y), norm_sub_rev (σ₁ y) (σ y), hσσ₁ y, hσL y])
          fun k y => (hσd₁ k y).trans (by gcongr; linarith)
      refine ⟨σ', hσ', fun y => ?_, hσd', fun c' hc' y hy => ?_⟩
      · linarith [norm_sub_le_norm_sub_add_norm_sub (σ y) (σ₁ y) (σ' y), hσσ₁ y, hσσ' y,
          min_le_left (η / 2) η']
      · rcases Finset.mem_insert.1 hc' with rfl | hc'
        · exact (min_le_right _ _).trans (hc y hy)
        · refine (min_le_left _ _).trans ?_
          linarith [hση c' hc' y hy, hσσ' y, norm_sub_norm_le (σ₁ y) (σ' y)]
  -- finitely many colours cover
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover
    (fun x₀ : Y => chartPatch (𝓡 3) x₀ (p x₀) (s x₀ / 4)) fun x₀ _ =>
      (isOpen_chartPatch x₀ _ _).mem_nhds ⟨mem_extChartAt_source x₀,
        Metric.mem_ball_self (by linarith [hs0 x₀])⟩
  obtain ⟨M, η, -, hη, h⟩ := key (T ×ˢ Finset.univ)
  obtain ⟨C, hC⟩ := exists_mem_gaugeGroup_of_norm_sub_le (e := e) hn1 L M hη
  refine ⟨C * L, fun r hr a ha hcurl σ hσ hσK hσd => ?_⟩
  have hr0 : 0 < r := by linarith
  have hLr : r ≤ L * r := le_mul_of_one_le_left hr0.le hL
  have hσL (k : Fin 3) (y : Y) : ‖twistedDeriv e n a k σ y‖ ≤ L * (L * r) :=
    (hσd k y).trans (mul_le_mul hKL hLr hr0.le (by positivity))
  have hσK' (y : Y) : ‖σ y‖ ≤ L := (hσK y).trans hKL
  obtain ⟨σ', hσ', hσσ, hσd', hση⟩ := h (L * r) (hr.trans hLr) a ha (fun k y =>
    (hcurl k y).trans (by
      rw [mul_pow]
      gcongr
      nlinarith)) σ hσ hσK' hσL
  obtain ⟨h, hh, h1, h2⟩ := hC (L * r) (by positivity) a σ σ' hσ hσ' hσK' hσL hσd'
    (fun y => (hσσ y).trans (by linarith)) fun y => by
      obtain ⟨x₀, hx₀, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
      set t := s x₀ / (4 * (L * r))
      have ht : 0 < t := div_pos (hs0 x₀) (by positivity)
      have hts : t ≤ s x₀ / 4 :=
        div_le_div_of_nonneg_left (hs0 x₀).le (by norm_num) (by linarith)
      obtain ⟨z, hz, -⟩ := exists_norm_sub_smul_le ht (extChartAt (𝓡 3) x₀ y - p x₀)
      have hy1 := mem_ball_iff_norm.1 hy.2
      refine hση (x₀, fun i => (z i : ZMod 4)) (by simp [hx₀]) y ⟨z, fun _ => rfl, ?_,
        extChartAt (𝓡 3) x₀ y, ?_, (extChartAt (𝓡 3) x₀).left_inv hy.1⟩
      · rw [gridPoint, mem_closedBall_iff_norm, add_sub_cancel_left]
        have := norm_sub_norm_le (t • WithLp.toLp 2 fun i => (z i : ℝ))
          (extChartAt (𝓡 3) x₀ y - p x₀)
        rw [norm_sub_rev _ (extChartAt (𝓡 3) x₀ y - p x₀)] at this
        exact (by linarith : ‖t • WithLp.toLp 2 fun i => (z i : ℝ)‖ ≤ s x₀ / 2)
      · rw [gridPoint, mem_closedBall_iff_norm, ← sub_sub]
        exact hz
  exact ⟨h, hh, fun k y => (h1 k y).trans_eq (mul_assoc C L r).symm, h2⟩

/-- **Nearly parallel unit quaternions** for a one-form with large curl. -/
theorem exists_nearlyParallel {n : Y → ℍ[ℝ]} (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ n)
    (hn1 : ∀ y, n y * n y = -1) : ∃ C : ℝ, ∀ r ≥ 1, ∀ a : Fin 3 → Y → ℝ,
      (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (a k)) → (∀ k y, |frameCurl he a k y| ≤ r ^ 2) →
      ∃ h ∈ InstantonFloer.Closed.gaugeGroup Y, ∀ k y,
        ‖frameDeriv e k h y - a k y • (h y * n y)‖ ≤ C * r := by
  obtain ⟨C, hC⟩ := exists_nearlyParallel_of_norm_le he hn hn1 1
  refine ⟨C, fun r hr a ha hcurl => ?_⟩
  obtain ⟨h, hh, h1, -⟩ := hC r hr a ha (by simpa using hcurl) 0 contMDiff_const (by simp)
    fun k y => by
      have h0 : twistedDeriv e n a k 0 y = 0 := by
        simp [twistedDeriv, Pi.zero_def, frameDeriv_fun_const]
      rw [h0, norm_zero]
      linarith
  exact ⟨h, hh, h1⟩

end SeibergWitten.FlowAsymptotics
