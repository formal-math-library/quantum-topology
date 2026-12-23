/-
Hills whose radii tend to zero are uniformly tame.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit
import Canon.Lemmas.MonopoleFloer.BlownUp.FamilyLimits
import Canon.Lemmas.MonopoleFloer.Limits.HillCurves
import Canon.Lemmas.MonopoleFloer.Push.RadialTame

/-!
# Hills are uniformly tame

The gradients of hills whose radii tend to zero form a family of perturbations which is tame in
order one.  On the cylinder their norm of order one is bounded by that of the spinor, and they tend
to zero along Cauchy sequences, as curves have small velocities where they are near zero.

## Main definition

* `MonopoleFloer.hillPath he hk r z`: the gradient of a hill of radius `r` along the path `z`.

## Main results

* `MonopoleFloer.exists_pathNormNat_hillPath_le`: the norm.
* `MonopoleFloer.tendsto_pathNormNat_hillPath`: radii which tend to zero.
* `MonopoleFloer.isTameFamily_radialTerm`: **hills are uniformly tame**.
-/

open scoped Manifold ContDiff NNReal Quaternion RealInnerProductSpace Topology
open MeasureTheory Set Manifold Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The derivatives of the spinors of a path form paths. -/
theorem exists_spinorAt_eq_deriv (i : Fin 3) (z : smoothPaths Y) :
    (∃ w : smoothPaths Y, ∀ t, spinorAt he t w = (spinorAt he t z).deriv i) ∧
      ∃ w : smoothPaths Y, ∀ t, spinorAt he t w = (spinorAt he t z).derivTranspose i := by
  have h1 := IsSmoothFunctionFamily.frameDeriv he (u := fun t => (z.1 t).2) z.2.2 i
  refine ⟨⟨⟨fun t => (0, frameDeriv e i (z.1 t).2), contMDiff_const, h1⟩, fun t => rfl⟩,
    ⟨fun t => (0, -(frameDeriv e i (z.1 t).2 + fun y => frameDivergence he i y • (z.1 t).2 y)),
      contMDiff_const, ?_⟩, fun t => rfl⟩
  exact (ContMDiff.add h1 (((contMDiff_finsetSum fun j _ => contMDiff_structureFunction he j i
    j).comp contMDiff_snd).smul z.2.2)).neg

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- The norm of order one of a spinor. -/
theorem fieldNorm_one_sq (z : smoothPaths Y) (t : ℝ) : fieldNorm e 1 (0, (z.1 t).2) ^ 2 =
    ‖spinorAt he t z‖ ^ 2 + ∑ i, ‖(spinorAt he t z).deriv i‖ ^ 2 := by
  have h1 (v : FrameFields he ℍ[ℝ]) : ‖v‖ ^ 2 = ∫ y, ‖v y‖ ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, FrameFields.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have h2 (l : ℕ) (i : Fin 3) (y : Y) :
      derivNormSq e l (fun p : Y => (0 : Y → Fin 3 → ℝ) p i) y = 0 := derivNormSq_const_zero l y
  rw [fieldNorm, Real.sq_sqrt (Finset.sum_nonneg fun l _ => integral_nonneg fun y =>
    add_nonneg (derivNormSq_nonneg _ _ _) (Finset.sum_nonneg fun i _ => derivNormSq_nonneg _ _ _))]
  simp only [h2, Finset.sum_const_zero, add_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, derivNormSq, h1]
  congr 1
  exact integral_finsetSum _ fun i _ => integrable_frameVolume he
    (((spinorAt he t z).deriv i).contMDiff.continuous.norm.pow 2)

/-- The norm of order one of a path of spinors. -/
theorem pathNormNat_one_sq (z : smoothPaths Y) : pathNormNat e 1 (fun t => (0, (z.1 t).2)) ^ 2 =
    (∫ t in (0 : ℝ)..1, ‖spinorAt he t z‖ ^ 2) +
      (∑ i, ∫ t in (0 : ℝ)..1, ‖(spinorAt he t z).deriv i‖ ^ 2) +
        ∫ t in (0 : ℝ)..1, ‖deriv (fun t => spinorAt he t z) t‖ ^ 2 := by
  have hz : IsSmoothFamily fun t => ((0, (z.1 t).2) : Field Y) := ⟨contMDiff_const, z.2.2⟩
  have h1 (t : ℝ) : timeDeriv 0 (fun t => ((0, (z.1 t).2) : Field Y)) t = (0, (z.1 t).2) := by
    simp [timeDeriv]
    rfl
  have h2 (t : ℝ) : timeDeriv 1 (fun t => ((0, (z.1 t).2) : Field Y)) t =
      (0, ((pathVelocity z).1 t).2) :=
    Prod.ext (funext fun y => by simp [timeDeriv]) rfl
  have h3 (t : ℝ) : fieldNorm e 0 (0, ((pathVelocity z).1 t).2) ^ 2 =
      ‖deriv (fun t => spinorAt he t z) t‖ ^ 2 := by
    rw [fieldNorm_zero_sq, deriv_spinorAt, norm_spinorAt_sq]
    simp
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  have h4 (i : Fin 3) : Continuous fun t => (spinorAt he t z).deriv i := by
    obtain ⟨w, hw⟩ := (exists_spinorAt_eq_deriv he i z).1
    simpa only [hw] using (contDiff_spinorAt he w).continuous
  rw [pathNormNat, Real.sq_sqrt (Finset.sum_nonneg fun j _ => integral_nonneg fun t => sq_nonneg _)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h1, h2,
    Nat.sub_zero, Nat.sub_self, h3, fieldNorm_one_sq he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one (α := ℝ))]
  have h5 := (contDiff_spinorAt he z).continuous
  rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    intervalIntegral.integral_finsetSum fun i _ => hi (by fun_prop)]

variable {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)

/-- The gradient of the hill with the profile `k` and the radius `r` along the path `z`. -/
def hillPath (r : ℝ) (z : smoothPaths Y) : smoothPaths Y :=
  ⟨fun t => radialTerm e (fun x => k (x / r ^ 2)) (z.1 t),
    (isSmoothMap_radialTerm he (κ := fun x => k (x / r ^ 2))
      (hk.comp (contDiff_id.div_const _))).isSmoothFamily z.2⟩

/-- The spinors of the gradient of a hill. -/
theorem spinorAt_hillPath (r : ℝ) (z : smoothPaths Y) (t : ℝ) : spinorAt he t (hillPath he hk r z) =
    k (‖spinorAt he t z‖ ^ 2 / r ^ 2) • spinorAt he t z := by
  rw [norm_spinorAt_sq]
  rfl

/-- The derivatives of the spinors of the gradient of a hill. -/
theorem deriv_spinorAt_hillPath (r : ℝ) (z : smoothPaths Y) (t : ℝ) (i : Fin 3) :
    (spinorAt he t (hillPath he hk r z)).deriv i =
      k (‖spinorAt he t z‖ ^ 2 / r ^ 2) • (spinorAt he t z).deriv i := by
  rw [spinorAt_hillPath]
  exact FrameFields.ext' (funext fun y => frameDeriv_const_smul i _
    ((spinorAt he t z).contMDiff.mdifferentiableAt (by simp)))

variable (hk1 : ∀ x, 1 ≤ x → k x = 0)
include hk1

/-- **Hills are bounded in order one**, uniformly in the radius. -/
theorem exists_pathNormNat_hillPath_le : ∃ K, ∀ r > 0, ∀ z : smoothPaths Y,
    pathNormNat e 1 (hillPath he hk r z).1 ≤ K * pathNormNat e 1 z.1 := by
  obtain ⟨K, hK0, hK⟩ := exists_hill_sq_le (FrameFields he ℍ[ℝ]) hk hk1
  refine ⟨√K, fun r hr z => ?_⟩
  have h1 := pathNormNat_scale_le he 1 z.2 1
  simp only [one_smul, abs_one, one_mul] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg K))
  have hg (v : FrameFields he ℍ[ℝ]) := (hK r hr v).trans (mul_le_of_le_one_right hK0
    (pow_le_one₀ (shortFactor_nonneg r v) (shortFactor_le_one r v)))
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  have hm {f g : ℝ → FrameFields he ℍ[ℝ]} (hf : Continuous f) (hg : Continuous g)
      (h : ∀ t, ‖f t‖ ^ 2 ≤ K * ‖g t‖ ^ 2) :
      ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 ≤ K * ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hi (by fun_prop)) (hi (by fun_prop))
      fun t _ => h t
  have hcd (i : Fin 3) (z : smoothPaths Y) : Continuous fun t => (spinorAt he t z).deriv i := by
    obtain ⟨w, hw⟩ := (exists_spinorAt_eq_deriv he i z).1
    simpa only [hw] using (contDiff_spinorAt he w).continuous
  have hcv (z : smoothPaths Y) : Continuous (deriv fun t => spinorAt he t z) :=
    (contDiff_infty_iff_deriv.1 (contDiff_spinorAt he z)).2.continuous
  have hkg (t : ℝ) : ‖k (‖spinorAt he t z‖ ^ 2 / r ^ 2)‖ ^ 2 ≤ K :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (by positivity)) 2).trans (hg _)
  have h2 : 0 ≤ √K * pathNormNat e 1 (fun t => (0, (z.1 t).2)) :=
    mul_nonneg (Real.sqrt_nonneg K) (Real.sqrt_nonneg _)
  refine (abs_le_of_sq_le_sq' ?_ h2).2
  rw [mul_pow, Real.sq_sqrt hK0]
  refine (pathNormNat_one_sq he (hillPath he hk r z)).trans_le ?_
  rw [pathNormNat_one_sq he z, mul_add, mul_add, Finset.mul_sum]
  refine add_le_add (add_le_add (hm (contDiff_spinorAt he _).continuous
    (contDiff_spinorAt he z).continuous fun t => ?_) (Finset.sum_le_sum fun i _ =>
      hm (hcd i _) (hcd i z) fun t => ?_)) (hm (hcv _) (hcv z) fun t => ?_)
  · rw [spinorAt_hillPath, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hkg t) (sq_nonneg _)
  · rw [deriv_spinorAt_hillPath, norm_smul, mul_pow]
    exact mul_le_mul_of_nonneg_right (hkg t) (sq_nonneg _)
  · simp only [spinorAt_hillPath]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_hill_le hk r
      ((contDiff_spinorAt he z).differentiable (by simp) t).hasDerivAt) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hg _) (sq_nonneg _)

variable [T2Space Y] {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
include hδ hδ0

/-- **Hills whose radii tend to zero** tend to zero along Cauchy sequences of paths. -/
theorem tendsto_pathNormNat_hillPath {z : ℕ → smoothPaths Y}
    (hz : Tendsto (fun i : ℕ × ℕ => pathNormNat e 1 ((z i.1).1 - (z i.2).1)) atTop (𝓝 0)) :
    Tendsto (fun n => pathNormNat e 1 (hillPath he hk (δ n) (z n)).1) atTop (𝓝 0) := by
  let φ (n : ℕ) (t : ℝ) : FrameFields he ℍ[ℝ] := spinorAt he t (z n)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) := contDiff_spinorAt he (z n)
  choose w hw using fun i z => (exists_spinorAt_eq_deriv he i z).1
  choose w' hw' using fun i z => (exists_spinorAt_eq_deriv he i z).2
  have h0 {F : ℝ → FrameFields he ℍ[ℝ]} : 0 ≤ ∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hs0 (z : smoothPaths Y) : 0 ≤ ∑ i, ∫ t in (0 : ℝ)..1, ‖(spinorAt he t z).deriv i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => h0
  -- the increments of the sequence
  have h2 {F : smoothPaths Y → ℝ} (hF : ∀ z, 0 ≤ F z)
      (hF' : ∀ z, F z ≤ pathNormNat e 1 (fun t => (0, (z.1 t).2)) ^ 2) :
      Tendsto (fun i : ℕ × ℕ => F (z i.1 - z i.2)) atTop (𝓝 0) := by
    have h3 := hz.pow 2
    rw [zero_pow two_ne_zero] at h3
    refine squeeze_zero (fun i => hF _) (fun i => (hF' _).trans (pow_le_pow_left₀
      (Real.sqrt_nonneg _) ?_ 2)) h3
    have h4 := pathNormNat_scale_le he 1 (z i.1 - z i.2).2 1
    simp only [one_smul, abs_one, one_mul] at h4
    exact h4
  have hd (t : ℝ) (i j : ℕ) : spinorAt he t (z i - z j) = φ i t - φ j t := map_sub _ _ _
  have hsub (i : Fin 3) (v v' : FrameFields he ℍ[ℝ]) :
      (v - v').deriv i = v.deriv i - v'.deriv i := FrameFields.ext' (funext fun y =>
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => L (e i y))
      ((v.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (v'.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv)
  have hd' (t : ℝ) (i j : ℕ) : deriv (fun t => spinorAt he t (z i - z j)) t =
      deriv (φ i) t - deriv (φ j) t := by
    simp only [hd]
    exact deriv_fun_sub ((hφ i).differentiable (by simp) t) ((hφ j).differentiable (by simp) t)
  -- the parts of the norm
  have h3 := tendsto_integral_hill hk hk1 hδ hδ0 (A := id) (B := id) (fun _ _ => rfl)
    (fun n => (hφ n).continuous) (fun n => (hφ n).continuous) (fun n => (hφ n).continuous)
      (h2 (F := fun z => ∫ t in (0 : ℝ)..1, ‖spinorAt he t z‖ ^ 2) (fun _ => h0) fun z => by
        rw [pathNormNat_one_sq he]
        linarith [h0 (F := deriv fun t => spinorAt he t z), hs0 z])
  have h4 (i : Fin 3) := tendsto_integral_hill hk hk1 hδ hδ0 (A := FrameFields.deriv i)
    (B := FrameFields.derivTranspose i) (FrameFields.inner_deriv i) (fun n => (hφ n).continuous)
      (fun n => by simpa only [hw] using (contDiff_spinorAt he (w i (z n))).continuous)
      (fun n => by simpa only [hw, hw'] using (contDiff_spinorAt he (w' i (w i (z n)))).continuous)
        ((h2 (F := fun z => ∫ t in (0 : ℝ)..1, ‖(spinorAt he t z).deriv i‖ ^ 2) (fun _ => h0)
          fun z => by
            rw [pathNormNat_one_sq he]
            linarith [h0 (F := deriv fun t => spinorAt he t z), h0 (F := fun t => spinorAt he t z),
              Finset.single_le_sum (f := fun i => ∫ t in (0 : ℝ)..1,
                ‖(spinorAt he t z).deriv i‖ ^ 2) (fun i _ => h0) (Finset.mem_univ i)]).congr
                  fun i => by simp only [hd, hsub])
  have h5 := tendsto_integral_deriv_hill hk hk1 hδ hδ0 hφ
    ((h2 (F := fun z => ∫ t in (0 : ℝ)..1, ‖deriv (fun t => spinorAt he t z) t‖ ^ 2) (fun _ => h0)
      fun z => by
        rw [pathNormNat_one_sq he]
        linarith [h0 (F := fun t => spinorAt he t z), hs0 z]).congr fun i => by simp only [hd'])
  have h6 := (h3.add (tendsto_finsetSum Finset.univ fun i _ => h4 i)).add h5
  have h7 (n : ℕ) : pathNormNat e 1 (hillPath he hk (δ n) (z n)).1 ^ 2 = _ :=
    pathNormNat_one_sq he (hillPath he hk (δ n) (z n))
  simp only [deriv_spinorAt_hillPath] at h7
  simp only [spinorAt_hillPath] at h7
  simp only [id_eq, Finset.sum_const_zero, add_zero, φ, ← h7] at h6
  exact (Real.sqrt_zero ▸ h6.sqrt).congr fun n => Real.sqrt_sq (Real.sqrt_nonneg _)

variable {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0 hk

/-- **Hills whose radii tend to zero are uniformly tame**, in order one. -/
theorem isTameFamily_radialTerm :
    IsTameFamily he u 1 fun n _ => radialTerm e fun x => k (x / δ n ^ 2) where
  smooth n z hz := (hillPath he hk (δ n) ⟨z, hz⟩).2
  apply_gaugeField n _ g hg x hx := apply_gaugeField_of_isTame (isTame_radialTerm hu hu0
    (hk.comp (contDiff_id.div_const _)) (R := δ n ^ 2) fun x hx => hk1 _
      ((one_le_div (pow_pos (hδ n) 2)).2 hx)) hu0 (contMDiff_direction he u hu hu0) hg hx
  linear_bound := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hk.continuous.continuousOn
    have hK' (x : ℝ) (hx : 0 ≤ x) : |k x| ≤ K := by
      rcases le_total x 1 with h | h
      · exact hK x ⟨hx, h⟩
      · rw [hk1 x h, abs_zero]
        exact (norm_nonneg _).trans (hK 0 (by simp))
    refine ⟨K, fun n _ x _ => (fieldNorm_radialTerm _ x).trans_le (mul_le_mul (hK' _ ?_)
      (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _) ((abs_nonneg _).trans
        (hK' 0 le_rfl)))⟩
    exact div_nonneg (integral_nonneg fun y => sq_nonneg _) (sq_nonneg _)
  covariant_bound R := by
    obtain ⟨K, hK⟩ := exists_pathNormNat_hillPath_le he hk hk1
    obtain ⟨R₁, hR₁⟩ := exists_pathNormNat_le_of_covariantNormSq_le he
      (contMDiff_direction he u hu hu0) (c := 0) (a := 0) contMDiff_const contMDiff_const
        (√R).toNNReal
    obtain ⟨C, hC⟩ := exists_covariantNormSq_le he hu hu0 (c₀ := 0) contMDiff_const
      (max R (max R₁ (|K| * |R₁|)))
    refine ⟨C, fun n s c z hc hz h => ?_⟩
    have h0 : 0 ≤ covariantNormSq he u 0 0 z :=
      integral_nonneg fun t => integral_nonneg fun y => by positivity
    have h1 : 0 ≤ functionNormSq e c :=
      integral_nonneg fun t => integral_nonneg fun y => by positivity
    have h2 : pathNormNat e 1 z ≤ R₁ := hR₁ z hz (by
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg R), Real.sq_sqrt ((add_nonneg h0 h1).trans h)]
      linarith)
    refine hC c z (hillPath he hk (δ n) ⟨z, hz⟩).1 hc hz (hillPath he hk (δ n) ⟨z, hz⟩).2 ?_
      (h2.trans ((le_max_left _ _).trans (le_max_right _ _))) (((hK _ (hδ n) ⟨z, hz⟩).trans
        (mul_le_mul (le_abs_self K) (h2.trans (le_abs_self _)) (Real.sqrt_nonneg _)
          (abs_nonneg K))).trans ((le_max_right _ _).trans (le_max_right _ _)))
    rw [sub_zero]
    exact le_trans (by linarith) (le_max_left _ _)
  cauchy j s l z hj hj1 hl hz h := by
    obtain rfl : j = 1 := le_antisymm (by exact_mod_cast hj1) hj
    have h1 := tendsto_pathNormNat_hillPath he hk hk1 (fun n => hδ (l n)) (hδ0.comp hl)
      (z := fun n => ⟨z n, hz n⟩) h
    have h2 : Tendsto (fun i : ℕ × ℕ =>
        pathNormNat e 1 (hillPath he hk (δ (l i.1)) ⟨z i.1, hz _⟩).1 +
          pathNormNat e 1 (hillPath he hk (δ (l i.2)) ⟨z i.2, hz _⟩).1) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq, ← add_zero (0 : ℝ)]
      exact (h1.comp tendsto_fst).add (h1.comp tendsto_snd)
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun i => pathNormNat_sub_le he 1
      (hillPath he hk (δ (l i.1)) ⟨z i.1, hz _⟩).2 (hillPath he hk (δ (l i.2)) ⟨z i.2, hz _⟩).2) h2

end MonopoleFloer
