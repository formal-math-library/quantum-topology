/-
Length and direction of a moving field.
-/
import Canon.Lemmas.Manifold.FrameHodge.SmallDivergence
import Canon.Lemmas.SeibergWitten.LargeField.LinePath
import Canon.Lemmas.SeibergWitten.MovingPath.DerivSize

/-!
# Length and direction of a moving field

A moving field is the product of its length and its direction. Both are changed near the zeros, so
that they are smooth. Trajectories for the perturbation `r F` are solutions for this length and this
direction.

## Main results

* `SeibergWitten.MovingPath.exists_isFieldAt`: length and direction.
* `SeibergWitten.MovingPath.isPathAt_of_eventually_timeDeriv_eq`,
  `SeibergWitten.MovingPath.isPathAt_of_timeDeriv_eq`: trajectories.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The derivatives of a smooth function of a path. -/
theorem pathDeriv_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : V → W} (hg : ContDiff ℝ ∞ g) {f : ℝ → Y → V}
    (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => g (f t y)) = fun t y => fderiv ℝ g (f t y) (pathDeriv e i f t y) := by
  funext t y
  have h1 := hg.differentiable (by simp) (f t y)
  rcases i with _ | k
  · exact (h1.hasFDerivAt.comp_hasDerivAt t (hf.differentiableAt y t).hasDerivAt).deriv
  · exact FrameHodge.frameDeriv_comp_fderiv ((hf.contMDiff t).mdifferentiableAt (by simp)) h1 k

variable [IsManifold (𝓡 3) ∞ Y]

/-- **Smooth functions of a path** have bounded derivatives. -/
theorem exists_derivSize_comp_le {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hg : ContDiff ℝ ∞ g)
    (k : ℕ) (M : ℝ) : ∃ C, 0 ≤ C ∧ ∀ f, IsSmoothFunctionFamily f → ∀ t y,
      derivSize e k f t y ≤ M → derivSize e k (fun t y => g (f t y)) t y ≤ C := by
  induction k generalizing W with
  | zero =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V) M).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    exact ⟨|B|, abs_nonneg B, fun f _ t y h =>
      (hB _ (mem_closedBall_zero_iff.2 h)).trans (le_abs_self B)⟩
  | succ k ih =>
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V) M).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    obtain ⟨C, hC, h1⟩ := ih hg'
    have hk : (0 : ℝ) ≤ 2 ^ (k + 1) - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
    set L := ContinuousLinearMap.id ℝ (V →L[ℝ] W)
    set N : ℝ := (2 ^ (k + 1) - 1) * ‖L‖
    have hN : 0 ≤ N := mul_nonneg hk L.opNorm_nonneg
    refine ⟨|B| + N * (C * |M|), by positivity, fun f hf t y h => ?_⟩
    have hf0 := derivSize_nonneg (e := e) k f t y
    have hgf : IsSmoothFunctionFamily fun t y => fderiv ℝ g (f t y) := hg'.contMDiff.comp hf
    have h2 (i : Option (Fin 3)) : derivSize e k (pathDeriv e i fun t y => g (f t y)) t y ≤
        N * (C * derivSize e k (pathDeriv e i f) t y) := by
      rw [pathDeriv_comp hg hf]
      exact (derivSize_bilin_le he L k hgf (hf.pathDeriv he i) t y).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h1 f hf t y
          ((derivSize_mono k.le_succ f t y).trans h)) (derivSize_nonneg _ _ _ _)) hN)
    refine add_le_add ((hB _ (mem_closedBall_zero_iff.2
      ((norm_le_derivSize _ f t y).trans h))).trans (le_abs_self B))
        ((Finset.sum_le_sum fun i _ => h2 i).trans ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    gcongr
    exact (sum_derivSize_pathDeriv_le k f t y).trans (h.trans (le_abs_self M))

/-- The length of a vector, changed near zero. -/
theorem exists_length {c : ℝ} (hc : 0 < c) : ∃ g : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ g ∧
    (∀ x, 0 < g x) ∧ ∀ x, c ^ 2 ≤ x ⬝ᵥ x → g x = √(x ⬝ᵥ x) := by
  have h0 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x ⬝ᵥ x := by
    unfold dotProduct
    fun_prop
  have h1 (x : Fin 3 → ℝ) : 0 < x ⬝ᵥ x + Real.smoothTransition (1 - x ⬝ᵥ x / c ^ 2) := by
    rcases lt_or_ge (x ⬝ᵥ x) (c ^ 2) with h | h
    · exact add_pos_of_nonneg_of_pos (dotProduct_self_star_nonneg x)
        (Real.smoothTransition.pos_of_pos (sub_pos.2 ((div_lt_one (by positivity)).2 h)))
    · exact add_pos_of_pos_of_nonneg ((by positivity : 0 < c ^ 2).trans_le h)
        (Real.smoothTransition.nonneg _)
  refine ⟨fun x => √(x ⬝ᵥ x + Real.smoothTransition (1 - x ⬝ᵥ x / c ^ 2)),
    (h0.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub (h0.div_const _)))).sqrt
      fun x => (h1 x).ne', fun x => Real.sqrt_pos.2 (h1 x), fun x hx => ?_⟩
  change √(x ⬝ᵥ x + Real.smoothTransition (1 - x ⬝ᵥ x / c ^ 2)) = _
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((one_le_div (by positivity)).2 hx)),
    add_zero]

/-- **Length and direction** of a moving field. -/
theorem exists_isFieldAt (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {c : ℝ}
    (hc : 0 < c) (M : ℝ) : ∃ D, ∀ F : ℝ → Y → Fin 3 → ℝ, IsSmoothFunctionFamily F →
      ∃ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ), (∀ t y, 0 < l t y ∧ l t y • v t y = F t y) ∧
        ∀ t y, c ≤ √(F t y ⬝ᵥ F t y) → l t y = √(F t y ⬝ᵥ F t y) ∧
          (derivSize e 3 F t y ≤ M → IsFieldAt e D l v t y) := by
  obtain ⟨g, hg, h0, h1⟩ := exists_length (half_pos hc)
  have hg' : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => (g x)⁻¹ • x :=
    (hg.inv fun x => (h0 x).ne').smul contDiff_id
  obtain ⟨C, hC, h2⟩ := exists_derivSize_comp_le he hg 3 M
  obtain ⟨C', hC', h3⟩ := exists_derivSize_comp_le he hg' 3 M
  refine ⟨C + C' + c⁻¹, fun F hF => ⟨fun t y => g (F t y), fun t y => (g (F t y))⁻¹ • F t y,
    fun t y => ⟨h0 _, smul_inv_smul₀ (h0 _).ne' _⟩, fun t y h => ?_⟩⟩
  have h4 (x : Fin 3 → ℝ) (hx : c / 2 < √(x ⬝ᵥ x)) : g x = √(x ⬝ᵥ x) :=
    h1 x ((Real.le_sqrt' (half_pos hc)).1 hx.le)
  have h5 : c / 2 < √(F t y ⬝ᵥ F t y) := (half_lt_self hc).trans_le h
  refine ⟨h4 _ h5, fun hM => ⟨hg.contMDiff.comp hF, hg'.contMDiff.comp hF, ?_, ?_, ?_, ?_⟩⟩
  · have h6 : Continuous fun p : ℝ × Y => √(F p.1 p.2 ⬝ᵥ F p.1 p.2) :=
      (hF.continuous.dotProduct hF.continuous).sqrt
    filter_upwards [h6.continuousAt.eventually (lt_mem_nhds h5)] with p hp
    have h7 : 0 < √(F p.1 p.2 ⬝ᵥ F p.1 p.2) := (half_pos hc).trans hp
    rw [h4 _ hp, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt (Real.sqrt_pos.1 h7).le, inv_mul_cancel₀ (Real.sqrt_pos.1 h7).ne']
  · rw [h4 _ h5, add_mul, inv_mul_eq_div]
    exact ((one_le_div hc).2 h).trans (le_add_of_nonneg_left (by positivity))
  · exact (h2 F hF t y hM).trans (by linarith [inv_pos.2 hc])
  · exact (h3 F hF t y hM).trans (by linarith [inv_pos.2 hc])

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- **Trajectories near a point** for a moving perturbation are solutions there. -/
theorem isPathAt_of_eventually_timeDeriv_eq {w v : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {r : ℝ}
    (hr : 0 < r) {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) {t : ℝ} {y : Y}
    (h : ∀ᶠ p in 𝓝 (t, y), let x := gradient he u (fun _ => (w p.1, 0)) (z p.1)
      (timeDeriv 1 z p.1).1 p.2 = -x.1 p.2 ∧ (timeDeriv 1 z p.1).2 p.2 = -x.2 p.2)
    (hw : ∀ᶠ p in 𝓝 (t, y), w p.1 p.2 = (r * l p.1 p.2) • v p.1 p.2) :
    IsPathAt he u l v r (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) t y := by
  have hd := contDiff_of_isSmoothFamily hz
  simp only [timeDeriv_one] at h
  refine ⟨⟨hz.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hz.2⟩, ?_, ?_⟩
  · filter_upwards [hw, h] with p hp h k
    have h1 : deriv (fun s => (z s).1 p.2) p.1 k = deriv (fun s => (z s).1 p.2 k) p.1 :=
      (hasDerivAt_pi.1 (((hd p.2).1.differentiable (by simp)) p.1).hasDerivAt k).deriv.symm
    refine h1.symm.trans ((congrFun h.1 k).trans ?_)
    change -(starCurvature he u (z p.1).1 p.2 k - 2 * (quadratic (direction he u p.2)
      ((z p.1).2 p.2) (Pi.single k 1)).im + w p.1 p.2 k) = -starCurvature he u (z p.1).1 p.2 k +
        r * (spinorVector (direction he u p.2) ((√r)⁻¹ • (z p.1).2 p.2) k - l p.1 p.2 * v p.1 p.2 k)
    rw [two_mul_quadratic_im, spinorVector_smul, inv_pow, Real.sq_sqrt hr.le, hp, Pi.smul_apply,
      smul_eq_mul]
    field_simp
    ring
  · filter_upwards [h] with p h
    have hf (i : Fin 3) : frameDeriv e i ((√r)⁻¹ • (z p.1).2) p.2 =
        (√r)⁻¹ • frameDeriv e i (z p.1).2 p.2 :=
      frameDeriv_const_smul i _ ((isSmoothField_slice hz p.1).2.mdifferentiableAt (by simp))
    refine (deriv_const_smul _ (((hd p.2).2.differentiable (by simp)) p.1)).trans ?_
    have h2 : deriv (fun s => (z s).2 p.2) p.1 =
        -(diracOperator he u (z p.1).1 (z p.1).2 p.2 + 0) := h.2
    rw [h2, add_zero, diracOperator, neg_neg, ← dirac_smul]
    simp only [hf]
    rfl

/-- **Trajectories** for a moving perturbation are solutions. -/
theorem isPathAt_of_timeDeriv_eq {w v : ℝ → Y → Fin 3 → ℝ} {l : ℝ → Y → ℝ} {r : ℝ} (hr : 0 < r)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (h : ∀ t, timeDeriv 1 z t = -gradient he u (fun _ => (w t, 0)) (z t)) {t : ℝ} {y : Y}
    (hw : ∀ᶠ p in 𝓝 (t, y), w p.1 p.2 = (r * l p.1 p.2) • v p.1 p.2) :
    IsPathAt he u l v r (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) t y :=
  isPathAt_of_eventually_timeDeriv_eq hr hz (.of_forall fun p =>
    ⟨congrFun (congrArg Prod.fst (h p.1)) p.2, congrFun (congrArg Prod.snd (h p.1)) p.2⟩) hw

end SeibergWitten.MovingPath
