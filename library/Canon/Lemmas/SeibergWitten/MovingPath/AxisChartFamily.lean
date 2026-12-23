/-
Coordinates along families of holomorphic curves in the product of the line and a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.AxisFamily
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPoints

/-!
# Coordinates along families of holomorphic curves

The zeros of sections of the line bundle of a moving field are holomorphic curves, if the
derivatives of the sections are complex linear there. We find coordinates along them that depend
continuously on a parameter.

## Main results

* `SeibergWitten.MovingPath.exists_lineCoordinate`: a complex coordinate of the line bundle.
* `SeibergWitten.MovingPath.exists_isAxisChart_family`: the coordinates.
-/

open Complex EmbeddedContact Filter Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open FloerAnalysis SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

/-- A complex coordinate of the spinors `w` with `v w = w n`, for directions near given ones. -/
theorem exists_lineCoordinate {v₀ n₀ : Fin 3 → ℝ} (hv₀ : v₀ ⬝ᵥ v₀ = 1) (hn₀ : n₀ ⬝ᵥ n₀ = 1) :
    ∃ π : ℍ[ℝ] →L[ℝ] ℂ, ∀ (v n : Fin 3 → ℝ) (w : ℍ[ℝ]), n ⬝ᵥ n = 1 →
      ‖imQ v - imQ v₀‖ + ‖imQ n - imQ n₀‖ ≤ 1 → imQ v * w = w * imQ n → π w = 0 → w = 0 := by
  obtain ⟨a, ha⟩ := exists_alphaPart_ne_zero v₀ n₀
  set q := ‖alphaPart v₀ n₀ a‖⁻¹ • alphaPart v₀ n₀ a with hq
  have hqv : imQ v₀ * q = q * imQ n₀ := by
    rw [hq, mul_smul_comm, smul_mul_assoc, imQ_mul_alphaPart hv₀ hn₀]
  have hq1 : ‖q‖ = 1 := norm_smul_inv_norm ha
  refine ⟨equivRealProdCLM.symm.toContinuousLinearMap ∘L
    (innerSL ℝ q).prod (-innerSL ℝ (q * imQ n₀)) ∘L ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] -
      ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (imQ v₀) (imQ n₀))), fun v n w hn h hw hπ => ?_⟩
  have h1 : spinorQuotient n₀ q (alphaPart v₀ n₀ w) = 0 := hπ
  have h2 := norm_spinorQuotient hn₀ hqv (imQ_mul_alphaPart (φ := w) hv₀ hn₀) hq1
  have h3 : alphaPart v n w = w := by
    rw [alphaPart, hw, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, sub_neg_eq_add,
      ← two_smul ℝ, smul_smul]
    norm_num
  have h4 := norm_alphaPart_sub_alphaPart_le (v := v) (n' := n₀) hn hv₀ w
  rw [h1, norm_zero] at h2
  rw [h3, norm_eq_zero.1 h2.symm, sub_zero] at h4
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg w])

/-- The derivatives of a family of functions on a small scale. -/
private theorem hasUniformDerivBounds_comp_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : ℝ × ℂ × ℂ → X} {W : Set (ℝ × ℂ × ℂ)} (hF : ContDiffOn ℝ ∞ F W) (hW : IsOpen W) {t : ℝ}
    (ht : 0 < t) (hWt : closedBall 0 (2 * t) ⊆ W) :
    HasUniformDerivBounds ⊤ (fun (a : ball (0 : ℝ) (2 * t)) (x : ℂ × ℂ) => F (a.1, t • x))
      (ball 0 2) := by
  refine (HasUniformDerivBounds.comp_affine (.of_contDiffOn_isCompact hF hW.uniqueDiffOn
    (isCompact_closedBall 0 (2 * t)) hWt ball_subset_closedBall isOpen_ball.uniqueDiffOn)
      isOpen_ball.uniqueDiffOn isOpen_ball.uniqueDiffOn
        (fun _ => t • ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)) (fun a => (a.1, 0)) (fun _ => le_rfl)
          fun a x hx => ?_).congr fun a x _ => by simp
  have h1 := a.2
  rw [mem_ball_zero_iff] at hx h1 ⊢
  have h2 : (a.1, (0 : ℂ × ℂ)) + (t • ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)) x = (a.1, t • x) := by
    simp
  refine (congrArg norm h2).trans_lt ?_
  rw [Prod.norm_mk, max_lt_iff, norm_smul, Real.norm_of_nonneg ht.le]
  exact ⟨h1, by nlinarith⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- **Coordinates along a family of curves** from a smooth family of coordinates of `ℂ × ℂ`. -/
theorem IsFieldChart.exists_isAxisChart_family {v' : ℝ → Y → Fin 3 → ℝ} {K' : ℝ}
    {Θ : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΘ : IsFieldChart he v' K' (ball 0 2) Θ J')
    {W : Set (ℝ × ℂ × ℂ)} (hW : IsOpen W) (h0 : 0 ∈ W) {G : ℝ × ℂ × ℂ → ℂ × ℂ}
    (hG : ContDiffOn ℝ ∞ G W) (hi : InjOn (fun x => (x.1, G x)) W) (hGΘ : MapsTo G W (ball 0 2))
    (hd : ∀ x ∈ W, Function.Injective fun w => fderiv ℝ G x (0, w)) {v : ℝ → ℝ → Y → Fin 3 → ℝ}
    (hv : ContDiffOn ℝ ∞ (fun x => v x.1 (Θ (G x)).1 (Θ (G x)).2) W)
    (hv1 : ∀ x ∈ W, v x.1 (Θ (G x)).1 (Θ (G x)).2 ⬝ᵥ v x.1 (Θ (G x)).1 (Θ (G x)).2 = 1)
    {Z : ℝ → Set (ℝ × Y)} (hZ : ∀ x ∈ W, Θ (G x) ∈ Z x.1 ↔ x.2.2 = 0)
    (hJ : ∀ x ∈ W, x.2.2 = 0 → ∀ w, boxQuaternion he Θ (G x) (fderiv ℝ G x (0, I • w)) =
      imQ (v x.1 (Θ (G x)).1 (Θ (G x)).2) * boxQuaternion he Θ (G x) (fderiv ℝ G x (0, w))) :
    ∃ (t K : ℝ) (J : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), 0 < t ∧ closedBall 0 (2 * t) ⊆ W ∧
      ∀ a ∈ ball 0 (2 * t), IsAxisChart he (v a) K (Z a) (fun x => Θ (G (a, t • x))) (J a) := by
  -- the differential and the almost complex structure
  let B (x : ℝ × ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
    boxQuaternion he Θ (G x) ∘L fderiv ℝ G x ∘L ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)
  let V (x : ℝ × ℂ × ℂ) : ℍ[ℝ] := imQ (v x.1 (Θ (G x)).1 (Θ (G x)).2)
  let J (x : ℝ × ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (B x).inverse ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ] (V x) ∘L B x
  have hB : ContDiffOn ℝ ∞ B W := ((hΘ.contDiffOn_boxQuaternion isOpen_ball).comp hG hGΘ).clm_comp
    ((hG.fderiv_of_isOpen hW (m := ∞) (by simp)).clm_comp contDiffOn_const)
  have hBi (x : ℝ × ℂ × ℂ) (hx : x ∈ W) : (B x).IsInvertible :=
    (isInvertible_boxQuaternion he (hΘ.isBox.injective_boxDeriv _ (hGΘ hx))).comp
      ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ G x ∘L
        ContinuousLinearMap.inr ℝ ℝ (ℂ × ℂ)).toLinearMap (hd x hx)).toContinuousLinearEquiv, rfl⟩
  have hBi' : ContDiffOn ℝ ∞ (fun x => (B x).inverse) W := fun x hx =>
    (hBi x hx).contDiffAt_map_inverse.comp_contDiffWithinAt x (hB x hx)
  have hJs : ContDiffOn ℝ ∞ J W := hBi'.clm_comp (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp
    imQCLM.contDiff).comp_contDiffOn hv |>.clm_comp hB)
  have hBJ (x : ℝ × ℂ × ℂ) (hx : x ∈ W) (w : ℂ × ℂ) : B x (J x w) = V x * B x w :=
    (hBi x hx).self_apply_inverse _
  have hJ0 (x : ℝ × ℂ × ℂ) (hx : x ∈ W) (hx0 : x.2.2 = 0) (w : ℂ × ℂ) : J x w = I • w :=
    (hBi x hx).injective ((hBJ x hx w).trans (hJ x hx hx0 w).symm)
  -- the scale
  obtain ⟨t, ht, htW⟩ : ∃ t > 0, closedBall 0 (2 * t) ⊆ W ∩ {x | ‖J x - J 0‖ ≤ 1 / 8} := by
    have h1 := (hJs.continuousOn.continuousAt (hW.mem_nhds h0)).eventually
      (closedBall_mem_nhds (J 0) (show (0 : ℝ) < 1 / 8 by norm_num))
    obtain ⟨r, hr, hrW⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hW.mem_nhds h0) h1)
    refine ⟨r / 2, half_pos hr, fun x hx => ?_⟩
    rw [mul_div_cancel₀ r two_ne_zero] at hx
    exact ⟨(hrW hx).1, (dist_eq_norm _ _).symm.trans_le (hrW hx).2⟩
  have hWt : closedBall 0 (2 * t) ⊆ W := fun x hx => (htW hx).1
  obtain ⟨C₁, -, h1⟩ := (hasUniformDerivBounds_comp_smul (hB.const_smul t) hW ht
    hWt).exists_forall_le 2 le_top
  have hJt := hasUniformDerivBounds_comp_smul hJs hW ht hWt
  obtain ⟨C₂, -, h2⟩ := hJt.exists_forall_le 2 le_top
  obtain ⟨C₃, -, h3⟩ := hJt.exists_lipschitz isOpen_ball.uniqueDiffOn (convex_ball 0 2)
  obtain ⟨C₄, h4⟩ := (isCompact_closedBall (0 : ℝ × ℂ × ℂ) (2 * t)).exists_bound_of_continuousOn
    (f := fun x => (B x).inverse) (hBi'.continuousOn.mono hWt)
  refine ⟨t, max (max C₁ C₂) (max C₃ (C₄ / t)), fun a x => J (a, t • x), ht, hWt, fun a ha => ?_⟩
  have hc : ContDiff ℝ ∞ fun x : ℂ × ℂ => (a, t • x) := by fun_prop
  have hm {x : ℂ × ℂ} (hx : x ∈ ball 0 2) : (a, t • x) ∈ closedBall (0 : ℝ × ℂ × ℂ) (2 * t) := by
    rw [mem_ball_zero_iff] at ha hx
    rw [mem_closedBall_zero_iff, Prod.norm_mk, max_le_iff, norm_smul, Real.norm_of_nonneg ht.le]
    exact ⟨ha.le, by nlinarith⟩
  have hGa : ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => G (a, t • x)) (ball 0 2) :=
    hG.comp hc.contDiffOn fun x hx => hWt (hm hx)
  have hΨ {x : ℂ × ℂ} (hx : x ∈ ball 0 2) :
      boxQuaternion he (fun x => Θ (G (a, t • x))) x = t • B (a, t • x) := by
    have h5 : HasFDerivAt (fun x : ℂ × ℂ => (a, t • x))
        ((0 : ℂ × ℂ →L[ℝ] ℝ).prod (t • .id ℝ (ℂ × ℂ))) x :=
      (hasFDerivAt_const a x).prodMk ((hasFDerivAt_id x).const_smul t)
    replace h5 : HasFDerivAt (fun x : ℂ × ℂ => G (a, t • x)) _ x :=
      ((hG.contDiffAt (hW.mem_nhds (hWt (hm hx)))).differentiableAt (by simp)).hasFDerivAt.comp x h5
    rw [boxQuaternion_comp (g := fun x => G (a, t • x)) ((hΘ.contMDiffOn.contMDiffAt
      (isOpen_ball.mem_nhds (hGΘ (hWt (hm hx))))).of_le (by simp)) h5.differentiableAt, h5.fderiv]
    refine ContinuousLinearMap.ext fun w => ?_
    change boxQuaternion he Θ _ (fderiv ℝ G _ (0, t • w)) = t • boxQuaternion he Θ _
      (fderiv ℝ G _ (0, w))
    rw [← map_smul, ← map_smul, show t • ((0 : ℝ), w) = (0, t • w) by simp]
  exact {
    contMDiffOn := hΘ.contMDiffOn.comp hGa.contMDiffOn fun x hx => hGΘ (hWt (hm hx))
    injOn := fun x hx y hy hxy => by
      have h5 := hi (hWt (hm hx)) (hWt (hm hy)) (Prod.ext rfl
        (hΘ.injOn (hGΘ (hWt (hm hx))) (hGΘ (hWt (hm hy))) hxy))
      exact smul_right_injective _ ht.ne' (congrArg Prod.snd h5)
    contDiffOn := hJs.comp hc.contDiffOn fun x hx => hWt (hm hx)
    isNearlyStandard := {
      apply_apply := fun x hx w => by
        have hx' := hWt (hm hx)
        refine (hBi _ hx').injective ?_
        rw [hBJ _ hx', hBJ _ hx', ← mul_assoc, imQ_mul_self_of_dotProduct_self (hv1 _ hx'),
          neg_one_mul, map_neg]
      norm_sub_smul_le := fun x hx w => by
        rw [← hJ0 0 h0 rfl w, ← sub_apply, div_eq_inv_mul, inv_eq_one_div]
        exact ContinuousLinearMap.le_of_opNorm_le _ (htW (hm hx)).2 w
      norm_sub_le := fun x y hx hy => (h3 ⟨a, ha⟩ x hx y hy).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)) }
    boxQuaternion_apply := fun x hx w => by
      rw [hΨ hx, smul_apply, smul_apply, hBJ _ (hWt (hm hx)), mul_smul_comm]
    norm_le := fun x hx w => by
      have h5 := (B (a, t • x)).inverse.le_of_opNorm_le (h4 _ (hm hx)) (B (a, t • x) w)
      rw [(hBi _ (hWt (hm hx))).inverse_apply_self] at h5
      refine h5.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))
      rw [hΨ hx, smul_apply, norm_smul, Real.norm_of_nonneg ht.le]
      field_simp
    norm_iteratedFDeriv_le := fun x hx k hk => by
      have h5 := h1 k hk ⟨a, ha⟩ x hx
      rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hx] at h5
      refine le_trans (le_of_eq (congrArg norm (EventuallyEq.iteratedFDeriv ℝ ?_ k).self_of_nhds))
        (h5.trans ((le_max_left _ _).trans (le_max_left _ _)))
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hΨ hy
    apply_eq := fun ζ hζ w => hJ0 _ (hWt (hm (by simpa using hζ))) (smul_zero t) w
    norm_iteratedFDeriv_structure_le := fun x hx => by
      have h5 := h2 2 le_rfl ⟨a, ha⟩ x hx
      rw [iteratedFDerivWithin_of_isOpen 2 isOpen_ball hx] at h5
      exact h5.trans ((le_max_right _ _).trans (le_max_left _ _))
    mem_iff := fun x hx => (hZ _ (hWt (hm hx))).trans (smul_eq_zero_iff_right ht.ne') }

variable [CompactSpace Y] [T2Space Y]

/-- The derivative in coordinates of a function that is smooth near the point. -/
private theorem fderiv_comp_eq_pathDeriv_of_eventually {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {f : ℝ → Y → V} {Φ : ℂ × ℂ → ℝ × Y} {x : ℂ × ℂ}
    (hf : ∀ᶠ q in 𝓝 (Φ x),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ (fun q : ℝ × Y => f q.1 q.2) q)
    (hΦ : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Φ x) (w : ℂ × ℂ) :
    fderiv ℝ (fun q => f (Φ q).1 (Φ q).2) x w =
      VortexSurface.pathDeriv e f (Φ x).1 (Φ x).2 (boxQuaternion he Φ x w) := by
  obtain ⟨g, hg, hgf⟩ := exists_contMDiff_eventuallyEq hf
  rw [← VortexSurface.pathDeriv_congr (f := fun t y => g (t, y)) hgf,
    ← fderiv_comp_eq_pathDeriv (he := he) (f := fun t y => g (t, y)) hg hΦ w]
  exact congrArg (fun L : ℂ × ℂ →L[ℝ] V => L w)
    (hgf.symm.comp_tendsto hΦ.continuousAt).fderiv_eq

variable {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn in
/-- **Coordinates along a family of holomorphic curves**, which depend continuously on the
parameter. -/
theorem exists_isAxisChart_family {v : ℝ → ℝ → Y → Fin 3 → ℝ} {σ : ℝ → ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}
    (hv : ∀ᶠ x : ℝ × ℝ × Y in 𝓝 (0, p), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3)))
      𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x : ℝ × ℝ × Y => v x.1 x.2.1 x.2.2) x ∧
      v x.1 x.2.1 x.2.2 ⬝ᵥ v x.1 x.2.1 x.2.2 = 1)
    (hσ : ∀ᶠ x : ℝ × ℝ × Y in 𝓝 (0, p), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3)))
      𝓘(ℝ, ℍ[ℝ]) ∞ (fun x : ℝ × ℝ × Y => σ x.1 x.2.1 x.2.2) x ∧
      imQ (v x.1 x.2.1 x.2.2) * σ x.1 x.2.1 x.2.2 =
        σ x.1 x.2.1 x.2.2 * imQ (direction he u x.2.2) ∧
      (σ x.1 x.2.1 x.2.2 = 0 →
        ∀ h, VortexSurface.defect e (v x.1 x.2.1) (σ x.1) x.2.1 x.2.2 h = 0))
    (h0 : σ 0 p.1 p.2 = 0) (h1 : ∃ h, VortexSurface.pathDeriv e (σ 0) p.1 p.2 h ≠ 0)
    {U : Set (ℝ × Y)} (hU : U ∈ 𝓝 p) : ∃ (K : ℝ) (Ψ : ℝ → ℂ × ℂ → ℝ × Y)
      (J : ℝ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), Ψ 0 0 = p ∧ (∀ᶠ a in 𝓝 (0 : ℝ),
      IsAxisChart he (v a) K {q | σ a q.1 q.2 = 0} (Ψ a) (J a) ∧ MapsTo (Ψ a) (ball 0 2) U) ∧
        ∀ x ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun a => Ψ a x) (𝓝 0) (𝓝 (Ψ 0 x)) := by
  borelize Y
  have hv0 := hv.self_of_nhds
  obtain ⟨π, hπ⟩ := exists_lineCoordinate hv0.2 (hn p.2)
  -- the directions near the point
  have h2 : ∀ᶠ x : ℝ × ℝ × Y in 𝓝 (0, p), ‖imQ (v x.1 x.2.1 x.2.2) - imQ (v 0 p.1 p.2)‖ +
      ‖imQ (direction he u x.2.2) - imQ (direction he u p.2)‖ ≤ 1 := by
    have h3 : ContinuousAt (fun x : ℝ × ℝ × Y => imQ (v x.1 x.2.1 x.2.2)) (0, p) :=
      imQCLM.continuous.continuousAt.comp hv0.1.continuousAt
    have h4 : Continuous fun x : ℝ × ℝ × Y => imQ (direction he u x.2.2) :=
      imQCLM.continuous.comp (hdir.continuous.comp (continuous_snd.comp continuous_snd))
    refine ((h3.sub continuousAt_const).norm.add
      (h4.continuousAt.sub continuousAt_const).norm).eventually (Iic_mem_nhds ?_)
    simp
  obtain ⟨A, W, hA, h0A, hW, hpW, hAW⟩ := mem_nhds_prod_iff'.1 (hv.and (hσ.and h2))
  -- coordinates near the point
  obtain ⟨K', Θ, J', hΘ, hΘW, hΘ0, -⟩ := exists_isFieldChart_const he (v := fun _ => v 0 p.1 p.2)
    contMDiff_const (fun _ => hv0.2) p (inter_mem (hW.mem_nhds hpW) hU)
  have hO : IsOpen (A ×ˢ ball (0 : ℂ × ℂ) 2) := hA.prod isOpen_ball
  have hm (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) :=
    hAW (show (q.1, Θ q.2) ∈ A ×ˢ W from ⟨hq.1, (hΘW hq.2).1⟩)
  let Q := boxQuaternion he Θ
  have hQ (x : ℂ × ℂ) (hx : x ∈ ball 0 2) : (Q x).IsInvertible :=
    isInvertible_boxQuaternion he (hΘ.isBox.injective_boxDeriv _ hx)
  have hΘs (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) ∞
        (fun q : ℝ × ℂ × ℂ => (q.1, Θ q.2)) q :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hΘ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hq.2)).comp q
        contDiff_snd.contMDiff.contMDiffAt)
  let s (q : ℝ × ℂ × ℂ) : ℍ[ℝ] := σ q.1 (Θ q.2).1 (Θ q.2).2
  let V (q : ℝ × ℂ × ℂ) : Fin 3 → ℝ := v q.1 (Θ q.2).1 (Θ q.2).2
  have hs : ContDiffOn ℝ ∞ s (A ×ˢ ball (0 : ℂ × ℂ) 2) := fun q hq =>
    (ContMDiffAt.comp (g := fun x : ℝ × ℝ × Y => σ x.1 x.2.1 x.2.2) q (hm q hq).2.1.1
      (hΘs q hq)).contDiffAt.contDiffWithinAt
  have hV : ContDiffOn ℝ ∞ V (A ×ˢ ball (0 : ℂ × ℂ) 2) := fun q hq =>
    (ContMDiffAt.comp (g := fun x : ℝ × ℝ × Y => v x.1 x.2.1 x.2.2) q (hm q hq).1.1
      (hΘs q hq)).contDiffAt.contDiffWithinAt
  -- the derivative of the section
  have hds (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) (w : ℂ × ℂ) :
      fderiv ℝ s q (0, w) = VortexSurface.pathDeriv e (σ q.1) (Θ q.2).1 (Θ q.2).2 (Q q.2 w) := by
    have h3 : ∀ᶠ x in 𝓝 (Θ q.2), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        (fun x : ℝ × Y => σ q.1 x.1 x.2) x := by
      filter_upwards [hW.mem_nhds (hΘW hq.2).1] with x hx
      exact ContMDiffAt.comp (g := fun x : ℝ × ℝ × Y => σ x.1 x.2.1 x.2.2) x
        (hAW (show (q.1, x) ∈ A ×ˢ W from ⟨hq.1, hx⟩)).2.1.1
          (contMDiffAt_const.prodMk contMDiffAt_id)
    have h4 := fderiv_comp_eq_pathDeriv_of_eventually (he := he) h3
      ((hΘ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hq.2)).mdifferentiableAt (by simp)) w
    rw [← h4]
    have h5 : HasFDerivAt (fun x : ℂ × ℂ => (q.1, x)) (.inr ℝ ℝ (ℂ × ℂ)) q.2 :=
      hasFDerivAt_prodMk_right q.1 q.2
    have h6 := ((hs.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q.2 h5
    exact (congrArg (fun L : ℂ × ℂ →L[ℝ] ℍ[ℝ] => L w) h6.fderiv).symm
  -- the derivative at the zeros
  have hz (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) (hq0 : s q = 0) (w : ℂ × ℂ)
      (hw : π (fderiv ℝ s q (0, w)) = 0) : fderiv ℝ s q (0, w) = 0 := by
    have h3 := ((hs.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h4 : DifferentiableAt ℝ (fun x => imQ (V x)) q := imQCLM.differentiableAt.comp q
      ((hV.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
    have h5 : DifferentiableAt ℝ (fun x : ℝ × ℂ × ℂ => imQ (direction he u (Θ x.2).2)) q :=
      imQCLM.differentiableAt.comp q ((ContMDiffAt.comp (g := fun x : ℝ × ℝ × Y =>
        direction he u x.2.2) q (hdir.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffAt
          (hΘs q hq)).contDiffAt.differentiableAt (by simp))
    have h6 : (fun x => imQ (V x) * s x) =ᶠ[𝓝 q]
        fun x => s x * imQ (direction he u (Θ x.2).2) := by
      filter_upwards [hO.mem_nhds hq] with x hx using (hm x hx).2.1.2.1
    have h7 := DFunLike.congr_fun (((h4.hasFDerivAt.mul' h3).congr_of_eventuallyEq h6.symm).unique
      (h3.mul' h5.hasFDerivAt)) (0, w)
    refine hπ _ _ _ (hn _) (hm q hq).2.2 ?_ hw
    simpa [hq0] using h7
  have hdef (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) (hq0 : s q = 0) (w : ℂ × ℂ) :
      fderiv ℝ s q (0, (Q q.2).inverse (imQ (V q) * Q q.2 w)) =
        -(imQ (V q) * fderiv ℝ s q (0, w)) := by
    rw [hds q hq, hds q hq, (hQ _ hq.2).self_apply_inverse]
    exact eq_neg_of_add_eq_zero_left ((hm q hq).2.1.2.2 hq0 _)
  have hπs (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) (w : ℂ × ℂ) :
      fderiv ℝ (fun q => π (s q)) q (0, w) = π (fderiv ℝ s q (0, w)) :=
    congrArg (fun L : ℝ × ℂ × ℂ →L[ℝ] ℂ => L (0, w)) (π.hasFDerivAt.comp q
      ((hs.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hπ0 (q : ℝ × ℂ × ℂ) (hq : q ∈ A ×ˢ ball (0 : ℂ × ℂ) 2) : π (s q) = 0 ↔ s q = 0 :=
    ⟨hπ _ _ _ (hn _) (hm q hq).2.2 (hm q hq).2.1.2.1, fun h => by rw [h, map_zero]⟩
  have h0O : 0 ∈ A ×ˢ ball (0 : ℂ × ℂ) 2 := ⟨h0A, mem_ball_self two_pos⟩
  have hs0 : s 0 = 0 := by simpa [s, hΘ0] using h0
  obtain ⟨h, hh⟩ := h1
  have hQs : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℂ => Q q.2) (A ×ˢ ball (0 : ℂ × ℂ) 2) :=
    (hΘ.contDiffOn_boxQuaternion isOpen_ball).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have hQi : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ × ℂ => (Q q.2).inverse) (A ×ˢ ball (0 : ℂ × ℂ) 2) :=
    fun q hq => ContDiffAt.comp_contDiffWithinAt (g := ContinuousLinearMap.inverse) q
      (hQ _ hq.2).contDiffAt_map_inverse (hQs q hq)
  obtain ⟨W', G, hW', h0W', hG, hG0, hGi, hGW⟩ := exists_axisFamily hO h0O
    (f := fun q => π (s q)) (π.contDiff.comp_contDiffOn hs) (by simp [hs0])
    (J := fun q => (Q q.2).inverse ∘L ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (V q)) ∘L Q q.2)
    (hQi.clm_comp (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp
      imQCLM.contDiff).comp_contDiffOn hV |>.clm_comp hQs))
    (fun q hq w => by
      have h3 : imQ (V q) * imQ (V q) = -1 := imQ_mul_self_of_dotProduct_self (hm q hq).1.2
      refine (hQ _ hq.2).injective ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
        (hQ _ hq.2).self_apply_inverse, ← mul_assoc, h3, neg_one_mul, map_neg])
    (fun q hq hq0 w hw => by
      rw [hπ0 q hq] at hq0
      rw [hπs q hq] at hw ⊢
      refine (congrArg π (hdef q hq hq0 w)).trans ?_
      rw [hz q hq hq0 w hw, mul_zero, neg_zero, map_zero])
    (v₀ := (Q 0).inverse h) (fun h3 => hh (by
      rw [hπs 0 h0O] at h3
      have h4 := hz 0 h0O hs0 _ h3
      rw [hds 0 h0O] at h4
      simpa [(hQ 0 h0O.2).self_apply_inverse, hΘ0] using h4))
  obtain ⟨t, K, J, ht, htW, hJ⟩ := hΘ.exists_isAxisChart_family hW' h0W' hG hGi
    (fun x hx => (hGW x hx).1.2) (fun x hx => (hGW x hx).2.2.1) (v := v)
    (hV.comp (contDiffOn_fst.prodMk hG) fun x hx => (hGW x hx).1)
    (fun x hx => (hm _ (hGW x hx).1).1.2) (Z := fun a => {q | σ a q.1 q.2 = 0})
    (fun x hx => (hπ0 _ (hGW x hx).1).symm.trans (hGW x hx).2.1) fun x hx hx0 w => by
      rw [(hGW x hx).2.2.2 hx0]
      exact (hQ _ (hGW x hx).1.2).self_apply_inverse _
  have hmt {a : ℝ} (ha : a ∈ ball 0 (2 * t)) {x : ℂ × ℂ} (hx : x ∈ ball 0 2) : (a, t • x) ∈ W' := by
    refine htW ?_
    rw [mem_ball_zero_iff] at ha hx
    rw [mem_closedBall_zero_iff, Prod.norm_mk, max_le_iff, norm_smul, Real.norm_of_nonneg ht.le]
    exact ⟨ha.le, by nlinarith⟩
  have h0t : (0 : ℝ) ∈ ball 0 (2 * t) := mem_ball_self (by positivity)
  refine ⟨K, fun a x => Θ (G (a, t • x)), J, ?_, ?_, fun x hx => ?_⟩
  · simp only [smul_zero]
    exact (congrArg Θ hG0).trans hΘ0
  · filter_upwards [isOpen_ball.mem_nhds h0t] with a ha
    exact ⟨hJ a ha, fun x hx => (hΘW (hGW _ (hmt ha hx)).1.2).2⟩
  · have h3 := hmt h0t hx
    exact (hΘ.contMDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hGW _ h3).1.2)).tendsto.comp
        (ContinuousAt.comp (g := G) (hG.continuousOn.continuousAt (hW'.mem_nhds h3))
          (Continuous.prodMk_left (t • x)).continuousAt)

end SeibergWitten.MovingPath
