/-
A motion of space with small support that makes a map affine near a point.
-/
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Topology.LocalDegree
import Canon.RibbonGraph.Boundary

/-!
# Linearising a germ by a motion

Let `f` be a smooth map of space with positive Jacobian at `x₀` and `L` a linear map of positive
determinant. Inside every neighbourhood of `f x₀` a motion with compact support carries the germ
of `f` at `x₀` to the affine map `x ↦ f x₀ + L (x - x₀)`: perturbations of the identity with a
small differential are ends of compactly supported isotopies, the linear maps near the identity
are germs of such perturbations at every scale, and every linear map of positive determinant is a
product of linear maps near the identity.

## Main results

* `RibbonGraphB.exists_cutoff_of_small`, `RibbonGraphB.exists_isIsotopy_of_small`: the cut-off
  of a perturbation and its isotopy.
* `RibbonGraphB.exists_isIsotopy_linear`: linear germs of positive determinant.
* `RibbonGraphB.exists_motion_eq_affine_near`: the motion.
-/

open Set Filter Metric Function CompactFamily
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A perturbation of the identity with compact support and differential of norm at most `1 / 2`
is the end of an isotopy with that support. -/
theorem exists_isIsotopy_id_add {g : E → E} (hg : ContDiff ℝ ∞ g) {C : Set E} (hC : IsCompact C)
    (hg0 : ∀ x ∉ C, g x = 0) (hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) :
    ∃ φ : ℝ → E → E, IsIsotopy C φ ∧ ∀ x, φ 1 x = x + g x := by
  let σ := Real.smoothTransition
  have hσ : ∀ s, ‖σ s‖ ≤ 1 := fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact Real.smoothTransition.le_one s
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hlip : LipschitzWith (1 / 2) g := lipschitzWith_of_nnnorm_fderiv_le hd fun x => by
    rw [← NNReal.coe_le_coe]
    simpa using hg' x
  have hsmall : ∀ s x, ‖σ s • fderiv ℝ g x‖ < 1 := fun s x => by
    have h := (norm_smul_le (σ s) (fderiv ℝ g x)).trans
      (mul_le_mul (hσ s) (hg' x) (norm_nonneg _) zero_le_one)
    linarith
  have hdet : ∀ s x, 0 < (fderiv ℝ (fun y => y + σ s • g y) x).det := fun s x => by
    have h : HasFDerivAt (fun y => y + σ s • g y)
        (ContinuousLinearMap.id ℝ E + σ s • fderiv ℝ g x) x :=
      (hasFDerivAt_id x).add ((hd x).hasFDerivAt.const_smul (σ s))
    rw [h.fderiv]
    exact LipschitzPerturbation.det_one_add_pos _ (hsmall s x)
  refine ⟨fun s y => y + σ s • g y, ⟨?_, fun p => ?_, hC, fun s p hp => ?_, fun s => ⟨?_, ?_⟩,
    hdet⟩, fun x => ?_⟩
  · exact contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      (hg.comp contDiff_snd))
  · show p + σ 0 • g p = p
    simp [σ]
  · show p + σ s • g p = p
    simp [hg0 p hp]
  · intro x y hxy
    have h1 : x - y = σ s • (g y - g x) := by
      have h0 : (x + σ s • g x) - (y + σ s • g y) = 0 := sub_eq_zero.2 hxy
      rw [← sub_eq_zero, ← h0]
      module
    have h2 : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
      have h3 : ‖g y - g x‖ ≤ 1 / 2 * ‖y - x‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul y x
      rw [norm_sub_rev y x] at h3
      calc ‖x - y‖ ≤ ‖σ s‖ * ‖g y - g x‖ := (congrArg _ h1).le.trans (norm_smul_le _ _)
        _ ≤ 1 * (1 / 2 * ‖x - y‖) := mul_le_mul (hσ s) h3 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  · exact surjective_of_eq_self (contDiff_id.add (hg.const_smul (σ s)))
      (fun p => (hdet s p).ne') hC fun p hp => by simp [hg0 p hp]
  · show x + σ 1 • g x = x + g x
    simp [σ]

variable (E) in
/-- One bound serves all scales: a map that vanishes at `p` and has differential of norm at most
`ε` on a ball about `p` has a multiple, cut off in that ball, with differential at most `1 / 2`
which is the map near `p`. -/
theorem exists_cutoff_of_small :
    ∃ ε > 0, ∀ (p : E) (r : ℝ), 0 < r → ∀ h : E → E, ContDiff ℝ ∞ h → h p = 0 →
      (∀ x ∈ closedBall p r, ‖fderiv ℝ h x‖ ≤ ε) →
        ∃ g : E → E, ContDiff ℝ ∞ g ∧ (∀ x ∉ closedBall p r, g x = 0) ∧
          (∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2) ∧ (∀ᶠ x in 𝓝 p, g x = h x) ∧
          ∀ x, ∃ c : ℝ, g x = c • h x := by
  let χ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ : ContDiff ℝ ∞ (χ : E → ℝ) := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨1 / (2 * (1 + C)), by positivity, fun p r hr h hh hp hb => ?_⟩
  set ε := 1 / (2 * (1 + C)) with hε
  have hε0 : 0 < ε := by positivity
  let g : E → E := fun x => χ (r⁻¹ • (x - p)) • h x
  have hgs : ContDiff ℝ ∞ g :=
    (hχ.comp ((contDiff_id.sub contDiff_const).const_smul r⁻¹)).smul hh
  have hout : ∀ x ∉ closedBall p r, g x = 0 := fun x hx => by
    rw [mem_closedBall, not_le, dist_eq_norm] at hx
    have : χ (r⁻¹ • (x - p)) = 0 := χ.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
        inv_mul_eq_div, le_div_iff₀ hr]
      exact (one_mul r).le.trans hx.le)
    simp [g, this]
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hg' : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ closedBall p r
    · have h1 : HasFDerivAt (fun y => χ (r⁻¹ • (y - p)))
          ((fderiv ℝ χ (r⁻¹ • (x - p))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
        (hχ.differentiable (by simp) _).hasFDerivAt.comp x
          (((hasFDerivAt_id x).sub_const p).const_smul r⁻¹)
      have h4 : HasFDerivAt g (χ (r⁻¹ • (x - p)) • fderiv ℝ h x +
          ((fderiv ℝ χ (r⁻¹ • (x - p))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)).smulRight (h x))
          x :=
        h1.smul (hhd x).hasFDerivAt
      rw [h4.fderiv]
      have hn : ‖h x‖ ≤ ε * r := by
        have h2 := (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le
          (fun y _ => hhd y) hb (mem_closedBall_self hr.le) hx
        rw [hp, sub_zero] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hx) hε0.le)
      have h3 : ‖(fderiv ℝ χ (r⁻¹ • (x - p))).comp (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
          C * r⁻¹ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hC _) ?_ (norm_nonneg _) hC0)
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
      refine (norm_add_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg χ.nonneg]
      calc χ (r⁻¹ • (x - p)) * ‖fderiv ℝ h x‖ + _ * ‖h x‖
          ≤ 1 * ε + C * r⁻¹ * (ε * r) := by
            gcongr
            · exact χ.le_one
            · exact hb x hx
        _ = ε * (1 + C) := by field_simp
        _ = 1 / 2 := by rw [hε]; field_simp
    · have h1 : g =ᶠ[𝓝 x] fun _ => (0 : E) :=
        (isClosed_closedBall.isOpen_compl.eventually_mem hx).mono fun y hy => hout y hy
      rw [h1.fderiv_eq]
      simp
  refine ⟨g, hgs, hout, hg', ?_, fun x => ⟨_, rfl⟩⟩
  filter_upwards [closedBall_mem_nhds p (show 0 < r / 2 by positivity)] with x hx
  have : χ (r⁻¹ • (x - p)) = 1 := χ.one_of_mem_closedBall (by
    rw [mem_closedBall_iff_norm] at hx
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_eq_div, div_le_iff₀ hr]
    exact hx.trans_eq (by show r / 2 = 1 / 2 * r; ring))
  simp [g, this]

variable (E) in
/-- One bound serves all scales: a map that vanishes at `p` and has differential of norm at most
`ε` on a ball about `p` is, near `p`, the displacement of the end of an isotopy supported in that
ball, and the end of the isotopy moves no zero of the map. -/
theorem exists_isIsotopy_of_small_fixing :
    ∃ ε > 0, ∀ (p : E) (r : ℝ), 0 < r → ∀ h : E → E, ContDiff ℝ ∞ h → h p = 0 →
      (∀ x ∈ closedBall p r, ‖fderiv ℝ h x‖ ≤ ε) →
        ∃ φ : ℝ → E → E, IsIsotopy (closedBall p r) φ ∧ (∀ᶠ x in 𝓝 p, φ 1 x = x + h x) ∧
          ∀ x, h x = 0 → φ 1 x = x := by
  obtain ⟨ε, hε, hcut⟩ := exists_cutoff_of_small E
  refine ⟨ε, hε, fun p r hr h hh hp hb => ?_⟩
  obtain ⟨g, hgs, hout, hg', hgh, hgc⟩ := hcut p r hr h hh hp hb
  obtain ⟨φ, hφ, hφ1⟩ := exists_isIsotopy_id_add hgs (isCompact_closedBall p r) hout hg'
  refine ⟨φ, hφ, hgh.mono fun x hx => by rw [hφ1, hx], fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hgc x
  rw [hφ1, hc, hx, smul_zero, add_zero]

variable (E) in
/-- The cut-off of a perturbation with a small differential, without the fixed zeros. -/
theorem exists_isIsotopy_of_small :
    ∃ ε > 0, ∀ (p : E) (r : ℝ), 0 < r → ∀ h : E → E, ContDiff ℝ ∞ h → h p = 0 →
      (∀ x ∈ closedBall p r, ‖fderiv ℝ h x‖ ≤ ε) →
        ∃ φ : ℝ → E → E, IsIsotopy (closedBall p r) φ ∧ ∀ᶠ x in 𝓝 p, φ 1 x = x + h x := by
  obtain ⟨ε, hε, h⟩ := exists_isIsotopy_of_small_fixing E
  exact ⟨ε, hε, fun p r hr g hg hp hb => (h p r hr g hg hp hb).imp fun φ hφ => ⟨hφ.1, hφ.2.1⟩⟩

/-- **Linear germs.** A linear map of positive determinant is, about every point and at every
scale, the germ of the end of an isotopy with small support. -/
theorem exists_isIsotopy_linear (B : E →L[ℝ] E) (hB : 0 < B.det) (p : E) {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → E → E, IsIsotopy (closedBall p r) φ ∧
      ∀ᶠ x in 𝓝 p, φ 1 x = p + B (x - p) := by
  obtain ⟨ε, hε, hsmall⟩ := exists_isIsotopy_of_small E
  let P : (E →L[ℝ] E) → Prop := fun B => ∃ φ : ℝ → E → E,
    IsIsotopy (closedBall p r) φ ∧ ∀ᶠ x in 𝓝 p, φ 1 x = p + B (x - p)
  obtain ⟨γ, hγ, hγ0, hγ1, hdet⟩ := B.exists_path_of_det_pos hB
  have h1 : P (γ 1) := by
    obtain ⟨φ, hφ, e⟩ := hsmall p r hr (fun _ => 0) contDiff_const rfl fun x _ => by
      simp [hε.le]
    exact ⟨φ, hφ, e.mono fun x hx => by rw [hx, hγ1]; simp⟩
  have hstep : ∀ Q B : E →L[ℝ] E, ‖Q - 1‖ ≤ ε → P B → P (Q.comp B) := by
    rintro Q B hQ ⟨ψ, hψ, hψe⟩
    obtain ⟨φ, hφ, hφe⟩ := hsmall p r hr (fun x => (Q - 1) (x - p))
      ((Q - 1).contDiff.comp (contDiff_id.sub contDiff_const)) (by simp) fun x _ => by
        have h : HasFDerivAt (fun x => (Q - 1) (x - p)) (Q - 1) x :=
          ((Q - 1).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)).congr_fderiv
            (Q - 1).comp_id
        rw [h.fderiv]
        exact hQ
    refine ⟨fun s y => φ s (ψ s y), by simpa using hφ.comp hψ, ?_⟩
    have ht : Tendsto (fun x => p + B (x - p)) (𝓝 p) (𝓝 p) := by
      have h : Continuous fun x => p + B (x - p) := by fun_prop
      simpa using h.tendsto p
    filter_upwards [hψe, ht.eventually hφe] with x hx hx'
    rw [hx, hx']
    simp
  have hP : P (γ 1) → P (γ 0) := by
    refine isPreconnected_Icc.induction₂' (fun t t' => P (γ t) → P (γ t')) (fun t₀ _ => ?_)
      (fun x y z _ _ _ hxy hyz h => hyz (hxy h)) (x := 1) (y := 0) (s := Icc (0 : ℝ) 1)
      ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    let e₀ := (γ t₀).toContinuousLinearEquivOfDetNeZero (hdet t₀)
    let Q : ℝ → E →L[ℝ] E := fun t => (γ t).comp (e₀.symm : E →L[ℝ] E)
    have hQc : Continuous Q := hγ.clm_comp continuous_const
    have hQ₀ : Q t₀ = 1 := ContinuousLinearMap.ext fun y => e₀.apply_symm_apply y
    have hη : 0 < min (1 / 2) (ε / 2) := by positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hQc.tendsto t₀ (closedBall_mem_nhds (Q t₀) hη))] with t ht
    rw [mem_preimage, mem_closedBall, dist_eq_norm, hQ₀] at ht
    let e := (γ t).toContinuousLinearEquivOfDetNeZero (hdet t)
    let Q' : E →L[ℝ] E := (γ t₀).comp (e.symm : E →L[ℝ] E)
    have hmul : Q t * Q' = 1 := ContinuousLinearMap.ext fun y => by
      show γ t (e₀.symm (e₀ (e.symm y))) = y
      rw [e₀.symm_apply_apply]
      exact e.apply_symm_apply y
    have hQ' : ‖Q' - 1‖ ≤ ε := by
      have h2 : Q' - 1 = (1 - Q t) * Q' := by rw [sub_mul, one_mul, hmul]
      have h3 : ‖Q'‖ ≤ 1 + ‖Q' - 1‖ := by
        calc ‖Q'‖ = ‖1 + (Q' - 1)‖ := by rw [add_sub_cancel]
          _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖Q' - 1‖ := norm_add_le _ _
          _ ≤ _ := add_le_add ContinuousLinearMap.norm_id_le le_rfl
      have h4 : ‖Q' - 1‖ ≤ ‖Q t - 1‖ * (1 + ‖Q' - 1‖) :=
        calc ‖Q' - 1‖ ≤ ‖1 - Q t‖ * ‖Q'‖ := (congrArg _ h2).le.trans (norm_mul_le _ _)
          _ ≤ _ := by rw [norm_sub_rev]; gcongr
      nlinarith [ht.trans (min_le_left _ _), ht.trans (min_le_right _ _), norm_nonneg (Q t - 1),
        norm_nonneg (Q' - 1)]
    have ht' : ‖Q t - 1‖ ≤ ε := ht.trans ((min_le_right _ _).trans (by linarith))
    constructor
    · intro h
      have e1 : (Q t).comp (γ t₀) = γ t := ContinuousLinearMap.ext fun y => by
        show γ t (e₀.symm (e₀ y)) = γ t y
        rw [e₀.symm_apply_apply]
      exact e1 ▸ hstep _ _ ht' h
    · intro h
      have e1 : Q'.comp (γ t) = γ t₀ := ContinuousLinearMap.ext fun y => by
        show γ t₀ (e.symm (e y)) = γ t₀ y
        rw [e.symm_apply_apply]
      exact e1 ▸ hstep _ _ hQ' h
  exact hγ0 ▸ hP h1

/-- The determinant of a linear map of space from the images of the coordinate directions. -/
theorem clm_det_eq_det3 (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
    L.det = det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)) := by
  obtain ⟨c, hc, hcs⟩ : ∃ c : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      (∀ v, c v = ![v.1, v.2.1, v.2.2]) ∧ ∀ f, c.symm f = (f 0, f 1, f 2) :=
    ⟨{ toFun := fun v => ![v.1, v.2.1, v.2.2]
       map_add' := fun u v => by ext i; fin_cases i <;> rfl
       map_smul' := fun a v => by ext i; fin_cases i <;> rfl
       invFun := fun f => (f 0, f 1, f 2)
       left_inv := fun v => rfl
       right_inv := fun f => by ext i; fin_cases i <;> rfl }, fun _ => rfl, fun _ => rfl⟩
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun c),
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, hc, hcs, det3]
  ring

/-- **Linearisation of a germ by a motion.** Inside a neighbourhood of `f x₀` a motion with
compact support carries the germ of `f` at `x₀` to the affine map with linear part `L`. -/
theorem exists_motion_eq_affine_near {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x₀ : ℝ × ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hdet : 0 < det3 (fderiv ℝ f x₀ (1, 0, 0)) (fderiv ℝ f x₀ (0, 1, 0)) (fderiv ℝ f x₀ (0, 0, 1)))
    (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (hL : 0 < det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1)))
    {O : Set (ℝ × ℝ × ℝ)} (hO : O ∈ 𝓝 (f x₀)) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ O ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Function.Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      ∀ᶠ x in 𝓝 x₀, G 1 (f x) = f x₀ + L (x - x₀) := by
  rw [← clm_det_eq_det3] at hdet hL
  set p := f x₀ with hp
  let A := (fderiv ℝ f x₀).toContinuousLinearEquivOfDetNeZero hdet.ne'
  let Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun y => f (x₀ + A.symm (y - p))
  have hΩ : ContDiff ℝ ∞ Ω :=
    hf.comp (contDiff_const.add (A.symm.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hΩp : Ω p = p := by simp [Ω, hp]
  have hΩd : fderiv ℝ Ω p = ContinuousLinearMap.id ℝ _ := by
    have h0 : HasFDerivAt (fun y => x₀ + A.symm (y - p))
        (A.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p :=
      (A.symm.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).const_add x₀
    have h1 : HasFDerivAt Ω ((fderiv ℝ f x₀).comp (A.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)) p := by
      refine HasFDerivAt.comp p ?_ h0
      simpa using (hf.differentiable (by simp) x₀).hasFDerivAt
    rw [h1.fderiv]
    exact ContinuousLinearMap.ext fun y => A.apply_symm_apply y
  obtain ⟨ε, hε, hsmall⟩ := exists_isIsotopy_of_small (ℝ × ℝ × ℝ)
  have hnear : ∀ᶠ y in 𝓝 p, ‖fderiv ℝ Ω y - ContinuousLinearMap.id ℝ _‖ ≤ ε ∧ y ∈ O := by
    refine Filter.Eventually.and ?_ hO
    have hc : ContinuousAt (fun y => ‖fderiv ℝ Ω y - ContinuousLinearMap.id ℝ _‖) p :=
      ((hΩ.continuous_fderiv (by simp)).sub continuous_const).norm.continuousAt
    exact hc.eventually (Iic_mem_nhds (by simpa [hΩd] using hε))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  obtain ⟨ξ, hξ, hξe⟩ := hsmall p r hr (fun y => Ω y - y) (hΩ.sub contDiff_id) (by simp [hΩp])
    fun y hy => by
      have h : HasFDerivAt (fun y => Ω y - y) (fderiv ℝ Ω y - ContinuousLinearMap.id ℝ _) y :=
        (hΩ.differentiable (by simp) y).hasFDerivAt.sub (hasFDerivAt_id y)
      rw [h.fderiv]
      exact (hball hy).1
  let B : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := L.comp (A.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
  have hB : 0 < B.det := by
    have e : L.det = B.det * (fderiv ℝ f x₀).det := by
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det,
        ← LinearMap.det_comp]
      exact congrArg _ (LinearMap.ext fun y => by
        show L y = L (A.symm (A y))
        rw [A.symm_apply_apply])
    exact pos_of_mul_pos_left (e ▸ hL) hdet.le
  obtain ⟨ψ, hψ, hψe⟩ := exists_isIsotopy_linear B hB p hr
  have hG : IsIsotopy (closedBall p r) fun s y => ψ s (invFun (ξ s) y) := by
    simpa using hψ.comp hξ.inverse
  refine ⟨fun s y => ψ s (invFun (ξ s) y), closedBall p r, hG.contDiff, hG.isCompact,
    fun y hy => (hball hy).2, hG.zero, hG.eq_self, fun t => (hG.bijective t).1,
    fun t x => (hG.det_pos t x).trans_eq (clm_det_eq_det3 _), ?_⟩
  have ht : Tendsto (fun x => p + A (x - x₀)) (𝓝 x₀) (𝓝 p) := by
    have h : Continuous fun x => p + A (x - x₀) := by fun_prop
    simpa using h.tendsto x₀
  filter_upwards [ht.eventually (hξe.and hψe)] with x hx
  have e : ξ 1 (p + A (x - x₀)) = f x := by
    rw [hx.1, add_sub_cancel]
    simp [Ω]
  show ψ 1 (invFun (ξ 1) (f x)) = p + L (x - x₀)
  rw [← e, leftInverse_invFun (hξ.bijective 1).1, hx.2]
  simp [B]

end RibbonGraphB

end
