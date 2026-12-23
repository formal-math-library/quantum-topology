/-
The dual tube of a tube that is turned about its core and thinned.
-/
import Canon.Lemmas.Knot.ThinnedTube
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.Fibration

/-!
# Turned and thinned tubes

Let a tube of a knot be turned about its core by a constant angle and thinned radially.  Then the
surgered manifold of the tube is also that of the new one, with one identification off the cores.

## Main results

* `RefinedNotions.ClosedTwist.exists_turnedTube`: the new tube.
* `RefinedNotions.ClosedTwist.exists_turnedDual`: its dual tube.
-/

open Set Function Knot FloerAnalysis FurtherProofs.ContactClass Knot.Tube
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.ClosedTwist

section Tube

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M 1}

/-- **A tube turned about its core and thinned**, its circle coordinate shifted. -/
theorem exists_turnedTube (T : Tube L) (γ : ℝ) (c : Circle) {s : ℝ} (hs : 0 ≤ s) :
    ∃ (L₁ : Link (𝓡 3) M 1) (T₁ : Tube L₁), (∀ p, T₁ 0 p = T 0 (p.1 + γ, c * radialShrink s p.2)) ∧
      ∀ {o : Manifold.Orientation (𝓡 3) M}, T.PreservesOrientation o →
        T₁.PreservesOrientation o := by
  let A : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (rotation c).toContinuousLinearEquiv
  let r : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, radialShrink s p.2)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.prodMk (contDiff_radialShrink
    (g := fun _ : ℝ × ℂ => s) contDiff_const contDiff_snd fun _ => hs)
  let G : ℝ × ℂ → ℝ × ℂ := fun p => A (r p) + (γ, 0)
  have hG : ∀ p, G p = (p.1 + γ, c * radialShrink s p.2) := fun p =>
    Prod.ext rfl (add_zero _)
  have hGs : ContDiff ℝ ∞ G := (A.contDiff.comp hr).add contDiff_const
  have hGd : ∀ p, fderiv ℝ G p = (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).comp (fderiv ℝ r p) := fun p =>
    (((A.hasFDerivAt).comp p (hr.differentiable (by simp) p).hasFDerivAt).add_const _).fderiv
  have hc : (c : ℂ) ≠ 0 := c.coe_ne_zero
  have hGm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ G := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hGs.contMDiff
  have hGm' : ∀ p, mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) G p =
      fderiv ℝ G p := fun p => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hT := T.contMDiff 0
  obtain ⟨L₁, T₁, h⟩ := Tube.exists_of_family (fun (_ : Fin 1) p => T 0 (G p))
    (fun _ => hT.comp hGm)
    (fun _ t w => by
      simp only [hG]
      rw [add_right_comm, T.periodic])
    (fun _ p v v' hv => by
      have h1 := fun v => mfderiv_comp_apply (g := T 0) (f := G) p (hT.mdifferentiable (by simp) _)
        (hGm.mdifferentiable (by simp) p) v
      have h2 := T.mfderiv_injective 0 _ ((h1 v).symm.trans (hv.trans (h1 v')))
      rw [hGm', hGd] at h2
      exact fderiv_prod_radialShrink_injective hs p (A.injective h2))
    fun i j a b w w' he => by
      simp only [hG] at he
      obtain ⟨-, h1, h2⟩ := T.injective he
      exact ⟨Subsingleton.elim i j, radialShrink_injective hs (mul_left_cancel₀ hc h1),
        by simpa using h2⟩
  refine ⟨L₁, T₁, fun p => (congrFun (h 0) p).trans (congrArg (T 0) (hG p)), fun {o} ho => ?_⟩
  refine (Tube.preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩
  obtain rfl := Subsingleton.elim i 0
  rw [h]
  refine Manifold.Orientation.PreservesAt.comp (g := T 0) (f := G) (ho 0 _) ?_
    ((T.contMDiff_self 0).mdifferentiableAt (by simp)) (hGs.contMDiff.mdifferentiableAt (by simp))
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h0 : fderiv ℝ r 0 = ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℂ)))).prodMk
      (Export.SphereGluing.hasFDerivAt_radialShrink_snd s)
    exact h1.fderiv.trans (ContinuousLinearMap.ext fun v => rfl)
  rw [hGd, h0, ContinuousLinearMap.comp_id]
  change 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
    ((rotation c).toLinearEquiv : ℂ →ₗ[ℝ] ℂ))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_rotation]
  exact one_pos

end Tube

/-- Thinning in polar coordinates. -/
theorem exists_radialShrink_exp {s : ℝ} (hs : 0 ≤ s) : ∃ l : ℝ → ℝ, ∀ z : ℂ,
    radialShrink s (Complex.exp z) = Complex.exp (z - l z.re) := by
  refine ⟨fun x => Real.log √(1 + s * Real.exp x ^ 2), fun z => ?_⟩
  have h : 0 < √(1 + s * Real.exp z.re ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log h, radialShrink,
    Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_eq_div]

variable {X X₀ : BasedThreeManifold} {K : Link (𝓡 3) X.carrier 1} {T T₁ : Tube K}

/-- **The dual tube of a turned and thinned tube.** -/
theorem exists_turnedDual (E : DualTube X X₀ T) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hT₁ : ∀ t w, T₁ 0 (t, w) = T 0 (t, Circle.exp γ * radialShrink s w)) :
    ∃ E₁ : DualTube X X₀ T₁, E₁.toBase = E.toBase ∧ ∀ t, E₁.knot 0 t = E.knot 0 (t - γ) := by
  obtain ⟨K₁, V, hV, hVo⟩ := exists_turnedTube E.tube (-γ) (Circle.exp (-γ)) hs
  obtain ⟨l, hl⟩ := exists_radialShrink_exp hs
  have hK : ∀ t, K₁ 0 t = E.knot 0 (t - γ) := fun t => by
    rw [← V.core, hV, radialShrink_zero, mul_zero, E.tube.core, sub_eq_add_neg]
  have hr : range (K₁ 0) = range (E.knot 0) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, (hK t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t + γ, by rw [hK, add_sub_cancel_right]⟩
  refine ⟨⟨K₁, V, hVo E.preservesOrientation, E.toBase, fun ⟨t, z⟩ => ?_, fun y => ?_, fun y hy =>
    E.contMDiffAt_toBase y (hr ▸ hy), fun y hy => E.preservesAt_toBase y (hr ▸ hy),
    E.toBase_basepoint⟩, rfl, hK⟩
  · have h1 : (Circle.exp (-γ) : ℂ) * radialShrink s (Complex.exp z) =
        Complex.exp (z - l z.re - γ * Complex.I) := by
      rw [hl, Circle.coe_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hV, dualPolarMap, h1]
    refine (E.toBase_dualPolarMap (t + -γ, z - l z.re - γ * Complex.I)).trans ?_
    rw [dualTurn_apply, dualTurn_apply, dualPolarMap, dualPolarMap, hT₁, hl, Circle.coe_exp,
      ← Complex.exp_add]
    congr 2
    · simp
      ring
    · congr 1
      apply Complex.ext <;> simp
  · rw [hr]
    exact E.toBase_mem_core_iff y

end RefinedNotions.ClosedTwist
