/-
The Fuchsian group of a uniformised surface and the matrices along its closed curves.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Teichmuller.HolonomyLift

/-!
# Covering transformations and tangent lifts

The group of a uniformised surface consists, up to sign, of all Möbius transformations that preserve
the projection.  The tangent lift along a regular closed curve is one of its elements, up to sign.

## Main statements

* `Links5.SpinLift.isQuotientCoveringMap`: the projection is the quotient by the group.
* `Links5.SpinLift.exists_deck`: the element of the group that belongs to a closed curve.
* `Links5.SpinLift.isHolonomyLift`: tangent lifts are lifts of the holonomy.
-/

open UpperHalfPlane Teichmuller Topology
open scoped MatrixGroups

namespace Links5.SpinLift

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)}

/-- A Möbius transformation that preserves the projection belongs to the group, up to sign. -/
theorem mem_or_neg_mem (h : IsUniformization Γ p) {M : SL(2, ℝ)} (hM : ∀ z, p (M • z) = p z) :
    M ∈ Γ ∨ -M ∈ Γ := by
  obtain ⟨A, hA, hAM⟩ := (h.2.2.2 I (M • I)).1 (hM I).symm
  rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p h.2.2.1 (A⁻¹ * M)
    (fun z => by rw [mul_smul, h.apply_smul (Γ.inv_mem hA), hM]) I
    (by rw [mul_smul, ← hAM, inv_smul_smul]) with e | e
  · exact Or.inl (inv_mul_eq_one.1 e ▸ hA)
  · rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at e
    exact Or.inr (by rwa [e, neg_neg])

/-- The projection is the quotient by the action of the group, if this does not contain `-1`. -/
theorem isQuotientCoveringMap (h : IsUniformization Γ p) (hneg : -1 ∉ Γ) :
    IsQuotientCoveringMap p Γ := by
  refine (isQuotientCoveringMap_iff ..).2 ⟨h.2.1, inferInstance, fun {z w} => ?_, fun z => ?_⟩
  · refine ⟨fun e => ?_, ?_⟩
    · obtain ⟨g, hg, e'⟩ := (h.2.2.2 w z).1 e.symm
      exact ⟨⟨g, hg⟩, e'⟩
    · rintro ⟨g, rfl⟩
      exact h.apply_smul g.2 w
  · obtain ⟨U, hU, hz, hinj⟩ := h.2.2.1.isLocallyInjective z
    refine ⟨U, hU.mem_nhds hz, fun g ⟨_, ⟨u, hu, rfl⟩, hgu⟩ => Subtype.ext ?_⟩
    exact (h.eq_one_or_eq_neg_one g.2 (hinj hgu hu (h.apply_smul g.2 u))).resolve_right
      fun e => hneg (e ▸ g.2)

/-- Tangent lifts along the lifts of a closed curve are lifts of the holonomy along the curve. -/
theorem isHolonomyLift (h : IsUniformization Γ p) {γ : ℝ → S} (hγ : Function.Periodic γ 1)
    {c : ℝ → ℍ} (hp : ∀ t, p (c t) = γ t) (hsm : ContDiff ℝ 1 fun t => (c t : ℂ))
    (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0) {M : SL(2, ℝ)} (hM : IsTangentLift c M) :
    IsHolonomyLift p id γ M := by
  refine ⟨⟨isCoveringMap_of_orbits Γ p h.2.1 h.2.2.1 h.2.2.2, continuous_id,
    fun a => ⟨Set.univ, Filter.univ_mem, Set.injOn_id _⟩, fun a b hab => ?_⟩, hγ, c,
    continuous_of_coe c hsm.continuous, hp, hsm, hreg, hM⟩
  obtain ⟨g, hg, rfl⟩ := (h.2.2.2 a b).1 hab
  exact ⟨Homeomorph.smul g, g, rfl, h.apply_smul hg, fun _ => rfl⟩

/-- **The tangent lift along a closed curve is a covering transformation**, up to sign. -/
theorem exists_deck (h : IsUniformization Γ p) {γ : ℝ → S} (hγ : Function.Periodic γ 1)
    {c : ℝ → ℍ} (hp : ∀ t, p (c t) = γ t) (hsm : ContDiff ℝ 1 fun t => (c t : ℂ))
    (hreg : ∀ t, deriv (fun s => (c s : ℂ)) t ≠ 0) {M : SL(2, ℝ)} (hM : IsTangentLift c M) :
    ∃ A ∈ Γ, (A = M ∨ A = -M) ∧ ∀ t, A • c t = c (t + 1) := by
  obtain ⟨A, hA, hA0⟩ := (h.2.2.2 (c 0) (c (0 + 1))).1 (by rw [hp, hp, hγ])
  have hc : Continuous c := continuous_of_coe c hsm.continuous
  have hAc : (fun t => A • c t) = fun t => c (t + 1) :=
    lift_unique p h.2.2.1 _ _ (hc.const_smul A) (hc.comp (continuous_id.add continuous_const))
      (fun t => by rw [h.apply_smul hA, hp, hp, hγ]) 0 hA0
  refine ⟨A, hA, ?_, congrFun hAc⟩
  obtain ⟨g, -, -, rfl, hg⟩ := hM
  obtain ⟨hz, μ, hμ, hv⟩ := hg 1 (Set.right_mem_Icc.2 zero_le_one)
  have hd : ∀ B : SL(2, ℝ), DifferentiableAt ℝ (fun s => ((B • c s : ℍ) : ℂ)) 0 := fun B =>
    (hasDerivAt_sl2_smul B c _ 0 (hsm.differentiable (by simp) 0).hasDerivAt).differentiableAt
  have hA1 : A • c 0 = g 1 • c 0 := by rw [hA0, hz, zero_add]
  have hv' : deriv (fun s => ((A • c s : ℍ) : ℂ)) 0 = deriv (fun s => (c s : ℂ)) 1 := by
    rw [show (fun s => ((A • c s : ℍ) : ℂ)) = fun s => (c (s + 1) : ℂ) from
      congrArg (fun (f : ℝ → ℍ) s => (f s : ℂ)) hAc,
      deriv_comp_add_const (fun s => (c s : ℂ)) 1 0, zero_add]
  have h1 := deriv_sl2_smul (g 1)⁻¹ (fun s => A • c s) 0 (hd A)
  have h2 := deriv_sl2_smul (g 1)⁻¹ (fun s => g 1 • c s) 0 (hd (g 1))
  have h3 := deriv_sl2_smul ((g 1)⁻¹ * A) c 0 (hsm.differentiable (by simp) 0)
  simp only [mul_smul] at h3
  simp only [inv_smul_smul] at h2
  rw [h3, hv', hA1] at h1
  rw [hv, mul_div_assoc, ← h1] at h2
  rcases sl2_eq_one_or_neg_one_of_fix ((g 1)⁻¹ * A) (c 0)
    (by rw [mul_smul, hA1, inv_smul_smul]) μ hμ (by
      rw [← mul_div_assoc, eq_div_iff (pow_ne_zero 2 (sl2_denom_ne_zero _ _)), mul_comm] at h2
      exact mul_right_cancel₀ (hreg 0) h2) with e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at e
    exact Or.inr e

end Links5.SpinLift
