/-
Clean meetings of the representations of two handlebodies at abelian representations.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Walker.Passage.Reducible

/-!
# Clean meetings at abelian representations

Let `Γ` be the group of a Heegaard surface and let `j₁ : Γ → G₁`, `j₂ : Γ → G₂` be the surjections
to the groups of the two handlebodies.  If the two sets of representations meet cleanly at an
abelian representation, and no homomorphism to the real numbers but `0` comes from both
handlebodies, then the only velocities of pairs of representations that keep the meeting are those
of conjugation.

## Main results

* `ComparisonTheorems.Walker.MeetCleanly.exists_coboundaryMap_eq`
-/

open Matrix SU2Rep
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- At a clean meeting the only velocities of pairs of representations of the two handlebodies that
keep the meeting to first order are those of conjugation. -/
theorem MeetCleanly.exists_coboundaryMap_eq
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ) (s : ℝ)
    {p : F →* Γ} (hp : Function.Surjective p) {j₁ : Γ →* G₁} (hj₁ : Function.Surjective j₁)
    {j₂ : Γ →* G₂} (hj₂ : Function.Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    {χ : F →* Circle}
    (h : MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {σ₁ : ℝ → G₁ →* specialUnitaryGroup (Fin 2) ℂ} {σ₂ : ℝ → G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    {Y₁ : G₁ → Matrix (Fin 2) (Fin 2) ℂ} {Y₂ : G₂ → Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : HasVelocity σ₁ Y₁) (h₂ : HasVelocity σ₂ Y₂)
    (hσ : Φ s ((σ₁ 0).comp j₁) = (σ₂ 0).comp j₂) (hχ : ((σ₂ 0).comp j₂).comp p = abelianRep χ)
    (hv : HasVelocity (fun t => Φ s ((σ₁ t).comp j₁)) fun γ => Y₂ (j₂ γ)) :
    ∃ C ∈ su2, Y₁ = coboundaryMap (σ₁ 0) C ∧ Y₂ = coboundaryMap (σ₂ 0) C := by
  -- the representation of the surface group where the two sets meet
  have hρχ : ∀ γ, ((σ₂ 0) (j₂ (p γ))) = abelianRep χ γ := fun γ => DFunLike.congr_fun hχ γ
  have hρ : ∀ γ, ((σ₂ 0) (j₂ γ)).1 0 1 = 0 := by
    intro γ
    obtain ⟨f, rfl⟩ := hp γ
    rw [hρχ]
    simp [abelianRep, Gauge.coe_torusSU2]
  have hρ₁ : (σ₁ 0).comp j₁ = (σ₂ 0).comp j₂ := by
    refine (Φ s).injective (hσ.trans (hΦ.2.2.2.2 s _ ?_).symm)
    exact not_isIrreducible_of_diag hρ
  -- the common velocity has a principal off-diagonal part
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ∀ γ, Y₂ (j₂ γ) 0 1 = c * (((σ₂ 0) (j₂ γ)).1 0 0 ^ 2 - 1) := by
    have h3 : (fun γ => Y₂ (j₂ (p γ)) 0 1) ∈
        normalVectors (movedRestrictions p j₁ (Φ s)) χ ∩
          normalVectors (movedRestrictions p j₂ id) χ := by
      refine ⟨⟨fun t => (Φ s ((σ₁ t).comp j₁)).comp p, _, fun t => ⟨σ₁ t, rfl⟩, ?_, hv.comp p,
        fun γ => rfl⟩, ⟨fun t => ((σ₂ t).comp j₂).comp p, _, fun t => ⟨σ₂ t, rfl⟩, hχ,
        (h₂.comp j₂).comp p, fun γ => rfl⟩⟩
      change (Φ s ((σ₁ 0).comp j₁)).comp p = abelianRep χ
      rw [hσ, hχ]
    rw [h] at h3
    obtain ⟨c, hc⟩ := h3
    refine ⟨c, fun γ => ?_⟩
    obtain ⟨f, rfl⟩ := hp γ
    have h4 : ((σ₂ 0) (j₂ (p f))).1 0 0 = χ f := by
      rw [hρχ]
      simp [abelianRep, Gauge.coe_torusSU2]
    rw [h4]
    exact (congrFun hc f).symm
  -- so it is the velocity of the unmoved representations of the first handlebody
  have h4 : (fun γ => Y₁ (j₁ γ)) = fun γ => Y₂ (j₂ γ) := by
    have h5 := hasVelocity_of_reducible hΦ.2.2.1 (s := s) (fun ρ hρ => ?_) hv (c := c) ?_ ?_
    · simp only [Equiv.symm_apply_apply] at h5
      exact (h₁.comp j₁).unique h5
    · exact (Φ s).symm_apply_eq.2 (hΦ.2.2.2.2 s ρ hρ).symm
    · rw [hσ]
      exact hρ
    · rw [hσ]
      exact hc
  have h4' : ∀ γ, Y₁ (j₁ γ) = Y₂ (j₂ γ) := congrFun h4
  have hρ₁' : ∀ γ, (σ₁ 0) (j₁ γ) = (σ₂ 0) (j₂ γ) := DFunLike.congr_fun hρ₁
  have hcob : ∀ C γ, coboundaryMap (σ₁ 0) C (j₁ γ) = coboundaryMap (σ₂ 0) C (j₂ γ) := fun C γ => by
    change (σ₁ 0 (j₁ γ)).1 * C * (σ₁ 0 (j₁ γ))⁻¹.1 - C = (σ₂ 0 (j₂ γ)).1 * C * (σ₂ 0 (j₂ γ))⁻¹.1 - C
    rw [hρ₁']
  -- the diagonal parts come from both handlebodies
  obtain ⟨w₁, hw₁⟩ := exists_eq_coboundaryMap_add (ρ₀ := σ₁ 0) (c := c)
    (hj₁.forall.2 fun γ => by rw [hρ₁', hρ]) h₁.mem_cocycles
    (hj₁.forall.2 fun γ => by rw [h4', hρ₁', hc])
  obtain ⟨w₂, hw₂⟩ := exists_eq_coboundaryMap_add (ρ₀ := σ₂ 0) (c := c)
    (hj₂.forall.2 hρ) h₂.mem_cocycles (hj₂.forall.2 hc)
  have h5 : w₁ = 0 := hj w₁ w₂ fun γ => by
    have h6 := h4' γ
    rw [hw₁, hw₂, Pi.add_apply, Pi.add_apply, hcob, add_right_inj] at h6
    simpa [coe_diagI] using congrFun (congrFun h6 0) 0
  have h6 : Y₁ = coboundaryMap (σ₁ 0) (su2Mat 0 c.re c.im) := by
    rw [hw₁, h5]
    funext γ
    simp
  refine ⟨su2Mat 0 c.re c.im, su2Mat_mem _ _ _, h6, ?_⟩
  funext δ
  obtain ⟨γ, rfl⟩ := hj₂ δ
  rw [← h4', h6, hcob]

end ComparisonTheorems.Walker
