/-
A twist that passes a meeting that is not clean changes the correction term.
-/
import Canon.Lemmas.Walker.Assembly.CorrectionValues
import Canon.Lemmas.Walker.Exchange.Unique

/-!
# The jump of the correction term

The representations that extend to the first of two handlebodies are moved by the twists along a
curve that cuts off a handle.  At one of the times before `1` the meeting with those that extend to
the second one is not clean at a common abelian representation.  Then the correction term there is
smaller by one than without the twists.

## Main result

* `ComparisonTheorems.Walker.IsCorrectionTerm.eq_add_one_of_twist`
-/

open Function Matrix Set SU2Rep
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- **The jump of the correction term** at a time `u` at which the two sets do not meet cleanly. -/
theorem IsCorrectionTerm.eq_add_one_of_twist {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ}
    (hp : Surjective p) (hpc : IsStandardGenerators (p ∘ evenTerms c) (p ∘ oddTerms c))
    {T : HandleCurve Γ g} (hT : T.IsPositive (p ∘ evenTerms c) (p ∘ oddTerms c)) {j₁ : Γ →* G₁}
    {j₂ : Γ →* G₂} (hj₁ : Surjective j₁) (hj₂ : Surjective j₂) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) {χ : Γ →* Circle}
    (hχ : abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂) {u : ℝ} (hu : u ∈ Ioo 0 1)
    (h : ∀ s, MeetCleanly (T.twist s '' extendableReps j₁) (extendableReps j₂) χ ↔ s ≠ u)
    {r r' : ℝ}
    (hr : IsCorrectionTerm c (fun _ => movedRestrictions p j₁ id) (movedRestrictions p j₂ id)
      (χ.comp p) r)
    (hr' : IsCorrectionTerm c (fun s => movedRestrictions p j₁ (T.twist s))
      (movedRestrictions p j₂ id) (χ.comp p) r') : r = r' + 1 := by
  have hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1 :=
    (map_commutatorProd _ _ _ _).trans hpc.commutatorProd_eq_one
  have hΦ := T.isStratifiedIsotopy_twist
  obtain ⟨B, ha, hb⟩ := exists_basis_evenTerms_oddTerms c
  -- logarithms of the character that extend to the handlebodies
  obtain ⟨y₁, hy₁⟩ := exists_character_basisLogarithm_eq hΦ hp hj₁ x₁
    ((abelianRep_comp_mem_iff hΦ hp).2 hχ).1
  obtain ⟨y₂, hy₂⟩ := exists_character_basisLogarithm_eq (Φ := fun _ => 1) (s := 0) .one hp hj₂ x₂
    ((abelianRep_comp_mem_iff hΦ hp).2 hχ).2
  -- the matrices of the normal vectors
  obtain ⟨V, hV⟩ := hΦ.isStratifiedFamily.exists_hasMatrix ha hb hp hR hj₁ x₁
    (S := ℝ × (Fin g → ℝ)) continuous_fst
    (w := fun s => basisLogarithm x₁ (MonoidHom.id G₁) s.2)
    (fun i => (continuous_basisLogarithm _ _ _).comp continuous_snd)
    (v := fun s => basisLogarithm x₁ (j₁.comp p) s.2) fun _ _ => rfl
  obtain ⟨A, hA⟩ := exists_isArgument hV
  obtain ⟨T₂, hT₂⟩ := exists_isArgument_movedRestrictions (Φ := fun _ => 1) .one c hp hR hj₂ x₂
    (τ := fun _ => 0) (y := id) continuous_const continuous_id
  obtain ⟨W₂, hW₂, -⟩ := hT₂.2 y₂
  simp only [id_eq, Equiv.Perm.coe_one, hy₂] at hW₂
  rw [← hy₁] at hW₂
  obtain ⟨W, hW⟩ := hW₂.of_sq_eq (congrArg (· ^ 2) (hy₂.trans hy₁.symm))
  have hWu := hW.mem_unitaryGroup (fun z hz => isCrossed_of_mem_normalVectors hz) fun z hz =>
    hermitianForm_self_eq_zero (by
      rintro _ ⟨σ, rfl⟩
      change σ (j₂ (p _)) = 1
      rw [hR, map_one, map_one]) hz
  have e := hr.eq_sub_of_movedRestrictions (Φ := fun _ => 1) .one hp hR hj₁ hj₂
    (hA.comp (f := fun q : unitInterval × (Fin g → ℝ) => (0, q.2)) (by fun_prop) (fun _ => rfl)
      fun q => by rw [T.twist_zero]) hT₂ hy₁ hy₂
  have e' := hr'.eq_sub_of_movedRestrictions hΦ hp hR hj₁ hj₂
    (hA.comp (f := fun q : unitInterval × (Fin g → ℝ) => ((q.1 : ℝ), q.2)) (by fun_prop)
      (fun _ => rfl) fun _ => rfl) hT₂ hy₁ hy₂
  -- the index of the twisted handlebody jumps at the time `u`
  have hT1 (s : Fin 1 → ℝ) : twistProd (fun _ => T) s = T.twist (s 0) := by simp [twistProd]
  have hQ (s : ℝ) : (fun ρ => ρ.comp p) '' (T.twist s '' extendableReps j₁) =
      movedRestrictions p j₁ (T.twist s) := image_comp_image_extendableReps _ _ _
  have hQ₂ : (fun ρ => ρ.comp p) '' extendableReps j₂ = movedRestrictions p j₂ id :=
    image_comp_extendableReps _ _
  obtain ⟨D, hD⟩ := Circle.exp_surjective (unitaryDet ⟨W, hWu⟩)
  have ex := sub_sum_argument_eq ha hb hp (T := fun _ : Fin 1 => T)
    (fun _ _ _ _ hz hw => hermitianForm_eq_of_foxSum_eq hT hz hw) (X := Unit) (κ := Unit)
    (Q₁ := fun _ => extendableReps j₁) (Q₂ := fun _ => extendableReps j₂) (χ := fun _ _ => χ)
    (v := fun _ _ => basisLogarithm x₁ (j₁.comp p) y₁) (fun _ _ => hy₁.symm)
    (fun _ _ => continuous_const) (fun _ _ => isRegularAt_range x₁ hj₁ hχ.1)
    (fun _ _ => isRegularAt_range x₂ hj₂ hχ.2) (fun _ => by
      by_cases h : ∀ γ, (χ γ : ℂ) ^ 2 = 1
      · exact .inl fun _ => h
      · exact .inr fun _ => not_forall.1 h)
    (V := fun _ => ⟨fun q => V (q.2 0, y₁), by fun_prop⟩) (W := fun _ => .const _ ⟨W, hWu⟩)
    (fun _ q => by rw [hT1, hQ]; exact hV (q.2 0, y₁)) (fun _ _ => by rwa [hQ₂])
    (A := fun _ => ⟨fun q => A (q.2 0, y₁), by have := hA.1; fun_prop⟩)
    (D := fun _ => .const _ (D / (2 * π)))
    (fun _ q => Circle.ext ((hA.det_eq (hV _)).trans (by rw [Circle.coe_exp]; push_cast; rfl)))
    (fun _ _ => by
      rw [ContinuousMap.const_apply, ContinuousMap.const_apply,
        mul_div_cancel₀ _ Real.two_pi_pos.ne', hD])
    (N := fun q => if q.2 0 < u then 1 else 0) (w := fun _ => 1)
    (fun _ _ _ => .of_forall fun _ => rfl) (fun _ s i r₁ r₂ h12 h₁ h₂ => ?_)
    (fun _ => ⟨fun _ => 0, fun _ => ?_⟩) (q := ((), fun _ => 0)) (q' := ((), fun _ => 1)) ?_ ?_
  · have m₀ := (hV (0, y₁)).meetingAngle_eq hW
    have m₁ := (hV (1, y₁)).meetingAngle_eq hW
    rw [hy₁, T.twist_zero] at m₀
    rw [hy₁] at m₁
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hu.1, hu.2.not_gt, if_true,
      if_false, ContinuousMap.coe_mk, ContinuousMap.const_apply] at ex
    have m₀' : phase (1 - (⟨W, hWu⟩⁻¹ * V (0, y₁)).1) / π = _ := m₀.symm
    have m₁' : phase (1 - (⟨W, hWu⟩⁻¹ * V (1, y₁)).1) / π = _ := m₁.symm
    rw [m₀', m₁'] at ex
    rw [e, e']
    simp only [Function.comp_apply, Icc.coe_one, Icc.coe_zero]
    linear_combination -ex
  · simp only [hT1, update_self, h, not_not, Subsingleton.elim i 0, forall_const,
      Finset.univ_unique, Finset.sum_singleton, one_mul] at h₁ h₂ ⊢
    by_cases h3 : r₁ < u ∧ u < r₂
    · have h4 : {r | r ∈ Ioo r₁ r₂ ∧ r = u} = {u} := by
        ext r
        constructor
        · exact And.right
        · rintro rfl
          exact ⟨h3, rfl⟩
      rw [h4]
      simp [h3.1, h3.2.not_gt]
    · have h4 : {r | r ∈ Ioo r₁ r₂ ∧ r = u} = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro r ⟨h5, rfl⟩
        exact h3 h5
      have h5 : r₁ < u ↔ r₂ < u := ⟨fun h => lt_of_le_of_ne (not_lt.1 fun h' => h3 ⟨h, h'⟩) h₂,
        fun h => h12.trans_lt h⟩
      rw [h4]
      simp [h5]
  · rw [hT1, h]
    exact hu.1.ne
  · rw [hT1, h]
    exact fun _ => hu.1.ne
  · rw [hT1, h]
    exact fun _ => hu.2.ne'

end ComparisonTheorems.Walker

end
