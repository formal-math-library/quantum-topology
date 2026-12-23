/-
Clean meetings at all common abelian representations make the irreducible meetings compact.
-/
import Canon.Lemmas.SU2Rep.Character
import Canon.Lemmas.Walker.Passage.CleanMeeting
import Canon.Lemmas.Walker.Passage.MovedRestriction
import Canon.Lemmas.Walker.Stability.Compact

/-!
# Compactness of the irreducible meetings of two handlebodies

Let `Γ` be the group of a Heegaard surface of a rational homology sphere and let `j₁ : Γ → G₁`,
`j₂ : Γ → G₂` be the surjections to the groups of the two handlebodies.  A stratified isotopy moves
the representations that come from `G₁`.  If the two sets of representations meet cleanly at all
common abelian representations, then the pairs of irreducible classes with the same image form a
compact set.

## Main results

* `ComparisonTheorems.Walker.exists_eq_abelianRep`: representations by diagonal matrices.
* `ComparisonTheorems.Walker.isCleanPair_of_meetCleanly`
* `ComparisonTheorems.Walker.exists_isCompact_meetings_of_meetCleanly`: for a compact set of times.
* `ComparisonTheorems.Walker.isCompact_meetings_of_meetCleanly`: for one time.
-/

open Matrix SU2Rep Set Function
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- A representation by diagonal matrices is the abelian representation of a character. -/
theorem exists_eq_abelianRep {ρ : F →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ γ, (ρ γ).1 0 1 = 0) : ∃ χ : F →* Circle, ρ = abelianRep χ := by
  have hn : ∀ γ, ‖(ρ γ).1 0 0‖ = 1 := fun γ => by
    have h1 := (su2_normal_form (ρ γ)).2.2
    rw [h, map_zero, add_zero, Complex.normSq_eq_norm_sq] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  let χ : F →* Circle :=
    { toFun γ := ⟨(ρ γ).1 0 0, mem_sphere_zero_iff_norm.2 (hn γ)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' γ δ := Subtype.ext (by
        simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h, zero_mul,
          add_zero]
        rfl) }
  refine ⟨χ, MonoidHom.ext fun γ => su2_ext ?_ ?_⟩
  · simp only [abelianRep, MonoidHom.comp_apply, Gauge.coe_torusSU2, diagonal_apply_eq]
    rfl
  · simp [abelianRep, Gauge.coe_torusSU2, h]

/-- Conjugation by `g⁻¹` undoes conjugation by `g`. -/
theorem conj_inv_conj (g : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : F →* specialUnitaryGroup (Fin 2) ℂ) : SU2Rep.conj g⁻¹ (SU2Rep.conj g ρ) = ρ := by
  ext1
  simp [SU2Rep.conj, mul_assoc]

variable {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- Clean meetings at all common abelian representations make all reducible meetings clean. -/
theorem isCleanPair_of_meetCleanly (hΦ : IsStratifiedIsotopy Φ) {s : ℝ} (hp : Surjective p)
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    (hA : ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hm : Φ s (σ.comp j₁) = τ.comp j₂) (hσ : ¬SU2Rep.IsIrreducible σ) :
    IsCleanPair (fun σ => Φ s (σ.comp j₁)) (fun τ => τ.comp j₂) σ τ := by
  have h1 : ¬SU2Rep.IsIrreducible (σ.comp j₁) := mt isIrreducible_of_comp hσ
  have h2 : σ.comp j₁ = τ.comp j₂ := (hΦ.map_reducible s h1).symm.trans hm
  obtain ⟨g, hg⟩ := exists_conj_diagonal_of_commute _ (commute_of_not_isIrreducible h1)
  obtain ⟨χ, hχ⟩ : ∃ χ, ((SU2Rep.conj g τ).comp j₂).comp p = abelianRep χ := by
    refine exists_eq_abelianRep fun γ => ?_
    have h3 := hg (p γ)
    rw [h2] at h3
    exact h3
  have hm' : Φ s ((SU2Rep.conj g σ).comp j₁) = (SU2Rep.conj g τ).comp j₂ := by
    have e₁ : (SU2Rep.conj g σ).comp j₁ = SU2Rep.conj g (σ.comp j₁) := rfl
    have e₂ : (SU2Rep.conj g τ).comp j₂ = SU2Rep.conj g (τ.comp j₂) := rfl
    rw [e₁, e₂, hΦ.map_conj, hm]
  have hc := hA χ ⟨⟨SU2Rep.conj g σ, by rw [← hχ, ← hm']⟩, ⟨SU2Rep.conj g τ, hχ⟩⟩
  have h3 : IsCleanPair (fun σ => Φ s (σ.comp j₁)) (fun τ => τ.comp j₂) (SU2Rep.conj g σ)
      (SU2Rep.conj g τ) := by
    intro σ' τ' Y₁ Y₂ X hσ' hτ' hY₁ hY₂ hX₁ hX₂
    rw [← hσ', ← hτ'] at hm' ⊢
    rw [← hτ'] at hχ
    rw [hX₂.unique (hY₂.comp j₂)] at hX₁
    exact hc.exists_coboundaryMap_eq hΦ s hp hj₁ hj₂ hj hY₁ hY₂ hm' hχ hX₁
  have h4 := h3.conj (fun k σ => hΦ.map_conj s k (σ.comp j₁)) (fun k τ => rfl) g⁻¹
  rwa [conj_inv_conj, conj_inv_conj] at h4

section Compact

variable {κ ι₁ ι₂ : Type*} [Fintype κ] [Fintype ι₁] [Fintype ι₂]

/-- **Compactness of the irreducible meetings** for a compact set `T` of times, if the two sets of
representations meet cleanly at all common abelian representations during `T`. -/
theorem exists_isCompact_meetings_of_meetCleanly (hΦ : IsStratifiedIsotopy Φ)
    (c : FreeGroupBasis κ F) (x₁ : FreeGroupBasis ι₁ G₁) (x₂ : FreeGroupBasis ι₂ G₂)
    (hp : Surjective p) (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    {T : Set ℝ} (hT : IsCompact T)
    (hA : ∀ s ∈ T, ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {R₁ : ℝ × irreducibleLocus G₁ → irreducibleLocus Γ}
    (hR₁ : ∀ s, IsMovedRestriction j₁ (Φ s) fun x => R₁ (s, x))
    {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ} (hr₂ : IsMovedRestriction j₂ id r₂) :
    ∃ K : Set (irreducibleLocus G₁ × irreducibleLocus G₂), IsCompact K ∧
      ∀ s ∈ T, ∀ a b, R₁ (s, a) = r₂ b → (a, b) ∈ K := by
  have hy : Surjective (FreeGroup.lift fun k => p (c k)) := fun γ => by
    obtain ⟨f, rfl⟩ := hp γ
    obtain ⟨w, rfl⟩ := surjective_lift_basis c f
    exact ⟨w, DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun k => p (c k))
      (p.comp (FreeGroup.lift c)) fun k => by simp) w⟩
  refine exists_isCompact_meetings_of_isCleanPair (f := fun s σ => Φ s (σ.comp j₁))
    (h := fun _ τ => τ.comp j₂) (H := fun z => r₂ z.2) (fun γ => ?_) (fun γ => ?_)
    (fun t g σ => hΦ.map_conj t g (σ.comp j₁)) (fun _ _ _ => rfl)
    (fun t σ σ' h => (MonoidHom.cancel_right hj₁).1 ((Φ t).injective h))
    (fun _ τ τ' h => (MonoidHom.cancel_right hj₂).1 h) hR₁ (fun _ => hr₂) hy x₁ x₂ hT
    fun s hs σ τ hm hσ => isCleanPair_of_meetCleanly hΦ hp hj₁ hj₂ hj (hA s hs) hm hσ
  · obtain ⟨k, δ, E, hE, h⟩ := hΦ.smooth γ
    exact ⟨k, j₁ ∘ δ, E, hE, fun t σ => h t (σ.comp j₁)⟩
  · exact ⟨1, fun _ => j₂ γ, fun z => z.2 0, (contDiff_apply _ _ 0).comp contDiff_snd,
      fun _ _ => rfl⟩

end Compact

/-- **Compactness of the irreducible meetings** at the time `s`, if the two sets of representations
meet cleanly at all common abelian representations. -/
theorem isCompact_meetings_of_meetCleanly {κ : Type*} [Fintype κ] {g : ℕ}
    [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    (hΦ : IsStratifiedIsotopy Φ) (c : FreeGroupBasis κ F) (x₁ : FreeGroupBasis (Fin g) G₁)
    (x₂ : FreeGroupBasis (Fin g) G₂) (hp : Surjective p) (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0) {s : ℝ}
    (hA : ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ s) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id) χ)
    {r₁ : irreducibleLocus G₁ → irreducibleLocus Γ} (hr₁ : IsMovedRestriction j₁ (Φ s) r₁)
    {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ} (hr₂ : IsMovedRestriction j₂ id r₂) :
    IsCompact {q : irreducibleLocus G₁ × irreducibleLocus G₂ | r₁ q.1 = r₂ q.2} := by
  have := t2Space_repSpace (Γ := Γ)
  obtain ⟨R, hR, hRs, -⟩ := hΦ.exists_isMovedRestriction (n := 6 * g - 6) hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  obtain rfl := hr₁.eq (hR s)
  obtain ⟨K, hK, hRK⟩ := exists_isCompact_meetings_of_meetCleanly hΦ c x₁ x₂ hp hj₁ hj₂ hj
    (isCompact_singleton (x := s)) (fun t ht => by rwa [mem_singleton_iff.1 ht]) hR hr₂
  refine hK.of_isClosed_subset (isClosed_eq ?_ ?_) fun q hq => hRK s rfl q.1 q.2 hq
  · exact hRs.continuous.comp (continuous_const.prodMk continuous_fst)
  · exact (IsMovedRestriction.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) (s := 0)
      hr₂ IsStratifiedIsotopy.one hj₂ (hasTangentCharts_of_freeGroupBasis x₂)).2.continuous.comp
        continuous_snd

end ComparisonTheorems.Walker
