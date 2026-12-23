/-
Perturbations that fix the representations near the reducible ones do not change Walker's correction
terms.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.SU2Rep.LocusMap
import Canon.Lemmas.Walker.Perturbation.TwistNormal

/-!
# Perturbations away from the reducible representations

The normal vectors of a set of representations at an abelian one, and with them Walker's correction
term, depend only on the set near the abelian representation.  So they do not change if the set is
moved by a map that fixes all representations near the reducible ones.

## Main definitions

* `ComparisonTheorems.Walker.FixesNearReducible Ψ`: the maps `Ψ t` fix all representations near the
  reducible ones.

## Main results

* `ComparisonTheorems.Walker.normalVectors_subset`: normal vectors depend only on the set near the
  abelian representation.
* `ComparisonTheorems.Walker.FixesNearReducible.normalVectors_mul`: moving representations away from the
  reducible ones does not change normal vectors.
* `ComparisonTheorems.Walker.FixesNearReducible.isCorrectionTerm_mul_iff`: nor does it change the
  correction terms.
-/

open Filter Matrix Set Topology

namespace ComparisonTheorems.Walker

variable {F Γ G : Type*} [Group F] [Group Γ] [Group G]

/-- A curve of representations with a velocity is continuous at time `0`. -/
theorem HasVelocity.tendsto {ρ : ℝ → F →* specialUnitaryGroup (Fin 2) ℂ}
    {X : F → Matrix (Fin 2) (Fin 2) ℂ} (h : HasVelocity ρ X) :
    Tendsto ρ (𝓝 0) (@nhds _ (SU2Rep.homTopology F) (ρ 0)) := by
  let _ := SU2Rep.homTopology F
  rw [SU2Rep.isInducing_homTopology.tendsto_nhds_iff, tendsto_pi_nhds]
  refine fun γ => IsInducing.subtypeVal.tendsto_nhds_iff.2 ?_
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => ?_
  exact (h.hasDerivAt γ i k).continuousAt

/-- The normal vectors of a set of representations at an abelian representation depend only on the
set near this representation. -/
theorem normalVectors_subset {Q Q' V : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {χ : F →* Circle}
    (hV : IsOpen[SU2Rep.homTopology F] V) (hχ : abelianRep χ ∈ Q → abelianRep χ ∈ V)
    (h : Q ∩ V ⊆ Q') : normalVectors Q χ ⊆ normalVectors Q' χ := by
  rintro z ⟨ρ, X, hρ, h0, hX, hz⟩
  have h0V : ρ 0 ∈ V := h0 ▸ hχ (h0 ▸ hρ 0)
  let _ := SU2Rep.homTopology F
  classical
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (if ρ t ∈ V then ρ t else ρ 0) = ρ t :=
    ((HasVelocity.tendsto hX).eventually (hV.mem_nhds h0V)).mono fun t ht => if_pos ht
  refine ⟨fun t => if ρ t ∈ V then ρ t else ρ 0, X, fun t => ?_, ?_, fun γ i k => ?_, hz⟩
  · dsimp only
    split_ifs with ht
    exacts [h ⟨hρ t, ht⟩, h ⟨hρ 0, h0V⟩]
  · simpa using h0
  · refine (hX γ i k).congr_of_eventuallyEq (hev.mono fun t ht => ?_)
    simp only [ht, ite_self]

/-- The representations of a quotient of `F` have the topology of representations of `F`. -/
theorem exists_isOpen_comp_iff {p : F →* Γ} (hp : Function.Surjective p)
    {U : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hU : IsOpen[SU2Rep.homTopology Γ] U) :
    ∃ V, IsOpen[SU2Rep.homTopology F] V ∧
      ∀ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, ρ.comp p ∈ V ↔ ρ ∈ U := by
  have h : SU2Rep.homTopology Γ = (SU2Rep.homTopology F).induced fun ρ => ρ.comp p := by
    simp only [SU2Rep.homTopology, induced_iInf, induced_compose]
    exact (hp.iInf_comp _).symm
  rw [h] at hU
  obtain ⟨V, hV, rfl⟩ := (@isOpen_induced_iff _ _ (SU2Rep.homTopology F) _ _).1 hU
  exact ⟨V, hV, fun ρ => Iff.rfl⟩

/-- A representation that becomes abelian when pulled back along a surjective homomorphism is
reducible. -/
theorem not_isIrreducible_of_comp_eq {p : F →* Γ} (hp : Function.Surjective p) {χ : F →* Circle}
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : ρ.comp p = abelianRep χ) :
    ¬SU2Rep.IsIrreducible ρ := fun hρ =>
  not_isIrreducible_abelianRep χ (h ▸ SU2Rep.isIrreducible_comp_of_surjective hρ hp)

/-- A permutation that fixes the reducible representations does not change the abelian
representations in a set of moved restrictions. -/
theorem abelianRep_mem_movedRestrictions_mul_iff {p : F →* Γ} (hp : Function.Surjective p)
    {j : Γ →* G} {Φ Ψ : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΨ : ∀ ρ, ¬SU2Rep.IsIrreducible ρ → Ψ ρ = ρ) (χ : F →* Circle) :
    abelianRep χ ∈ movedRestrictions p j (Ψ * Φ) ↔ abelianRep χ ∈ movedRestrictions p j Φ := by
  constructor
  · rintro ⟨σ, hσ⟩
    have h := not_isIrreducible_of_comp_eq hp hσ
    exact ⟨σ, (congrArg (MonoidHom.comp · p) (Ψ.injective (hΨ _ h)).symm).trans hσ⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (congrArg (MonoidHom.comp · p)
      (hΨ _ (not_isIrreducible_of_comp_eq hp hσ))).trans hσ⟩

/-- The correction term depends only on the normal vectors and on the start of the motion. -/
theorem isCorrectionTerm_congr {g : ℕ} {c : FreeGroupBasis (Fin (2 * g)) F}
    {Q₁ Q₁' : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} (h0 : Q₁ 0 = Q₁' 0)
    (h : ∀ s, normalVectors (Q₁ s) = normalVectors (Q₁' s)) {χ : F →* Circle} {r : ℝ} :
    IsCorrectionTerm c Q₁ Q₂ χ r ↔ IsCorrectionTerm c Q₁' Q₂ χ r := by
  simp only [IsCorrectionTerm, IsChernNumber, h0, h]

/-- The maps `Ψ t` of `Hom(Γ, SU(2))` fix all representations in a neighbourhood of the set of
reducible ones. -/
def FixesNearReducible (Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) : Prop :=
  ∃ U, IsOpen[SU2Rep.homTopology Γ] U ∧ (∀ ρ, ¬SU2Rep.IsIrreducible ρ → ρ ∈ U) ∧
    ∀ t, ∀ ρ ∈ U, Ψ t ρ = ρ

namespace FixesNearReducible

variable {p : F →* Γ} {j : Γ →* G} {Φ Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
  {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}

/-- **Moving representations away from the reducible ones does not change normal vectors.** -/
theorem normalVectors_mul (hΨ : FixesNearReducible Ψ) (hp : Function.Surjective p) (s : ℝ) :
    normalVectors (movedRestrictions p j (Ψ s * Φ s)) =
      normalVectors (movedRestrictions p j (Φ s)) := by
  obtain ⟨U, hU, hred, hΨ⟩ := hΨ
  obtain ⟨V, hV, hVU⟩ := exists_isOpen_comp_iff hp hU
  have hmem : ∀ {χ : F →* Circle} {φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) →
      Γ →* specialUnitaryGroup (Fin 2) ℂ}, abelianRep χ ∈ movedRestrictions p j φ →
      abelianRep χ ∈ V := by
    rintro χ φ ⟨σ, hσ⟩
    rw [← hσ]
    exact (hVU _).2 (hred _ (not_isIrreducible_of_comp_eq hp hσ))
  refine funext fun χ =>
    (normalVectors_subset hV hmem ?_).antisymm (normalVectors_subset hV hmem ?_)
  · rintro _ ⟨⟨σ, rfl⟩, hσ⟩
    exact ⟨σ, congrArg (MonoidHom.comp · p) ((Ψ s).injective (hΨ s _ ((hVU _).1 hσ))).symm⟩
  · rintro _ ⟨⟨σ, rfl⟩, hσ⟩
    exact ⟨σ, congrArg (MonoidHom.comp · p) (hΨ s _ ((hVU _).1 hσ))⟩

/-- **Moving representations away from the reducible ones does not change the correction
terms.** -/
theorem isCorrectionTerm_mul_iff (hΨ : FixesNearReducible Ψ) (h0 : Ψ 0 = 1)
    (hp : Function.Surjective p) {g : ℕ} {c : FreeGroupBasis (Fin (2 * g)) F} {χ : F →* Circle}
    {r : ℝ} :
    IsCorrectionTerm c (fun s => movedRestrictions p j (Ψ s * Φ s)) Q₂ χ r ↔
      IsCorrectionTerm c (fun s => movedRestrictions p j (Φ s)) Q₂ χ r :=
  isCorrectionTerm_congr (by rw [h0, one_mul]) (hΨ.normalVectors_mul hp)

/-- Moving representations away from the reducible ones does not change clean meetings. -/
theorem meetCleanly_mul_iff (hΨ : FixesNearReducible Ψ) (hp : Function.Surjective p) (s : ℝ)
    {χ : F →* Circle} :
    MeetCleanly (movedRestrictions p j (Ψ s * Φ s)) Q₂ χ ↔
      MeetCleanly (movedRestrictions p j (Φ s)) Q₂ χ := by
  rw [MeetCleanly, MeetCleanly, hΨ.normalVectors_mul hp]

end FixesNearReducible

end ComparisonTheorems.Walker
