/-
The correction term is unchanged by isomorphisms of the free group.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.SU2Rep.StandardGenerators

/-!
# Transport of the correction term

Walker's correction term is computed from a free group with a basis and two sets of representations.
An isomorphism with another free group carries these data to data with the same correction terms.

## Main results

* `ComparisonTheorems.Walker.meetCleanly_iff_of_mulEquiv`
* `ComparisonTheorems.Walker.isCorrectionTerm_of_mulEquiv`
-/

open Matrix Set unitInterval
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F F' : Type*} [Group F] [Group F']
  {Q : Set (F →* specialUnitaryGroup (Fin 2) ℂ)} {Q' : Set (F' →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A homomorphism is unchanged by composition with an isomorphism and its inverse. -/
theorem comp_comp_symm {H : Type*} [Monoid H] (e : F ≃* F') (χ : F' →* H) :
    (χ.comp (e : F →* F')).comp (e.symm : F' →* F) = χ :=
  MonoidHom.ext fun x => congrArg χ (e.apply_symm_apply x)

/-- Normal vectors composed with a homomorphism are normal vectors of the composed
representations. -/
theorem comp_mem_normalVectors (e : F →* F') (hQ : ∀ ρ ∈ Q', ρ.comp e ∈ Q) {χ : F' →* Circle}
    {z : F' → ℂ} (hz : z ∈ normalVectors Q' χ) : z ∘ e ∈ normalVectors Q (χ.comp e) := by
  obtain ⟨ρ, X, hρ, h0, hd, hX⟩ := hz
  exact ⟨fun t => (ρ t).comp e, X ∘ e, fun t => hQ _ (hρ t),
    congrArg (fun φ => MonoidHom.comp φ e) h0, fun γ => hd (e γ), fun γ => hX (e γ)⟩

/-- The normal vectors read through an isomorphism of groups. -/
theorem mem_normalVectors_iff_of_mulEquiv (e : F ≃* F')
    (hQ : ∀ ρ : F' →* specialUnitaryGroup (Fin 2) ℂ, ρ ∈ Q' ↔ ρ.comp (e : F →* F') ∈ Q)
    {χ : F' →* Circle} {z : F' → ℂ} :
    z ∈ normalVectors Q' χ ↔ z ∘ e ∈ normalVectors Q (χ.comp (e : F →* F')) := by
  refine ⟨comp_mem_normalVectors (e : F →* F') fun ρ => (hQ ρ).1, fun h => ?_⟩
  have h' := comp_mem_normalVectors (Q := Q') (e.symm : F' →* F)
    (fun ρ hρ => (hQ _).2 (by rwa [← comp_comp_symm e.symm ρ] at hρ)) h
  rwa [comp_comp_symm, show (z ∘ e) ∘ (e.symm : F' →* F) = z from
    funext fun x => congrArg z (e.apply_symm_apply x)] at h'

/-- Clean meetings read through an isomorphism of groups. -/
theorem meetCleanly_iff_of_mulEquiv {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂' : Set (F' →* specialUnitaryGroup (Fin 2) ℂ)} (e : F ≃* F')
    (hQ : ∀ ρ : F' →* specialUnitaryGroup (Fin 2) ℂ, ρ ∈ Q' ↔ ρ.comp (e : F →* F') ∈ Q)
    (hQ₂ : ∀ ρ : F' →* specialUnitaryGroup (Fin 2) ℂ, ρ ∈ Q₂' ↔ ρ.comp (e : F →* F') ∈ Q₂)
    (χ : F' →* Circle) :
    MeetCleanly Q' Q₂' χ ↔ MeetCleanly Q Q₂ (χ.comp (e : F →* F')) := by
  have hinj : ∀ z w : F' → ℂ, z ∘ e = w ∘ e ↔ z = w := fun z w =>
    e.surjective.injective_comp_right.eq_iff
  unfold MeetCleanly
  constructor
  · intro h
    ext z
    have hz : z = (z ∘ e.symm) ∘ e := funext fun x => congrArg z (e.symm_apply_apply x).symm
    have := Set.ext_iff.1 h (z ∘ e.symm)
    rw [Set.mem_inter_iff, mem_normalVectors_iff_of_mulEquiv e hQ,
      mem_normalVectors_iff_of_mulEquiv e hQ₂, ← hz] at this
    refine this.trans (exists_congr fun a => ?_)
    rw [← hinj, ← hz]
    rfl
  · intro h
    ext z
    rw [Set.mem_inter_iff, mem_normalVectors_iff_of_mulEquiv e hQ,
      mem_normalVectors_iff_of_mulEquiv e hQ₂]
    refine (Set.ext_iff.1 h (z ∘ e)).trans (exists_congr fun a => ?_)
    rw [← hinj]
    rfl

/-- The hermitian form is natural for homomorphisms of groups. -/
theorem hermitianForm_map (e : F →* F') (a b : Fin g → F) (χ : F' →* Circle) (z w : F' → ℂ) :
    hermitianForm (e ∘ a) (e ∘ b) χ z w =
      hermitianForm a b (χ.comp e) (z ∘ e) (w ∘ e) := by
  have h : ∀ z w : F' → ℂ, cupForm (e ∘ a) (e ∘ b) χ z w =
      cupForm a b (χ.comp e) (z ∘ e) (w ∘ e) := fun z w => by
    unfold cupForm cup
    refine Finset.sum_congr rfl fun i _ => ?_
    have hR := SU2Rep.map_commutatorProd e a b i
    simp only [Function.comp_apply, MonoidHom.comp_apply, map_mul, map_inv, hR]
    rfl
  unfold hermitianForm
  rw [h, h]

/-- A unitary frame read through an isomorphism of groups. -/
theorem isUnitaryFrame_comp_symm (e : F ≃* F') {a b : Fin g → F} {χ : F' →* Circle}
    {f : Fin g ⊕ Fin g → F → ℂ} (h : IsUnitaryFrame a b (χ.comp (e : F →* F')) f) :
    IsUnitaryFrame (e ∘ a) (e ∘ b) χ fun k => f k ∘ e.symm := by
  refine ⟨fun k γ δ => ?_, ?_⟩
  · refine (congrArg (f k) (map_mul e.symm γ δ)).trans ((h.1 k _ _).trans ?_)
    exact congrArg (fun x => f k (e.symm γ) + (χ x : ℂ) ^ 2 * f k (e.symm δ)) (e.apply_symm_apply γ)
  · rw [← h.2]
    ext k l
    refine (hermitianForm_map (e : F →* F') a b χ _ _).trans ?_
    congr 1 <;> exact funext fun x => congrArg _ (e.symm_apply_apply x)

/-- The graph of a unitary matrix read through an isomorphism of groups. -/
theorem isGraph_comp_symm (e : F ≃* F') {f : Fin g ⊕ Fin g → F → ℂ} {U : unitaryGroup (Fin g) ℂ}
    {L : Set (F → ℂ)} {L' : Set (F' → ℂ)} (hL : ∀ z, z ∈ L' ↔ z ∘ e ∈ L) (h : IsGraph f U L) :
    IsGraph (fun k => f k ∘ e.symm) U L' := by
  unfold IsGraph at h ⊢
  ext z
  rw [hL, h]
  refine exists_congr fun y => ?_
  rw [← (e.surjective.injective_comp_right (γ := ℂ)).eq_iff]
  refine Eq.congr_left (funext fun x => ?_)
  simp

/-- The relative Chern number read through an isomorphism of groups. -/
theorem isChernNumber_of_mulEquiv (e : F ≃* F') {a b : Fin g → F}
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₁' : ℝ → Set (F' →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ₁ : ∀ s (ρ : F' →* specialUnitaryGroup (Fin 2) ℂ), ρ ∈ Q₁' s ↔ ρ.comp (e : F →* F') ∈ Q₁ s)
    (hQ : ∀ ρ : F' →* specialUnitaryGroup (Fin 2) ℂ, ρ ∈ Q' ↔ ρ.comp (e : F →* F') ∈ Q)
    {v₁ v₂ : Additive F →+ ℝ} {v₁' v₂' : Additive F' →+ ℝ}
    (hv₁ : ∀ x, v₁ (Additive.ofMul x) = v₁' (Additive.ofMul (e x)))
    (hv₂ : ∀ x, v₂ (Additive.ofMul x) = v₂' (Additive.ofMul (e x)))
    {N : ℤ} (h : IsChernNumber a b Q₁ Q v₁ v₂ N) :
    IsChernNumber (e ∘ a) (e ∘ b) Q₁' Q' v₁' v₂' N := by
  obtain ⟨f, U₀, U₁, θ, hf, hQ', hU, hinv, hdet, hN⟩ := h
  have hχ : ∀ s t : ℝ, character (s • v₁ - t • v₂) =
      (character (s • v₁' - t • v₂')).comp (e : F →* F') := fun s t => by
    ext1 x
    simp [character, hv₁, hv₂]
  let f' : C(I × I, Fin g ⊕ Fin g → F' → ℂ) :=
    ⟨fun p k => f p k ∘ e.symm, by fun_prop⟩
  have hgr : ∀ {L : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
      {L' : Set (F' →* specialUnitaryGroup (Fin 2) ℂ)},
      (∀ ρ : F' →* specialUnitaryGroup (Fin 2) ℂ, ρ ∈ L' ↔ ρ.comp (e : F →* F') ∈ L) →
      ∀ (s t : I) (U : unitaryGroup (Fin g) ℂ),
        IsGraph (f (s, t)) U (normalVectors L (character ((s : ℝ) • v₁ - (t : ℝ) • v₂))) →
        IsGraph (f' (s, t)) U (normalVectors L' (character ((s : ℝ) • v₁' - (t : ℝ) • v₂'))) :=
    fun hL s t U h => isGraph_comp_symm e (fun z => mem_normalVectors_iff_of_mulEquiv e hL)
      (by rwa [← hχ])
  refine ⟨f', U₀, U₁, θ, fun s t => isUnitaryFrame_comp_symm e ?_, fun t => ⟨?_, ?_⟩,
    fun s => ⟨?_, ?_⟩, hinv, hdet, hN⟩
  · rw [← hχ]
    exact hf s t
  · exact hgr hQ 0 t 1 (hQ' t).1
  · exact hgr hQ 1 t 1 (hQ' t).2
  · exact hgr (hQ₁ _) s 0 _ (hU s).1
  · exact hgr (hQ₁ _) s 1 _ (hU s).2

open Casson.IsCassonOrientation in
/-- **The correction term** is unchanged when all data are carried along by an isomorphism of free
groups. -/
theorem isCorrectionTerm_of_mulEquiv (e : F ≃* F') {c : FreeGroupBasis (Fin (2 * g)) F}
    {c' : FreeGroupBasis (Fin (2 * g)) F'} (hc : ∀ i, c' i = e (c i))
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₁' : ℝ → Set (F' →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ₁ : ∀ s (ρ : F' →* specialUnitaryGroup (Fin 2) ℂ), ρ ∈ Q₁' s ↔ ρ.comp (e : F →* F') ∈ Q₁ s)
    (hQ : ∀ ρ : F' →* specialUnitaryGroup (Fin 2) ℂ, ρ ∈ Q' ↔ ρ.comp (e : F →* F') ∈ Q)
    {χ : F' →* Circle} {r : ℝ} (h : IsCorrectionTerm c Q₁ Q (χ.comp (e : F →* F')) r) :
    IsCorrectionTerm c' Q₁' Q' χ r := by
  obtain ⟨v₁, v₂, N, h₁, h₁', h₂, h₂', hN, hr⟩ := h
  have hchar : ∀ (v : Additive F →+ ℝ) (t : ℝ),
      (character (t • v.comp (MonoidHom.toAdditive (e.symm : F' →* F)))).comp (e : F →* F') =
        character (t • v) := fun v t => by
    ext1 x
    simp [character]
  have hinj : ∀ ψ : F' →* Circle, ψ.comp (e : F →* F') = χ.comp (e : F →* F') → ψ = χ := fun ψ h =>
    by rw [← comp_comp_symm e ψ, h, comp_comp_symm]
  have ha : evenTerms c' = e ∘ evenTerms c := funext fun i => hc _
  have hb : oddTerms c' = e ∘ oddTerms c := funext fun i => hc _
  refine ⟨v₁.comp (MonoidHom.toAdditive (e.symm : F' →* F)),
    v₂.comp (MonoidHom.toAdditive (e.symm : F' →* F)), N, fun s => ?_, hinj _ ?_, fun s => ?_,
    hinj _ ?_, ?_, ?_⟩
  · rw [hQ₁]
    have := h₁ s
    rwa [← hchar] at this
  · have := hchar v₁ 1
    rwa [one_smul, one_smul, h₁'] at this
  · rw [hQ]
    have := h₂ s
    rwa [← hchar] at this
  · have := hchar v₂ 1
    rwa [one_smul, one_smul, h₂'] at this
  · rw [ha, hb]
    exact isChernNumber_of_mulEquiv e hQ₁ hQ (fun x => by simp) (fun x => by simp) hN
  · rw [hr, ha, hb]
    simp [intersectionForm]

end ComparisonTheorems.Walker
