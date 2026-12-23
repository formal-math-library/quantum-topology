/-
Isotopies of the irreducible classes lift to stratified isotopies of the representations.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.Isotopy.Lift
import Canon.Bridge.Proofs.Casson.Heegaard.LocusQuotient
import Canon.Lemmas.Walker.Perturbation.Near
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Lifting isotopies of the irreducible locus

A compactly supported isotopy of the irreducible locus of a surface group ends in a map that is
induced by an isotopy of the irreducible representations.  This isotopy fixes all representations
outside a compact set, so it extends by the identity to the reducible representations.

## Main results

* `ComparisonTheorems.Walker.exists_isStratifiedIsotopy_lift`: the lift, fixing all representations near
  the reducible ones.
-/

noncomputable section

open Function Matrix Set Topology
open scoped ContDiff Manifold

namespace ComparisonTheorems.Walker

open Canon.CassonHeegaard (IsEquivariantIsotopy SUTwoTuple conjugate entries surfaceRepresentations)
open Casson.HeegaardLocus
open Casson.HeegaardSign (letterTuple letters)
open SU2Rep (IsStandardGenerators irreducibleLocus)

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- A representation of a surface group is determined by the values on the letters. -/
theorem eq_of_letterTuple_eq (hab : IsStandardGenerators a b)
    {ρ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ} (h : letterTuple a b ρ = letterTuple a b σ) :
    ρ = σ :=
  hom_ext_of_surjective (surjective_lift_letters hab) fun k => congrFun h k

/-- Irreducible representations have their tuples of values in `surfaceRepresentations`. -/
theorem letterTuple_mem_iff (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    letterTuple a b ρ ∈ surfaceRepresentations g ↔ SU2Rep.IsIrreducible ρ := by
  rw [← isIrreducibleValues_letters_iff hab]
  refine ⟨fun ⟨σ, hσ, h⟩ => ?_, fun h => ⟨ρ, fun _ => rfl, h⟩⟩
  rwa [← eq_of_letterTuple_eq hab (funext hσ)]

/-- The values of a reducible representation commute, those of an irreducible one do not. -/
theorem isIrreducible_iff_letters (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    SU2Rep.IsIrreducible ρ ↔ ∃ k l, ρ (letters a b k) * ρ (letters a b l) ≠
      ρ (letters a b l) * ρ (letters a b k) := by
  refine (SU2Rep.forall_invariant_iff_exists_not_commute ρ).trans ⟨?_, fun ⟨k, l, h⟩ => ⟨_, _, h⟩⟩
  rintro ⟨γ, δ, h⟩
  by_contra hc
  push Not at hc
  obtain ⟨v, rfl⟩ := surjective_lift_letters hab γ
  obtain ⟨w, rfl⟩ := surjective_lift_letters hab δ
  refine h (SU2Rep.commute_map_freeGroup (ρ.comp (FreeGroup.lift (letters a b))) _ (fun l => ?_) w)
  refine (SU2Rep.commute_map_freeGroup (ρ.comp (FreeGroup.lift (letters a b))) _ (fun k => ?_)
    v).symm
  simpa using hc l k

/-- **Extension to the reducible representations**: an isotopy of the irreducible representations,
as tuples, with compact support is part of a stratified isotopy that fixes all other
representations. -/
theorem exists_isStratifiedIsotopy_of_tuples (hab : IsStandardGenerators a b)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsEquivariantIsotopy Φ) :
    ∃ Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ), IsStratifiedIsotopy Ψ ∧
      (∀ t ρ, SU2Rep.IsIrreducible ρ → letterTuple a b (Ψ t ρ) = Φ t (letterTuple a b ρ)) ∧
      ∃ C ⊆ surfaceRepresentations g, IsCompact C ∧
        ∀ t ρ, letterTuple a b ρ ∉ C → Ψ t ρ = ρ := by
  obtain ⟨F, G, hF, hG, hFG⟩ := hΦ.smooth
  obtain ⟨C, hCs, hC, hfix⟩ := hΦ.compactSupport
  have hex : ∀ t ρ, ∃ σ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      (SU2Rep.IsIrreducible ρ → letterTuple a b σ = Φ t (letterTuple a b ρ)) ∧
        (¬SU2Rep.IsIrreducible ρ → σ = ρ) := by
    intro t ρ
    by_cases hρ : SU2Rep.IsIrreducible ρ
    · obtain ⟨σ, hσ, -⟩ := (isIrreducibleValues_letters_iff hab _).2
        ((hΦ.bijOn t).mapsTo ((letterTuple_mem_iff hab ρ).2 hρ))
      exact ⟨σ, fun _ => funext hσ, fun h => absurd hρ h⟩
    · exact ⟨ρ, fun h => absurd h hρ, fun _ => rfl⟩
  choose σ hσ hσ' using hex
  have hirr : ∀ t ρ, SU2Rep.IsIrreducible (σ t ρ) ↔ SU2Rep.IsIrreducible ρ := by
    intro t ρ
    by_cases hρ : SU2Rep.IsIrreducible ρ
    · refine iff_of_true ((letterTuple_mem_iff hab _).1 ?_) hρ
      rw [hσ t ρ hρ]
      exact (hΦ.bijOn t).mapsTo ((letterTuple_mem_iff hab ρ).2 hρ)
    · rw [hσ' t ρ hρ]
  have hbij : ∀ t, Bijective (σ t) := by
    refine fun t => ⟨fun ρ τ h => ?_, fun τ => ?_⟩
    · by_cases hρ : SU2Rep.IsIrreducible ρ
      · have hτ : SU2Rep.IsIrreducible τ := (hirr t τ).1 (h ▸ (hirr t ρ).2 hρ)
        refine eq_of_letterTuple_eq hab ((hΦ.bijOn t).injOn ((letterTuple_mem_iff hab ρ).2 hρ)
          ((letterTuple_mem_iff hab τ).2 hτ) ?_)
        rw [← hσ t ρ hρ, ← hσ t τ hτ, h]
      · have hτ : ¬SU2Rep.IsIrreducible τ := fun hτ => hρ ((hirr t ρ).1 (h ▸ (hirr t τ).2 hτ))
        rw [← hσ' t ρ hρ, ← hσ' t τ hτ, h]
    · by_cases hτ : SU2Rep.IsIrreducible τ
      · obtain ⟨x, hx, hxτ⟩ := (hΦ.bijOn t).surjOn ((letterTuple_mem_iff hab τ).2 hτ)
        obtain ⟨ρ, hρx, hρ⟩ := (isIrreducibleValues_letters_iff hab x).2 hx
        refine ⟨ρ, eq_of_letterTuple_eq hab ?_⟩
        rw [hσ t ρ hρ, ← hxτ]
        exact congrArg (Φ t) (funext hρx)
      · exact ⟨τ, hσ' t τ hτ⟩
  have hoff : ∀ t ρ, letterTuple a b ρ ∉ C → σ t ρ = ρ := by
    intro t ρ hρC
    by_cases hρ : SU2Rep.IsIrreducible ρ
    · refine eq_of_letterTuple_eq hab ?_
      rw [hσ t ρ hρ, hfix t _ ((letterTuple_mem_iff hab ρ).2 hρ) hρC]
    · exact hσ' t ρ hρ
  -- a function which is `1` on the compact set and `0` at the reducible representations
  have hs : IsClosed {e : Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ |
      ∀ k l, Matrix.of (e k) * Matrix.of (e l) = Matrix.of (e l) * Matrix.of (e k)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_eq (by fun_prop) (by fun_prop)
  have hd : Disjoint {e : Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ |
      ∀ k l, Matrix.of (e k) * Matrix.of (e l) = Matrix.of (e l) * Matrix.of (e k)}
        (entries '' C) := by
    refine disjoint_left.2 ?_
    rintro _ he ⟨x, hx, rfl⟩
    obtain ⟨ρ, hρx, hρ⟩ := (isIrreducibleValues_letters_iff hab x).2 (hCs hx)
    obtain ⟨k, l, hkl⟩ := (isIrreducible_iff_letters hab ρ).1 hρ
    rw [hρx, hρx] at hkl
    exact hkl (Subtype.ext (he k l))
  obtain ⟨κ, hκ0, hκ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) hs
    (hC.image Casson.HeegaardLift.continuous_tupleEntries).isClosed hd
  have hκ : ContDiff ℝ ∞ κ := κ.contMDiff.contDiff
  have hred : ∀ ρ, ¬SU2Rep.IsIrreducible ρ → κ (entries (letterTuple a b ρ)) = 0 := by
    refine fun ρ hρ => hκ0 fun k l => ?_
    rw [isIrreducible_iff_letters hab] at hρ
    push Not at hρ
    exact congrArg Subtype.val (hρ k l)
  -- the family and its inverse on the letters
  have hsm : ∀ (φ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (K : ℝ → (Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ) → Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ (uncurry K) →
      (∀ t ρ, ¬SU2Rep.IsIrreducible ρ → φ t ρ = ρ) →
      (∀ t ρ, SU2Rep.IsIrreducible ρ →
        K t (entries (letterTuple a b ρ)) = entries (letterTuple a b (φ t ρ))) →
      (∀ t ρ, letterTuple a b ρ ∉ C → φ t ρ = ρ) → IsSmoothFamily φ := by
    intro φ K hK h0 h1 h2
    refine (isSmoothFamily_iff_of_surjective (surjective_lift_letters hab)).2
      ⟨fun z => z.2 + κ z.2 • (K z.1 z.2 - z.2), ?_, fun t ρ => ?_⟩
    · exact contDiff_snd.add ((hκ.comp contDiff_snd).smul (hK.sub contDiff_snd))
    · show entries (letterTuple a b ρ) + κ (entries (letterTuple a b ρ)) •
        (K t (entries (letterTuple a b ρ)) - entries (letterTuple a b ρ)) =
          entries (letterTuple a b (φ t ρ))
      by_cases hρ : SU2Rep.IsIrreducible ρ
      · rw [h1 t ρ hρ]
        by_cases hC : letterTuple a b ρ ∈ C
        · rw [show κ (entries (letterTuple a b ρ)) = 1 from hκ1 (mem_image_of_mem _ hC), one_smul,
            add_sub_cancel]
        · rw [h2 t ρ hC, sub_self, smul_zero, add_zero]
      · rw [hred ρ hρ, zero_smul, add_zero, h0 t ρ hρ]
  let Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) := fun t =>
    Equiv.ofBijective (σ t) (hbij t)
  have hΨ : ∀ t ρ, Ψ t ρ = σ t ρ := fun _ _ => rfl
  refine ⟨Ψ, ⟨?_, ?_, ?_, ?_, fun t ρ => hσ' t ρ⟩, hσ, C, hCs, hC, hoff⟩
  · ext1 ρ
    by_cases hρ : SU2Rep.IsIrreducible ρ
    · refine eq_of_letterTuple_eq hab ?_
      rw [hΨ, hσ 0 ρ hρ, hΦ.zero _ ((letterTuple_mem_iff hab ρ).2 hρ)]
      rfl
    · exact hσ' 0 ρ hρ
  · refine hsm _ F hF (fun t ρ => hσ' t ρ) (fun t ρ hρ => ?_) hoff
    rw [(hFG t _ ((letterTuple_mem_iff hab ρ).2 hρ)).1, ← hσ t ρ hρ]
    rfl
  · refine hsm _ G hG (fun t ρ hρ => ?_) (fun t ρ hρ => ?_) fun t ρ hρ => ?_
    · exact (Ψ t).symm_apply_eq.2 (hσ' t ρ hρ).symm
    · obtain ⟨τ, rfl⟩ := (Ψ t).surjective ρ
      have hτ : SU2Rep.IsIrreducible τ := (hirr t τ).1 hρ
      rw [Equiv.symm_apply_apply, hΨ, hσ t τ hτ]
      exact (hFG t _ ((letterTuple_mem_iff hab τ).2 hτ)).2
    · exact (Ψ t).symm_apply_eq.2 (hoff t ρ hρ).symm
  · intro t k ρ
    have hk : SU2Rep.IsIrreducible (SU2Rep.conj k ρ) ↔ SU2Rep.IsIrreducible ρ := by
      have h : SU2Rep.RepSpace.mk (SU2Rep.conj k ρ) = SU2Rep.RepSpace.mk ρ :=
        (Quotient.sound (s := SU2Rep.conjSetoid Γ) ⟨k, rfl⟩).symm
      rw [← SU2Rep.mk_mem_irreducibleLocus_iff, ← SU2Rep.mk_mem_irreducibleLocus_iff, h]
    by_cases hρ : SU2Rep.IsIrreducible ρ
    · refine eq_of_letterTuple_eq hab ((hσ t _ (hk.2 hρ)).trans ?_)
      refine (hΦ.map_conjugate t _ ((letterTuple_mem_iff hab ρ).2 hρ) k).trans ?_
      exact congrArg (conjugate k) (hσ t ρ hρ).symm
    · exact (hσ' t _ fun h => hρ (hk.1 h)).trans (congrArg (SU2Rep.conj k) (hσ' t ρ hρ).symm)

/-- **Lifting isotopies**: the end of a compactly supported isotopy of the irreducible classes is
induced by the end of a stratified isotopy, which fixes all representations near the reducible
ones. -/
theorem exists_isStratifiedIsotopy_lift (hab : IsStandardGenerators a b)
    [SU2Rep.HasTraceCharts Γ (6 * g - 6)]
    {ψ : ℝ → irreducibleLocus Γ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ irreducibleLocus Γ}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ) :
    ∃ Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ), IsStratifiedIsotopy Ψ ∧
      (∀ ρ (hρ : SU2Rep.RepSpace.mk ρ ∈ irreducibleLocus Γ),
        SU2Rep.RepSpace.mk (Ψ 1 ρ) = ψ 1 ⟨SU2Rep.RepSpace.mk ρ, hρ⟩) ∧ FixesNearReducible Ψ := by
  obtain ⟨Φ, hΦ, hΦq⟩ := (isClassMap_surfaceClass hab).exists_isEquivariantIsotopy_lift hψ
  obtain ⟨Ψ, hΨ, hΨΦ, C, hCs, hC, hfix⟩ := exists_isStratifiedIsotopy_of_tuples hab hΦ
  refine ⟨Ψ, hΨ, fun ρ hρ => ?_, {ρ | letterTuple a b ρ ∉ C}, ?_, fun ρ hρ hm => ?_, hfix⟩
  · have hirr := SU2Rep.mk_mem_irreducibleLocus_iff.1 hρ
    obtain ⟨hm, h⟩ := hΦq ⟨_, (letterTuple_mem_iff hab ρ).2 hirr⟩
    rw [surfaceClass_eq hab hρ ⟨_, (letterTuple_mem_iff hab ρ).2 hirr⟩ fun k => rfl] at h
    have hirr' : SU2Rep.RepSpace.mk (Ψ 1 ρ) ∈ irreducibleLocus Γ :=
      SU2Rep.mk_mem_irreducibleLocus_iff.2
        ((letterTuple_mem_iff hab _).1 ((hΨΦ 1 ρ hirr).symm ▸ hm))
    rw [← h, surfaceClass_eq hab hirr' ⟨_, hm⟩ fun k => congrFun (hΨΦ 1 ρ hirr) k]
  · let _ := SU2Rep.homTopology Γ
    have hc : Continuous fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ => letterTuple a b ρ :=
      continuous_pi fun k => SU2Rep.continuous_hom_apply (letters a b k)
    exact hC.isClosed.isOpen_compl.preimage hc
  · exact hρ ((letterTuple_mem_iff hab ρ).1 (hCs hm))

end ComparisonTheorems.Walker

end
