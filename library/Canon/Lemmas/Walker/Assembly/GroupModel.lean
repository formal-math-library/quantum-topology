/-
The corrected count of a Heegaard splitting in terms of its fundamental groups.
-/
import Canon.Lemmas.Walker.Assembly.CorrectionValues
import Canon.Lemmas.Walker.Passage.FiniteMeetings
import Canon.Lemmas.Walker.Turning.Handlebody

/-!
# The corrected intersection number in terms of classes

## Main result

* `ComparisonTheorems.Walker.isCorrectedIntersection_iff`: the corrected intersection number, with
  characters of the surface minus a disc, in terms of classes of representations of the surface
  group.
-/

open Function Matrix Set
open SU2Rep (RepSpace)
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂] {p : F →* Γ}
  {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
  {c : FreeGroupBasis (Fin (2 * g)) F} {x₁ : FreeGroupBasis (Fin g) G₁}
  {x₂ : FreeGroupBasis (Fin g) G₂}

/-- If the matrix of the handlebodies on the homology is invertible over the rational numbers, then
they have finitely many common abelian representations up to conjugation. -/
theorem finite_setOf_abelianRep_mem_extendableReps (hΦ : IsStratifiedIsotopy Φ)
    (hp : Surjective p) (h₁ : Surjective j₁) (h₂ : Surjective j₂)
    (hdet : (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det ≠ 0) :
    {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂}.Finite :=
  Set.Finite.of_finite_image
    (setOf_abelianRep_mem_eq (j₁ := j₁) (j₂ := j₂) hΦ hp ▸
      finite_setOf_abelianRep_mem hΦ 1 hp h₁ h₂ hdet)
    fun _ _ _ _ h => (MonoidHom.cancel_right hp).1 h

/-- **The corrected intersection number** in terms of the classes of representations of the surface
group: the sum of the correction terms `I` of the common abelian classes of the two handlebodies
minus the intersection number of the irreducible ones. -/
theorem isCorrectedIntersection_iff [SU2Rep.HasTraceCharts G₁ (3 * g - 3)]
    [SU2Rep.HasTraceCharts G₂ (3 * g - 3)] [SU2Rep.HasTraceCharts Γ (6 * g - 6)]
    (hΦ : IsStratifiedIsotopy Φ)
    (hpc : SU2Rep.IsStandardGenerators (p ∘ evenTerms c) (p ∘ oddTerms c)) (hp : Surjective p)
    (h₁ : Surjective j₁) (h₂ : Surjective j₂)
    (hdet : (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det ≠ 0) {w : ℝ} :
    IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w ↔
      ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus G₁))
        (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (SU2Rep.irreducibleLocus G₂))
        (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (SU2Rep.irreducibleLocus Γ))
        (r₁ : SU2Rep.irreducibleLocus G₁ → SU2Rep.irreducibleLocus Γ)
        (r₂ : SU2Rep.irreducibleLocus G₂ → SU2Rep.irreducibleLocus Γ) (I : RepSpace Γ → ℝ),
        IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁ ∧
        IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂ ∧
        IsSymplecticOrientation (p ∘ evenTerms c) (p ∘ oddTerms c) oS ∧
        IsMovedRestriction j₁ (Φ 1) r₁ ∧ IsMovedRestriction j₂ id r₂ ∧
        Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂ ∧
        (∀ χ, abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂ →
          MeetCleanly (Φ 1 '' extendableReps j₁) (extendableReps j₂) χ ∧
            correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) =
              {I (RepSpace.mk (abelianRep χ))}) ∧
        w = (∑ᶠ x ∈ (fun χ => RepSpace.mk (abelianRep χ)) ''
            {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂}, I x) -
          Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
  have hR : p (SU2Rep.commutatorProd (evenTerms c) (oddTerms c) g) = 1 :=
    (SU2Rep.map_commutatorProd _ _ _ _).trans hpc.commutatorProd_eq_one
  have hclean (χ : Γ →* Circle) : MeetCleanly (movedRestrictions p j₁ (Φ 1))
      (movedRestrictions p j₂ id) (χ.comp p) ↔
        MeetCleanly (Φ 1 '' extendableReps j₁) (extendableReps j₂) χ := by
    rw [← image_comp_image_extendableReps, ← image_comp_extendableReps, meetCleanly_comp_iff hp]
  have hval {χ : Γ →* Circle} {r : ℝ} : correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) =
      {r} ↔ IsCorrectionTerm c (fun s => movedRestrictions p j₁ (Φ s)) (movedRestrictions p j₂ id)
        (χ.comp p) r :=
    (correctionValues_eq_singleton_iff hΦ hp h₁ h₂ x₁ x₂).trans ⟨fun h => (h r).2 rfl, fun h _ =>
      ⟨fun h' => h'.unique hΦ hp hR h₁ h₂ x₁ x₂ h, fun h' => h'.symm ▸ h⟩⟩
  have hzero {χ : Γ →* Circle} {r : ℝ} (hr : correctionValues c p j₁ j₂ Φ
      (RepSpace.mk (abelianRep χ)) = {r}) (hχ : χ ^ 2 = 1) : r = 0 :=
    (hval.1 hr).eq_zero_of_sq_eq_one hΦ hp hR h₁ h₂ x₁ x₂ (congrArg (·.comp p) hχ)
  have hB := finite_setOf_abelianRep_mem_extendableReps hΦ hp h₁ h₂ hdet
  have hsum {I₀ : (F →* Circle) → ℝ} {I : RepSpace Γ → ℝ}
      (hI : ∀ χ, abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂ →
        I₀ (χ.comp p) = I (RepSpace.mk (abelianRep χ)) ∧
          correctionValues c p j₁ j₂ Φ (RepSpace.mk (abelianRep χ)) =
            {I (RepSpace.mk (abelianRep χ))}) :
      (∑ᶠ χ ∈ {χ | abelianRep χ ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id},
        I₀ χ) / 2 = ∑ᶠ x ∈ (fun χ => RepSpace.mk (abelianRep χ)) ''
          {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂}, I x := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hB.image _)]
    exact finsum_div_two_eq_sum_of_finite hΦ hp hB (by simp) fun χ hχ =>
      ⟨(hI χ hχ).1, hzero (hI χ hχ).2⟩
  refine exists_congr fun o₁ => exists_congr fun o₂ => exists_congr fun oS => exists_congr fun r₁ =>
    exists_congr fun r₂ => ?_
  constructor
  · rintro ⟨I₀, ho₁, ho₂, hoS, hr₁, hr₂, ht, hI₀, rfl⟩
    have hI (χ : Γ →* Circle) (hχ : abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂) :=
      hI₀ (χ.comp p) ((abelianRep_comp_mem_iff hΦ hp).2 hχ)
    obtain ⟨I, hII⟩ := exists_forall_correctionValues_eq hΦ hp h₁ h₂ x₁ x₂
      (A := {χ | abelianRep χ ∈ extendableReps j₁ ∩ extendableReps j₂}) fun χ hχ =>
        (correctionValues_eq_singleton_iff hΦ hp h₁ h₂ x₁ x₂).1 (hval.2 (hI χ hχ).2)
    exact ⟨I, ho₁, ho₂, hoS, hr₁, hr₂, ht, fun χ hχ => ⟨(hclean χ).1 (hI χ hχ).1, (hII χ hχ).2⟩,
      congrArg (· - _) (hsum hII)⟩
  · rintro ⟨I, ho₁, ho₂, hoS, hr₁, hr₂, ht, hI, rfl⟩
    have hinj : Injective fun χ : Γ →* Circle => χ.comp p := fun χ ψ h =>
      (MonoidHom.cancel_right hp).1 h
    have hI₀ (χ : Γ →* Circle) := hinj.extend_apply
      (fun χ => I (RepSpace.mk (abelianRep χ))) (fun _ => 0) χ
    refine ⟨_, ho₁, ho₂, hoS, hr₁, hr₂, ht, fun χ hχ => ?_, congrArg (· - _)
      (hsum fun χ hχ => ⟨hI₀ χ, (hI χ hχ).2⟩).symm⟩
    obtain ⟨χ, h, rfl⟩ := (setOf_abelianRep_mem_eq hΦ hp).subset hχ
    exact ⟨(hclean χ).2 (hI χ h).1, (hI₀ χ).symm ▸ hval.1 (hI χ h).2⟩

end ComparisonTheorems.Walker
