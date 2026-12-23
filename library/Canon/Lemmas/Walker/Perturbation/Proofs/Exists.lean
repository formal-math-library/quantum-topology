/-
Existence of corrected intersection numbers.
-/
import Canon.Lemmas.Walker.Assembly.WordValue
import Canon.Lemmas.Walker.Frames.Existence
import Canon.Lemmas.Walker.Passage.Homology
import Canon.Lemmas.Walker.Perturbation.CentralCharacter
import Canon.Lemmas.Walker.Perturbation.Proofs.Value

/-!
# Existence of corrected intersection numbers

Two homomorphisms from a surface group onto free groups of rank `g`, as from a Heegaard splitting,
have a corrected intersection number if the determinant of the homology matrix is not `0`.  Twists
along finitely many curves make the two sets of representations meet cleanly at the common abelian
ones, and a second isotopy makes them transverse at the irreducible ones.

## Main results

* `ComparisonTheorems.Walker.exists_isStratifiedIsotopy_isCorrectedIntersection`
* `ComparisonTheorems.Walker.WordPair.exists_isValue`
-/

open Function Matrix Set
open SU2Rep hiding IsIrreducible
open scoped ContDiff Manifold

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- **A corrected intersection number exists**, if the determinant of the homology matrix is not
`0`. -/
theorem exists_isStratifiedIsotopy_isCorrectedIntersection [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (hpc : IsStandardGenerators (fun i => p (evenTerms c i)) fun i => p (oddTerms c i))
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (h : (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det ≠ 0) :
    ∃ Φ w, IsStratifiedIsotopy Φ ∧ IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w := by
  obtain ⟨hp, -⟩ := surjective_and_ker_eq_of_isStandardGenerators c p hpc
  have hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0 := fun f₁ f₂ hf =>
    eq_zero_of_det_homologyMatrix_ne_zero h fun γ => hf (p γ)
  set Q₁ := range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁
  set Q₂ := range fun σ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₂
  -- the common characters, as characters of the surface group
  have hA := (finite_setOf_abelianRep_mem .one 0 hp hj₁ hj₂ h).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := hA.exists_equiv_fin
  have hχ : ∀ k, ∃ χ : Γ →* Circle, (e.symm k).1 = χ.comp p ∧ abelianRep χ ∈ Q₁ ∧
      abelianRep χ ∈ Q₂ := fun k => by
    obtain ⟨χ₁, h1⟩ := exists_comp_eq_of_abelianRep_mem hp hj₁ (e.symm k).2.1
    obtain ⟨τ, hτ⟩ := (e.symm k).2.2
    refine ⟨χ₁.comp j₁, h1, ⟨abelianRep χ₁, rfl⟩, τ, (MonoidHom.cancel_right hp).1 ?_⟩
    exact hτ.trans (congrArg abelianRep h1)
  choose χ hχ hχ₁ hχ₂ using hχ
  -- twists that make the meetings clean
  obtain ⟨m, T, -, hT⟩ := exists_handleCurve_detecting hpc
  obtain ⟨s, -, hs⟩ := hT.exists_meetCleanly (Q₁ := fun _ => Q₁) (Q₂ := fun _ => Q₂) (χ := χ)
    (fun k => isRegularAt_range x₁ hj₁ (hχ₁ k)) (fun k => isRegularAt_range x₂ hj₂ (hχ₂ k))
    (fun k hk => meetCleanly_of_sq_eq_one x₁ x₂ hj₁ hj₂ hj hk (hχ₁ k) (hχ₂ k))
    (S := fun _ => univ) fun _ => infinite_univ
  set Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) := fun t =>
    twistProd T fun j => t * s j with hΦT
  have hΦ : IsStratifiedIsotopy Φ := isStratifiedIsotopy_twistProd T s
  have hΦ1 : movedRestrictions p j₁ (Φ 1) = (fun ρ => ρ.comp p) '' (twistProd T s '' Q₁) := by
    simp only [hΦT, one_mul, Q₁, ← range_comp]
    rfl
  have hQ₂ : movedRestrictions p j₂ id = (fun ρ => ρ.comp p) '' Q₂ := by
    rw [← range_comp]
    rfl
  have hclean : ∀ η : F →* Circle,
      abelianRep η ∈ movedRestrictions p j₁ (Φ 1) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ 1)) (movedRestrictions p j₂ id) η := by
    rintro η ⟨h1, h2⟩
    rw [← mul_one (Φ 1), abelianRep_mem_movedRestrictions_mul_iff hp fun ρ => hΦ.map_reducible 1]
      at h1
    have h3 := (meetCleanly_comp_iff hp).2 (hs (e ⟨η, h1, h2⟩))
    rwa [← hχ, e.symm_apply_apply, ← hΦ1, ← hQ₂] at h3
  -- the correction terms
  have hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1 := by
    rw [← hpc.commutatorProd_eq_one, map_commutatorProd]
  choose! I hI using fun η => exists_isCorrectionTerm hΦ c hp hR hj₁ hj₂ x₁ x₂ (s := 1) (χ := η)
  -- the orientations and the maps of classes
  obtain ⟨o₁, ho₁⟩ := Casson.exists_isPresentationOrientation x₁
  obtain ⟨o₂, ho₂⟩ := Casson.exists_isPresentationOrientation x₂
  obtain ⟨oS, hoS⟩ := Casson.exists_isSymplecticOrientation hpc
  obtain ⟨R₁, hR₁, -⟩ := hΦ.exists_isMovedRestriction (m := 3 * g - 3) (n := 6 * g - 6) hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  obtain ⟨R₂, hR₂, -⟩ := IsStratifiedIsotopy.one.exists_isMovedRestriction (m := 3 * g - 3)
    (n := 6 * g - 6) hj₂ (hasTangentCharts_of_freeGroupBasis x₂)
  obtain ⟨Ψ, hΨ, -, hw⟩ := exists_isCorrectedIntersection (ι := Unit) (c := c) hp hj₁
    (fun _ => hj₂) ho₁ (fun _ => ho₂) hoS hΦ (hR₁ 1) (fun _ => hR₂ 0)
    (fun _ => isCompact_meetings_of_meetCleanly hΦ c x₁ x₂ hp hj₁ hj₂ hj hclean (hR₁ 1) (hR₂ 0))
    (I := fun _ => I) fun _ η hη => ⟨hclean η hη, hI η hη⟩
  exact ⟨_, _, hΨ.mul hΦ, hw ()⟩

/-- **A pair of families of words has a corrected intersection number**, if the determinant of the
map of the first homology groups is positive. -/
theorem WordPair.exists_isValue {W : WordPair g} (hW : 0 < W.det) : ∃ w, W.IsValue w := by
  have hu : Surjective (wordHom W.u W.hu) := fun y =>
    let ⟨x, hx⟩ := W.su y
    ⟨PresentedGroup.mk _ x, hx⟩
  have hv : Surjective (wordHom W.v W.hv) := fun y =>
    let ⟨x, hx⟩ := W.sv y
    ⟨PresentedGroup.mk _ x, hx⟩
  obtain ⟨Φ, w, hΦ, h⟩ := exists_isStratifiedIsotopy_isCorrectedIntersection
    (c := FreeGroupBasis.ofFreeGroup (Fin (2 * g))) (p := PresentedGroup.mk {boundaryWord g})
    (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroupBasis.ofFreeGroup (Fin g))
    (isStandardGenerators_surfaceGroup g) hu hv hW.ne'
  exact ⟨w, Φ, hΦ, h⟩

end ComparisonTheorems.Walker
