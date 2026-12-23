/-
The corrected intersection number at an end of the sweep.
-/
import Canon.Lemmas.Walker.Exchange.DiffeomorphNumber
import Canon.Lemmas.Walker.Perturbation.Proofs.Exists
import Canon.Lemmas.Walker.Sweep.Central

/-!
# The value at an end of the sweep

At an end of the sweep the second handlebody is moved by a central character, which comes from the
first one.  So the moved isotopy gives a corrected intersection number of the two handlebodies, with
the intersection number at the end of the sweep.

## Main results

* `ComparisonTheorems.Walker.exists_isCorrectionTerm_centralMul`: the correction terms exist.
* `ComparisonTheorems.Walker.exists_isCorrectedIntersection_centralMul`
-/

open Function Matrix Module Set
open SU2Rep hiding IsIrreducible
open scoped ContDiff Manifold

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- **The value at an end of the sweep.**  Let `f` be the map of representations of the second
handlebody, followed by the multiplication with a character `ε` with values `1` and `-1` that comes
from the first one.  If the first handlebody, moved by the isotopy `Φ`, meets the values of `f`
cleanly, then their irreducible classes meet in a compact set, and a corrected intersection number
of the two handlebodies is given by their intersection number and by the correction terms of the
isotopy, read through `ε`. -/
theorem exists_isCorrectedIntersection_centralMul [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} (hp : Surjective p)
    {j₁ : Γ →* G₁} (hj₁ : Surjective j₁) {j₂ : Γ →* G₂} (hj₂ : Surjective j₂)
    (hj : ∀ (f₁ : Additive G₁ →+ ℝ) (f₂ : Additive G₂ →+ ℝ),
      (∀ γ, f₁ (Additive.ofMul (j₁ γ)) = f₂ (Additive.ofMul (j₂ γ))) → f₁ = 0)
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation (fun i => p (evenTerms c i)) (fun i => p (oddTerms c i)) oS)
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {η₁ : G₁ →* Circle} (hη₁ : η₁ ^ 2 = 1) {η₂ : G₂ →* Circle} (hη₂ : η₂ ^ 2 = 1)
    (hε : η₁.comp j₁ ^ 2 = 1) (hε' : (η₁.comp j₁).comp p ^ 2 = 1)
    {f : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ τ, f τ = centralMul hε ((centralMul hη₂ τ).comp j₂))
    (hclean : ∀ χ : Γ →* Circle,
      abelianRep χ ∈ range (fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) →
        abelianRep χ ∈ range f → MeetCleanly (Φ 1 ''
          range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) (range f) χ)
    {r : irreducibleLocus G₁ → irreducibleLocus Γ} (hr : IsMovedRestriction j₁ (Φ 1) r)
    {v : irreducibleLocus G₂ → irreducibleLocus Γ}
    (hv : ∀ τ (hτ : RepSpace.mk τ ∈ irreducibleLocus G₂),
      (v ⟨RepSpace.mk τ, hτ⟩).1 = RepSpace.mk (f τ)) :
    IsCompact {q : irreducibleLocus G₁ × irreducibleLocus G₂ | r q.1 = v q.2} ∧
      ∀ I : (F →* Circle) → ℝ, (∀ χ : F →* Circle,
        abelianRep χ ∈ movedRestrictions p j₁ id ∩ movedRestrictions p j₂ id →
          IsCorrectionTerm c (fun s => centralMul hε' '' movedRestrictions p j₁ (Φ s))
            (movedRestrictions p j₂ id) χ (I χ)) →
        ∃ Ψ, IsStratifiedIsotopy Ψ ∧ IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Ψ
          ((∑ᶠ χ ∈ {χ | abelianRep χ ∈ movedRestrictions p j₁ id ∩ movedRestrictions p j₂ id},
            I χ) / 2 - compactIntersectionNumber o₁ o₂ oS r v) := by
  have := t2Space_repSpace (Γ := Γ)
  have := t2Space_repSpace (Γ := G₁)
  have := t2Space_repSpace (Γ := G₂)
  have hΦ' := hΦ.centralTwist hε
  set Φ' : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) := fun t =>
    centralTwist hε * Φ t * centralTwist hε
  obtain ⟨R₁, hR₁, -⟩ := hΦ'.exists_isMovedRestriction (m := 3 * g - 3) (n := 6 * g - 6) hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  obtain ⟨R₂, hR₂, -⟩ := IsStratifiedIsotopy.one.exists_isMovedRestriction (m := 3 * g - 3)
    (n := 6 * g - 6) hj₂ (hasTangentCharts_of_freeGroupBasis x₂)
  have hA : ∀ χ : F →* Circle, abelianRep χ ∈ movedRestrictions p j₁ (Φ' 1) ↔
      abelianRep χ ∈ movedRestrictions p j₁ id := fun χ => by
    rw [← mul_one (Φ' 1), abelianRep_mem_movedRestrictions_mul_iff hp fun ρ => hΦ'.map_reducible 1]
    rfl
  have hmoved : ∀ s, movedRestrictions p j₁ (Φ' s) =
      centralMul hε' '' movedRestrictions p j₁ (Φ s) := fun s =>
    movedRestrictions_centralMul p j₁ hη₁ hε hε' (Φ s)
  -- the twisted isotopy makes the meetings clean
  have hclean' : ∀ χ : F →* Circle,
      abelianRep χ ∈ movedRestrictions p j₁ (Φ' 1) ∩ movedRestrictions p j₂ id →
        MeetCleanly (movedRestrictions p j₁ (Φ' 1)) (movedRestrictions p j₂ id) χ := by
    rintro χ ⟨h1, h2⟩
    obtain ⟨χ₁, rfl⟩ := exists_comp_eq_of_abelianRep_mem hp hj₁ ((hA χ).1 h1)
    obtain ⟨χ₂, h3⟩ := exists_comp_eq_of_abelianRep_mem hp hj₂ h2
    replace h3 : χ₁.comp j₁ = χ₂.comp j₂ := (MonoidHom.cancel_right hp).1 h3
    have h4 := hclean (η₁.comp j₁ * χ₁.comp j₁) ⟨abelianRep (η₁ * χ₁), rfl⟩
      ⟨centralMul hη₂ (abelianRep χ₂), by
        rw [hf, centralMul_centralMul, h3, ← centralMul_abelianRep hε]; rfl⟩
    have h5 : range f = centralMul hε ''
        range fun τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ => τ.comp j₂ := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨τ, rfl⟩
        exact ⟨_, ⟨centralMul hη₂ τ, rfl⟩, (hf τ).symm⟩
      · rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
        exact ⟨centralMul hη₂ τ, by rw [hf, centralMul_centralMul]⟩
    have h6 : (Φ 1 '' range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j₁) =
        centralMul hε '' (Φ' 1 '' range fun σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ =>
          σ.comp j₁) := by
      have h7 : ∀ σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ,
          centralMul hε (Φ' 1 (σ.comp j₁)) = Φ 1 ((centralMul hη₁ σ).comp j₁) := fun σ =>
        centralMul_centralMul hε _
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨_, ⟨σ, rfl⟩, rfl⟩
        exact ⟨_, ⟨_, ⟨centralMul hη₁ σ, rfl⟩, rfl⟩, by rw [h7, centralMul_centralMul]⟩
      · rintro _ ⟨_, ⟨_, ⟨σ, rfl⟩, rfl⟩, rfl⟩
        exact ⟨_, ⟨centralMul hη₁ σ, rfl⟩, (h7 σ).symm⟩
    rw [h5, h6, meetCleanly_centralMul_iff] at h4
    have h7 := (meetCleanly_comp_iff hp).2 h4
    simp only [← range_comp] at h7
    exact h7
  have hc' := isCompact_meetings_of_meetCleanly hΦ' c x₁ x₂ hp hj₁ hj₂ hj hclean' (hR₁ 1) (hR₂ 0)
  -- the diffeomorphisms
  obtain ⟨T, hT⟩ := exists_central_diffeomorph hoS.choose.hasTangentCharts hε
  obtain ⟨S₁, hS₁⟩ := exists_central_diffeomorph (hasTangentCharts_of_freeGroupBasis x₁) hη₁
  obtain ⟨S₂, hS₂⟩ := exists_central_diffeomorph (hasTangentCharts_of_freeGroupBasis x₂) hη₂
  have e₁ : T ∘ (fun a => R₁ (1, a)) = r ∘ S₁ := central_comp_eq hε hη₁
    (f := fun σ => Φ' 1 (σ.comp j₁)) (f' := fun σ => Φ 1 (σ.comp j₁)) (r := fun a => R₁ (1, a))
    (fun σ => (centralMul_centralMul hε _).symm) (hR₁ 1) hr hT hS₁
  have e₂ : T ∘ (fun a => R₂ (0, a)) = v ∘ S₂ := central_comp_eq hε hη₂
    (f := fun τ => τ.comp j₂) (f' := f) (r := fun a => R₂ (0, a))
    (fun τ => by rw [hf, centralMul_centralMul]) (hR₂ 0) hv hT hS₂
  have hs₁ := (hR₁ 1).contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6) hΦ' hj₁
    (hasTangentCharts_of_freeGroupBasis x₁)
  have hs₂ := IsMovedRestriction.contMDiff_and_isProperMap (m := 3 * g - 3) (n := 6 * g - 6)
    (s := 0) (hR₂ 0) IsStratifiedIsotopy.one hj₂ (hasTangentCharts_of_freeGroupBasis x₂)
  refine ⟨isCompact_setOf_eq_of_diffeomorph e₁ e₂ hc', fun I hI => ?_⟩
  obtain ⟨Ψ, hΨ, -, hw⟩ := exists_isCorrectedIntersection (ι := Unit) (c := c) hp hj₁
    (fun _ => hj₂) ho₁ (fun _ => ho₂) hoS hΦ' (hR₁ 1) (fun _ => hR₂ 0) (fun _ => hc')
    (I := fun _ => I) fun _ χ hχ => ⟨hclean' χ hχ, by
      simp only [hmoved]
      exact hI χ ⟨(hA χ).1 hχ.1, hχ.2⟩⟩
  refine ⟨_, hΨ.mul hΦ', ?_⟩
  convert hw () using 2
  · simp only [mem_inter_iff, hA]
  · rw [compactIntersectionNumber_eq_of_diffeomorph (by
        simp only [finrank_euclideanSpace, Fintype.card_fin]
        omega) hs₁.1 hs₂.1 hs₁.2 hs₂.2 hc' e₁ e₂
      (preserves_central_of_isPresentationOrientation (by omega)
        (hasTangentCharts_of_freeGroupBasis x₁) hη₁ hS₁ ho₁)
      (preserves_central_of_isPresentationOrientation (by omega)
        (hasTangentCharts_of_freeGroupBasis x₂) hη₂ hS₂ ho₂)
      (preserves_central_of_isSymplecticOrientation (by omega) hoS.choose.hasTangentCharts hε hT
        hoS)]

/-- **Correction terms exist** also for an isotopy that is read through a character with values `1`
and `-1`. -/
theorem exists_isCorrectionTerm_centralMul {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ}
    (hp : Surjective p) (hR : p (commutatorProd (evenTerms c) (oddTerms c) g) = 1)
    {j₁ : Γ →* G₁} (hj₁ : Surjective j₁) {j₂ : Γ →* G₂} (hj₂ : Surjective j₂)
    (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {η₁ : G₁ →* Circle} (hη₁ : η₁ ^ 2 = 1) (hε' : (η₁.comp j₁).comp p ^ 2 = 1) {χ : F →* Circle}
    (hχ : abelianRep χ ∈ movedRestrictions p j₁ id ∩ movedRestrictions p j₂ id) :
    ∃ r, IsCorrectionTerm c (fun s => centralMul hε' '' movedRestrictions p j₁ (Φ s))
      (movedRestrictions p j₂ id) χ r := by
  have hε : η₁.comp j₁ ^ 2 = 1 := MonoidHom.ext fun γ => DFunLike.congr_fun hη₁ (j₁ γ)
  have h := exists_isCorrectionTerm (hΦ.centralTwist hε) c hp hR hj₁ hj₂ x₁ x₂ (s := 0) (χ := χ)
    (by rwa [(hΦ.centralTwist hε).zero])
  have hmoved : ∀ s, movedRestrictions p j₁ (centralTwist hε * Φ s * centralTwist hε :
      Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) =
        centralMul hε' '' movedRestrictions p j₁ (Φ s) :=
    fun s => movedRestrictions_centralMul p j₁ hη₁ hε hε' (Φ s)
  simpa only [hmoved] using h

end ComparisonTheorems.Walker
