/-
The corrected intersection number does not depend on the bases of a marking.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Casson.AllMarkings
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Walker.Assembly.CorrectionTransport
import Canon.Lemmas.Walker.Marking.FormInvariance

/-!
# The corrected intersection number and the bases of a marking

Two markings with one base point and one disc differ by their bases.  The bases of the group of the
punctured surface have conjugate boundary words, so they give the same correction terms and the same
orientation of the representation space of the surface; those of the groups of the handlebodies give
the same orientations of the representation spaces of the handlebodies, or both opposite ones.  So
the corrected intersection numbers agree.

## Main results

* `ComparisonTheorems.Walker.isCorrectionTerm_of_isConj`: the correction terms.
* `ComparisonTheorems.Walker.IsCorrectedIntersection.of_isConj`: the corrected intersection numbers.
* `ComparisonTheorems.Walker.isPositiveBasis_of_mulEquiv`: positively related bases and isomorphisms.
-/

open Matrix SU2Rep
open Casson.IsCassonOrientation
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F Γ G G₁ G₂ : Type*} [Group F] [Group Γ] [Group G] [Group G₁] [Group G₂]

/-- The moved restrictions, composed with an inner automorphism, are moved restrictions. -/
theorem comp_conj_mem_movedRestrictions_iff {p : F →* Γ} {j : Γ →* G}
    {φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ A ρ, φ (conj A ρ) = conj A (φ ρ)) (k : F)
    (ρ : F →* specialUnitaryGroup (Fin 2) ℂ) :
    ρ ∈ movedRestrictions p j φ ↔
      ρ.comp (MulAut.conj k : F →* F) ∈ movedRestrictions p j φ := by
  have key : ∀ (A : specialUnitaryGroup (Fin 2) ℂ) (ρ : F →* specialUnitaryGroup (Fin 2) ℂ),
      ρ ∈ movedRestrictions p j φ → conj A ρ ∈ movedRestrictions p j φ := by
    rintro A _ ⟨σ, rfl⟩
    exact ⟨conj A σ, congrArg (fun ρ => MonoidHom.comp ρ p) (hφ A (σ.comp j))⟩
  have h : ρ.comp (MulAut.conj k : F →* F) = conj (ρ k) ρ := MonoidHom.ext fun x => by simp [conj]
  rw [h]
  refine ⟨key _ ρ, fun h' => ?_⟩
  have := key (ρ k)⁻¹ _ h'
  rwa [show conj (ρ k)⁻¹ (conj (ρ k) ρ) = ρ from MonoidHom.ext fun x => by simp [conj, mul_assoc]]
    at this

/-- The boundary word of a basis carried along by an isomorphism. -/
theorem commutatorWord_map {F' : Type*} [Group F'] (e : F ≃* F')
    (c : FreeGroupBasis (Fin (2 * g)) F) : commutatorWord (c.map e) = e (commutatorWord c) :=
  (congrArg commutatorWord (funext (c.map_apply e))).trans
    (Casson.map_commutatorWord (e : F →* F') c)

/-- **The correction term** is the same for two bases with conjugate boundary words. -/
theorem isCorrectionTerm_of_isConj {c c' : FreeGroupBasis (Fin (2 * g)) F}
    (hc : IsConj (commutatorWord c) (commutatorWord c'))
    {Q₁ : ℝ → Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    {Q₂ : Set (F →* specialUnitaryGroup (Fin 2) ℂ)}
    (hQ₁ : ∀ s (k : F) (ρ : F →* specialUnitaryGroup (Fin 2) ℂ),
      ρ ∈ Q₁ s ↔ ρ.comp (MulAut.conj k : F →* F) ∈ Q₁ s)
    (hQ₂ : ∀ (k : F) (ρ : F →* specialUnitaryGroup (Fin 2) ℂ),
      ρ ∈ Q₂ ↔ ρ.comp (MulAut.conj k : F →* F) ∈ Q₂)
    {χ : F →* Circle} {r : ℝ} (h : IsCorrectionTerm c Q₁ Q₂ χ r) :
    IsCorrectionTerm c' Q₁ Q₂ χ r := by
  obtain ⟨k, hk⟩ := isConj_iff.1 hc
  have hχ : χ.comp (MulAut.conj k : F →* F) = χ := MonoidHom.ext fun x => by simp
  refine (isCorrectionTerm_iff_of_commutatorWord_eq (c := c.map (MulAut.conj k)) ?_ Q₁ Q₂ χ r).1
    (isCorrectionTerm_of_mulEquiv (MulAut.conj k) (fun i => c.map_apply _ i) (fun s => hQ₁ s k)
      (hQ₂ k) (by rwa [hχ]))
  exact (commutatorWord_map (MulAut.conj k) c).trans hk

/-- **The corrected intersection number** is the same for two bases of the group of the punctured
surface with conjugate boundary words, and for all bases of the groups of the handlebodies that are
positively related to them. -/
theorem IsCorrectedIntersection.of_isConj [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c c' : FreeGroupBasis (Fin (2 * g)) F} (hc : IsConj (commutatorWord c) (commutatorWord c'))
    {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂} {x₁ x₁' : FreeGroupBasis (Fin g) G₁}
    {x₂ x₂' : FreeGroupBasis (Fin g) G₂}
    (hx : IsPositiveBasis c x₁ x₂ (j₁.comp p) (j₂.comp p))
    (hx' : IsPositiveBasis c' x₁' x₂' (j₁.comp p) (j₂.comp p))
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}
    (hΦ : ∀ t A ρ, Φ t (conj A ρ) = conj A (Φ t ρ)) {w : ℝ}
    (h : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w) :
    IsCorrectedIntersection c' p j₁ j₂ x₁' x₂' Φ w := by
  obtain ⟨o₁, o₂, oS, r₁, r₂, I, ho₁, ho₂, hoS, hr₁, hr₂, ht, hA, hw⟩ := h
  have hS := Casson.isSymplecticOrientation_of_isConj c c' p hc hoS
  have hA' := fun χ hχ => (hA χ hχ).imp_right (isCorrectionTerm_of_isConj hc
    (fun s => comp_conj_mem_movedRestrictions_iff (hΦ s))
    (comp_conj_mem_movedRestrictions_iff fun _ _ => rfl))
  rcases mul_pos_iff.1 (Casson.det_basisMatrix_mul_pos c c' hc _ _ hx hx') with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨o₁, o₂, oS, r₁, r₂, I, (Casson.isPresentationOrientation_basisChange x₁ x₁' ho₁).1 h₁,
      (Casson.isPresentationOrientation_basisChange x₂ x₂' ho₂).1 h₂, hS, hr₁, hr₂, ht, hA', hw⟩
  · refine ⟨-o₁, -o₂, oS, r₁, r₂, I, (Casson.isPresentationOrientation_basisChange x₁ x₁' ho₁).2 h₁,
      (Casson.isPresentationOrientation_basisChange x₂ x₂' ho₂).2 h₂, hS, hr₁, hr₂, ht, hA', ?_⟩
    rw [Manifold.intersectionNumber_neg_left, Manifold.intersectionNumber_neg_right, neg_neg, hw]

/-- The exponent sums of an element in a basis, both carried along by an isomorphism. -/
theorem exponentSum_map_apply {G' : Type*} [Group G'] (e : G ≃* G') (x : FreeGroupBasis (Fin g) G)
    (y : G) : exponentSum (x.map e) (e y) = exponentSum x y := by
  simp [exponentSum, FreeGroupBasis.map]

/-- Bases that are positively related remain so when all data are carried along by isomorphisms of
the three groups. -/
theorem isPositiveBasis_of_mulEquiv {F' G₁' G₂' : Type*} [Group F'] [Group G₁'] [Group G₂']
    (e : F ≃* F') (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂') {c : Fin (2 * g) → F} {c' : Fin (2 * g) → F'}
    (hc : ∀ i, c' i = e (c i)) {j₁ : F →* G₁} {j₁' : F' →* G₁'} (h₁ : ∀ y, j₁' (e y) = e₁ (j₁ y))
    {j₂ : F →* G₂} {j₂' : F' →* G₂'} (h₂ : ∀ y, j₂' (e y) = e₂ (j₂ y))
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    (h : IsPositiveBasis c x₁ x₂ j₁ j₂) :
    IsPositiveBasis c' (x₁.map e₁) (x₂.map e₂) j₁' j₂' := by
  unfold IsPositiveBasis at h ⊢
  simpa only [homologyMatrix, hc, h₁, h₂, exponentSum_map_apply] using h

end ComparisonTheorems.Walker

end
