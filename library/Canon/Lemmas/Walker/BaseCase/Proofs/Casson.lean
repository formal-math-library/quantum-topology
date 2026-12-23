/-
For integral homology spheres the irreducible part of Walker's count is Casson's.
-/
import Canon.Lemmas.Links5.Proofs.CassonIntersection.Number
import Canon.Lemmas.Walker.BaseCase.Characters
import Canon.Lemmas.Walker.BaseCase.Homology
import Canon.Lemmas.Walker.Proofs.Marking.Exists

/-!
# The irreducible count of an integral homology sphere

In Walker's count for a Heegaard splitting of an integral homology sphere, the intersection number
of the irreducible representations of the two handlebodies is minus twice the Casson invariant, for
every marking of the splitting and every stratified isotopy.

## Main results

* `ComparisonTheorems.Walker.surjective_abelianization_of_isMarking`
* `ComparisonTheorems.Walker.intersectionNumber_eq_neg_two_mul`
-/

open SU2Rep Function
open Casson.IsCassonOrientation (IsMarking puncturedSurface IsPresentationOrientation
  IsSymplecticOrientation evenTerms oddTerms)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {W₁ W₂ : Set M} {x₀ : M}
  {hx₀ : x₀ ∈ W₁ ∩ W₂} {ψ : EuclideanSpace ℝ (Fin 3) → M} {hψ : x₀ ∈ puncturedSurface W₁ W₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface W₁ W₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface W₁ W₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩)}

/-- For a splitting of an integral homology sphere the group of the surface maps onto the product of
the first homology groups of the two handlebodies. -/
theorem surjective_abelianization_of_isMarking (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    Surjective fun γ : FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ =>
      (Abelianization.of (inclusionHom Set.inter_subset_left hx₀ γ),
        Abelianization.of (inclusionHom Set.inter_subset_right hx₀ γ)) := by
  have h1 : Manifold3.firstHomologyOrder M = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨hM.2.2.2.2.2, ⟨0⟩⟩
  have hdet := det_homologyMatrix_of_isMarking hs hm
  rw [h1, Nat.cast_one] at hdet
  intro z
  obtain ⟨y, hy⟩ := surjective_abelianization_of_isUnit_det c x₁ x₂ _ _ (hdet ▸ isUnit_one) z
  refine ⟨inclusionHom Set.sdiff_subset hψ y, ?_⟩
  rw [← hy]
  induction y using Path.Homotopic.Quotient.ind with | mk γ => rfl

/-- **The irreducible count of an integral homology sphere.**  At the end of a stratified isotopy
the intersection number of the representation spaces of the two handlebodies is minus twice the
Casson invariant. -/
theorem intersectionNumber_eq_neg_two_mul (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam)
    [HasTraceCharts (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
    {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
      Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩))}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
      (irreducibleLocus (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩))}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6))
      (irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩))}
    {r₁ : irreducibleLocus (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) →
      irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩)}
    {r₂ : irreducibleLocus (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) →
      irreducibleLocus (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩)}
    (h₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (h₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hS : IsSymplecticOrientation (fun i => inclusionHom Set.sdiff_subset hψ (evenTerms c i))
      (fun i => inclusionHom Set.sdiff_subset hψ (oddTerms c i)) oS)
    (hr₁ : IsMovedRestriction (inclusionHom Set.inter_subset_left hx₀) (Φ 1) r₁)
    (hr₂ : IsMovedRestriction (inclusionHom Set.inter_subset_right hx₀) id r₂)
    (ht : Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) r₁ r₂) :
    Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ = -(2 * lam M o hM) := by
  obtain ⟨r₀, η, hr₀, hη, ht₀, hfin, hn⟩ := hΦ.exists_intersectionNumber_eq x₁ x₂
    (surjective_abelianization_of_isMarking hM hs hm) o₁ o₂ oS hr₁ hr₂ ht
  have hor : Casson.IsCassonOrientation g o W₁ W₂ x₀ hx₀ hs o₁ o₂ oS :=
    ⟨hM, ⟨ψ, hψ, ℓ, c, x₁, x₂, hm⟩, fun ψ' hψ' ℓ' c' x₁' x₂' hm' =>
      ⟨Bridge.isPresentationOrientation_pair_of_isMarking hs hm hm' h₁ h₂,
        Bridge.isSymplecticOrientation_of_isMarking hs hm hm' hS⟩⟩
  have hres : Published5.Casson.HasIntersectionNumber o hs hx₀
      (Manifold.intersectionNumber o₁ o₂ oS r₁ r₂) := by
    refine ⟨o₁, o₂, oS, r₀, r₂, η, hor, ?_, ?_, hη, ht₀, ?_, hn⟩
    · rintro ⟨_, σ, rfl, hσ⟩
      exact ⟨σ, rfl, (hr₀ σ _).symm⟩
    · rintro ⟨_, σ, rfl, hσ⟩
      exact ⟨σ, rfl, (hr₂ σ _).symm⟩
    · refine (hfin.image fun p => r₂ p.2).subset ?_
      rintro _ ⟨⟨a, ha⟩, b, rfl⟩
      exact ⟨(a, b), ha, rfl⟩
  have hu := Links5.existsUnique_hasIntersectionNumber (o := o) hM hs hx₀
  rw [← Links5.intersectionNumber_eq_neg_two_mul hM hs hx₀ hlam,
    Published5.Casson.intersectionNumber, dif_pos hu]
  exact hu.unique hres hu.choose_spec.1

/-- The group of the punctured surface of a marking maps onto that of the surface. -/
theorem surjective_inclusionHom_of_isMarking (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    Surjective (inclusionHom (Set.sdiff_subset (s := W₁ ∩ W₂)) hψ) :=
  MonoidHom.range_eq_top.1 (eq_top_iff.2
    ((MonoidHom.range_eq_top.2 (Bridge.isStandardGenerators_of_isMarking hs hm).1).ge.trans
      (FreeGroup.range_lift_le (by
        rintro _ ⟨i | i, rfl⟩
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]))))

/-- **The base case.**  For a splitting of an integral homology sphere every value of the corrected
intersection number is twice the Casson invariant, plus half the correction term `r` of the trivial
character. -/
theorem exists_eq_two_mul_add (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂)
    (hm : IsMarking o W₁ W₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam)
    [HasTraceCharts (FundamentalGroup ↥W₁ ⟨x₀, hx₀.1⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥W₂ ⟨x₀, hx₀.2⟩) (3 * g - 3)]
    [HasTraceCharts (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩) (6 * g - 6)]
    {Φ : ℝ → Equiv.Perm (FundamentalGroup ↥(W₁ ∩ W₂) ⟨x₀, hx₀⟩ →*
      Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ) {w : ℝ}
    (hw : IsCorrectedIntersection c (inclusionHom Set.sdiff_subset hψ)
      (inclusionHom Set.inter_subset_left hx₀) (inclusionHom Set.inter_subset_right hx₀)
      x₁ x₂ Φ w) :
    ∃ r, IsCorrectionTerm c
      (fun s => movedRestrictions (inclusionHom Set.sdiff_subset hψ)
        (inclusionHom Set.inter_subset_left hx₀) (Φ s))
      (movedRestrictions (inclusionHom Set.sdiff_subset hψ)
        (inclusionHom Set.inter_subset_right hx₀) id) 1 r ∧ w = 2 * lam M o hM + r / 2 := by
  obtain ⟨o₁, o₂, oS, r₁, r₂, r, h₁, h₂, hS, hr₁, hr₂, ht, hr, rfl⟩ := hw.exists_eq_sub hΦ
    (surjective_inclusionHom_of_isMarking hs hm) (surjective_abelianization_of_isMarking hM hs hm)
  refine ⟨r, hr, ?_⟩
  rw [intersectionNumber_eq_neg_two_mul hM hs hm hlam hΦ h₁ h₂ hS hr₁ hr₂ ht]
  push_cast
  ring

end ComparisonTheorems.Walker
