/-
Joining families whose strips of index zero off the basepoint are constant.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.Joining
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericExists
import Canon.Lemmas.RefinedNotions.SignedNaturality.SlowJoinings.Proofs.SlowDiscs

/-!
# Joining families with constant strips

Let a family of paths lead from a path to another one, both regular in low index on a set of
generators, and let no path of the family have non-constant discs of index at most zero into which a
disc of the hat complex can break.  Then a regular family leads from the one to the other whose
strips of index zero off the basepoint are constant.  So the strips that are counted for the hat
flavour are the identity.

## Main results

* `RefinedNotions.SignedNaturality.exists_regular_slowJoining`: the family; all its strips that are not
  constant are regular.
* `RefinedNotions.SignedNaturality.exists_slowJoining`: the family as a joining family that is regular
  in low index.
-/

open Set FloerAnalysis FloerAnalysis.Continuation HeegaardFloer StatementNotions
open FurtherTheory.FloerNaturality FloerAnalysis.Degeneration
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {b : Fin D.k}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The family.**  All its strips that are not constant are regular. -/
theorem exists_regular_slowJoining (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsPathJoining J P P' 1)
    (hA : ∀ t, A.IsPath (J t)) (hlow : ∀ t, HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper)
      (D.w b) (Subtype.val '' S) (J t)) (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasDomainAntichain D S) :
    ∃ K T, IsPathJoining K P P' T ∧ (∀ t, A.IsPath (K t)) ∧
      (∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y), ∀ u ∈ familyPoints K x y φ,
        (∃ z z', u z ≠ u z') →
          IsRegularMember p K (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u) ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w b) φ 0 →
        ∀ u ∈ familyPoints K x y φ, ∀ z z', u z = u z' := by
  obtain ⟨m, Y, δ, h, O, H⟩ := exists_isPerturbation one_pos hA hJ
  have hε0 : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hε1 : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have Hs := fun n => isPerturbation_slow H (hε0 n) (hε1 n)
  obtain ⟨U, hU⟩ := (𝓝 (0 : ℕ → Fin m → ℝ)).exists_antitone_basis
  choose c hreg hcU using fun n => ((Hs n).dense_regularParameters hp hp'
    ((Hs n).hasFredholmMembers hp hp') ((Hs n).hasNullSingularMoves hp hp')).inter_nhds_nonempty
      (hU.mem n)
  obtain ⟨n, hn⟩ := (eventually_const_slow H hlow hk hS hanti (hU.tendsto hcU)
    tendsto_one_div_add_atTop_nhds_zero_nat hε0 hε1).exists
  have hjoin := (Hs n).isPathJoining_member (c n)
  have e : 1 / ((n : ℝ) + 1) * (1 / (1 / ((n : ℝ) + 1))) = 1 := mul_one_div_cancel (hε0 n).ne'
  rw [mul_neg, e, hJ.eq_bot (-1) le_rfl, hJ.eq_top 1 le_rfl] at hjoin
  exact ⟨slowJoining J Y h (c n) (1 / (n + 1)), _, hjoin, (Hs n).isPath_member (c n), hreg n, hn⟩

/-- **The family between paths that are regular in low index.** -/
theorem exists_slowJoining (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsPathJoining J P P' 1)
    (hA : ∀ t, A.IsPath (J t)) (hlow : ∀ t, HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper)
      (D.w b) (Subtype.val '' S) (J t)) (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasDomainAntichain D S) (hP : IsLowRegular p S P)
    (hP' : IsLowRegular p S P') :
    ∃ K T, IsLowRegularJoining A p S K P P' T ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w b) φ 0 →
      ∀ u ∈ familyPoints K x y φ, ∀ z z', u z = u z' := by
  obtain ⟨K, T, hK, hKA, hreg, hconst⟩ := exists_regular_slowJoining hp hp' hJ hA hlow hk hS hanti
  exact ⟨K, T, ⟨hK, hKA, hP, hP', fun x _ y _ φ _ _ _ => hreg x y φ⟩, hconst⟩

end RefinedNotions.SignedNaturality
