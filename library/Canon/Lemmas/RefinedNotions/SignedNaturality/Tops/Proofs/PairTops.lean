/-
Hat tops of pairs of joined families of circles.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.ModTwoTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.Proofs.SlideModels

/-!
# Hat tops of joined families

Let two families of circles be joined by isotopies and handleslides, and let their diagram be
admissible.  The homology of their signed complex has no torsion, so they have a hat top, as they
have one modulo two.  The hat tops are the cycles whose absolute degree is half the number of
circles and whose class generates the classes of this degree freely.

## Main results

* `RefinedNotions.SignedNaturality.exists_isGradedTop_half`: the highest class and its degree.
* `RefinedNotions.SignedNaturality.isHatTop_iff`: hat tops in terms of the absolute degree.
* `RefinedNotions.SignedNaturality.hasHatTop_of_systemsJoined`: their existence.
-/

open Set Function HeegaardFloer FloerAnalysis Finsupp FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree IsGradedSet hasDegreeDifference_of_class)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N} {hij : i ≠ j} {δ : PointedDegree}
  (hδ : IsMoveDegree δ) (hk : D.k = 1) (hA : (D.pair i j hij).IsAdmissible)
  (hj : MOV.SystemsJoined (range D.w) (D.curve i) (D.curve j)) {m : Fin D.k}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} {P : D.PathOn}
  (hP : Δ.IsRegularPath 3 i j hij P)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hk hj in
/-- The torsion generators of joined families are in one structure. -/
theorem hasOneTorsionClass_of_systemsJoined (hij : i ≠ j) : HasOneTorsionClass D m i j :=
  fun x y hx hy => by
    set E := D.pair i j hij
    have hS : Subtype.val ⁻¹' torsionLabel E E.lower E.upper = torsionSet E m :=
      preimage_torsionLabel (D := E) hk m (windingSpan_eq_of_systemsJoined hj)
    have h : IsGradedSet E (torsionSet E m) := hS ▸ isGradedLabel_torsionLabel hk
      (Isotopy.isDiagramFamily_lower E) (Isotopy.isDiagramFamily_upper E) E.crosses
    obtain ⟨_, φ, μ, n, hμ, hn, -⟩ := (h x hx y hy).exists
    exact ⟨φ, μ, n m, hμ, hn m⟩

include hk hA hj hP

/-- The homology of joined families has no torsion. -/
theorem hasFreeHomology_of_systemsJoined : (absoluteRule _ _).HasFreeHomology m i j P := by
  have hF := areFamilies_curve D hij
  exact (isFreePair_iff hF hk (i := i) (j := j) hA m hP).1 (IsJoinedPair.isFreePair hk
    ⟨hF.isDiagramFamily i, hF.isDiagramFamily j, hF.crosses i j hij, hA, hj⟩)

include hδ

/-- **The highest class** of joined families has half the number of circles as absolute degree. -/
theorem exists_isGradedTop_half :
    ∃ (M : D.Generator i j → ℤ) (e : ℤ) (θ : torsionGenerators D m i j →₀ ℤ),
      IsTorsionDegree (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) M ∧
        (∀ x ∈ torsionGenerators D m i j,
          δ (D.pair i j hij) x - (D.d : ℚ) / 2 = (M x - e : ℤ)) ∧
        IsGradedTop ((absoluteRule _ _).differential m P (torsionGenerators D m i j))
          (fun x => M x.1) e θ := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  obtain ⟨M, e, t, hM, hδM, ht⟩ := exists_isGradedTop_mod_two hk hA hj hP hδ 1 (m := m)
  have hσ := isLawful_twist_absoluteRule (1 : ClassCharacter D.Surface D.d) m
  rw [SignRule.twist_one] at hσ ht
  obtain ⟨θ, hθ⟩ := exists_isGradedTop_of_mod_two (SignRule.shiftsDegree_differential hM hij)
    (hσ.differential_differential hk hP (isDiscSetting_torsionGenerators hA))
    (hasFreeHomology_of_systemsJoined hk hA hj hP) ht
  exact ⟨M, e, θ, hM, hδM, hθ⟩

/-- **Hat tops** of joined families are the cycles of half the number of circles as degree whose
class generates those of this degree freely. -/
theorem isHatTop_iff {θ : torsionGenerators D m i j →₀ ℤ} :
    (absoluteRule _ _).IsHatTop m P θ ↔
      IsFreeTop ((absoluteRule _ _).differential m P _) (degreeChains δ m hij (D.d / 2)) θ := by
  obtain ⟨M, e, θ₀, hM, hδM, h⟩ := exists_isGradedTop_half hδ hk hA hj hP
  have hc : degreeChains δ m hij (D.d / 2) =
      chainsOfDegree ℤ (fun x : torsionGenerators D m i j => M x.1) e :=
    congrArg _ (Set.ext fun x => by
      have := hδM x.1 x.2
      rw [mem_ofPred_eq, mem_ofPred_eq, ← sub_eq_zero, this, Int.cast_eq_zero, sub_eq_zero])
  have hspin := hasOneTorsionClass_of_systemsJoined hk hj hij (m := m)
  rw [hc]
  constructor
  · rintro ⟨-, M', e', hM', h'⟩
    rw [← h.chainsOfDegree_eq h' fun x y => ?_]
    · exact h'.isFreeTop
    · obtain ⟨φ, μ, n, hμ, hn⟩ := hspin x.1 y.1 x.2 y.2
      exact (hM' x.1 y.1 x.2 y.2 φ μ n hμ hn).trans (hM x.1 y.1 x.2 y.2 φ μ n hμ hn).symm
  · exact fun h' => ⟨hspin, M, e, hM, h', h.mem_range⟩

omit hδ in
/-- **Joined families have a hat top.** -/
theorem hasHatTop_of_systemsJoined : (absoluteRule _ _).HasHatTop m i j P := by
  obtain ⟨δ, hδ, -⟩ := exists_hasProductDegree
  obtain ⟨M, e, θ, hM, -, h⟩ := exists_isGradedTop_half hδ hk hA hj hP
  exact ⟨θ, hasOneTorsionClass_of_systemsJoined hk hj hij, M, e, hM, h⟩

/-- Joined families have a free top in half the number of circles as degree. -/
theorem exists_isFreeTop_half : ∃ θ,
    IsFreeTop ((absoluteRule _ _).differential m P _) (degreeChains δ m hij (D.d / 2)) θ :=
  (hasHatTop_of_systemsJoined hk hA hj hP).imp fun _ => (isHatTop_iff hδ hk hA hj hP).1

end RefinedNotions.SignedNaturality
