/-
The intersection number of the words of a marking and Casson's intersection number.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Lemmas.Links5.Proofs.CassonIntersection.Marking
import Canon.Other.Proofs.Manifold.Casson.Heegaard.Proofs
import Canon.Published5.CassonIntersection

/-!
# Casson's intersection number, on words and on classes

`Published5.Casson.intersectionNumber` is the intersection number of the representation spaces of
the two handlebodies of a Heegaard splitting of an oriented integral homology sphere.
`Canon.CassonHeegaard.intersectionNumber` is a number of two families of words in a free group, and
the words are those in which free generators of the handlebodies write generators of the surface.

## Main results

* `Links5.hasIntersectionNumber_iff`, `Links5.intersectionNumber_eq`: for the words of any marking
  of the splitting the two differ by the factor `(-1) ^ (g + 1)`, where `g` is the genus.
* `Links5.existsUnique_hasIntersectionNumber`: exactly one integer is the intersection number.
* `Links5.intersectionNumber_eq_neg_two_mul`: it is minus twice the Casson invariant.
-/

noncomputable section

open SU2Rep Casson.HeegaardSign Casson.HeegaardLift
open Casson.IsCassonOrientation (IsMarking puncturedSurface)
open Canon.CassonHeegaard (IsSplittingPair homologyMatrix)
open scoped Manifold ContDiff

namespace Links5

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {g : ℕ} {x₀ : M}

/-- Casson's intersection number of a splitting of a homology sphere exists, and every such number
is `(-1) ^ (g + 1)` times the intersection number of the words of any marking. -/
theorem exists_hasIntersectionNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    (m : Canon.HeegaardMarking o.toOther g H₁ H₂) :
    (∃ n, Published5.Casson.HasIntersectionNumber o hs hx₀ n) ∧
      ∀ n, Published5.Casson.HasIntersectionNumber o hs hx₀ n →
        n = (-1) ^ (g + 1) * Canon.CassonHeegaard.intersectionNumber m.leftWord m.rightWord := by
  obtain ⟨ψ, hψ, ℓ, c, x₁, x₂, m', hm, hw⟩ := Bridge.exists_isMarking_heegaardMarking hM hs o x₀ hx₀
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  have hab := isStandardGenerators_of_isMarking hs hm
  have hp := isSplittingPair_of_isMarking hM hs hm
  refine ⟨?_, ?_⟩
  · obtain ⟨r₁, hr₁⟩ := exists_isRestriction_of_surjective
      (surjective_of_surjective_lift_generatorWords hp.surjective_left)
    obtain ⟨r₂, hr₂⟩ := exists_isRestriction_of_surjective
      (surjective_of_surjective_lift_generatorWords hp.surjective_right)
    obtain ⟨o₁, o₂, oS, hor⟩ := Bridge.exists_isCassonOrientation hM hs o hx₀
    obtain ⟨hpres, hsymp⟩ := hor.2.2 ψ hψ ℓ c x₁ x₂ hm
    obtain ⟨η, hη, ht⟩ := exists_transverse_isotopy_loci hab hp hr₁ hr₂ hpres hsymp
    refine ⟨_, o₁, o₂, oS, r₁, r₂, η, hor, hr₁, hr₂, hη, ht, ?_, rfl⟩
    refine ((finite_meetings_loci hab hp hr₁ hr₂ hη ht).image fun p => r₂ p.2).subset ?_
    rintro _ ⟨⟨A, hA⟩, B, rfl⟩
    exact ⟨(A, B), hA, rfl⟩
  · rintro n ⟨o₁, o₂, oS, r₁, r₂, η, hor, hr₁, hr₂, hη, ht, -, rfl⟩
    obtain ⟨hpres, hsymp⟩ := hor.2.2 ψ hψ ℓ c x₁ x₂ hm
    obtain ⟨Φ, hΦ⟩ :=
      exists_hasIntersectionNumber_intersectionNumber hab hp hr₁ hr₂ hpres hsymp hη ht
    have hn : _ = (homologyMatrix (leftWord c x₁) (rightWord c x₂)).det.sign * _ :=
      hp.intersectionNumber_eq hΦ
    have hl : leftWord c x₁ = m'.leftWord := funext fun j => (leftWord_apply ..).trans (hw j).1
    have hr : rightWord c x₂ = m'.rightWord := funext fun j => (rightWord_apply ..).trans (hw j).2
    rw [Int.sign_eq_one_of_pos (det_pos_of_isMarking hm), one_mul, hl, hr] at hn
    rw [Canon.CassonHeegaard.intersectionNumber_eq_of_markings m m', hn, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨g + 1, rfl⟩, one_mul]

/-- **Casson's intersection number is well defined** for Heegaard splittings of oriented integral
homology spheres. -/
theorem existsUnique_hasIntersectionNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂) :
    ∃! n, Published5.Casson.HasIntersectionNumber o hs hx₀ n := by
  obtain ⟨-, -, -, -, -, -, m, -⟩ := Bridge.exists_isMarking_heegaardMarking hM hs o x₀ hx₀
  obtain ⟨⟨k, hk⟩, h⟩ := exists_hasIntersectionNumber hM hs hx₀ m
  exact ⟨k, hk, fun l hl => (h l hl).trans (h k hk).symm⟩

/-- **The two relations.**  For a splitting of genus `g` of an oriented integral homology sphere the
integer `n` is the intersection number, for some equivariant isotopy, of the words of any marking
exactly when `(-1) ^ (g + 1) * n` is Casson's intersection number of the splitting. -/
theorem hasIntersectionNumber_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    (m : Canon.HeegaardMarking o.toOther g H₁ H₂) (n : ℤ) :
    (∃ Φ, Canon.CassonHeegaard.HasIntersectionNumber m.leftWord m.rightWord Φ n) ↔
      Published5.Casson.HasIntersectionNumber o hs hx₀ ((-1) ^ (g + 1) * n) := by
  have hp : IsSplittingPair m.leftWord m.rightWord :=
    Canon.HeegaardMarking.isSplittingPair (M := Canon.OrientedHomologySphere.ofData M o hM) m
  obtain ⟨⟨k, hk⟩, h⟩ := exists_hasIntersectionNumber hM hs hx₀ m
  constructor
  · rintro ⟨Φ, hΦ⟩
    rwa [← hp.intersectionNumber_eq hΦ, ← h k hk]
  · intro hn
    obtain ⟨l, Φ, hΦ⟩ := hp.exists_hasIntersectionNumber
    have e := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (h _ hn)
    exact ⟨Φ, by rwa [e, hp.intersectionNumber_eq hΦ]⟩

/-- **The two numbers.**  Casson's intersection number of a splitting of genus `g` of an oriented
integral homology sphere is `(-1) ^ (g + 1)` times the intersection number of the words of any
marking of the splitting. -/
theorem intersectionNumber_eq (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    (m : Canon.HeegaardMarking o.toOther g H₁ H₂) :
    Published5.Casson.intersectionNumber o hs hx₀ =
      (-1) ^ (g + 1) * Canon.CassonHeegaard.intersectionNumber m.leftWord m.rightWord := by
  have h := existsUnique_hasIntersectionNumber (o := o) hM hs hx₀
  rw [Published5.Casson.intersectionNumber, dif_pos h]
  exact (exists_hasIntersectionNumber hM hs hx₀ m).2 _ h.choose_spec.1

/-- **Casson's formula.**  Casson's intersection number is minus twice the Casson invariant. -/
theorem intersectionNumber_eq_neg_two_mul (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂)
    {lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
      Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ}
    (hlam : Casson.IsCassonInvariant lam) :
    Published5.Casson.intersectionNumber o hs hx₀ = -(2 * lam M o hM) := by
  obtain ⟨-, -, -, -, -, -, m, -⟩ := Bridge.exists_isMarking_heegaardMarking hM hs o x₀ hx₀
  obtain ⟨f, hf, -⟩ := Canon.cassonInvariant_heegaard_proved.1
  have h : 2 * lam M o hM =
      (-1) ^ g * Canon.CassonHeegaard.intersectionNumber m.leftWord m.rightWord := by
    rw [hlam.eq_toOurs hf]
    exact Canon.CassonHeegaard.isCountedEverywhere hf (.ofData M o hM) g H₁ H₂ m
  rw [intersectionNumber_eq hM hs hx₀ m, h, pow_succ]
  ring

end Links5

end
