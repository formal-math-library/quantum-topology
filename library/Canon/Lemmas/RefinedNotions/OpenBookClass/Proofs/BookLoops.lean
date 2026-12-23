/-
The closed page of the wound diagram of a book.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookHandle
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreDomain

/-!
# The closed page of the wound diagram of a book

On the surface of a book the closed page is a periodic domain of the lower circles and the wound
family, which jumps by one across the wound longitude.  The canonical class takes the Euler
characteristic of the page on it.  So this number is the index of the loops of discs at every
generator of the canonical class, if the manifold of the book is a rational homology sphere.

## Main results

* `RefinedNotions.OpenBookClass.exists_isPeriodicDomain_book`: the domain and the index.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.ContactClass FurtherProofs.OpenBook
open SingularHomology (integralH1)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {n j : ℕ}

/-- **The closed page** is a periodic domain that is not zero, and the loops of discs at a generator
of the canonical class have the Euler characteristic of the page as index. -/
theorem exists_isPeriodicDomain_book (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hX : Finite (integralH1 X.carrier)) (hF : B.IsFrame F) (hn : 1 < n) (hj : j < n) :
    ∃ P, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.wound (bumpShift n)))
        {F.bumpPoint n j} P ∧
      (∃ p ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)), P p ≠ 0) ∧
      ∀ p, SymmetricProductSpace.mk p ∈
          torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)) →
        IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
          (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed (F.bumpPoint n j)) (B.placed ∘ p)
          S.canonicalClass →
        HasLoopIndex F.lower (F.wound (bumpShift n)) (F.bumpPoint n j) F.μ (2 - B.number)
          (SymmetricProductSpace.mk p) := by
  have h := isHandleTriple_book hρ hX hF hn hj
  have hoff {m : ℕ} (hm : m < n) :
      F.bumpPoint n m ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) := fun hp =>
    F.bumpPoint_notMem hm (Or.inl hp)
  obtain ⟨A, c, hAρ, hA⟩ := B.exists_angle hρ
  have hA := (hA F hF).1
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  obtain ⟨b, f, hf⟩ := hσ.exists_isFibreFunction hA (isShift_bumpShift n) fun t ht =>
    bumpShift_eq_zero n ht
  obtain ⟨-, -, hjump⟩ := exists_isNullCombination_fibre hn h.isPointed hA hf
  obtain ⟨ε, hε⟩ := F.exists_isGap
  have hθ := fun h => wound_returnHeight_add_notMem hε (m := 0) (n := n) (by omega) (Or.inl h)
  obtain ⟨m, hm, hmj⟩ : ∃ m < n, m ≠ j := by
    rcases eq_or_ne j 0 with rfl | h0
    exacts [⟨1, hn, one_ne_zero⟩, ⟨0, by omega, h0.symm⟩]
  refine ⟨_, hf.isPeriodicDomain hA _, ⟨F.bumpPoint n m, hoff hm, ?_⟩, fun p hp hs => ?_⟩
  · rw [hf.apply_bumpPoint hA hj, hf.apply_bumpPoint hA hm]
    omega
  · exact hasLoopIndex_of_hasChernPairing h (hF.isComplexHeegaardDiagram (hoff hj))
      (hf.isPeriodicDomain hA _) hθ (hjump _ hθ)
      (hF.hasChernPairing_fibre_canonicalClass hA hAρ hf (hoff hj)) hp ⟨p, rfl, hs⟩

end RefinedNotions.OpenBookClass

end
