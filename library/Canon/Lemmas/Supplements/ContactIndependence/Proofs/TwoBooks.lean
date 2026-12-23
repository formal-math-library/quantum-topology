/-
Two open books of one contact structure that have no class in common.
-/
import Canon.FloerApplications.ContactIndependence
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.FibredPlusGroup
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TwistedSphere
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameClass
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.BookModulus
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.HomogeneousBook

/-!
# Two open books without a common class

Let `B` be the binding of an open book of the three-sphere with pages of genus `g ≥ 2`.  One more
twist along the boundary of the page makes it an open book of an integral homology sphere `Y`, the
surgery on `B` with coefficient one or minus one, whose binding is the dual knot.  The two surgeries
on the bindings that are framed by the pages have one result `Y₀`, and `-Y₀ → -Y → -S³` is the
cobordism `-Y₀ → -S³` of the old book, blown up.

Let `c₀` be the homogeneous class of `ĤF(-Y₀, k)`.  The old book gives the class of the tight
structure of the sphere, which is not zero; so `c₀` goes to a generator of `ĤF(-S³)` for both
structures that have the value `1` or `-1` on the exceptional sphere.  They restrict to one
structure of `-Y₀ → -Y` and to two of `-Y → -S³`, whose maps lower the degree by `g (g - 1)` and by
`(g - 1) (g - 2)`.  Hence the image of `c₀` in `ĤF(-Y)` has nonzero parts in two degrees, which
differ by `2 g - 2`.

The same contact structure of `Y` is supported by an open book with pages of genus `g' > g`.  The
image of its class is homogeneous modulo `2 g' - 2`, which does not divide `2 g - 2`.  So no element
is the class of both books.

## Main results

* `Supplements.ContactIndependence.exists_books_forall_not_isOpenBookClass`
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis StatementNotions
open FarFloer.ContactIndependence FurtherProofs.ContactClass FurtherProofs.OpenBook

noncomputable section

namespace Supplements.ContactIndependence

/-- **Two open books without a common class**: they support one contact structure, have connected
bindings off the basepoint and pages of genus at least two. -/
theorem exists_books_forall_not_isOpenBookClass : ∃ (X : BasedThreeManifold)
    (α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (K K' : Knot.Link (𝓡 3) X.carrier 1) (π π' : X.carrier → ℂ) (g g' : ℕ)
    (S : BindingSurgery X K π),
    Manifold3.IsContactForm X.orientation α ∧
      (Manifold3.IsSupportingOpenBook X.orientation α K π ∧ 2 ≤ g ∧
        Surface.IsOfType ↥({q | π q = 1} \ range (K 0)) g 0 1 ∧ X.basepoint ∉ range (K 0)) ∧
      (Manifold3.IsSupportingOpenBook X.orientation α K' π' ∧ 2 ≤ g' ∧
        Surface.IsOfType ↥({q | π' q = 1} \ range (K' 0)) g' 0 1 ∧ X.basepoint ∉ range (K' 0)) ∧
      ∀ (S' : BindingSurgery X K' π') (s : X.SpinClass)
        (c : SignedFloerLimit (reversedBased X.orientation X.basepoint) s),
        IsOpenBookClass α S c → ¬ IsOpenBookClass α S' c := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨N, X, X₀, β, K, π, g, T, B, E, α, hN, hβ, hβ0, hK, hg, hP, hT, hπ, hw, hX, hα, hB, hPB,
    hwB⟩ := exists_twistedSphere
  obtain ⟨u⟩ := nonempty_crossField E (isOpenBook_backTurn B hπ hK.2.1) (isPageFramed_backTurn B hπ)
  obtain ⟨hcyc, h1⟩ := hβ0.hasNonzeroTriple hK (untwistedSurgery B E hK.2.1 hπ hw u hT)
    ⟨g, hg, isOfType_fibration hK.2.1 hP _⟩
  obtain ⟨K', π', g', hK', hg', hP', hw'⟩ := exists_supportingOpenBook_off hα (g + 1) X.basepoint
  refine ⟨X, α, _, K', _, π', g, g', twistedSurgery B E hK.2.1 hπ hw u, hα, ⟨hB, hg, hPB, hwB⟩,
    ⟨hK', by omega, hP', hw'⟩, fun S' s c hc hc' => ?_⟩
  obtain ⟨-, -, -, ⟨⟨m, o₀⟩, ⟨n, o⟩, a, b, h₀, h₁⟩, hc⟩ := hc
  obtain ⟨-, -, -, ⟨⟨m', o₀'⟩, ⟨n', o'⟩, a', b', h₀', h₁'⟩, hc'⟩ := hc'
  obtain ⟨h, hh, e⟩ := hc _ _ _ _ h₀ h₁
  obtain ⟨h', hh', e'⟩ := hc' _ _ _ _ h₀' h₁'
  obtain ⟨-, x, hx, ha⟩ := h₀
  obtain ⟨-, x', hx', ha'⟩ := h₀'
  obtain ⟨ho, σ, f, hf, rfl⟩ := h₁
  obtain ⟨ho', σ', f', hf', rfl⟩ := h₁'
  have := Nat.le_of_dvd (by omega) (dvd_of_twistedSurgery hN h1 hX rfl hg
    (isOfType_fibration hB.2.1 hPB _) σ (hasHomogeneousTriple_of_eq hX (by omega)
      (isOfType_fibration hK'.2.1 hP' S') σ σ' ho ho' (nonempty_plusGroup_equiv hcyc m
        (pos_of_turnedTwoHandle σ) o₀) hf hf' hx hx' ha ha' hh hh' (e.trans e'.symm)))
  omega

end Supplements.ContactIndependence

end
