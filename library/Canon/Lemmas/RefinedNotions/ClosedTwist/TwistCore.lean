/-
The core of a twist and the pages of open books.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteCore
import Canon.Lemmas.RefinedNotions.OpenBookClass.Retwist
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.ThinTube
import Canon.Lemmas.Surface.DiscType

/-!
# The core of a twist, and pages

The core of a twist is a circle of a page that is moved by the page turn, so its class in the first
homology is that of the circle.  All pages of an open book have the same type, and a twist does not
change it.

## Main results

* `RefinedNotions.ClosedTwist.hasInfiniteCore_of_turn`: the core.
* `RefinedNotions.ClosedTwist.isOfType_turnedPage`: the pages of an open book.
* `RefinedNotions.ClosedTwist.isOfType_retwistedPage`: the pages after a twist.
-/

open Set SingularHomology FloerAnalysis FloerTheory.NegativeDefinite Manifold3
open FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- A circle of infinite order in the first homology has infinite order after the page turn. -/
theorem hasInfiniteCore_of_turn {X : BasedThreeManifold} {n : ℕ} {L : Knot.Link (𝓡 3) X.carrier n}
    {T : Knot.Tube L} {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (h : IsTurnedBook X.orientation T ρ H) {c : C(Circle, X.carrier)}
    (hc : ¬IsOfFinAddOrder (integralH1.map c windingOne)) {C : Knot.Link (𝓡 3) X.carrier 1} {t₀ : ℝ}
    (hC : ∀ t, C 0 t = H t₀ (c (Circle.exp t))) : HasInfiniteCore C := by
  intro c' hc'
  have h1 : c.Homotopic c' := ⟨{
    toFun := fun p => H (p.1 * t₀) (c p.2)
    continuous_toFun := h.contMDiff.continuous.comp
      (f := fun p : unitInterval × Circle => ((p.1 : ℝ) * t₀, c p.2)) (by fun_prop)
    map_zero_left := fun u => by simp [h.turn_zero]
    map_one_left := fun u => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      simp [hc', hC] }⟩
  rwa [← integralH1.map_eq_of_homotopic h1]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {o : Manifold.Orientation (𝓡 3) M} {ρ : M → ℂ} {g b p : ℕ}

/-- All pages of an open book have the same type. -/
theorem isOfType_turnedPage (hB : IsSupportingOpenBook.IsOpenBook o L ρ)
    (h : Surface.IsOfType ↥({q | ρ q = 1} \ L.carrier) g b p) (z : Circle) :
    Surface.IsOfType ↥({q | z * ρ q = 1} \ L.carrier) g b p := by
  obtain ⟨T, H, hH, -⟩ := exists_isTurnedBook hB isOpen_univ (subset_univ _)
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine h.of_homeomorph ((H t).toHomeomorph.subtype fun q => ?_).symm
  by_cases hq : q ∈ L.carrier
  · exact iff_of_false (fun h1 => h1.2 hq) fun h1 => h1.2 ((hH.turn_of_mem t hq).symm ▸ hq)
  · exact and_congr (Iff.of_eq (congrArg (· = 1) (hH.angle_turn t hq).symm))
      (iff_of_true hq (hH.turn_notMem t hq))

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {L' : Knot.Link (𝓡 3) N n} {o' : Manifold.Orientation (𝓡 3) N} {T : Knot.Tube L}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {T' : Knot.Tube L'} {ρ' : N → ℂ} {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
  {A : ℂ → M} {ι : M → N} {f : ℂ → ℂ}

/-- The pages have the same type after the monodromy is changed along an annulus. -/
theorem isOfType_retwistedPage (hU : IsRetwisted f o T ρ H o' T' ρ' H' A ι)
    (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)
    (ht : Surface.IsOfType ↥({q | ρ q = 1} \ L.carrier) g b p) :
    Surface.IsOfType ↥({q | ρ' q = 1} \ L'.carrier) g b p :=
  ht.of_homeomorph (OpenBookClass.nonempty_homeomorph_page hU h hA fun hc => by
    simpa using congrArg Complex.re hc).some

end RefinedNotions.ClosedTwist

end
