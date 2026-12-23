/-
Maps near homeomorphisms with prescribed values on a set.
-/
import Canon.Lemmas.TopologicalFour.Shrinking

/-!
# The controlled shrinking criterion

A map is near homeomorphisms relative to a set `A` when, for every `ε`, some homeomorphism agrees
with it on `A` and is `ε`-close to it everywhere.  Such maps compose, and a surjection of compact
metric spaces is one when it can be shrunk by homeomorphisms supported in an open set off `A`.

* `TopologicalFour.exists_homeomorph_comp_eqOn`: composites of such maps are such maps;
* `TopologicalFour.exists_homeomorph_of_shrinking_supportedIn`: the criterion with supports.
-/

open Metric Set

namespace TopologicalFour

/-- Shrinking by homeomorphisms which fix the points outside `U` gives homeomorphisms near `f`
which agree with it outside `U` and carry `U` onto the complement of the image of the rest. -/
theorem exists_homeomorph_of_shrinking_supportedIn {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y] {f : X → Y} (hc : Continuous f)
    (hs : Function.Surjective f) {U : Set X}
    (hf : ∀ ε > 0, ∃ h : X ≃ₜ X, (∀ x, x ∉ U → h x = x) ∧ (∀ x, dist (f (h x)) (f x) < ε) ∧
      ∀ y, diam (h '' (f ⁻¹' {y})) < ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X ≃ₜ Y, (∀ x, x ∉ U → g x = f x) ∧ g '' U = (f '' Uᶜ)ᶜ ∧
      ∀ x, dist (g x) (f x) < ε := by
  obtain ⟨g, hgU, hg⟩ := exists_homeomorph_eqOn_of_forall_exists_shrinking hc hs (A := Uᶜ) hf hε
  refine ⟨g, hgU, ?_, hg⟩
  rw [← hgU.image_eq, image_compl_eq g.bijective, compl_compl]

/-- If `f` is near homeomorphisms agreeing with it on `A` and `g` near homeomorphisms agreeing
with it on a set that contains `f '' A`, then `g ∘ f` is near homeomorphisms agreeing with it
on `A`. -/
theorem exists_homeomorph_comp_eqOn {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y]
    [CompactSpace Y] [MetricSpace Z] {f : X → Y} {g : Y → Z} (hg : Continuous g) {A : Set X}
    {B : Set Y} (hAB : MapsTo f A B)
    (hf : ∀ ε > 0, ∃ φ : X ≃ₜ Y, EqOn φ f A ∧ ∀ x, dist (φ x) (f x) < ε)
    (hg' : ∀ ε > 0, ∃ ψ : Y ≃ₜ Z, EqOn ψ g B ∧ ∀ y, dist (ψ y) (g y) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : X ≃ₜ Z, EqOn θ (g ∘ f) A ∧ ∀ x, dist (θ x) (g (f x)) < ε := by
  obtain ⟨ψ, hψA, hψ⟩ := hg' (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) (ε / 2) (half_pos hε)
  obtain ⟨φ, hφA, hφ⟩ := hf η hη
  refine ⟨φ.trans ψ, fun a ha => ?_, fun x => ?_⟩
  · simp [hφA ha, hψA (hAB ha)]
  · calc dist (ψ (φ x)) (g (f x))
        ≤ dist (ψ (φ x)) (g (φ x)) + dist (g (φ x)) (g (f x)) := dist_triangle _ _ _
      _ < ε := by linarith [hψ (φ x), hmod (hφ x)]

end TopologicalFour
