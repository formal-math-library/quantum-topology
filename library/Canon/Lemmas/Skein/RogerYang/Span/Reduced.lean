/-
The reduced links of the skein module of arcs and links.
-/
import Canon.Lemmas.Skein.RogerYang.Span.IdealArc
import Canon.Lemmas.Skein.RogerYang.Span.Induction

/-!
# Reduced links

A reduced link is crossingless, has no inessential component and has at most one end at every
puncture.  As an arc with simple ends joins two punctures, it is essential, so only knots have to
be removed from a crossingless link with simple ends to reduce it.

## Main definitions

* `Skein.RogerYang.Span.crossinglessSet`: classes of crossingless links with simple ends.
* `Skein.RogerYang.Span.reducedSet`: the classes of the reduced links.

## Main statements

* `Skein.RogerYang.Span.span_reduced_eq_top_of`: the reduced links span, given resolution of
  crossings and removal of discs.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Skein.RogerYang.Span

open Straighten

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S] {ι : S → Sbar}

/-- The classes of the crossingless links with at most one end at every puncture. -/
def crossinglessSet (ι : S → Sbar) (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R]
    (s : Rˣ) (u : ↥(range ι)ᶜ → Rˣ) : Set (SkeinModule o R s u) :=
  {x | ∃ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ HasSimpleEnds a ∧
      x = SkeinModule.mk o R s u L}

/-- The classes of the reduced links: crossingless, without inessential component, and with at
most one end at every puncture. -/
def reducedSet (ι : S → Sbar) (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R]
    (s : Rˣ) (u : ↥(range ι)ᶜ → Rˣ) : Set (SkeinModule o R s u) :=
  {x | ∃ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a ∧ IsEssentialParam L c a ∧
      HasSimpleEnds a ∧ x = SkeinModule.mk o R s u L}

variable {o : Manifold.Orientation (𝓡 2) Sbar} {R : Type*} [CommRing R] {s : Rˣ}
  {u : ↥(range ι)ᶜ → Rˣ}

/-- **The reduced links span**, given that two ends at one puncture merge, that crossings resolve
and that a knot bounding a disc with at most one puncture is a scalar. -/
theorem span_reduced_eq_top_of (hι : IsEmbedding ι)
    {χ : Sbar → OpenPartialHomeomorph Sbar ℂ}
    (hχ : ∀ v ∈ (range ι)ᶜ, IsEndChart (range ι)ᶜ (χ v) v)
    (hmerge : ∀ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ)
      (h : IsLinkParam (range ι)ᶜ c a), (∀ j e, HasStraightEnd χ a j e) → ¬ HasSimpleEnds a →
      SkeinModule.mk o R s u (linkOf h) ∈ Submodule.span R (fewerArcsSet o R s u m))
    (hresolve : simpleEndsSet o R s u χ ⊆ Submodule.span R (crossinglessSet ι o R s u))
    (hdisc : ∀ (L : Link (range ι)ᶜ) (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ)
      (a : Fin m → ℝ × ℝ → Sbar × ℝ) (i : Fin n), L.IsCrossingless c a → HasSimpleEnds a →
      (∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range (fun s => (c i (s, 0)).1) ∧
        (d '' {z | ‖(z : ℂ)‖ < 1} \ range ι).Subsingleton) →
      ∃ (L' : Link (range ι)ᶜ) (n' m' : ℕ) (c' : Fin n' → ℝ × ℝ → Sbar × ℝ)
        (a' : Fin m' → ℝ × ℝ → Sbar × ℝ) (r : R), n' < n ∧ L'.IsCrossingless c' a' ∧
          HasSimpleEnds a' ∧ SkeinModule.mk o R s u L = r • SkeinModule.mk o R s u L') :
    Submodule.span R (reducedSet ι o R s u) = ⊤ := by
  have h1 : Submodule.span R (crossinglessSet ι o R s u) = ⊤ := by
    rw [eq_top_iff, ← span_simpleEnds_eq_top hχ hmerge, Submodule.span_le]
    exact hresolve
  rw [eq_top_iff, ← h1, Submodule.span_le]
  rintro _ ⟨L, n, m, c, a, hL, ha, rfl⟩
  induction n using Nat.strong_induction_on generalizing L m with
  | _ n ih =>
    by_cases h : IsEssentialParam L c a
    · exact Submodule.subset_span ⟨L, n, m, c, a, hL, h, ha, rfl⟩
    · obtain ⟨i, hi⟩ := not_forall_not.1 fun hloop =>
        h (isEssentialParam_of_hasSimpleEnds hL ha hloop)
      obtain ⟨L', n', m', c', a', r, hlt, hL', ha', e⟩ := hdisc L n m c a i hL ha hi
      rw [e]
      exact Submodule.smul_mem _ r (ih n' hlt L' m' c' a' hL' ha')

end Skein.RogerYang.Span
