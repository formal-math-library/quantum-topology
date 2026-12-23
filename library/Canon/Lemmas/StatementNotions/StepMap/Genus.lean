/-
The genus under equivalences of the circles.
-/
import Canon.FloerAnalysis.Naturality.SmallPerturbation
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The genus under equivalences of the circles

A step that changes the upper or the lower circles keeps the others, so the two diagrams have
equally many circles and the same genus.

## Main results

* `StatementNotions.genus_eq_of_upperStep`, `StatementNotions.genus_eq_of_lowerStep`: the genus stays.
* `StatementNotions.isImageDiagram_refl`: a diagram is its own image under the identity.
-/

open FloerAnalysis HeegaardFloer

open scoped Manifold ContDiff

namespace StatementNotions

/-- Two families of pairwise disjoint circles with the same images have equally many. -/
theorem card_eq_of_range_eq {S S' : Type} {e : S → S'} (he : Function.Injective e) {p q : ℕ}
    {γ : Fin p → Circle → S} {δ : Fin q → Circle → S'}
    (hγ : Pairwise fun i j => Disjoint (Set.range (γ i)) (Set.range (γ j)))
    (hδ : Pairwise fun i j => Disjoint (Set.range (δ i)) (Set.range (δ j)))
    (h : (Set.range fun i => Set.range (e ∘ γ i)) = Set.range (Set.range ∘ δ)) : p = q := by
  have inj : ∀ {T : Type} {k : ℕ} {ζ : Fin k → Circle → T},
      (Pairwise fun i j => Disjoint (Set.range (ζ i)) (Set.range (ζ j))) →
      Function.Injective fun i => Set.range (ζ i) := fun {T k ζ} hζ i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hζ hne) ⟨1, rfl⟩ (hij.le ⟨1, rfl⟩)
  have hp : Function.Injective fun i => Set.range (e ∘ γ i) := fun i j hij => inj hγ (by
    simpa only [Set.range_comp, (Set.image_injective.2 he).eq_iff] using hij)
  have := congrArg Set.ncard h
  rwa [Set.ncard_range_of_injective hp, Set.ncard_range_of_injective (f := Set.range ∘ δ) (inj hδ),
    Nat.card_fin, Nat.card_fin] at this

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The circles of one handlebody of a diagram are pairwise disjoint. -/
theorem pairwise_disjoint_circles (D : AnalyticDiagram X.orientation) :
    (Pairwise fun i j => Disjoint (Set.range (D.lower i)) (Set.range (D.lower j))) ∧
      Pairwise fun i j => Disjoint (Set.range (D.upper i)) (Set.range (D.upper j)) :=
  have h := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower) (b := D.upper)
    fun _ _ => ⟨rfl, rfl⟩
  ⟨h.1.disjoint, h.2.1.disjoint⟩

/-- Isotopies and handleslides of the upper circles keep the genus. -/
theorem genus_eq_of_upperStep (σ : UpperTriangleStep f s D J D' J') : D'.genus = D.genus := by
  have := card_eq_of_range_eq σ.surfaceEquiv.injective (pairwise_disjoint_circles D).1
    (pairwise_disjoint_circles D').1 σ.lower_eq
  omega

/-- Isotopies and handleslides of the lower circles keep the genus. -/
theorem genus_eq_of_lowerStep (σ : LowerTriangleStep f s D J D' J') : D'.genus = D.genus := by
  have := card_eq_of_range_eq σ.surfaceEquiv.injective (pairwise_disjoint_circles D).2
    (pairwise_disjoint_circles D').2 σ.upper_eq
  omega

/-- A diagram is its own image under the identity. -/
theorem isImageDiagram_refl (D : AnalyticDiagram X.orientation) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D (Homeomorph.refl D.Surface) := by
  simp only [IsImageDiagram, Diffeomorph.coe_refl, Set.image_id]
  exact ⟨trivial, trivial, trivial, rfl, trivial, trivial, rfl⟩

end StatementNotions
