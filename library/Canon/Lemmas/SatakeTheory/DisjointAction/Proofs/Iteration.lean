import Canon.Lemmas.LanglandsSpectral.HK.CommutingSquares
import Canon.Lemmas.SatakeTheory.DisjointAction.CartesianTransport
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.DisjointColour
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.DisjointFamily
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.RestrictCoCartesian
import Canon.Lemmas.SatakeTheory.DisjointAction.PullPushOf

/-!
# Iterated Hecke functors over the disjoint locus

Squares of operations that start in a tuple `P` of colours have canonical equivalences over the
operations under `P`.  Over the locus where the points of two colours are disjoint, acting by their
convolution is compared with acting in turn by the pull-push of the comparison of the convolution
with the exterior product.

## Main results

* `SatakeTheory.nonempty_canonicalEquivalence_under`
* `SatakeTheory.exists_isPullPushOf_disjointRestriction`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry SSet InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- **Commutative squares that start in one object have canonical equivalences** over the objects
under it. -/
theorem nonempty_canonicalEquivalence_under {C : Type (u + 1)} [Category.{0} C] {Z : SSet.{u + 1}}
    {p : Z ⟶ nerve C} (hp : IsCoCartesianFibration p) {a b b' c : C} {f : a ⟶ b} {g : b ⟶ c}
    {f' : a ⟶ b'} {g' : b' ⟶ c} (w : f' ≫ g' = f ≫ g) :
    Nonempty ((w : f' ≫ g' = f ≫ g) ×' (d : Edge _ _) ×
      (σ : Edge.CompStruct (nerve.edgeMk (Under.homMk f : Under.mk (𝟙 a) ⟶ Under.mk f))
        (nerve.edgeMk (Under.homMk g : Under.mk f ⟶ Under.mk (f ≫ g))) d) ×
      (σ' : Edge.CompStruct (nerve.edgeMk (Under.homMk f' : Under.mk (𝟙 a) ⟶ Under.mk f'))
        (nerve.edgeMk (Under.homMk g' w : Under.mk f' ⟶ Under.mk (f ≫ g))) d) ×
      CanonicalEquivalence (pullback.snd p (nerveMap (Under.forget a))) σ σ') := by
  obtain ⟨d, σ, σ', ⟨h⟩⟩ := exists_canonicalEquivalence_of_comp_eq
    (hp.of_isPullback (IsPullback.of_hasPullback p (nerveMap (Under.forget a))))
    (f := (Under.homMk f : Under.mk (𝟙 a) ⟶ Under.mk f))
    (g := (Under.homMk g : Under.mk f ⟶ Under.mk (f ≫ g)))
    (f' := (Under.homMk f' : Under.mk (𝟙 a) ⟶ Under.mk f'))
    (g' := Under.homMk g' w) (Under.UnderMorphism.ext w.symm)
  exact ⟨w, d, σ, σ', h⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {Z : SSet.{u + 1}}
  {r : Z ⟶ globalAutomorphicFamily χ hχ}

include hH in
/-- **Iteration over the disjoint locus**: over the locus where the points of two colours are
disjoint, the canonical equivalence of acting by their convolution with acting in turn is the
pull-push of that of the convolution with their exterior product. -/
theorem exists_isPullPushOf_disjointRestriction
    (hZ : IsCoCartesianFibration (r ≫ globalAutomorphicFamily.proj χ hχ))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ globalAutomorphicFamily.proj χ hχ) e →
      IsUniversalGlobalEdge χ hχ (r.app _ e).1) (n m : ℕ) :
    let canonical {a b b' c : HeckeActionOperad.{u + 1}} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b')
        (g' : b' ⟶ c) :=
      (w : f' ≫ g' = f ≫ g) ×' (d : Edge _ _) ×
        (σ : Edge.CompStruct (nerve.edgeMk (Under.homMk f : Under.mk (𝟙 a) ⟶ Under.mk f))
          (nerve.edgeMk (Under.homMk g : Under.mk f ⟶ Under.mk (f ≫ g))) d) ×
        (σ' : Edge.CompStruct (nerve.edgeMk (Under.homMk f' : Under.mk (𝟙 a) ⟶ Under.mk f'))
          (nerve.edgeMk (Under.homMk g' w : Under.mk f' ⟶ Under.mk (f ≫ g))) d) ×
        CanonicalEquivalence (pullback.snd (r ≫ globalAutomorphicFamily.proj χ hχ)
          (nerveMap (Under.forget a))) σ σ'
    ∃ (E : canonical (convolveMap n m) (heckeMap (n + m + 1)) (actFirstMap n m) (actSecondMap n m))
      (D : canonical (convolveMap n m) (disjointMap n m) (exteriorMap n m) (𝟙 _)),
      E.2.2.2.2.IsPullPushOf D.2.2.2.2 (disjointRestriction χ hχ (pairObject n m) r) := by
  let P := pairObject.{u + 1} n m
  have hq := isCoCartesianFibration_disjointFamily_proj hH χ hχ P
  have : InnerFibration (disjointRestriction χ hχ P r).right.hom := hq.1
  have := (hZ.of_isPullback (IsPullback.of_hasPullback (r ≫ globalAutomorphicFamily.proj χ hχ)
    (nerveMap (Under.forget P)))).1
  have hR := fun e => isCoCartesianEdge_restrict (e := e) hH χ hχ P hZ hr
  refine (nonempty_canonicalEquivalence_under hZ
    (LanglandsSpectral.convolveMap_comp_heckeMap n m).symm).elim fun E =>
    (nonempty_canonicalEquivalence_under hZ
      (LanglandsSpectral.convolveMap_comp_disjointMap n m).symm).elim fun D =>
    ⟨E, D, CanonicalEquivalence.isPullPushOf (R := disjointRestriction χ hχ P r) hR
      (fun z hz ⟨e₂, h₂, H₂⟩ ⟨e₁, h₁, H₁⟩ => ?_) _ _⟩
  obtain ⟨T, hT⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (nerve.edgeMk (Under.homMk (disjointMap n m) :
      Under.mk (convolveMap n m) ⟶ Under.mk (convolveMap n m ≫ disjointMap n m)))
  exact isCartesianEdge_of_isEquivalence hq hT
    (DisjointAction.isEquivalence_disjointMap hH χ hχ rfl hq rfl hT)
    (IsCoCartesianEdge.second_of_triangle hq.1 z (H₂ ▸ hR e₂ h₂) (H₁ ▸ hR e₁ h₁))
    ((SSet.δ_naturality_apply (disjointFamily.proj χ hχ P) 0 z).trans
      ((congrArg (SimplicialObject.δ (nerve (Under P)) 0) hz :).trans D.2.2.1.d₀))

end SatakeTheory

end
