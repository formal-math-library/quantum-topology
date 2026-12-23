import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.MainEquivalence.AffineQuotient

/-!
# Equivariant maps give maps of quotient stacks

An equivariant map of affine schemes with an action of an affine group gives a map of the quotient
stacks over the classifying stack.

## Main results

* `SSet.IsUniversalMapTo.exists_lift`: a map to a left fibration over `S`, given on the source of a
  universal map, extends strictly over `S`.
* `MainEquivalence.IsAffineQuotient.exists_map`: the map of the quotient stacks.
-/

universe u

open CategoryTheory SSet InfinityCat DerivedGeometry SatakeTheory.DerivedFoundations

noncomputable section

namespace SSet

variable {B : SSet.{u}} [Quasicategory B] {P : ObjectProperty (Over B)} {T U S W : Over B}

/-- A map to a left fibration over `S`, given on the source of a universal map, extends to the
target, strictly over `S`. -/
theorem IsUniversalMapTo.exists_lift {η : T ⟶ U} (hη : IsUniversalMapTo P η)
    (hS : leftFibrations S.hom) (hPS : P S) (hW : leftFibrations W.hom) (hPW : P W) {φ : W ⟶ S}
    (hφ : leftFibrations φ.left) {b : U ⟶ S} {τ : T ⟶ W} (hτ : τ ≫ φ = η ≫ b) :
    ∃ θ : U ⟶ W, θ ≫ φ = b ∧ AreNaturallyEquivalentOver W.hom τ.left (η ≫ θ).left := by
  have := hS.innerFibration
  have : Quasicategory S.left := quasicategory_of_innerFibration S.hom
  let g : Over.mk (η.left ≫ b.left) ⟶ Over.mk b.left := Over.homMk η.left rfl
  have hg : IsLocalAlong g (Over.mk φ.left) := by
    have h := (hη.2.2 S hS hPS).isWeakEquivalence_precomp_lift hS hW φ hφ (hη.2.2 W hW hPW) b
    have (T : Over S.left) : KanComplex (mapOver T.hom (Over.mk φ.left).hom) :=
      hφ.kanComplex_mapOver T.hom
    exact (isLocalAlong_iff_isEquivalence_precomp g (Over.mk φ.left)).2
      ((isEquivalence_iff_isWeakEquivalence _).2 h)
  obtain ⟨F, hF⟩ := hg.exists_comp_areNaturallyEquivalentOver (Q := Over.mk φ.left) hφ
    (Over.homMk τ.left (congrArg CommaMorphism.left hτ))
  have := hW.innerFibration
  obtain ⟨K, K₀, K₁, hK, hi⟩ := hF.exists_invertibleTransformation
  have hθ : F.left ≫ W.hom = U.hom := by
    rw [← Over.w φ, ← Over.w b, ← Category.assoc]
    exact congrArg (· ≫ S.hom) (Over.w F)
  refine ⟨Over.homMk F.left hθ, Over.OverMorphism.ext (Over.w F),
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hW)
      (areNaturallyEquivalentOver_of_transformation K K₀ K₁ ?_ hi)⟩
  rw [Over.w (η ≫ Over.homMk F.left hθ), ← Over.w (η ≫ b)]
  refine (congrArg (K ≫ ·) (Over.w φ).symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ S.hom) (hK.trans (congrArg (_ ≫ ·) (Over.w (g ≫ F))))).trans
      (Category.assoc _ _ _)))

end SSet

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

/-- **Equivariant maps give maps of the quotient stacks** over the classifying stack. -/
theorem IsAffineQuotient.exists_map {R' : Type u} [CommRing R'] [Algebra k R'] {Z' : Prestack k}
    {c' : AffineCoaction k H R'}
    {ζ' : (ClassicalPrestack.quotient (affineAction c')).animatedPoints ⟶ Z'.obj} {f' : Z' ⟶ BG}
    (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f)
    (h' : IsAffineQuotient η c' ζ' f') (φ : (affineAction c').Hom (affineAction c)) :
    ∃ θ : Z' ⟶ Z, θ ≫ f = f' ∧ AreNaturallyEquivalentOver Z.proj
      (nerveMap (ClassicalPrestack.quotientMap φ).toFunctor ≫ ζ.left)
      (ζ'.left ≫ Prestack.Hom.points θ) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨θ, hθ, e⟩ := h'.isUniversalMapTo.exists_lift hη.1 hη.2.1 h.isUniversalMapTo.1
    h.isUniversalMapTo.2.1 (φ := f.hom) h.leftFibrations_points (b := f'.hom)
    (τ := ClassicalPrestack.animatedPointsMap (ClassicalPrestack.quotientMap φ) ≫ ζ)
    (Over.OverMorphism.ext ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.comp_points).trans
      h'.comp_points.symm)))
  exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ, e⟩

end MainEquivalence

end
