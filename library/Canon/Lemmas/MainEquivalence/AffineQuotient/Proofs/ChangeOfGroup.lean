import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.StacksWithLoops

/-!
# Equivariant maps along homomorphisms give maps of quotient stacks

Let `G' ⟶ G` be a homomorphism of affine groups.  A map `X' ⟶ X` of affine schemes that is
equivariant along it gives a map of the quotient stacks over that of the classifying stacks.

## Main definitions and results

* `MainEquivalence.quotientMapAlong`: the map of quotient prestacks.
* `MainEquivalence.IsAffineQuotient.exists_map_along`: the map of quotient stacks.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry HopfAlgebra InfinityCat SatakeTheory.DerivedFoundations SSet

namespace MainEquivalence

section Points

variable {k H H' R R' : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {c : AffineCoaction k H R} {c' : AffineCoaction k H' R'} {π : H →ₐc[k] H'} {ρ : R →ₐ[k] R'}
  (h : c'.coact.comp ρ = (Algebra.TensorProduct.map (π : H →ₐ[k] H') ρ).comp c.coact)

include h in
/-- An equivariant map takes translates to translates. -/
theorem translate_comp_of_equivariant {A : CommAlgCat.{u} k} (g : Points k H' A)
    (x : R' →ₐ[k] A) : (translate c'.coact (algHom g) x).comp ρ =
      translate c.coact (algHom (pointsPrecomp π A g)) (x.comp ρ) := by
  refine (congrArg (Algebra.TensorProduct.productMap (algHom g) x).comp h).trans ?_
  refine congrArg (AlgHom.comp · c.coact) (?_ : (Algebra.TensorProduct.productMap (algHom g) x).comp
    (Algebra.TensorProduct.map (π : H →ₐ[k] H') ρ) = _)
  ext <;> simp
  rfl

/-- The map of quotient prestacks of an equivariant map along a homomorphism. -/
def quotientMapAlong : (ClassicalPrestack.quotient (affineAction c')).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.quotient (affineAction c)).toBasedCategory where
  obj a := ⟨a.base, CommAlgCat.ofHom (a.point.hom.comp ρ)⟩
  map {a b} f := ⟨f.base, pointsPrecomp π b.base f.elem, CommAlgCat.hom_ext
    ((translate_comp_of_equivariant h f.elem (f.base.hom.comp a.point.hom)).symm.trans
      (congrArg (fun x : CommAlgCat.of k R' ⟶ b.base => x.hom.comp ρ) f.act_map))⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (pointsPrecomp π a.base))
  map_comp {_ _ b} _ g := ActedFunctor.QuotientPoint.Hom.ext rfl
    (map_mul (pointsPrecomp π b.base) g.elem _)
  w := rfl

end Points

variable {k H H' R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {c : AffineCoaction k H R} {c' : AffineCoaction k H' R'} {π : H →ₐc[k] H'} {ρ : R →ₐ[k] R'}
  {B B' Z Z' : Prestack k} {η : classifyingPoints k H ⟶ B.obj}
  {η' : classifyingPoints k H' ⟶ B'.obj}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ B}
  {ζ' : (ClassicalPrestack.quotient (affineAction c')).animatedPoints ⟶ Z'.obj} {f' : Z' ⟶ B'}
  {b : B' ⟶ B}

/-- **Equivariant maps along homomorphisms give maps of quotient stacks**, over the map of
classifying stacks of the homomorphism. -/
theorem IsAffineQuotient.exists_map_along (hη : IsClassifyingStack k H η)
    (hζ : IsAffineQuotient η c ζ f) (hζ' : IsAffineQuotient η' c' ζ' f')
    (hb : IsInducedClassifyingMap π η' η b)
    (h : c'.coact.comp ρ = (Algebra.TensorProduct.map (π : H →ₐ[k] H') ρ).comp c.coact) :
    ∃ θ : Z' ⟶ Z, θ ≫ f = f' ≫ b ∧ AreNaturallyEquivalentOver Z.proj
      (nerveMap (quotientMapAlong h).toFunctor ≫ ζ.left) (ζ'.left ≫ Prestack.Hom.points θ) := by
  have := animatedAlgebras.quasicategory k
  have h₁ : ((ClassicalPrestack.animatedPointsMap (quotientMapAlong h) ≫ ζ) ≫ f.hom).left =
      nerveMap (affineAction c').torsorFunctor ≫ (classifyingPointsMap π).left ≫ η.left :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hζ.comp_points)
  have h₂ : (ζ' ≫ f'.hom ≫ b.hom).left =
      nerveMap (affineAction c').torsorFunctor ≫ η'.left ≫ b.hom.left :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b.hom.left) hζ'.comp_points).trans
      (Category.assoc _ _ _))
  obtain ⟨τ, hτ, e⟩ := exists_comp_eq_of_areNaturallyEquivalentOver (S := B.obj) (φ := f.hom)
    hζ.leftFibrations_points Z.property
    (τ := ClassicalPrestack.animatedPointsMap (quotientMapAlong h) ≫ ζ) (g := ζ' ≫ f'.hom ≫ b.hom)
    (by
      rw [h₁, h₂]
      exact CatTransfer.areNaturallyEquivalentOver_symm
        (leftFibrations.isCoCartesianFibration B.property)
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ hb))
  obtain ⟨θ, hθ, e'⟩ := hζ'.isUniversalMapTo.exists_lift hη.1 hη.2.1 hζ.isUniversalMapTo.1
    hζ.isUniversalMapTo.2.1 (φ := f.hom) hζ.leftFibrations_points (b := f'.hom ≫ b.hom) hτ
  exact ⟨ObjectProperty.homMk θ, ObjectProperty.hom_ext _ hθ,
    CatTransfer.areNaturallyEquivalentOver_trans (leftFibrations.isCoCartesianFibration Z.property)
      e e'⟩

end MainEquivalence

end
