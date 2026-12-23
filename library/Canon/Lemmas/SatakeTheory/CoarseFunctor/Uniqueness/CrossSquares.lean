import Canon.LanglandsStatement.SatakeFunctor.RootSet
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.LanglandsSpectral.HK.GlobalChainPush

/-!
# Squares of maps from chains on the curve to chains on discs

For a smooth projective curve a map from a chain on the curve to a chain on discs has an inverse
image along every morphism of chains on the curve, over the algebra of the source, and an image
along every map of the algebra of the chain on discs.

## Main results

* `SatakeTheory.CoarseFunctor.exists_postcomp_eq_precomp`: the inverse image.
* `SatakeTheory.CoarseFunctor.exists_precomp_eq_postcomp`: the image, with the runs of steps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
  LanglandsSpectral InfinityCat

namespace SatakeTheory.CoarseFunctor

/-- Runs of steps are kept by an identification of operations. -/
theorem exists_isComap_of_comp_eq {ρ ρ' : FactorisationOperation.{w}} (e : ρ = ρ') {f : ρ ⟶ ρ'}
    (h : eqToHom e.symm ≫ f ≫ eqToHom rfl = 𝟙 ρ') (D : RootSet ρ) :
    ∃ D' : RootSet ρ', RootSet.IsComap f D D' := by
  subst e
  obtain rfl : f = 𝟙 ρ := by simpa using h
  exact ⟨D, RootSet.isComap_id_iff.2 rfl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A A' : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G}

/-- **The inverse image of a map to a chain on discs** along a morphism of chains on the curve. -/
theorem exists_postcomp_eq_precomp (a : A ⟶ A') (f' : CrossChain A' B') :
    ∃ (B : ColourChain.{u, w} X G) (f : CrossChain A B) (h : B ⟶ B'),
      f.postcomp h = f'.precomp a ∧ ∀ z : B.chain.algebra, ∃ y : A.algebra,
        (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom z =
          f'.map.hom ((GlobalChain.Hom.map a).hom y) := by
  let o : CrossMap A.operation B'.operation := f'.operation.precomp (GlobalChain.Hom.operation a)
  let f := CrossChain.toRestrict A o (𝟙 A.algebra)
  obtain ⟨h, ⟨-, hm, hh⟩, -⟩ := CrossChain.existsUnique_factor
    (B := CrossChain.restrictChain A o (𝟙 A.algebra)) (𝟙 B'.operation) f (f'.precomp a)
    (GlobalChain.Hom.map a ≫ f'.map)
    (Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) o)
    (Category.id_comp (GlobalChain.Hom.map a ≫ f'.map))
  exact ⟨_, f, h, hh, fun z => ⟨z, DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hm) z⟩⟩

/-- **The image of a map to a chain on discs** along a map of the algebra of that chain. -/
theorem exists_precomp_eq_postcomp (f : CrossChain A B) {R : CommAlgCat.{u} k}
    (φ : B.chain.algebra ⟶ R) (D : RootSet B.chain.operation) :
    ∃ (B' : ColourChain.{u, w} X G)
      (f' : CrossChain (GlobalChain.push A (𝟙 A.operation) (f.map ≫ φ)) B') (h : B ⟶ B')
      (D' : RootSet B'.chain.operation),
      f.postcomp h = f'.precomp (GlobalChain.toPush A (𝟙 A.operation) (f.map ≫ φ)) ∧
        RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D' ∧
          Function.Injective f'.map.hom ∧
            ChainPoint.Hom.map (ColourChain.Hom.chain h) = φ ≫ f'.map := by
  let A' := GlobalChain.push A (𝟙 A.operation) (f.map ≫ φ)
  let o : CrossMap A'.operation B.operation := f.operation
  let f' := CrossChain.toRestrict A' o (𝟙 R)
  have e₁ : f.operation.postcomp (𝟙 B.operation) = o.precomp (𝟙 A.operation) :=
    (Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{w}) _).trans
      (Category.id_comp (obj := Operation HeckeActionOperad.toFinPtd.{w}) _).symm
  obtain ⟨h, ⟨ho, hm, hh⟩, -⟩ := CrossChain.existsUnique_factor
    (C := CrossChain.restrictChain A' o (𝟙 R)) (𝟙 B.operation) f
    (f'.precomp (GlobalChain.toPush A (𝟙 A.operation) (f.map ≫ φ))) φ e₁
    (Category.comp_id (f.map ≫ φ)).symm
  obtain ⟨D', hD'⟩ := exists_isComap_of_comp_eq B.operation_eq
    ((ColourChain.Hom.operation_eq h).trans ((congrArg _ ho).trans
      (ColourOperation.toFactorisation.map_id B.operation))) D
  exact ⟨_, f', h, D', hh, hD', fun _ _ h => h, hm.trans (Category.comp_id φ).symm⟩

end SatakeTheory.CoarseFunctor
