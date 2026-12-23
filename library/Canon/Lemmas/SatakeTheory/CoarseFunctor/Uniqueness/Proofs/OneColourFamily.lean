import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.OneColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RescaledFamily

/-!
# The automorphic family does not depend on the identification of ratios for one colour

The automorphic family is formed with an identification of the ratios of a line with relative
determinants.  Two identifications differ by a unit.  Where this unit has natural square roots, the
two families agree over the operators with at most one colour.

## Main results

* `SatakeTheory.CoarseFunctor.exists_oneColourIso`: the isomorphism.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ χ' : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ')

/-- **The families of two identifications** agree over the operators with at most one colour, if
the unit between them has natural square roots. -/
theorem exists_oneColourIso
    (w : ∀ (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
      (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (_ : CrossChain A B)
      (_ : RootSet B.chain.operation), (B.chain.algebra)ˣ)
    (hw : ∀ (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
      (B : ColourChain.{u, u + 1} X (hopfGroup k H)) (f : CrossChain A B)
      (D : RootSet B.chain.operation), A.operation.src.points.index.card ≤ 1 →
      IsReduced B.chain.algebra → ∀ a : f.LineRatio L D.before D.after rfl rfl,
        χ' f D a = (w A B f D * w A B f D) • χ f D a)
    (hw' : ∀ {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
      {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : CrossChain A B} {f' : CrossChain A' B'}
      {a : A ⟶ A'} {h : B ⟶ B'} (_ : f.postcomp h = f'.precomp a) {D : RootSet B.chain.operation}
      {D' : RootSet B'.chain.operation}
      (_ : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D'),
      A.operation.src.points.index.card ≤ 1 → A'.operation.src.points.index.card ≤ 1 →
      IsReduced B.chain.algebra → IsReduced B'.chain.algebra →
        (ChainPoint.Hom.map (ColourChain.Hom.chain h)).hom (w A B f D : B.chain.algebra) =
          w A' B' f' D') :
    ∃ e : pullback (globalAutomorphicFamily.proj χ hχ) (nerveMap oneColourToHecke.{u + 1}) ≅
        pullback (globalAutomorphicFamily.proj χ' hχ') (nerveMap oneColourToHecke.{u + 1}),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      e.hom ≫ pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ' hχ' =
        pullback.fst _ _ ≫ globalAutomorphicFamily.keepColours χ hχ ∧
      ∀ (Z : SSet.{u + 1}) (z : Z ⟶ pullback (globalAutomorphicFamily.proj χ hχ)
          (nerveMap oneColourToHecke.{u + 1})) (F : Z ⟶ (halfTwisted L : SSet.{u + 1})),
        z ≫ pullback.fst _ _ =
            F ≫ globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι →
          z ≫ e.hom ≫ pullback.fst _ _ =
            F ≫ globalAutomorphicFamily.fromBunSheaves χ' hχ' ≫ (fibre _ _).ι := by
  let W : RatioRoots χ χ' :=
    { unit := fun f D => w _ _ f D
      ratio_eq := fun f D => hw _ _ f D
      map_unit := fun {_ _ _ _ _ _ _ _} e {_ _} hD => hw' e hD }
  have hG (x : IsOneColour.{u + 1}.FullSubcategory) :
      (oneColourToHecke.obj x).points.index.card ≤ 1 := x.property
  refine ⟨⟨W.pullbackMap hχ hχ' hG, W.symm.pullbackMap hχ' hχ hG, W.pullbackMap_symm hχ' hG, ?_⟩,
    W.pullbackMap_snd hχ' hG, W.pullbackMap_keepColours hχ' hG,
    fun Z z F => W.pullbackMap_bunSheaves hχ' hG z F⟩
  exact (congrArg (fun V => W.symm.pullbackMap hχ' hχ hG ≫ V.pullbackMap hχ hχ' hG)
    W.symm_symm.symm).trans (W.symm.pullbackMap_symm hχ hG)

end SatakeTheory.CoarseFunctor

end
