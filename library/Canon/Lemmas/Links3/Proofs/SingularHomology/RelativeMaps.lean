import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Lemmas.SingularHomology.PairIsoNaturality

/-!
# The maps of pairs in relative singular homology

`TopPair.singularHomologyMap` is the map that a map of pairs induces on the homology of all singular
chains of the space modulo those of the subspace. The official relative homology
`TopCat.relativeSingularHomologyFunctor` is made of normalized chains. The two are naturally
isomorphic.

## Main result

* `Published3.Links.SingularPair.singularHomologyMap_eq`
-/

noncomputable section

open CategoryTheory Limits

universe u

namespace Published3.Links.SingularPair

/-- The inclusion of a pair is a monomorphism of spaces. -/
private theorem mono_pairMap (P : TopPair.{u}) : Mono P.map :=
  (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective

attribute [local instance] mono_pairMap

variable (R : Type u) [CommRing R]

/-- The relative homology of a pair is the official one. -/
def relativeHomologyIso (P : TopPair.{u}) (n : ℕ) :
    (TopCat.relativeSingularHomologyFunctor R (n : ℤ)).obj (Arrow.mk P.map) ≅
      P.singularHomology R n :=
  TopCat.relativeSingularHomologyIso R P.map n

/-- The map of relative homology that a map of pairs induces is the official one. -/
theorem singularHomologyMap_eq {P Q : TopPair.{u}} (g : P ⟶ Q) (n : ℕ) :
    (TopCat.relativeSingularHomologyFunctor R (n : ℤ)).map
        (Arrow.homMk (TopPair.Hom.snd g) (TopPair.Hom.fst g) (TopPair.Hom.w g) :
          Arrow.mk P.map ⟶ Arrow.mk Q.map) ≫ (relativeHomologyIso R Q n).hom =
      (relativeHomologyIso R P n).hom ≫ TopPair.singularHomologyMap R g n := by
  have w := (TopPair.Hom.w g).symm
  have h₁ := TopCat.relativeSingularHomologyIsoNormalizedNat_hom_naturality R P.map Q.map _ _ w n
  have h₂ := TopCat.homologyCokernelSingularIsoNormalized_hom_naturality R P.map Q.map _ _ w n
  refine ((reassoc_of% h₁) _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg _ ((Iso.eq_inv_comp _).2 (((reassoc_of% h₂) _).symm.trans ?_))
  rw [Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  rfl

end Published3.Links.SingularPair
