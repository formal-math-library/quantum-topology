import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.ConstructibleInverseImage
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.GeometricFrobenius
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.InverseImagePairs

/-!
# `ℓ`-adic sheaves on a variety over a finite field and their Frobenius maps

Let `X` be a scheme of finite type over a finite field, and let `M₀` be an `ℓ`-adic sheaf on `X`. Its
inverse image `M` on the base change to an extension field has a Frobenius map `F* : Fr^* M ≅ M`
(Beilinson, Bernstein and Deligne, *Faisceaux pervers*, 5.1.1).

## Main definitions

* `WebsterWilliamson.SmallSite.frobeniusMap p X F R`: the isomorphism `F*`.
* `WebsterWilliamson.SmallSite.withFrobenius p X F ℓ R`: the functor that takes `M₀` to the pair
  `(M, F*)`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {k : Type} [Field k]

/-- The projection of the base change of `X` to `X`. -/
abbrev baseChangeFst (X : Over (Spec (.of k))) (F : Type) [Field F] [Algebra k F] :
    baseChange X F ⟶ X.left :=
  pullback.fst X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F)))

/-- The inverse image of an `ℓ`-adic sheaf on `X` is an `ℓ`-adic sheaf. -/
theorem ellAdicSheaf_systemPull {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] {F : Type} [Field F] [Algebra k F] {ℓ : ℕ} {R : Type} [CommRing R]
    {M : ℕᵒᵖ ⥤ EtaleSheaf R X.left} (hM : ellAdicSheaf ℓ R _ M) :
    ellAdicSheaf ℓ R _ ((systemPull R (baseChangeFst X F)).obj M) := by
  have := noetherianSpace (X := X)
  let Y : Over (Spec (.of F)) :=
    .mk (pullback.snd X.hom (Spec.map (CommRingCat.ofHom (algebraMap k F))))
  have : LocallyOfFiniteType Y.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  have : QuasiCompact Y.hom := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  have : TopologicalSpace.NoetherianSpace (baseChange X F) := noetherianSpace (X := Y)
  exact ⟨hM.1.comp _, fun m ↦ constructibleEtaleSheaf_pull (hM.2 m)⟩

variable [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p] (X : Over (Spec (.of k))) (F : Type)
  [Field F] [Algebra k F]

variable (ℓ : ℕ) (R : Type) [CommRing R]

/-- The Frobenius map `F* : Fr^* M ≅ M` of the inverse image `M` of a sheaf on `X`. -/
def frobeniusMap : EtaleSheaf.pull R (baseChangeFst X F) ⋙
    EtaleSheaf.pull R (geometricFrobenius p X F) ≅ EtaleSheaf.pull R (baseChangeFst X F) :=
  EtaleSheaf.pullEndIso (geometricFrobenius_fst p X F) (pushFrobeniusOverIso p X.hom R)

/-- The functor `M₀ ↦ (M, F*)` from the `ℓ`-adic sheaves on `X` to those on the base change with a
Frobenius map. -/
def withFrobenius [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] :
    (ellAdicSheaf ℓ R X.left).FullSubcategory ⥤ FrobeniusPair ℓ R p X F where
  obj M := ⟨⟨(systemPull R (baseChangeFst X F)).obj M.obj,
    Functor.whiskerLeft M.obj (frobeniusMap p X F R).hom⟩, inferInstance,
      ellAdicSheaf_systemPull M.property⟩
  map f := ObjectProperty.homMk ⟨Functor.whiskerRight f.hom _, NatTrans.ext (funext fun m ↦
    (frobeniusMap p X F R).hom.naturality (f.hom.app m))⟩
  map_id _ := ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext (Functor.whiskerRight_id' _))
  map_comp _ _ := ObjectProperty.hom_ext _ (Endofunctor.Algebra.ext
    (Functor.whiskerRight_comp _ _ _))

end WebsterWilliamson.SmallSite
