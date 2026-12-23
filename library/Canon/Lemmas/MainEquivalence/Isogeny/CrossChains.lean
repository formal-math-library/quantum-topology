import Canon.LanglandsStatement.CrossChain
import Canon.Lemmas.MainEquivalence.Isogeny.ChainPoints
import Canon.Lemmas.MainEquivalence.Isogeny.GlobalChains

/-!
# Restriction from the curve to discs along a map of groups

A map from a chain of modifications on the curve to one on discs gives a map of the induced chains,
compatibly with maps of chains on both sides.

## Main definitions

* `MainEquivalence.inducedColour`: an induced chain on discs over an operation with a colour as
  output.
* `MainEquivalence.crossMap`: the map of induced chains.

## Main results

* `MainEquivalence.crossMap_precomp`, `MainEquivalence.crossMap_postcomp`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A A' : GlobalChain.{u, w} X (hopfGroup k H₁)} {B B' : ColourChain.{u, w} X (hopfGroup k H₁)}
  (T : InducedGlobalBundles φ A) (T' : InducedGlobalBundles φ A') (S : InducedBundles φ B.chain)
  (S' : InducedBundles φ B'.chain)

/-- The induced chain on discs over the same operation. -/
@[reducible] def inducedColour : ColourChain.{u, w} X (hopfGroup k H₂) :=
  ⟨B.operation, S.chain, B.operation_eq⟩

/-- The map of induced chains on discs. -/
@[reducible] def inducedColourMap (h : B ⟶ B') : inducedColour S ⟶ inducedColour S' :=
  ⟨ColourChain.Hom.operation (B := B) (C := B') h, S.map S' (ColourChain.Hom.chain h),
    ColourChain.Hom.operation_eq (B := B) (C := B') h⟩

/-- The maps of induced bundles at the nodes. -/
def crossTorsor (f : CrossChain A B) (n : ChainNode B.chain.operation) :
    SchemeTorsor.MapOver (f.restriction n).base (S.torsor n)
      (T.torsor (f.operation.lift (B.node n))) :=
  mapAlong (S.along n) (T.along (f.operation.lift (B.node n))) (f.restriction n).torsor

@[reassoc]
theorem along_crossTorsor (f : CrossChain A B) (n : ChainNode B.chain.operation) :
    (S.along n).hom ≫ (crossTorsor T S f n).hom =
      (f.restriction n).torsor.hom ≫ (T.along (f.operation.lift (B.node n))).hom :=
  hom_mapAlong _ _ _

/-- The map from the induced chain on the curve to that on discs. -/
@[reducible] def crossMap (f : CrossChain A B) : CrossChain T.chain (inducedColour S) where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  restriction n :=
    ⟨(f.restriction n).base, (f.restriction n).isDiscToCurve, crossTorsor T S f n⟩
  naturality {n n'} h hn :=
    comp_eq_comp_along (S.along n') (T.along (f.operation.lift (B.node n))) (S.along n)
      (T.along (f.operation.lift (B.node n'))) (S.restrict_along h).symm
      (along_crossTorsor T S f n) (along_crossTorsor T S f n') (T.restrict_along _).symm
      (f.naturality h hn)

/-- Maps of chains on the curve are kept. -/
theorem crossMap_precomp (f : CrossChain A B) (g : A' ⟶ A) :
    crossMap T' S (f.precomp g) = (crossMap T S f).precomp (T'.map T g) :=
  CrossChain.ext' rfl rfl (fun _ => rfl) fun n =>
    (GlobalChain.comp_restrict_self (A := T'.chain) _ _).trans
      (hom_ext_along (S.along n) (m := crossTorsor T' S (f.precomp g) n)
        (n := (((crossMap T S f).precomp (T'.map T g)).restriction n).torsor)
        ((along_crossTorsor T' S _ n).trans
          (((CommSq.mk (along_crossTorsor T S f n).symm).horiz_comp
            ⟨(T'.along_mapTorsor T g _).symm⟩).horiz_comp ⟨T'.restrict_along _⟩).w))

/-- Maps of chains on discs are kept. -/
theorem crossMap_postcomp (f : CrossChain A B) (h : B ⟶ B') :
    crossMap T S' (f.postcomp h) = (crossMap T S f).postcomp (inducedColourMap S S' h) :=
  CrossChain.ext' rfl rfl (fun n => (f.postcomp_base_ι h n).trans
      ((crossMap T S f).postcomp_base_ι (inducedColourMap S S' h) n).symm) fun n =>
    (GlobalChain.comp_restrict_self (A := T.chain) _ _).trans
      (hom_ext_along (S'.along n) (m := crossTorsor T S' (f.postcomp h) n)
        (n := (((crossMap T S f).postcomp (inducedColourMap S S' h)).restriction n).torsor)
        ((along_crossTorsor T S' _ n).trans
          (((CommSq.mk (S.along_mapTorsor S' (ColourChain.Hom.chain h) n).symm).horiz_comp
            ⟨(along_crossTorsor T S f _).symm⟩).horiz_comp ⟨T.restrict_along _⟩).w))

end MainEquivalence
