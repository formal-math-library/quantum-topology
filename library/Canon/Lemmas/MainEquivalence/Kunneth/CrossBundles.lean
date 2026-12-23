import Canon.Lemmas.MainEquivalence.Kunneth.ChainBundles
import Canon.Lemmas.MainEquivalence.Kunneth.CurveBundles

/-!
# Restriction from the curve to discs for a second group

A map from a chain of modifications on the curve to one on discs extends to the chains of bundles
that belong to them, compatibly with maps of chains on both sides.

## Main definitions

* `MainEquivalence.colourBundles`: a chain of such bundles over an operation with a colour as
  output.
* `MainEquivalence.crossExtension`: the map of the chains of bundles.

## Main results

* `MainEquivalence.crossExtension_precomp`, `MainEquivalence.crossExtension_postcomp`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} {G G' : Over (Spec (CommRingCat.of k))}
  [GrpObj G] [GrpObj G']

/-- The discs of a node over the curve times the spectrum of an algebra. -/
theorem base_domainPoint {A : GlobalChain.{u, w} X G} {B : ChainPoint.{u, w} X G}
    {φ : A.algebra ⟶ B.algebra} {n : ChainNode B.operation} {m : GlobalNode A.operation}
    (r : DiscRestriction (B.torsor n) (A.torsor m) (graphsComplementι _) φ) {a : R ⟶ A.algebra}
    {b : R ⟶ B.algebra} (h : a ≫ φ = b) :
    r.base ≫ domainPoint A a m = nodePoint B b n :=
  (Category.assoc _ _ _).symm.trans (comp_eq_discPoint r.isDiscToCurve h)

variable {𝓔 : TorsorTransfer G G' (X ⊗ testScheme R)} {A A' : GlobalChain.{u, w} X G}
  {B B' : ColourChain.{u, w} X G} {a : R ⟶ A.algebra} {a' : R ⟶ A'.algebra}
  {b : R ⟶ B.chain.algebra} {b' : R ⟶ B'.chain.algebra} (T : CurveBundles 𝓔 A a)
  (T' : CurveBundles 𝓔 A' a') (S : ChainBundles 𝓔 B.chain b) (S' : ChainBundles 𝓔 B'.chain b')

/-- The chain of the bundles over the same operation. -/
@[reducible] def colourBundles : ColourChain.{u, w} X G' :=
  ⟨B.operation, S.chain, B.operation_eq⟩

/-- The map of the chains of bundles. -/
@[reducible] def colourBundlesMap (h : B ⟶ B')
    (hb : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain h) = b') :
    colourBundles S ⟶ colourBundles S' :=
  ⟨ColourChain.Hom.operation (B := B) (C := B') h, S.map S' (ColourChain.Hom.chain h) hb,
    ColourChain.Hom.operation_eq (B := B) (C := B') h⟩

/-- The maps of the bundles at the nodes. -/
def crossTorsorMap (f : CrossChain A B) (h : a ≫ f.map = b) (n : ChainNode B.chain.operation) :
    MapOver (f.restriction n).base (S.torsor n) (T.torsor (f.operation.lift (B.node n))) :=
  𝓔.map (base_domainPoint (f.restriction n) h) (T.along (f.operation.lift (B.node n))) (S.along n)
    (f.restriction n).torsor

/-- **The map from the chain of bundles on the curve to that on discs.** -/
@[reducible] def crossExtension (f : CrossChain A B) (h : a ≫ f.map = b) :
    CrossChain T.chain (colourBundles S) where
  operation := f.operation
  map := f.map
  points_eq := f.points_eq
  restriction n :=
    ⟨(f.restriction n).base, (f.restriction n).isDiscToCurve, crossTorsorMap T S f h n⟩
  naturality {n n'} hn hs :=
    𝓔.hom_map_comp_eq (base_domainPoint (f.restriction n) h)
      (functionsTestHom_nodePoint B.chain b hn)
      (restrictDomain_domainPoint A a
        (f.operation.lift_mono (B.node_mono hn) (B.node_support_nonempty hs)))
      (base_domainPoint (f.restriction n') h) (T.along (f.operation.lift (B.node n))) (S.along n)
      (T.along (f.operation.lift (B.node n'))) (S.along n') (B.chain.restrict hn)
      (f.restriction n).torsor (f.restriction n').torsor
      (A.restrict (f.operation.lift_mono (B.node_mono hn) (B.node_support_nonempty hs)))
      (f.naturality hn hs)

/-- Maps of chains on the curve are kept. -/
theorem crossExtension_precomp (f : CrossChain A B) (g : A' ⟶ A) (hf : a ≫ f.map = b)
    (hg : a' ≫ GlobalChain.Hom.map g = a) (h : a' ≫ (f.precomp g).map = b) :
    crossExtension T' S (f.precomp g) h =
      (crossExtension T S f hf).precomp (T'.map T g hg) :=
  CrossChain.ext' rfl rfl (fun _ => rfl) fun n =>
    (GlobalChain.comp_restrict_self (A := T'.chain) _ _).trans
      (𝓔.hom_map_comp_comp
        (restrictDomain_domainPoint A' a'
          (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node n)).le)
        (liftDomain_domainPoint g hg _) (base_domainPoint (f.restriction n) hf)
        (base_domainPoint ((f.precomp g).restriction n) h) _ _ _ _ (f.restriction n).torsor
        (GlobalChain.Hom.torsor g _) (A'.restrict _)
        ((f.precomp g).restriction n).torsor rfl).symm

/-- Maps of chains on discs are kept. -/
theorem crossExtension_postcomp (f : CrossChain A B) (l : B ⟶ B') (hf : a ≫ f.map = b)
    (hl : b ≫ ChainPoint.Hom.map (ColourChain.Hom.chain l) = b')
    (h : a ≫ (f.postcomp l).map = b') : crossExtension T S' (f.postcomp l) h =
      (crossExtension T S f hf).postcomp (colourBundlesMap S S' l hl) :=
  CrossChain.ext' rfl rfl (fun n => (f.postcomp_base_ι l n).trans
      ((crossExtension T S f hf).postcomp_base_ι (colourBundlesMap S S' l hl) n).symm) fun n =>
    (GlobalChain.comp_restrict_self (A := T.chain) _ _).trans
      (𝓔.hom_map_comp_comp
        (restrictDomain_domainPoint A a ((f.operation.lift_postcomp (ColourChain.Hom.operation l)
          (B'.node n)).trans (congrArg f.operation.lift (ColourChain.node_lift l n).symm)).le)
        (base_domainPoint (f.restriction _) hf) (liftDiscHom_nodePoint _ hl n)
        (base_domainPoint ((f.postcomp l).restriction n) h) _ _ _ _
        (ChainPoint.Hom.torsor (ColourChain.Hom.chain l) n) (f.restriction _).torsor
        (A.restrict _) ((f.postcomp l).restriction n).torsor rfl).symm

end MainEquivalence
