import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree

/-!
# The bundle of a chain on a disc, in that on the whole curve at a cut

A map from a chain on the curve to one on discs takes the bundle at a node on the disc to that on
the whole curve at every cut under its node on the curve, naturally in both chains.

## Main definitions

* `SatakeTheory.CoarseFunctor.discToCut`

## Main results

* `SatakeTheory.CoarseFunctor.discToCut_naturality`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel
open SatakeTheory.Tori (restrict_nodeToCut)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A A' : GlobalChain.{u, u + 1} X G}
  {B B' : ColourChain.{u, u + 1} X G}

/-- **The bundle of a chain on a disc in that on the whole curve** at a cut. -/
def discToCut (x : CrossChain A B) (n : ChainNode B.chain.operation) {c : GlobalCut A.operation}
    (h : c.1 ≤ x.operation.lift (B.node n)) :
    MapOver ((x.restriction n).base ≫ nodeι A.points _) (B.chain.torsor n) (cutWhole A c) :=
  (x.restriction n).torsor.compOver (nodeToCut h) rfl

theorem discToCut_hom (x : CrossChain A B) (n : ChainNode B.chain.operation)
    {c : GlobalCut A.operation} (h : c.1 ≤ x.operation.lift (B.node n)) :
    (discToCut x n h).hom = (x.restriction n).torsor.hom ≫ (nodeToCut h).hom :=
  rfl

theorem precomp_restriction_hom (f : A ⟶ A') (y : CrossChain A' B)
    (n : ChainNode B.chain.operation) :
    ((y.precomp f).restriction n).torsor.hom = ((y.restriction n).torsor.hom ≫
      (GlobalChain.Hom.torsor f (y.operation.lift (B.node n))).hom) ≫ (A.restrict
        (y.operation.lift_precomp (GlobalChain.Hom.operation f) (B.node n)).le).hom :=
  rfl

/-- After a map of chains on the curve. -/
theorem discToCut_precomp (f : A ⟶ A') (y : CrossChain A' B) {n : ChainNode B.chain.operation}
    {c : GlobalCut A.operation} {c' : GlobalCut A'.operation}
    (h : c.1 ≤ (y.precomp f).operation.lift (B.node n))
    (h' : c'.1 ≤ y.operation.lift (B.node n)) (hf : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation f)) :
    (discToCut (y.precomp f) n h).hom = (discToCut y n h').hom ≫ (cutTorsor f hf).hom := by
  rw [discToCut_hom, discToCut_hom, precomp_restriction_hom,
    Category.assoc (y.restriction n).torsor.hom (nodeToCut h').hom,
    nodeToCut_cutTorsor f h h' hf
      (y.operation.lift_precomp (GlobalChain.Hom.operation f) (B.node n)).le, nodeTorsor_hom]
  simp only [Category.assoc]

/-- Before a map of chains on discs. -/
theorem discToCut_postcomp (x : CrossChain A B) (ψ : B ⟶ B') {n : ChainNode B.chain.operation}
    {n' : ChainNode B'.chain.operation}
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain ψ)))
    (hs : n'.support.Nonempty) {c : GlobalCut A.operation}
    (h : c.1 ≤ x.operation.lift (B.node n))
    (h' : c.1 ≤ (x.postcomp ψ).operation.lift (B'.node n')) :
    (discToCut (x.postcomp ψ) n' h').hom =
      ((ChainPoint.Hom.torsor (ColourChain.Hom.chain ψ) n').hom ≫ (B.chain.restrict hn).hom) ≫
        (discToCut x n h).hom := by
  have h₀ := ((x.operation.lift_postcomp (ColourChain.Hom.operation ψ) (B'.node n')).trans
    (congrArg x.operation.lift (ColourChain.node_lift ψ n').symm)).le
  change (((ChainPoint.Hom.torsor (ColourChain.Hom.chain ψ) n').hom ≫
    (x.restriction _).torsor.hom) ≫ (A.restrict h₀).hom) ≫ (nodeToCut h').hom =
      (_ ≫ (B.chain.restrict hn).hom) ≫ (x.restriction n).torsor.hom ≫ (nodeToCut h).hom
  rw [Category.assoc, restrict_nodeToCut, Category.assoc, Category.assoc,
    ← Category.assoc (B.chain.restrict hn).hom, x.naturality hn (hs.image _), Category.assoc,
    restrict_nodeToCut]

/-- **The bundle on a disc is natural in both chains.** -/
theorem discToCut_naturality {f : A ⟶ A'} {ψ : B ⟶ B'} {x : CrossChain A B} {y : CrossChain A' B'}
    (e : y.precomp f = x.postcomp ψ) {n : ChainNode B.chain.operation}
    {n' : ChainNode B'.chain.operation}
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain ψ)))
    (hs : n'.support.Nonempty) {c : GlobalCut A.operation} {c' : GlobalCut A'.operation}
    (h : c.1 ≤ x.operation.lift (B.node n)) (h' : c'.1 ≤ y.operation.lift (B'.node n'))
    (hf : c.1 ≤ c'.1.lift (GlobalChain.Hom.operation f)) :
    ((ChainPoint.Hom.torsor (ColourChain.Hom.chain ψ) n').hom ≫ (B.chain.restrict hn).hom) ≫
      (discToCut x n h).hom = (discToCut y n' h').hom ≫ (cutTorsor f hf).hom := by
  have key : ∀ {z w : CrossChain A B'} (_ : z = w) (hz : c.1 ≤ z.operation.lift (B'.node n'))
      (hw : c.1 ≤ w.operation.lift (B'.node n')),
      (discToCut z n' hz).hom = (discToCut w n' hw).hom := by
    rintro z _ rfl hz hw
    rfl
  have h₁ : c.1 ≤ (y.precomp f).operation.lift (B'.node n') :=
    (hf.trans (GlobalNode.lift_monotone _ h')).trans
      (y.operation.lift_precomp (GlobalChain.Hom.operation f) (B'.node n')).ge
  have h₂ : c.1 ≤ (x.postcomp ψ).operation.lift (B'.node n') := e ▸ h₁
  exact (discToCut_postcomp x ψ hn hs h h₂).symm.trans
    ((key e.symm h₂ h₁).trans (discToCut_precomp f y h₁ h' hf))

end SatakeTheory.CoarseFunctor

end
