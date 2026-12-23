import Canon.Lemmas.MainEquivalence.Isogeny.RootedGlobalChains
import Canon.Lemmas.SatakeTheory.HeckeKernel.ChainModification

/-!
# Modifications of induced chains

A homomorphism of groups takes chains of modifications on the curve to such chains.  The bundles of
a chain at two cuts under a node agree off its punctured points, and so do those of the induced
chain; the isomorphism for the induced chain extends that of the chain.

## Main results

* `MainEquivalence.commonIso_along`: isomorphisms of torsors under a common one.
* `MainEquivalence.InducedGlobalBundles.commonIso_nodeToCut_along`: those of a chain.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}

section Torsors

variable {D Y U : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor (hopfGroup k H₁) D}
  {P Q : SchemeTorsor (hopfGroup k H₁) Y} {T' : SchemeTorsor (hopfGroup k H₂) D}
  {P' Q' : SchemeTorsor (hopfGroup k H₂) Y} {b c : D ⟶ Y} {s : MapOver b T P} {t : MapOver c T Q}
  {s' : MapOver b T' P'} {t' : MapOver c T' Q'} {v : U ⟶ D} {j : U ⟶ Y} (hs : v ≫ b = j)
  (ht : v ≫ c = j) (w : TorsorMapAlong φ T T') (p : TorsorMapAlong φ P P')
  (q : TorsorMapAlong φ Q Q')

include hs in
/-- The maps to common torsors commute with maps along a map of groups. -/
theorem toCommon_along (hp : w.hom ≫ s'.hom = s.hom ≫ p.hom) :
    (toCommon s hs).hom ≫ w.hom = (p.pullback j).hom ≫ (toCommon s' hs).hom := by
  have hp' : P.pullbackFst j ≫ p.hom = (p.pullback j).hom ≫ P'.pullbackFst j :=
    p.pullback_hom_pullbackFst j
  refine s'.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hp, ← Category.assoc, toCommon_hom, Category.assoc, toCommon_hom, hp']
  · rw [Category.assoc, w.hom_proj, (toCommon s hs).isPullback.w, Category.assoc,
      (toCommon s' hs).isPullback.w, ← Category.assoc, (p.pullback j).hom_proj]

/-- **Isomorphisms of torsors under a common one** commute with maps along a map of groups. -/
theorem commonIso_along (hp : w.hom ≫ s'.hom = s.hom ≫ p.hom)
    (hq : w.hom ≫ t'.hom = t.hom ≫ q.hom) :
    (commonIso s t hs ht).hom.hom ≫ (q.pullback j).hom =
      (p.pullback j).hom ≫ (commonIso s' t' hs ht).hom.hom := by
  have hq' : Q.pullbackFst j ≫ q.hom = (q.pullback j).hom ≫ Q'.pullbackFst j :=
    q.pullback_hom_pullbackFst j
  refine (Q'.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, ← hq', ← Category.assoc, commonIso_hom, Category.assoc, Category.assoc,
      commonIso_hom, ← Category.assoc (p.pullback j).hom, ← toCommon_along hs w p hp,
      Category.assoc, hq]
  · rw [Category.assoc, (q.pullback j).hom_proj, SchemeTorsor.Hom.hom_proj, Category.assoc,
      SchemeTorsor.Hom.hom_proj, (p.pullback j).hom_proj]

end Torsors

namespace InducedGlobalBundles

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H₁)} (T : InducedGlobalBundles φ A)
  {d c : GlobalCut A.operation} {N : GlobalNode A.operation}

variable (d) in
/-- The map of the bundles on the whole curve at a cut. -/
def wholeAlong : TorsorMapAlong φ (cutWhole A d) (cutWhole T.chain d) :=
  T.cutAlong d

/-- The induced bundle at a node in that on the whole curve at a cut under it. -/
def nodeToWhole (h : d.1 ≤ N) : MapOver (nodeι A.points N) (T.torsor N) (cutWhole T.chain d) :=
  nodeToCut (A := T.chain) (d := d) (N := N) h

/-- The maps from nodes to cuts commute with the maps to induced bundles. -/
theorem along_nodeToWhole (h : d.1 ≤ N) : (T.along N).hom ≫ (T.nodeToWhole h).hom =
    (nodeToCut (A := A) h).hom ≫ (T.wholeAlong d).hom := by
  have hT : (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) ≫ (T.along d.1).hom =
      (T.wholeAlong d).hom ≫ (T.chain.torsor d.1).pullbackFst (d.1.wholeCurve T.chain.points d.2) :=
    (T.along d.1).pullback_hom_pullbackFst _
  have hT' : (T.nodeToWhole h).hom ≫ (T.chain.torsor d.1).pullbackFst
      (d.1.wholeCurve T.chain.points d.2) = (T.restrict h).hom :=
    nodeToCut_fst (A := T.chain) (d := d) (N := N) h
  refine ((T.chain.torsor d.1).isPullback_pullbackFst
    (d.1.wholeCurve T.chain.points d.2)).hom_ext ?_ ?_
  · rw [Category.assoc, hT', Category.assoc, ← hT, ← Category.assoc, nodeToCut_fst]
    exact (T.restrict_along h).symm
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (T.nodeToWhole h).isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (T.along N).hom_proj).trans
        ((nodeToCut (A := A) h).isPullback.w.symm.trans
          ((congrArg (_ ≫ ·) (T.wholeAlong d).hom_proj.symm).trans (Category.assoc _ _ _).symm)))))

/-- **The isomorphism of the bundles of an induced chain at two cuts** extends that of the
chain. -/
theorem commonIso_nodeToCut_along {ι : Type u} [Fintype ι] {l : ι → Fin A.operation.tgt.size}
    (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l) :
    (commonIso (nodeToCut (A := A) hd) (nodeToCut (A := A) hc) (complementToNode_ι A.points hl)
        (complementToNode_ι A.points hl)).hom.hom ≫
        ((T.wholeAlong c).pullback (graphsComplementι fun i => A.points (l i))).hom =
      ((T.wholeAlong d).pullback (graphsComplementι fun i => A.points (l i))).hom ≫
        (commonIso (T.nodeToWhole hd) (T.nodeToWhole hc) (complementToNode_ι A.points hl)
          (complementToNode_ι A.points hl)).hom.hom :=
  commonIso_along (complementToNode_ι A.points hl) (complementToNode_ι A.points hl) (T.along N)
    (T.wholeAlong d) (T.wholeAlong c) (T.along_nodeToWhole hd) (T.along_nodeToWhole hc)

end InducedGlobalBundles

end MainEquivalence
