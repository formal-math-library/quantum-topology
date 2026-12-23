import Canon.Lemmas.SatakeTheory.LocalHecke.NodePush

/-!
# The maps of morphisms of chains at nodes are functorial

## Main results

* `SatakeTheory.LocalHecke.nodePush_id`, `SatakeTheory.LocalHecke.nodePush_comp`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory.LocalHecke

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B C : ChainPoint.{u, w} X G}

/-- The map at a node of the identity is the identity. -/
theorem nodePush_id {n : ChainNode A.operation} (h : n ≤ n.lift (ChainPoint.Hom.id A).operation)
    {d : n.disc A.points ⟶ n.disc A.points} (hd : d.map = (ChainPoint.Hom.id A).map) (w) :
    nodePush (ChainPoint.Hom.id A) h d hd = .idMap (A.torsor n) w :=
  SchemeTorsor.MapOver.ext ((A.restrict_trans _ _).trans (A.restrict_refl _))

/-- The maps at nodes of a composite compose. -/
theorem nodePush_comp {f : ChainPoint.Hom A B} {g : ChainPoint.Hom B C} {n : ChainNode A.operation}
    {n' : ChainNode B.operation} {n'' : ChainNode C.operation} (h₁ : n ≤ n'.lift f.operation)
    (h₂ : n' ≤ n''.lift g.operation) (h : n ≤ n''.lift (ChainPoint.Hom.comp f g).operation)
    {d : n.disc A.points ⟶ n'.disc B.points} (hd : d.map = f.map)
    {d' : n'.disc B.points ⟶ n''.disc C.points} (hd' : d'.map = g.map)
    {e : n.disc A.points ⟶ n''.disc C.points} (he : e.map = (ChainPoint.Hom.comp f g).map) (w) :
    (nodePush g h₂ d' hd').compOver (nodePush f h₁ d hd) w =
      nodePush (ChainPoint.Hom.comp f g) h e he := by
  refine SchemeTorsor.MapOver.ext ?_
  change ((g.torsor _).hom ≫ (B.restrict h₂).hom) ≫ (f.torsor _).hom ≫ (A.restrict h₁).hom =
    (((g.torsor _).hom ≫ (f.torsor _).hom) ≫ (A.restrict _).hom) ≫ (A.restrict h).hom
  rw [Category.assoc, ← Category.assoc (B.restrict h₂).hom, f.naturality, Category.assoc,
    A.restrict_trans]
  exact ((ChainPoint.comp_restrict _ _ _).trans (Category.assoc _ _ _)).symm

end SatakeTheory.LocalHecke

end
