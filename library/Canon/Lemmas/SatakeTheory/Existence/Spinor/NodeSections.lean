import Canon.Lemmas.LanglandsTheory.LoopFamilies.SectionImages
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscForm

/-!
# Adjoint sections at the nodes of a chain

The bundle at a node of a chain has adjoint sections on the disc of the node.  Nodes that restrict
to each other and morphisms of chains give semilinear maps of them, functorially, and these respect
the invariant form.

## Main definitions

* `SatakeTheory.NodeSections A n`: the sections at a node.
* `SatakeTheory.nodeRestrict`, `SatakeTheory.nodePush`: restriction and the map of a morphism.

## Main results

* `SatakeTheory.discForm_nodeRestrict`, `SatakeTheory.discForm_nodePush`: the invariant form.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsTheory.LoopFamilies
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Restrictions of sections along equal maps agree. -/
theorem discPullback_congr {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))} {f f' : D ⟶ D'}
    (hf : f.map = f'.map) {e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P}
    {e' : SchemeTorsor.MapOver (testHom (functionsFunctor.map f')) P' P} (he : e.hom = e'.hom)
    (s : DiscSections D P) : DiscSections.pullback f e s = DiscSections.pullback f' e' s := by
  obtain rfl : f = f' := PuncturedDiscData.Hom.ext hf
  obtain rfl : e = e' := SchemeTorsor.MapOver.ext he
  rfl

variable {A B C : ChainPoint.{u, w} X (hopfGroup k H)}

variable (A) in
/-- The adjoint sections of the bundle at a node, on its disc. -/
abbrev NodeSections (n : ChainNode A.operation) : Type u :=
  DiscSections (n.disc A.points) (A.torsor n)

instance (n : ChainNode A.operation) : Module A.algebra (NodeSections A n) :=
  DiscSections.moduleAlgebra (D := n.disc A.points)

variable (A) in
/-- The adjoint sections off the points. -/
abbrev OuterSections (hA : (colour A.operation).isHecke = true) : Type u :=
  NodeSections A (topNode hA)

instance (hA : (colour A.operation).isHecke = true) : Module A.algebra (OuterSections A hA) :=
  DiscSections.moduleAlgebra (D := (topNode hA).disc A.points)

variable {n N N' : ChainNode A.operation} {m M : ChainNode B.operation}

/-- The restriction of sections to the disc of another node. -/
def nodeRestrict (h : n ≤ N) : NodeSections A n →ₗ[A.algebra] NodeSections A N where
  toFun := DiscSections.pullback (ChainNode.discHom A.disjoint h) (A.restrict h)
  map_add' := map_add _
  map_smul' := (DiscSections.pullbackₛₗ (ChainNode.discHom A.disjoint h)
    (A.restrict h)).map_smulₛₗ

/-- The map of sections of a morphism of chains. -/
def nodePush (f : ChainPoint.Hom A B) (h : n ≤ m.lift f.operation) :
    NodeSections A n →ₛₗ[f.map.hom.toRingHom] NodeSections B m where
  toFun := DiscSections.pullback (imageHom f h) (imageOver f h)
  map_add' := map_add _
  map_smul' := (DiscSections.pullbackₛₗ (imageHom f h) (imageOver f h)).map_smulₛₗ

theorem nodeRestrict_nodeRestrict (h : n ≤ N) (h' : N ≤ N') (s : NodeSections A n) :
    nodeRestrict h' (nodeRestrict h s) = nodeRestrict (h.trans h') s :=
  DiscSections.pullback_pullback (A.restrict h) (A.restrict h') (A.restrict (h.trans h'))
    (A.restrict_trans h h') s

theorem nodePush_nodeRestrict (f : ChainPoint.Hom A B) (hn : n ≤ N) (hm : m ≤ M)
    (h : n ≤ m.lift f.operation) (h' : N ≤ M.lift f.operation) (s : NodeSections A n) :
    nodePush f h' (nodeRestrict hn s) = nodeRestrict hm (nodePush f h s) := by
  have h'' : n ≤ M.lift f.operation := hn.trans h'
  refine (DiscSections.pullback_pullback (h := imageHom f h'') (A.restrict hn) (imageOver f h')
    (imageOver f h'') ?_ s).trans (DiscSections.pullback_pullback (h := imageHom f h'')
      (imageOver f h) (B.restrict hm) (imageOver f h'') ?_ s).symm
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (A.restrict_trans hn h'))
  · change (B.restrict hm).hom ≫ (f.torsor m).hom ≫ (A.restrict h).hom =
      (f.torsor M).hom ≫ (A.restrict h'').hom
    rw [← Category.assoc, f.naturality, Category.assoc, A.restrict_trans]

theorem nodePush_id (h : n ≤ n.lift (ChainPoint.Hom.id A).operation) (s : NodeSections A n) :
    nodePush (ChainPoint.Hom.id A) h s = s :=
  DiscSections.pullback_id (imageOver (ChainPoint.Hom.id A) h)
    ((A.restrict_trans _ _).trans (A.restrict_refl _)) s

theorem nodePush_nodePush (f : ChainPoint.Hom A B) (g : ChainPoint.Hom B C)
    {l : ChainNode C.operation} (h : n ≤ m.lift f.operation) (h' : m ≤ l.lift g.operation)
    (h'' : n ≤ l.lift (ChainPoint.Hom.comp f g).operation) (s : NodeSections A n) :
    nodePush g h' (nodePush f h s) = nodePush (ChainPoint.Hom.comp f g) h'' s := by
  refine DiscSections.pullback_pullback (imageOver f h) (imageOver g h')
    (imageOver (ChainPoint.Hom.comp f g) h'') ?_ s
  change ((g.torsor _).hom ≫ (B.restrict h').hom) ≫ (f.torsor _).hom ≫ (A.restrict h).hom =
    (((g.torsor _).hom ≫ (f.torsor _).hom) ≫ (A.restrict _).hom) ≫ (A.restrict h'').hom
  rw [Category.assoc, ← Category.assoc (B.restrict h').hom, f.naturality, Category.assoc,
    A.restrict_trans]
  exact ((ChainPoint.comp_restrict _ _ _).trans (Category.assoc _ _ _)).symm

/-- Maps of sections are semilinear over the functions on the discs. -/
theorem nodePush_smul (f : ChainPoint.Hom A B) (h : n ≤ m.lift f.operation)
    (c : (functionsFunctor.obj (n.disc A.points) : Type u)) (s : NodeSections A n) :
    nodePush f h (c • s) = (functionsFunctor.map (imageHom f h)).hom c • nodePush f h s :=
  (DiscSections.pullback (imageHom f h) (imageOver f h)).map_smulₛₗ c s

theorem nodeRestrict_smul (h : n ≤ N)
    (c : (functionsFunctor.obj (n.disc A.points) : Type u)) (s : NodeSections A n) :
    nodeRestrict h (c • s) =
      (functionsFunctor.map (ChainNode.discHom A.disjoint h)).hom c • nodeRestrict h s :=
  (DiscSections.pullback (ChainNode.discHom A.disjoint h) (A.restrict h)).map_smulₛₗ c s

/-- The maps in the definition of chains with roots are of this kind. -/
theorem pushSections_eq_nodePush (f : ChainPoint.Hom A B) {L : Set (Label A.operation)}
    {L' : Set (Label B.operation)} {n : ChainNode A.operation} {n' : ChainNode B.operation}
    (h : n.around L ≤ (n'.around L').lift f.operation) (s : A.SectionsOn L n) :
    ChainPoint.pushSections f h s = nodePush (n := n.around L) (m := n'.around L') f h s :=
  discPullback_congr (D := A.discOn L) (D' := B.discOn L') (f := ChainPoint.pushDiscHom f h.1)
    (f' := imageHom f h) (imageHom_map f h).symm (e := ChainPoint.pushTorsor f h)
    (e' := imageOver f h) rfl s

theorem sectionsRestrict_eq_nodeRestrict {L L' : Set (Label A.operation)}
    {n n' : ChainNode A.operation} (hL : L' ⊆ L) (h : n.around L ≤ n'.around L')
    (s : A.SectionsOn L n) :
    A.sectionsRestrict hL h s = nodeRestrict (n := n.around L) (N := n'.around L') h s :=
  rfl

/-- Agreeing pairs are those with one restriction off all points. -/
theorem mem_agreeing_iff {hA : (colour A.operation).isHecke = true} {L : Set (Label A.operation)}
    {n n' : ChainNode A.operation} (h : ChainNode.AgreesOff n n' L) (hn : n.around L ≤ topNode hA)
    (hn' : n'.around L ≤ topNode hA) (hL : L = Set.univ)
    (p : A.SectionsOn L n × A.SectionsOn L n') :
    p ∈ A.agreeing h ↔ nodeRestrict hn p.1 = nodeRestrict hn' p.2 := by
  subst hL
  have h₁ : n'.offPoints Set.univ ≤ topNode hA :=
    ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩
  have h₂ : topNode hA ≤ n'.offPoints Set.univ :=
    ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩
  constructor
  · intro hp
    exact (nodeRestrict_nodeRestrict h.around_le h₁ p.1).symm.trans
      ((congrArg (nodeRestrict h₁) hp).trans
        (nodeRestrict_nodeRestrict (n'.around_le_offPoints _) h₁ p.2))
  · intro hp
    exact (nodeRestrict_nodeRestrict hn h₂ p.1).symm.trans
      ((congrArg (nodeRestrict h₂) hp).trans (nodeRestrict_nodeRestrict hn' h₂ p.2))

variable {d : ℕ} (b : Module.Basis (Fin d) k (adjointComodule k H)) {β : Matrix (Fin d) (Fin d) k}
  (hβ : (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
    Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H))

/-- **Morphisms of chains respect the invariant form.** -/
theorem discForm_nodePush (f : ChainPoint.Hom A B) (h : n ≤ m.lift f.operation)
    (s t : NodeSections A n) :
    discForm (B.torsor m) b hβ (nodePush f h s) (nodePush f h t) =
      (functionsFunctor.map (imageHom f h)).hom (discForm (A.torsor n) b hβ s t) :=
  discForm_pullback (A.torsor n) b hβ (imageOver f h) s t

/-- **Restriction to another node respects the invariant form.** -/
theorem discForm_nodeRestrict (h : n ≤ N) (s t : NodeSections A n) :
    discForm (A.torsor N) b hβ (nodeRestrict h s) (nodeRestrict h t) =
      (functionsFunctor.map (ChainNode.discHom A.disjoint h)).hom
        (discForm (A.torsor n) b hβ s t) :=
  discForm_pullback (A.torsor n) b hβ (A.restrict h) s t

end SatakeTheory
