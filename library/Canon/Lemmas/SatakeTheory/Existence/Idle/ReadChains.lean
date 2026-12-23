import Canon.LanglandsStatement.SatakeFunctor.ChainPoint

/-!
# A chain of modifications read over another operation with the same output

Let each node of an operation be read as a node of a second one with the same output, around the
same labels with the same ones punctured, monotonically.  A chain over the second operation gives
one over the first: the bundle at a node is that at the node it is read as.  Maps of chains whose
maps of operations move the labels equally, and whose lifts restrict from the nodes read, go to
maps.  So idle steps are inserted into a chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions and results

* `SatakeTheory.NodeReading`: a reading, with `SatakeTheory.NodeReading.self`.
* `SatakeTheory.readChain`, `SatakeTheory.readMap`: the chains and maps.
* `SatakeTheory.readMap_id`, `SatakeTheory.readMap_comp`: their functoriality.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation
open LanglandsStatement.ChainPoint (functionsTestHom_comp functionsTestHom_congr liftDiscHom)

namespace SatakeTheory

/-- An operation into the target of another one, with the same output. -/
abbrev otherOperation (ρ : FactorisationOperation.{w}) {Y : FactorisationOperad.{w}}
    (h : Y ⟶ ρ.tgt) : FactorisationOperation.{w} :=
  ⟨Y, ρ.tgt, h, ρ.root⟩

/-- A map to the target of an operation, for an equal operation. -/
def castHom {ρ ρ' : FactorisationOperation.{w}} (e : ρ = ρ') {Y : FactorisationOperad.{w}}
    (h : Y ⟶ ρ.tgt) : Y ⟶ ρ'.tgt :=
  e ▸ h

theorem otherOperation_castHom {ρ ρ' : FactorisationOperation.{w}} (e : ρ = ρ')
    {Y : FactorisationOperad.{w}} (h : Y ⟶ ρ.tgt) :
    otherOperation ρ' (castHom e h) = otherOperation ρ h := by
  subst e
  rfl

/-- A reading of the nodes over an operation as nodes over another one with the same output. -/
structure NodeReading (ρ : FactorisationOperation.{w}) {Y : FactorisationOperad.{w}}
    (h : Y ⟶ ρ.tgt) where
  /-- The inputs of the node read. -/
  inputs : ChainNode (otherOperation ρ h) → Set (Fin ρ.src.index.card)
  inputs_subset : ∀ n, inputs n ⊆ heckeInputs ρ
  mem_of_precedes : ∀ n a b, Precedes ρ a b → b ∈ inputs n → a ∈ inputs n
  mem_punctured : ∀ n n', n ≤ n' → ∀ a, ¬ (a ∈ inputs n ↔ a ∈ inputs n') → ∀ j, Reaches ρ a j →
    Near ρ n'.support j → j ∈ n'.punctured

namespace NodeReading

variable {ρ : FactorisationOperation.{w}} {Y : FactorisationOperad.{w}} {h : Y ⟶ ρ.tgt}
  (r : NodeReading ρ h)

/-- The node read. -/
def node (n : ChainNode (otherOperation ρ h)) : ChainNode ρ where
  support := n.support
  punctured := n.punctured
  inputs := r.inputs n
  isHecke := n.isHecke
  punctured_subset := n.punctured_subset
  inputs_subset := r.inputs_subset n
  mem_of_precedes := r.mem_of_precedes n

/-- Reading preserves restriction. -/
theorem node_mono {n n' : ChainNode (otherOperation ρ h)} (hn : n ≤ n') : r.node n ≤ r.node n' :=
  ⟨hn.1, hn.2.1, r.mem_punctured n n' hn⟩

/-- The nodes as they are. -/
def self (ρ : FactorisationOperation.{w}) : NodeReading ρ ρ.hom where
  inputs n := n.inputs
  inputs_subset n := n.inputs_subset
  mem_of_precedes n := n.mem_of_precedes
  mem_punctured _ _ hn := hn.2.2

/-- A reading, for an equal operation. -/
def cast {ρ' : FactorisationOperation.{w}} (e : ρ = ρ') : NodeReading ρ' (castHom e h) :=
  e.rec r

end NodeReading

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

section Chain

variable (A : ChainPoint.{u, w} X G) {Y : FactorisationOperad.{w}} {h : Y ⟶ A.operation.tgt}
  (r : NodeReading A.operation h)

/-- The bundle of a chain read over another operation at a node. -/
def readTorsor (n : ChainNode (otherOperation A.operation h)) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj
      (ChainNode.disc (ρ := otherOperation A.operation h) A.points n))) :=
  A.torsor (r.node n)

/-- The restriction of a chain read over another operation. -/
def readRestrict {n n' : ChainNode (otherOperation A.operation h)} (hn : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X
      (ChainNode.discHom (ρ := otherOperation A.operation h) A.disjoint hn))
      (readTorsor A r n') (readTorsor A r n) :=
  A.restrict (r.node_mono hn)

/-- **A chain read over another operation** with the same output. -/
def readChain : ChainPoint.{u, w} X G where
  operation := otherOperation A.operation h
  algebra := A.algebra
  points := A.points
  disjoint := A.disjoint
  torsor n := readTorsor A r n
  restrict hn := readRestrict A r hn
  restrict_refl n := A.restrict_refl (r.node n)
  restrict_trans hn hn' := A.restrict_trans (r.node_mono hn) (r.node_mono hn')

end Chain

/-- A map of operations goes with a map of the operations read: it moves the labels equally and the
nodes read of lifts restrict from the lifts of the nodes read. -/
structure NodeReading.Follows {ρ ρ' : FactorisationOperation.{w}} {Y Y' : FactorisationOperad.{w}}
    {h : Y ⟶ ρ.tgt} {h' : Y' ⟶ ρ'.tgt} (r : NodeReading ρ h) (r' : NodeReading ρ' h')
    (f : otherOperation ρ h ⟶ otherOperation ρ' h') (o : ρ ⟶ ρ') : Prop where
  labelMap_eq : ∀ j, labelMap f j = labelMap o j
  node_lift_le : ∀ n, r.node (n.lift f) ≤ (r'.node n).lift o

namespace NodeReading.Follows

variable {ρ ρ' ρ₁ ρ₁' : FactorisationOperation.{w}} {Y Y' : FactorisationOperad.{w}}
  {h : Y ⟶ ρ.tgt} {h' : Y' ⟶ ρ'.tgt} {r : NodeReading ρ h} {r' : NodeReading ρ' h'}

variable (r) in
/-- Identities go together. -/
theorem id : r.Follows r (𝟙 _) (𝟙 ρ) where
  labelMap_eq _ := rfl
  node_lift_le n := by rw [ChainNode.lift_id, ChainNode.lift_id]

/-- Maps that go together do so for equal operations. -/
theorem cast {f : otherOperation ρ h ⟶ otherOperation ρ' h'} {o : ρ ⟶ ρ'} (H : r.Follows r' f o)
    (e : ρ = ρ₁) (e' : ρ' = ρ₁') {f₁ : otherOperation ρ₁ (castHom e h) ⟶
      otherOperation ρ₁' (castHom e' h')} {o₁ : ρ₁ ⟶ ρ₁'}
    (hf : f₁ = eqToHom (otherOperation_castHom e h) ≫ f ≫
      eqToHom (otherOperation_castHom e' h').symm)
    (ho : o₁ = eqToHom e.symm ≫ o ≫ eqToHom e') : (r.cast e).Follows (r'.cast e') f₁ o₁ := by
  subst e e'
  obtain rfl : f₁ = f := hf.trans ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl : o₁ = o := by simpa using ho
  exact H

end NodeReading.Follows

section Maps

variable {A B C : ChainPoint.{u, w} X G} {YA YB YC : FactorisationOperad.{w}}
  {hA : YA ⟶ A.operation.tgt} {hB : YB ⟶ B.operation.tgt} {hC : YC ⟶ C.operation.tgt}
  {rA : NodeReading A.operation hA} {rB : NodeReading B.operation hB}
  {rC : NodeReading C.operation hC}
  {f : otherOperation A.operation hA ⟶ otherOperation B.operation hB}
  {f' : otherOperation B.operation hB ⟶ otherOperation C.operation hC}

/-- The points of a map read over other operations. -/
theorem readPoints_eq {g : ChainPoint.Hom A B} (hf : rA.Follows rB f g.operation)
    (i : Label (otherOperation B.operation hB)) :
    B.points i = testHom g.map ≫ A.points (labelMap (ρ := otherOperation A.operation hA)
      (ρ' := otherOperation B.operation hB) f i) :=
  (g.points_eq i).trans (congrArg (fun j => testHom g.map ≫ A.points j) (hf.labelMap_eq i).symm)

/-- The map of bundles of a map read over other operations at a node. -/
def readMapTorsor (g : ChainPoint.Hom A B) (hf : rA.Follows rB f g.operation)
    (n : ChainNode (otherOperation B.operation hB)) :
    SchemeTorsor.MapOver (functionsTestHom X (liftDiscHom (A := readChain A rA)
      (B := readChain B rB) f g.map (readPoints_eq hf) n)) (readTorsor B rB n)
      (readTorsor A rA (n.lift f)) :=
  SchemeTorsor.MapOver.compOver (g.torsor (rB.node n)) (A.restrict (hf.node_lift_le n))
    (functionsTestHom_comp (ChainNode.discHom A.disjoint (hf.node_lift_le n))
      (liftDiscHom g.operation g.map g.points_eq (rB.node n))
      (liftDiscHom (A := readChain A rA) (B := readChain B rB) f g.map (readPoints_eq hf) n)
      (Category.id_comp _))

/-- Maps of bundles read over other operations commute with restriction. -/
theorem readMapTorsor_naturality (g : ChainPoint.Hom A B) (hf : rA.Follows rB f g.operation)
    {n n' : ChainNode (otherOperation B.operation hB)} (h : n ≤ n') :
    (readRestrict B rB h).hom ≫ (readMapTorsor g hf n).hom =
      (readMapTorsor g hf n').hom ≫ (readRestrict A rA (ChainNode.lift_monotone f h)).hom :=
  (Category.assoc (B.restrict (rB.node_mono h)).hom _ _).symm.trans
    ((congrArg (· ≫ (A.restrict (hf.node_lift_le n)).hom) (g.naturality (rB.node_mono h))).trans
      ((ChainPoint.comp_restrict _ _ _).trans
        (ChainPoint.comp_restrict (g.torsor (rB.node n')).hom _ _).symm))

/-- **A map of chains read over other operations.** -/
def readMap (g : ChainPoint.Hom A B) (hf : rA.Follows rB f g.operation) :
    ChainPoint.Hom (readChain A rA) (readChain B rB) where
  operation := f
  map := g.map
  points_eq := readPoints_eq hf
  torsor n := readMapTorsor g hf n
  naturality h := readMapTorsor_naturality g hf h

/-- The identity read over other operations is the identity. -/
theorem readMap_id (hf : rA.Follows rA (𝟙 _) (ChainPoint.Hom.id A).operation) :
    readMap (ChainPoint.Hom.id A) hf = ChainPoint.Hom.id (readChain A rA) :=
  ChainPoint.Hom.ext' (A := readChain A rA) (B := readChain A rA) rfl rfl fun n =>
    (ChainPoint.comp_restrict_self (A := readChain A rA) _ _).trans
      (A.restrict_trans (n := rA.node (n.lift (𝟙 _))) _ _)

/-- The map of bundles of a composite at a node, restricted in two ways. -/
theorem comp_torsor_restrict (g : ChainPoint.Hom A B) (g' : ChainPoint.Hom B C)
    {m : ChainNode B.operation} {mC : ChainNode C.operation} {mA mA' : ChainNode A.operation}
    (h' : m ≤ mC.lift g'.operation) (h : mA ≤ m.lift g.operation) (hA' : mA' ≤ mA)
    (h'' : mA' ≤ mC.lift (ChainPoint.Hom.comp g g').operation) :
    ((ChainPoint.Hom.comp g g').torsor mC).hom ≫ (A.restrict h'').hom =
      (((g'.torsor mC).hom ≫ (B.restrict h').hom) ≫
        ((g.torsor m).hom ≫ (A.restrict h).hom)) ≫ (A.restrict hA').hom := by
  change (((g'.torsor mC).hom ≫ (g.torsor (mC.lift g'.operation)).hom) ≫
    (A.restrict _).hom) ≫ (A.restrict h'').hom = _
  simp only [Category.assoc]
  refine congrArg ((g'.torsor mC).hom ≫ ·) ?_
  rw [← Category.assoc (B.restrict h').hom, g.naturality h', Category.assoc]
  refine congrArg ((g.torsor (mC.lift g'.operation)).hom ≫ ·) ?_
  simp only [A.restrict_trans]
  exact A.restrict_trans _ _

/-- **Composites are read as composites.** -/
theorem readMap_comp (g : ChainPoint.Hom A B) (g' : ChainPoint.Hom B C)
    (hf : rA.Follows rB f g.operation) (hf' : rB.Follows rC f' g'.operation)
    {f'' : otherOperation A.operation hA ⟶ otherOperation C.operation hC} (e : f'' = f ≫ f')
    (hf'' : rA.Follows rC f'' (ChainPoint.Hom.comp g g').operation) :
    readMap (ChainPoint.Hom.comp g g') hf'' =
      ChainPoint.Hom.comp (readMap g hf) (readMap g' hf') := by
  subst e
  exact ChainPoint.Hom.ext' (A := readChain A rA) (B := readChain C rC) rfl rfl fun n =>
    (ChainPoint.comp_restrict_self (A := readChain A rA) _ _).trans
      (comp_torsor_restrict g g' (hf'.node_lift_le n) (hf.node_lift_le (n.lift f'))
        (rA.node_mono (ChainNode.lift_comp_le f f' n).1) (hf''.node_lift_le n))

end Maps

end SatakeTheory

end
