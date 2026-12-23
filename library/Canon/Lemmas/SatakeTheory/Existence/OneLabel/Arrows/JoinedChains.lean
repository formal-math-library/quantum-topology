import Canon.Lemmas.SatakeTheory.Existence.Idle.ReadChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.PlacedNodes

/-!
# Chains of joined steps read over operations between steps

A chain of modifications over the join of steps is a chain over every operation between tuples of
steps whose nodes are read as nodes of the join, functorially.

## Main definitions and results

* `SatakeTheory.JoinedChain`: chains over the join of steps, with `SatakeTheory.JoinedChain.read`.
* `SatakeTheory.JoinedChain.readMap`: their maps, with `SatakeTheory.JoinedChain.readMap_comp`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperad FactorisationOperation
open LanglandsTheory.UnitAssociative (steps stepsMap)
open LanglandsStatement.ChainPoint (functionsTestHom_comp functionsTestHom_congr liftDiscHom)

namespace SatakeTheory

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- A chain of modifications over the join of steps. -/
structure JoinedChain (n : ℕ) : Type (max (u + 1) w) where
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The point of the curve. -/
  points : Label (joinedSteps.{w} n) → (testScheme algebra ⟶ X)
  disjoint : IsClusterDisjoint X (colour (joinedSteps.{w} n)) points
  /-- The bundle at a node. -/
  torsor (m : ChainNode (joinedSteps.{w} n)) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc points)))
  /-- The restriction of bundles. -/
  restrict {m m' : ChainNode (joinedSteps.{w} n)} (h : m ≤ m') :
    SchemeTorsor.MapOver (functionsTestHom X (ChainNode.discHom disjoint h)) (torsor m') (torsor m)
  restrict_refl (m : ChainNode (joinedSteps.{w} n)) : (restrict (le_refl m)).hom = 𝟙 _
  restrict_trans {m m' m'' : ChainNode (joinedSteps.{w} n)} (h : m ≤ m') (h' : m' ≤ m'') :
    (restrict h').hom ≫ (restrict h).hom = (restrict (h.trans h')).hom

namespace JoinedChain

variable {X G} {n p q p' q' : ℕ} (A : JoinedChain.{u, w} X G n)

/-- The chain. -/
def toChain : ChainPoint.{u, w} X G :=
  { A with operation := joinedSteps n }

variable {f : steps.{w} p ⟶ steps q} {r : Fin q} (R : StepReading n f r)
  {f' : steps.{w} p' ⟶ steps q'} {r' : Fin q'} (R' : StepReading n f' r')

/-- The bundle read at a node. -/
def readTorsor (m : ChainNode (stepsOperation f r)) :
    SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj
      (ChainNode.disc (ρ := stepsOperation f r) A.points m))) :=
  A.torsor (R.node m)

theorem read_disjoint : IsClusterDisjoint X (colour (stepsOperation f r)) A.points :=
  A.disjoint

/-- The restriction of bundles read. -/
def readRestrict {m m' : ChainNode (stepsOperation f r)} (h : m ≤ m') :
    SchemeTorsor.MapOver (functionsTestHom X
      (ChainNode.discHom (ρ := stepsOperation f r) A.read_disjoint h)) (A.readTorsor R m')
      (A.readTorsor R m) :=
  A.restrict (R.node_mono h)

/-- **The chain read over an operation between steps.** -/
def read : ChainPoint.{u, w} X G where
  operation := stepsOperation f r
  algebra := A.algebra
  points := A.points
  disjoint := A.read_disjoint
  torsor m := A.readTorsor R m
  restrict h := A.readRestrict R h
  restrict_refl m := A.restrict_refl (R.node m)
  restrict_trans h h' := A.restrict_trans (R.node_mono h) (R.node_mono h')

section Maps

variable {A B C : JoinedChain.{u, w} X G n} {p₁ q₁ p₂ q₂ p₃ q₃ : ℕ}
  {f₁ : steps.{w} p₁ ⟶ steps q₁} {r₁ : Fin q₁} {f₂ : steps.{w} p₂ ⟶ steps q₂} {r₂ : Fin q₂}
  {f₃ : steps.{w} p₃ ⟶ steps q₃} {r₃ : Fin q₃} {R₁ : StepReading n f₁ r₁}
  {R₂ : StepReading n f₂ r₂} {R₃ : StepReading n f₃ r₃}
  {o : stepsOperation f₁ r₁ ⟶ stepsOperation f₂ r₂}
  {o' : stepsOperation f₂ r₂ ⟶ stepsOperation f₃ r₃}

/-- The points of a map read over other operations. -/
theorem readPoints_eq (g : ChainPoint.Hom A.toChain B.toChain)
    (i : Label (stepsOperation f₂ r₂)) : B.points i = testHom g.map ≫ A.points
      (labelMap (ρ := stepsOperation f₁ r₁) (ρ' := stepsOperation f₂ r₂) o i) :=
  (g.points_eq i).trans (congrArg (fun j => testHom g.map ≫ A.points j)
    (Subsingleton.elim (α := Fin 1) _ _))

/-- The map of bundles of a map read over other operations at a node. -/
def readMapTorsor (g : ChainPoint.Hom A.toChain B.toChain)
    (ho : ∀ m, R₁.node (m.lift o) ≤ (R₂.node m).lift g.operation)
    (m : ChainNode (stepsOperation f₂ r₂)) :
    SchemeTorsor.MapOver (functionsTestHom X (liftDiscHom (A := A.read R₁)
      (B := B.read R₂) o g.map (readPoints_eq g) m)) (B.readTorsor R₂ m)
      (A.readTorsor R₁ (m.lift o)) :=
  SchemeTorsor.MapOver.compOver (g.torsor (R₂.node m)) (A.restrict (ho m))
    (functionsTestHom_comp (ChainNode.discHom A.disjoint (ho m))
      (liftDiscHom g.operation g.map g.points_eq (R₂.node m))
      (liftDiscHom (A := A.read R₁) (B := B.read R₂) o g.map (readPoints_eq g) m)
      (Category.id_comp _))

/-- Maps of bundles read over other operations commute with restriction. -/
theorem readMapTorsor_naturality (g : ChainPoint.Hom A.toChain B.toChain)
    (ho : ∀ m, R₁.node (m.lift o) ≤ (R₂.node m).lift g.operation)
    {m m' : ChainNode (stepsOperation f₂ r₂)} (h : m ≤ m') :
    (B.readRestrict R₂ h).hom ≫ (readMapTorsor g ho m).hom =
      (readMapTorsor g ho m').hom ≫ (A.readRestrict R₁ (ChainNode.lift_monotone o h)).hom :=
  (Category.assoc (B.restrict (R₂.node_mono h)).hom _ _).symm.trans
    ((congrArg (· ≫ (A.restrict (ho m)).hom) (g.naturality (R₂.node_mono h))).trans
      ((ChainPoint.comp_restrict (A := A.toChain) _ _ _).trans
        (ChainPoint.comp_restrict (A := A.toChain) (g.torsor (R₂.node m')).hom _ _).symm))

/-- **A map of chains read over other operations.** -/
def readMap (g : ChainPoint.Hom A.toChain B.toChain)
    (ho : ∀ m, R₁.node (m.lift o) ≤ (R₂.node m).lift g.operation) :
    ChainPoint.Hom (A.read R₁) (B.read R₂) where
  operation := o
  map := g.map
  points_eq := readPoints_eq g
  torsor m := readMapTorsor g ho m
  naturality h := readMapTorsor_naturality g ho h

/-- The identity read over an operation is the identity. -/
theorem readMap_id (ho : ∀ m, R₁.node (m.lift (𝟙 (stepsOperation f₁ r₁))) ≤
      (R₁.node m).lift (ChainPoint.Hom.id A.toChain).operation) :
    readMap (ChainPoint.Hom.id A.toChain) ho = ChainPoint.Hom.id (A.read R₁) :=
  ChainPoint.Hom.ext' (A := A.read R₁) (B := A.read R₁) rfl rfl fun m =>
    (ChainPoint.comp_restrict_self (A := A.read R₁) _ _).trans
      (A.restrict_trans (m := R₁.node (m.lift (𝟙 _))) _ _)

/-- **Composites are read as composites.** -/
theorem readMap_comp (g : ChainPoint.Hom A.toChain B.toChain)
    (g' : ChainPoint.Hom B.toChain C.toChain)
    (ho : ∀ m, R₁.node (m.lift o) ≤ (R₂.node m).lift g.operation)
    (ho' : ∀ m, R₂.node (m.lift o') ≤ (R₃.node m).lift g'.operation)
    {o'' : stepsOperation f₁ r₁ ⟶ stepsOperation f₃ r₃} (e : o'' = o ≫ o')
    (ho'' : ∀ m, R₁.node (m.lift o'') ≤
      (R₃.node m).lift (ChainPoint.Hom.comp g g').operation) :
    readMap (ChainPoint.Hom.comp g g') ho'' =
      ChainPoint.Hom.comp (readMap g ho) (readMap g' ho') := by
  subst e
  exact ChainPoint.Hom.ext' (A := A.read R₁) (B := C.read R₃) rfl rfl fun m =>
    (ChainPoint.comp_restrict_self (A := A.read R₁) _ _).trans
      (comp_torsor_restrict (A := A.toChain) (B := B.toChain) (C := C.toChain) g g' (ho' m)
        (ho (m.lift o')) (R₁.node_mono (ChainNode.lift_comp_le o o' m).1) (ho'' m))

end Maps

end JoinedChain

end SatakeTheory

end
