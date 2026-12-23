import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.FinitePlaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.JoinedChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.ChosenCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SpinorLoops

/-!
# Test chains

A chain over the join of steps with a coordinate and frames, which has a chart with spinors over
all operations between placed steps.  The crystals on these chains are the crystals on all chains.

## Main definitions and results

* `SatakeTheory.TestChain`: these chains, with `SatakeTheory.testChains`, the prestack of them.
* `SatakeTheory.isEquivalence_dmodPullback_testChainsι`: their crystals.
* `SatakeTheory.readTestChains`: their readings over all operations between placed steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsTheory.ChainMoves
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel
open SatakeTheory.PlacedSteps (PlacedOperation reading toSteps node_lift)

namespace SatakeTheory

/-- A function that generates the ideal of the points on their disc. -/
structure DiscCoordinate {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (D : PuncturedDiscData X) where
  /-- The function. -/
  function : (functionsFunctor.obj D : Type u)
  span_function : graphsFunctionsIdeal D = Ideal.span {function}

/-- A section of a bundle. -/
structure BundleFrame {S : Scheme.{u}} {G Y : Over S} [GrpObj G] (P : SchemeTorsor G Y) where
  /-- The section. -/
  toTot : Y ⟶ P.tot
  toTot_proj : toTot ≫ P.proj = 𝟙 Y

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- Operations between placed steps have one label. -/
theorem hasOneLabel_toSteps (o : PlacedOperation.{u + 1} n) : HasOneLabel ((toSteps n).obj o) where
  isHecke := rfl
  subsingleton := inferInstanceAs (Subsingleton (Fin 1))
  subsingleton_input _ := inferInstanceAs (Subsingleton (Fin 1))

namespace JoinedChain

variable {A B C : JoinedChain.{u, u + 1} X (hopfGroup k H) n}

variable (A) in
/-- The chain as a point over the join of steps. -/
def toPoint : (chainsOver k H X (joinedSteps.{u + 1} n)).obj :=
  ⟨A.toChain, rfl⟩

theorem exists_toPoint (y : (chainsOver k H X (joinedSteps.{u + 1} n)).obj) :
    ∃ A : JoinedChain.{u, u + 1} X (hopfGroup k H) n, A.toPoint = y := by
  obtain ⟨⟨σ, R, x, hx, t, r, h, h'⟩, e⟩ := y
  obtain rfl : σ = joinedSteps n := e
  exact ⟨⟨R, x, hx, t, r, h, h'⟩, rfl⟩

/-- Maps of chains over the join of steps keep the nodes. -/
theorem le_lift (g : A.toPoint ⟶ B.toPoint) (m : ChainNode (joinedSteps.{u + 1} n)) :
    m ≤ m.lift (ChainPoint.Hom.operation g.1) := by
  rw [show ChainPoint.Hom.operation g.1 = 𝟙 _ from chainFibre_hom_operation g]
  exact (ChainNode.lift_id _).ge

/-- Nodes read over an operation between placed steps lift to nodes of the whole chain. -/
theorem node_le_lift (g : A.toPoint ⟶ B.toPoint) {o o' : PlacedOperation.{u + 1} (n + 1)}
    (f : o ⟶ o') (m : ChainNode ((toSteps (n + 1)).obj o')) :
    (reading o).node (m.lift ((toSteps (n + 1)).map f)) ≤
      ((reading o').node m).lift (ChainPoint.Hom.operation g.1) := by
  rw [node_lift]
  exact le_lift g _

/-- A map of chains read over a part of an operation between placed steps. -/
abbrev readHom (g : A.toPoint ⟶ B.toPoint) {o o' : PlacedOperation.{u + 1} (n + 1)} (f : o ⟶ o') :
    A.read (reading o) ⟶ B.read (reading o') :=
  readMap (R₁ := reading o) (R₂ := reading o') (o := (toSteps (n + 1)).map f) g.1 (node_le_lift g f)

theorem readHom_id (o : PlacedOperation.{u + 1} (n + 1)) :
    readHom (𝟙 A.toPoint) (𝟙 o) = 𝟙 (A.read (reading o)) :=
  readMap_id _

theorem readHom_comp (g : A.toPoint ⟶ B.toPoint) (g' : B.toPoint ⟶ C.toPoint)
    {o o' o'' : PlacedOperation.{u + 1} (n + 1)} (f : o ⟶ o') (f' : o' ⟶ o'') :
    readHom (g ≫ g') (f ≫ f') = readHom g f ≫ readHom g' f' :=
  readMap_comp g.1 g'.1 (node_le_lift g f) (node_le_lift g' f') ((toSteps (n + 1)).map_comp f f') _

end JoinedChain

variable (k H X n) in
/-- The prestack of chains over the join of steps. -/
abbrev joinedChains : ClassicalPrestack k :=
  chosenPoints (chainsOver k H X (joinedSteps.{u + 1} n)) JoinedChain.toPoint
    fun {_ y} _ => JoinedChain.exists_toPoint y

/-- Their reading over one operation between placed steps. -/
def readOver (o : PlacedOperation.{u + 1} (n + 1)) : (joinedChains k H X n).toBasedCategory ⥤ᵇ
    (chainsOver k H X ((toSteps (n + 1)).obj o)).toBasedCategory where
  obj A := ⟨JoinedChain.read A (reading o), rfl⟩
  map g := ⟨JoinedChain.readHom g.hom (𝟙 o), IsHomLift.of_fac' _ _ _ rfl rfl
    (((toSteps (n + 1)).map_id o).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩
  map_id _ := Functor.Fiber.hom_ext (JoinedChain.readHom_id o)
  map_comp f g := Functor.Fiber.hom_ext ((congrArg (JoinedChain.readHom (f.hom ≫ g.hom))
    (Category.comp_id (𝟙 o)).symm).trans (JoinedChain.readHom_comp f.hom g.hom (𝟙 o) (𝟙 o)))
  w := rfl

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

/-- A chain over the join of steps with a coordinate and frames, that has a chart with spinors over
all operations between placed steps. -/
structure TestChain (n : ℕ) extends JoinedChain.{u, u + 1} X (hopfGroup k H) n where
  /-- The coordinate. -/
  coordinate : DiscCoordinate (wholeDisc toJoinedChain.toChain)
  /-- The frames of the bundles. -/
  frame (m : ChainNode (joinedSteps.{u + 1} n)) : BundleFrame (torsor (aroundAll m ∅))
  /-- The frame off the point. -/
  outer : BundleFrame (torsor (topNode rfl))
  hasSpinorChart (o : PlacedOperation.{u + 1} (n + 1)) :
    hasSpinorChart 𝒜 F (toJoinedChain.read (reading o))

variable {𝒜 F}

include hH in
theorem JoinedChain.hasSpinorChart_read {A B : JoinedChain.{u, u + 1} X (hopfGroup k H) n}
    (g : A.toPoint ⟶ B.toPoint) {o : PlacedOperation.{u + 1} (n + 1)}
    (h : hasSpinorChart 𝒜 F (A.read (reading o))) : hasSpinorChart 𝒜 F (B.read (reading o)) :=
  have : Subsingleton (B.read (reading o)).operation.Label := (hasOneLabel_toSteps o).subsingleton
  h.imp fun _ hi => hi.map hH (readHom g (𝟙 o)) rfl

namespace TestChain

/-- The chain over the join of steps. -/
def toPoint (A : TestChain 𝒜 F n) : (chainsOver k H X (joinedSteps.{u + 1} n)).obj :=
  ⟨A.toChain, rfl⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem toPoint_mem_range {A : JoinedChain.{u, u + 1} X (hopfGroup k H) n}
    (h : HasCoordinate A.toChain) (h' : ∀ m, HasFrame A.toChain (aroundAll m ∅))
    (hA : ∀ o, SatakeTheory.hasSpinorChart 𝒜 F (A.read (reading o))) :
    A.toPoint ∈ Set.range (toPoint (𝒜 := 𝒜) (F := F)) := by
  have h₀ : HasFrame A.toChain (topNode rfl) :=
    ⟨sectionAt (le_topNode _ _ ∅) _ (h' (topNode rfl)).choose_spec, sectionAt_proj _ _ _⟩
  exact ⟨⟨A, ⟨_, h.choose_spec⟩, fun m => ⟨_, (h' m).choose_spec⟩, ⟨_, h₀.choose_spec⟩, hA⟩, rfl⟩

include hH in
/-- Images of test chains are test chains. -/
theorem mem_range_toPoint (A : TestChain 𝒜 F n)
    {y : (chainsOver k H X (joinedSteps.{u + 1} n)).obj} (g : A.toPoint ⟶ y) :
    y ∈ Set.range (toPoint (𝒜 := 𝒜) (F := F)) := by
  obtain ⟨B, rfl⟩ := JoinedChain.exists_toPoint y
  have h := HasCoordinate.map g ⟨A.coordinate.function, A.coordinate.span_function⟩
  have h' (m : ChainNode (joinedSteps.{u + 1} n)) : HasFrame B.toChain (aroundAll m ∅) :=
    HasFrame.map g.1 (JoinedChain.le_lift g _) ⟨(A.frame m).toTot, (A.frame m).toTot_proj⟩
  exact toPoint_mem_range h h' fun o => JoinedChain.hasSpinorChart_read hH g (A.hasSpinorChart o)

end TestChain

variable (𝒜 F)

/-- **The prestack of test chains.** -/
def testChains (n : ℕ) : ClassicalPrestack k :=
  chosenPoints (chainsOver k H X (joinedSteps.{u + 1} n)) (TestChain.toPoint (𝒜 := 𝒜) (F := F))
    fun {A _} g => A.mem_range_toPoint hH g

/-- The test chains as chains. -/
def testChainsι (n : ℕ) : (testChains hH 𝒜 F n).toBasedCategory ⥤ᵇ
    (chainsOver k H X (joinedSteps.{u + 1} n)).toBasedCategory :=
  chosenPointsι _ _ _

include hH in
/-- **Chains are test chains smooth locally.** -/
theorem holdsSmoothLocally_range_toPoint (n : ℕ) :
    HoldsSmoothLocally fun y : (chainsOver k H X (joinedSteps.{u + 1} n)).obj =>
      y ∈ Set.range (TestChain.toPoint (𝒜 := 𝒜) (F := F)) := fun y p => by
  obtain ⟨A, rfl⟩ := JoinedChain.exists_toPoint y
  have hs : HoldsSmoothLocally (X := joinedChains k H X n) fun A =>
      HasCoordinate (JoinedChain.toChain A) ∧
        ∀ m, HasFrame (JoinedChain.toChain A) (aroundAll m ∅) :=
    holdsSmoothLocally_inverseImage (W := chainsOver k H X (joinedSteps n))
      (P := fun y => HasCoordinate y.1 ∧ ∀ m, HasFrame y.1 (aroundAll (cutAt m y) ∅))
      (fun f h => ⟨h.1.map f, fun m => (h.2 m).map f.1 (lift_cutAt m f).ge⟩)
      (holdsSmoothLocally_hasCoordinate.inf (fun f h => h.map f)
        (.forall holdsSmoothLocally_hasFrame fun m _ _ f h => h.map f.1 (lift_cutAt m f).ge))
      (chosenPointsι _ _ _)
  have ho : HoldsSmoothLocally (X := joinedChains k H X n) fun A =>
      ∀ o, hasSpinorChart 𝒜 F (JoinedChain.read A (reading o)) :=
    .forall (fun o =>
      have := (hasOneLabel_toSteps o).subsingleton
      holdsSmoothLocally_inverseImage (W := chainsOver k H X ((toSteps (n + 1)).obj o))
        (P := fun y => hasSpinorChart 𝒜 F y.1)
        (fun {_ b} f => hasSpinorChart_of_hom hH (hasOneLabel_toSteps o) f.1 (.inl b.2))
        (holdsSmoothLocally_isSpinorChart hH F rfl) (readOver o))
      fun _ _ _ g h => JoinedChain.hasSpinorChart_read hH g.hom h
  obtain ⟨B, m, hB, hm⟩ :=
    ho.inf (fun g h o => JoinedChain.hasSpinorChart_read hH g.hom (h o)) hs A p
  exact ⟨JoinedChain.toPoint B, m.hom, TestChain.toPoint_mem_range hB.2.1 hB.2.2 hB.1, hm⟩

/-- **Crystals on test chains are crystals on chains.** -/
theorem isEquivalence_dmodPullback_testChainsι (n : ℕ) :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (testChainsι hH 𝒜 F n)) :=
  isEquivalence_dmodPullback_chosenPointsι _ (holdsSmoothLocally_range_toPoint hH 𝒜 F n)

namespace TestChain

variable {𝒜 F}

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps of test chains keep the nodes. -/
theorem le_lift {A B : TestChain 𝒜 F n} (g : A.toPoint ⟶ B.toPoint)
    (m : ChainNode (joinedSteps.{u + 1} n)) : m ≤ m.lift (ChainPoint.Hom.operation g.1) :=
  JoinedChain.le_lift g m

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Nodes read over an operation between placed steps lift to nodes of the whole chain. -/
theorem node_le_lift {A B : TestChain 𝒜 F n} (g : A.toPoint ⟶ B.toPoint)
    {o o' : PlacedOperation.{u + 1} (n + 1)} (f : o ⟶ o')
    (m : ChainNode ((toSteps (n + 1)).obj o')) :
    (reading o).node (m.lift ((toSteps (n + 1)).map f)) ≤
      ((reading o').node m).lift (ChainPoint.Hom.operation g.1) :=
  JoinedChain.node_le_lift g f m

end TestChain

/-- **The reading of test chains** over the operations between placed steps. -/
def readTestChains (n : ℕ) : (testChains hH 𝒜 F n).obj × PlacedOperation.{u + 1} (n + 1) ⥤
    (hasSpinorChart.{u, u + 1} 𝒜 F).FullSubcategory where
  obj A := ⟨JoinedChain.read (TestChain.toJoinedChain A.1) (reading A.2),
    TestChain.hasSpinorChart A.1 A.2⟩
  map {A B} g := (hasSpinorChart.{u, u + 1} 𝒜 F).homMk
    (JoinedChain.readMap (A := TestChain.toJoinedChain A.1) (B := TestChain.toJoinedChain B.1)
      (R₁ := reading A.2) (R₂ := reading B.2) (o := (toSteps (n + 1)).map g.2) g.1.hom.1
      (TestChain.node_le_lift g.1.hom g.2))
  map_id A := ObjectProperty.hom_ext _ (JoinedChain.readMap_id (A := TestChain.toJoinedChain A.1)
    (R₁ := reading A.2) (TestChain.node_le_lift (𝟙 (TestChain.toPoint A.1)) (𝟙 A.2)))
  map_comp {A B C} f g := ObjectProperty.hom_ext _
    (JoinedChain.readMap_comp (A := TestChain.toJoinedChain A.1) (B := TestChain.toJoinedChain B.1)
      (C := TestChain.toJoinedChain C.1) f.1.hom.1 g.1.hom.1 (TestChain.node_le_lift f.1.hom f.2)
      (TestChain.node_le_lift g.1.hom g.2) ((toSteps (n + 1)).map_comp f.2 g.2) _)

end SatakeTheory

end
