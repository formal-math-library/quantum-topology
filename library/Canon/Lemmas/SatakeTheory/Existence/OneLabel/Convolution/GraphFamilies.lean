import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphLoci
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LoopPrestack

/-!
# Families of graphs between the bundles of a chain

The windows of the bundles of a chain of modifications at one point have a graph for each two
bundles, and these graphs compose.  The jets of the changes of frames act on the families of such
graphs, so a chain has a point in their quotient, naturally in the bundles that one keeps.

## Main definitions

* `SatakeTheory.OneLabel.GraphFamily`: the families.
* `SatakeTheory.OneLabel.graphFamilies`: the action of the jets, with
  `SatakeTheory.OneLabel.restrictFamilies` for some of the bundles and
  `SatakeTheory.OneLabel.familyWindow` for the lattices.
* `SatakeTheory.OneLabel.bundlePair`: two bundles of a chain.
* `SatakeTheory.OneLabel.chainsOfLevels`, `SatakeTheory.OneLabel.chainFamilies`: the chains whose loops
  have the levels of the windows, and the functor from them to the quotient.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake DerivedGeometry
  Opposite

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {I J K : Type} [Preorder I] [Preorder J] [Preorder K] {l : I → ℕ}

variable (l) in
/-- Graphs between the windows of each two bundles of a chain that compose. -/
structure GraphFamily (R : CommAlgCat.{u} k) where
  /-- The graphs. -/
  graph {i j : I} (h : i < j) : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ (l j) (l i)
  graphMul_graph {i j p : I} (h : i < j) (h' : j < p) :
    graphMul (graph h) (graph h') = graph (h.trans h')
  range_graph {i j : I} (h : i < j) : Set.range (graph h).left ⊆ graphLocus ρ (l j) (l i)

variable {ρ} {R S : CommAlgCat.{u} k}

/-- The lattice of a graph is moved by the jet of its target. -/
theorem moveGraph_window {a b : ℕ} (γ : DiscJet k H R (2 * b))
    (γ' : DiscJet k H R (2 * a)) (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b) :
    moveGraph γ γ' x ≫ graphLattice ρ a b =
      (jetsOnWindows ρ b le_rfl).act R γ (x ≫ graphLattice ρ a b) := by
  have h : (ρ.discJetPoints b).act R γ (x ≫ graphLattice ρ a b) =
      (ρ.discJetPoints b).act R (DiscJet.truncate le_rfl γ) (x ≫ graphLattice ρ a b) := by
    rw [DiscJet.truncate_self]
  exact (moveGraph_graphLattice γ γ' x).trans h

namespace GraphFamily

/-- Families with the same graphs are equal. -/
theorem ext_graph {x y : GraphFamily ρ l R} (h : ∀ {i j : I} (h : i < j), x.graph h = y.graph h) :
    x = y := by
  cases x
  cases y
  congr
  funext i j
  exact funext h

/-- The graphs over another algebra. -/
def map (f : R ⟶ S) (x : GraphFamily ρ l R) : GraphFamily ρ l S where
  graph h := (algSpec (.of k)).map f.op ≫ x.graph h
  graphMul_graph h h' := by rw [← comp_graphMul, x.graphMul_graph]
  range_graph h := by
    rw [Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (Set.range_comp_subset_range _ _).trans (x.range_graph h)

/-- The graphs between some of the bundles. -/
def restrict (φ : J ↪o I) (x : GraphFamily ρ l R) : GraphFamily ρ (l ∘ φ) R where
  graph h := x.graph (φ.lt_iff_lt.2 h)
  graphMul_graph _ _ := x.graphMul_graph _ _
  range_graph _ := x.range_graph _

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H] (hl : Antitone l)

/-- The graphs after changes of the frames. -/
def move (γ : chainJet k H R fun i => 2 * l i) (x : GraphFamily ρ l R) : GraphFamily ρ l R where
  graph {i j} h := moveGraph (γ.1 i) (γ.1 j) (x.graph h)
  graphMul_graph {i j p} h h' := by rw [graphMul_moveGraph, x.graphMul_graph]
  range_graph {i j} h := range_moveGraph_subset (hl h.le) (γ.2 i j _) (x.range_graph h)

end GraphFamily

variable (ρ)

section Quotient

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H] (hl : Antitone l)

/-- **The action of the jets of a chain on the families of graphs.** -/
def graphFamilies : ActedFunctor (chainJets k H fun i => 2 * l i) where
  space :=
    { obj := GraphFamily ρ l
      map := fun f => ↾GraphFamily.map f
      map_id := fun R => ConcreteCategory.hom_ext _ _ fun x => GraphFamily.ext_graph fun h =>
        (congrArg (· ≫ x.graph h) ((algSpec (.of k)).map_id (op R))).trans (Category.id_comp _)
      map_comp := fun f g => ConcreteCategory.hom_ext _ _ fun x => GraphFamily.ext_graph fun h =>
        (congrArg (· ≫ x.graph h) ((algSpec (.of k)).map_comp g.op f.op)).trans
          (Category.assoc _ _ _) }
  act _ :=
    { toFun γ := GraphFamily.move hl γ
      map_one' := funext fun _ => GraphFamily.ext_graph fun _ => moveGraph_one _
      map_mul' := fun _ _ => funext fun _ => GraphFamily.ext_graph fun _ =>
        moveGraph_mul _ _ _ _ _ }
  natural f _ x := GraphFamily.ext_graph fun h => map_moveGraph _ _ (x.graph h) f

/-- The graphs between some of the bundles. -/
def familyRestriction (φ : J ↪o I) : (graphFamilies ρ hl).space ⟶
    (graphFamilies ρ (hl.comp_monotone φ.monotone)).space where
  app _ := ↾GraphFamily.restrict φ
  naturality _ _ _ := rfl

/-- The graphs between some of the bundles, up to jets. -/
def restrictFamilies (φ : J ↪o I) :
    (ClassicalPrestack.quotient (graphFamilies ρ hl)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient
        (graphFamilies ρ (hl.comp_monotone φ.monotone))).toBasedCategory :=
  ClassicalPrestack.quotientMapOver (chainJets.restrict k H (fun i => 2 * l i) φ)
    (familyRestriction ρ hl φ) fun _ _ _ => rfl

/-- The graph between two bundles. -/
def familyMember {i j : I} (h : i < j) : (graphFamilies ρ hl).space ⟶
    (Scheme.schemePoints (.of k)).obj (graphAmbient ρ (l j) (l i)) where
  app _ := ↾fun x => x.graph h
  naturality _ _ _ := rfl

/-- The lattice of the graph between two bundles, up to jets. -/
def familyWindow {i j : I} (h : i < j) :
    (ClassicalPrestack.quotient (graphFamilies ρ hl)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (jetsOnWindows ρ (l i) le_rfl)).toBasedCategory :=
  ClassicalPrestack.quotientMapOver (chainJets.eval k H (fun i => 2 * l i) i)
    (familyMember ρ hl h ≫ (Scheme.schemePoints (.of k)).map (graphLattice ρ (l j) (l i)))
    fun _ _ x => moveGraph_window _ _ (x.graph h)

/-- The lattices of the graphs between some of the bundles. -/
theorem restrictFamilies_familyWindow (φ : J ↪o I) {i j : J} (h : i < j) :
    (restrictFamilies ρ hl φ).comp (familyWindow ρ _ h) =
      familyWindow ρ hl (φ.lt_iff_lt.2 h) :=
  rfl

end Quotient

section Chains

variable (k H) in
/-- Two bundles of a chain. -/
@[reducible] def bundlePair (i j : I) : (loopPrestack k H I).toBasedCategory ⥤ᵇ
    (loopPrestack k H (Fin 2)).toBasedCategory :=
  LoopChain.restrict ![i, j]

variable (l) in
/-- The loops between the bundles have the levels of their windows. -/
def hasLevels : ObjectProperty (LoopChain k H I) := fun P =>
  ∀ ⦃i j : I⦄, i < j → LoopChain.hasLevel ρ (l i - l j) i j P

variable {ρ} in
/-- Maps of chains keep the levels. -/
theorem hasLevels_of_hom {P Q : LoopChain k H I} (f : P ⟶ Q) (h : hasLevels ρ l P) :
    hasLevels ρ l Q :=
  fun _ _ hij => (h hij).map f

variable (l) in
/-- The chains whose loops have the levels of their windows. -/
@[reducible] def chainsOfLevels : ClassicalPrestack k :=
  ClassicalPrestack.restrictPoints (loopPrestack k H I) (hasLevels ρ l) hasLevels_of_hom

/-- Some of the bundles. -/
def restrictLevels (φ : J ↪o I) :
    (chainsOfLevels ρ l).toBasedCategory ⥤ᵇ (chainsOfLevels ρ (l ∘ φ)).toBasedCategory :=
  ClassicalPrestack.restrictPointsLift
    ((ClassicalPrestack.restrictPointsι _ _ _).comp (LoopChain.restrict φ)) fun P _ _ h =>
      P.property (φ.lt_iff_lt.2 h)

variable {ρ} (hl : Antitone l)
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)

include hl in
/-- The level of a loop is the difference of those of its windows. -/
theorem add_sub_le {i j : I} (h : i < j) : l j + (l i - l j) ≤ l i :=
  (Nat.add_sub_cancel' (hl h.le)).le

/-- The graphs of the loops of a chain. -/
def LoopChain.graphFamily {P : LoopChain k H I} (h : hasLevels ρ l P) :
    GraphFamily ρ l P.base where
  graph hij := graphPointOver (h hij) (add_sub_le hl hij)
  graphMul_graph {i j p} hij hjp := (graphPointOver_graphComp (h hij) (h hjp)
    (M := l i - l p) (by
      rw [LoopChain.between_mul]
      exact h (hij.trans hjp)) _ _ (add_sub_le hl (hij.trans hjp))).trans (by
        congr 1
        exact LoopChain.between_mul P i j p)
  range_graph _ := hρ _ _

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H]

/-- **The functor from chains to the quotient of the families of graphs by jets.** -/
def chainFamilies : (chainsOfLevels ρ l).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.quotient (graphFamilies ρ hl)).toBasedCategory where
  toFunctor := ActedFunctor.QuotientPoint.ofPoints
    (ObjectProperty.ι _ ⋙ LoopChain.jets k H fun i => 2 * l i)
    (fun P => LoopChain.graphFamily hl hρ P.property) fun {P _} f =>
      GraphFamily.ext_graph fun h =>
        LoopChain.moveGraph_between f.hom (P.property h) (add_sub_le hl h)
  w := rfl

/-- The functors to the quotients for some of the bundles. -/
theorem chainFamilies_restrictFamilies (φ : J ↪o I) :
    (chainFamilies hl hρ).comp (restrictFamilies ρ hl φ) = (restrictLevels ρ φ).comp
      (chainFamilies (hl.comp_monotone φ.monotone) hρ) :=
  rfl

variable (ρ) in
/-- Two of the bundles, with a loop of the level of the first window. -/
def toLevelPair {i j : I} (h : i < j) : (chainsOfLevels ρ l).toBasedCategory ⥤ᵇ
    (levelChains (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ (l i) 0
      1).toBasedCategory :=
  ClassicalPrestack.restrictPointsLift
    ((ClassicalPrestack.restrictPointsι _ _ _).comp (bundlePair k H i j)) fun P =>
      LoopChain.hasLevel_mono (Nat.sub_le _ _) _ (P.property h)

/-- The lattices of the graphs of a chain are those of its loops. -/
theorem toLevelPair_levelWindow {i j : I} (h : i < j) :
    (toLevelPair ρ h).comp (levelWindow _ ρ 0 1 le_rfl) =
      (chainFamilies hl hρ).comp (familyWindow ρ hl h) :=
  based_ext <| ActedFunctor.QuotientPoint.functor_ext
    (fun P => congrArg (ActedFunctor.QuotientPoint.mk _)
      (graphPointOver_graphLattice (P.property h) _ (add_sub_le hl h)).symm)
    (fun _ => HEq.rfl) fun _ => HEq.rfl

end Chains

end SatakeTheory.OneLabel

end
