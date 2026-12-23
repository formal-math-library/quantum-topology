import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.ActedAtlas
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphFamilies
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphLoci
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PointPairs
import Canon.Lemmas.SatakeTheory.Existence.QuotientFrames

/-!
# Families of graphs as points of products

The graphs between the bundles of a chain are determined by those between neighbours.  So families
of graphs of three or four bundles are the points of the products of the spaces of graphs that lie
in the loci of loops.  Loops up to their graphs give such families, and the chains of their products
have the same points in the quotient by jets.

## Main definitions and results

* `SatakeTheory.OneLabel.familyPoints`: the prestack of families.
* `SatakeTheory.OneLabel.loopFamilies`, `SatakeTheory.OneLabel.loopFamilies_actedAtlas`: the families of
  loops up to their graphs and their points in the quotient.
* `SatakeTheory.OneLabel.familyPair`, `SatakeTheory.OneLabel.familyTriple`: the points of products, with
  `bijective_map_familyPair`, `coversLocus_familyPair` and the same for triples.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake DerivedGeometry
  Opposite

open DerivedGeometry.ClassicalPrestack (ofFunctor ofFunctorMap)
open DerivedGeometry.ClosedSupport (pointRange)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

section Neighbours

variable {ρ} {n : ℕ} {l : Fin (n + 1) → ℕ}

/-- The graphs between neighbours determine a family. -/
theorem GraphFamily.ext_neighbours {R : CommAlgCat.{u} k} {x y : GraphFamily ρ l R}
    (h : ∀ i : Fin n, x.graph i.castSucc_lt_succ = y.graph i.castSucc_lt_succ) : x = y :=
  GraphFamily.ext_graph fun {i j} hij => by
    induction j using Fin.induction with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j ih =>
      obtain rfl | hi := (Fin.le_castSucc_iff.2 hij).eq_or_lt
      · exact h j
      · rw [← x.graphMul_graph hi j.castSucc_lt_succ, ← y.graphMul_graph hi j.castSucc_lt_succ,
          ih hi, h j]

/-- The levels of the loops between neighbours give those of the others. -/
theorem hasLevels_of_neighbours (hl : Antitone l) {P : LoopChain k H (Fin (n + 1))}
    (h : ∀ i : Fin n, LoopChain.hasLevel ρ (l i.castSucc - l i.succ) i.castSucc i.succ P) :
    hasLevels ρ l P := fun i j hij => by
  induction j using Fin.induction with
  | zero => exact absurd hij (Fin.not_lt_zero _)
  | succ j ih =>
    obtain rfl | hi := (Fin.le_castSucc_iff.2 hij).eq_or_lt
    · exact h j
    · have h₁ := hl hi.le
      have h₂ := hl j.castSucc_lt_succ.le
      refine LoopChain.hasLevel_mono (N := l j.castSucc - l j.succ + (l i - l j.castSucc))
        (by omega) _ ?_
      rw [LoopChain.hasLevel, ← LoopChain.between_mul P i j.castSucc j.succ]
      exact HasLevel.mul (ih hi) (h j)

end Neighbours

section

variable {ρ} {n : ℕ} {l : Fin (n + 1) → ℕ} (hl : Antitone l)

/-- Framed chains of given levels. -/
def framedLevels : (framedWindows ρ l).toBasedCategory ⥤ᵇ (chainsOfLevels ρ l).toBasedCategory :=
  ClassicalPrestack.restrictPointsLift
    ((ClassicalPrestack.restrictPointsι _ _ _).comp (framedToLoops k H n)) fun P =>
      hasLevels_of_neighbours hl P.property

end

section Loops

variable {ρ} {n : ℕ} {l : Fin (n + 1) → ℕ} (hl : Antitone l)
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)

/-- The chains of levels of the products of loops. -/
@[reducible] def loopLevels : (loopGraphs ρ fun i => hl i.castSucc_lt_succ.le).toBasedCategory ⥤ᵇ
    (chainsOfLevels ρ l).toBasedCategory :=
  (graphsToFramed ρ _).comp (framedLevels hl)

/-- The graphs between neighbours are those of the loops. -/
theorem graphFamily_loopLevels (P : LoopGraphs ρ fun i : Fin n => hl i.castSucc_lt_succ.le)
    (i : Fin n) : (LoopChain.graphFamily hl hρ ((loopLevels hl).obj P).property).graph
      i.castSucc_lt_succ = P.graph i := by
  have h {a b N : ℕ} {g g' : LoopGroup k H P.base} (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g')
      (hab : a + N ≤ b) (e : g = g') : graphPointOver hg hab = graphPointOver hg' hab := by
    subst e
    rfl
  exact h (((loopLevels hl).obj P).property i.castSucc_lt_succ) (P.level i) _
    (LoopGraphs.cons_inv_mul P i)

/-- Maps that keep the graphs change the frames by arcs with trivial jets. -/
theorem jets_loopLevels {P Q : (loopGraphs ρ fun i : Fin n => hl i.castSucc_lt_succ.le).obj}
    (f : P ⟶ Q) (i : Fin (n + 1)) :
    (LoopChain.Hom.change ((loopLevels hl).map f).hom).jet (2 * l i)
      (LoopChain.arc ((loopLevels hl).map f).hom i) = 1 := by
  obtain ⟨d, hd, h⟩ := LoopGraphs.exists_arc f i
  have : LoopChain.arc ((loopLevels hl).map f).hom i = d⁻¹ := by
    have hc (R : LoopGraphs ρ fun i : Fin n => hl i.castSucc_lt_succ.le) :
        ((loopLevels hl).obj R).obj.loop = Fin.partialProd R.loop :=
      funext fun i => Fin.cases (Fin.partialProd_zero R.loop).symm (fun _ => rfl) i
    have key : ArcGroup.toLoopGroup k H Q.base d⁻¹ = (Fin.partialProd Q.loop i)⁻¹ * 1 *
        (DiscChange.ofUnit (LoopGraphs.Hom.base f) 1).loops H (Fin.partialProd P.loop i) := by
      rw [← h, map_inv]
      group
    exact LoopChain.eq_arc _ (key.trans (congrArg₂ (fun x y => x⁻¹ * 1 *
      (DiscChange.ofUnit (LoopGraphs.Hom.base f) 1).loops H y) (congrFun (hc Q) i).symm
        (congrFun (hc P) i).symm))
  rw [this]
  refine DiscJet.ext ((congrArg (Units.map _) (DiscChange.factor_ofUnit _ 1)).trans (map_one _)) ?_
  exact (map_inv (arcJet (2 * l i)) d).trans (inv_eq_one.2 hd)

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H]

variable (ρ) in
/-- The families of graphs, as a prestack. -/
@[reducible]
def familyPoints {I : Type} [Preorder I] {l : I → ℕ} (hl : Antitone l) : ClassicalPrestack k :=
  ofFunctor (graphFamilies ρ hl).space

/-- **Loops up to their graphs are families of graphs.** -/
def loopFamilies : (loopGraphs ρ fun i => hl i.castSucc_lt_succ.le).toBasedCategory ⥤ᵇ
    (familyPoints ρ hl).toBasedCategory where
  toFunctor :=
    { obj := fun P : LoopGraphs ρ _ =>
        ⟨P.base, LoopChain.graphFamily hl hρ ((loopLevels hl).obj P).property⟩
      map := fun {P Q} f => ⟨LoopGraphs.Hom.base f, GraphFamily.ext_neighbours fun i =>
        (congrArg (_ ≫ ·) (graphFamily_loopLevels hl hρ P i)).trans
          ((LoopGraphs.Hom.map_graph f i).trans (graphFamily_loopLevels hl hρ Q i).symm)⟩ }
  w := rfl

/-- **Loops up to their graphs and the chains of their products** have the same points in the
quotient. -/
theorem loopFamilies_actedAtlas : (loopFamilies hl hρ).comp (actedAtlas (graphFamilies ρ hl)) =
    (loopLevels hl).comp (chainFamilies hl hρ) :=
  based_ext <| ActedFunctor.QuotientPoint.functor_ext (fun _ => rfl) (fun _ => HEq.rfl)
    fun f => heq_of_eq (Subtype.ext (funext fun i => (jets_loopLevels hl f i).symm))

end Loops

section Atlas

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H] {I J : Type} [Preorder I] [Preorder J]
  {l : I → ℕ} (hl : Antitone l)

/-- The families between some of the bundles in the quotients. -/
theorem actedAtlas_restrictFamilies (φ : J ↪o I) :
    (actedAtlas (graphFamilies ρ hl)).comp (restrictFamilies ρ hl φ) =
      (ofFunctorMap (familyRestriction ρ hl φ)).comp (actedAtlas _) :=
  rfl

/-- The lattices of the graphs in the quotients. -/
theorem actedAtlas_familyWindow {i j : I} (h : i < j) :
    (actedAtlas (graphFamilies ρ hl)).comp (familyWindow ρ hl h) =
      (ofFunctorMap (familyMember ρ hl h)).comp ((ofFunctorMap
        ((Scheme.schemePoints (.of k)).map (graphLattice ρ (l j) (l i)))).comp
          (quotientAtlas (A := jetsOnWindows ρ (l i) le_rfl) (Iso.refl _))) :=
  based_ext <| ActedFunctor.QuotientPoint.functor_ext (fun _ => rfl) (fun _ => HEq.rfl)
    fun _ => HEq.rfl

end Atlas

section Cover

variable {ρ} [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H] {n : ℕ} {l : Fin (n + 1) → ℕ}
  {hl : Antitone l} {Y : Over (Spec (CommRingCat.of k))}
  {N : (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj Y}

/-- Points that determine the graphs between neighbours have the maps of the families. -/
theorem bijective_map_of_neighbours (h : ∀ i : Fin n,
      ∃ q : Y ⟶ graphAmbient ρ (l i.succ) (l i.castSucc), ∀ (R : CommAlgCat.{u} k)
        (x : GraphFamily ρ l R), N.app R x ≫ q = x.graph i.castSucc_lt_succ)
    (a b : (familyPoints ρ hl).obj) : Function.Bijective ((ofFunctorMap N).map : (a ⟶ b) → _) :=
  ⟨fun _ _ e => Subtype.ext (congrArg
    (fun m : (ofFunctorMap N).obj a ⟶ (ofFunctorMap N).obj b => m.1) e),
    fun f => ⟨⟨f.1, GraphFamily.ext_neighbours fun i => by
      obtain ⟨q, hq⟩ := h i
      have e : (algSpec (.of k)).map f.1.op ≫ N.app a.1 a.2 = N.app b.1 b.2 := f.2
      exact (congrArg (_ ≫ ·) (hq _ a.2).symm).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q) e).trans (hq _ b.2)))⟩, rfl⟩⟩

variable (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)

/-- Families of graphs cover the points that loops cover. -/
theorem coversLocus_of_loops
    {y : ∀ P : LoopGraphs ρ fun i : Fin n => hl i.castSucc_lt_succ.le,
      (algSpec (.of k)).obj (op P.base) ⟶ Y}
    {hy : ∀ {P Q : LoopGraphs ρ fun i : Fin n => hl i.castSucc_lt_succ.le} (f : P ⟶ Q),
      (algSpec (.of k)).map (LoopGraphs.Hom.base f).op ≫ y P = y Q}
    (e : ∀ P, y P = N.app P.base ((loopFamilies hl hρ).obj P).2) {S : Set Y.left}
    (hS : CoversLocus (LoopGraphs.points y hy) {x | pointRange x ⊆ S})
    (hN : ∀ {R : CommAlgCat.{u} k} (x : GraphFamily ρ l R), Set.range (N.app R x).left ⊆ S) :
    CoversLocus (ofFunctorMap N) {x | pointRange x ⊆ S} where
  mem b _ := hN b.2
  exists_smooth a ha hred p := by
    obtain ⟨P, m, h⟩ := hS.exists_smooth a ha hred p
    exact ⟨(loopFamilies hl hρ).obj P, ⟨m.1, m.2.trans (e P)⟩, h⟩

end Cover

section Products

variable [IsAlgClosed k] [Algebra.Smooth k H] [IsDomain H]
  (hρ : ∀ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b), Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b)

/-- The graphs between three bundles. -/
def familyPair {l : Fin 3 → ℕ} (hl : Antitone l) :
    (graphFamilies ρ hl).space ⟶ (Scheme.schemePoints (.of k)).obj
      (graphAmbient ρ (l 1) (l 0) ⨯ graphAmbient ρ (l 2) (l 1)) :=
  liftPoints (familyMember ρ hl (i := 0) (j := 1) (by decide))
    (familyMember ρ hl (i := 1) (j := 2) (by decide))

/-- The graphs between four bundles. -/
def familyTriple {l : Fin 4 → ℕ} (hl : Antitone l) : (graphFamilies ρ hl).space ⟶
    (Scheme.schemePoints (.of k)).obj
      ((graphAmbient ρ (l 1) (l 0) ⨯ graphAmbient ρ (l 2) (l 1)) ⨯ graphAmbient ρ (l 3) (l 2)) :=
  liftPoints (liftPoints (familyMember ρ hl (i := 0) (j := 1) (by decide))
    (familyMember ρ hl (i := 1) (j := 2) (by decide)))
      (familyMember ρ hl (i := 2) (j := 3) (by decide))

/-- The composite of two graphs of a family. -/
theorem liftPoints_graphComp {I : Type} [Preorder I] {l : I → ℕ} (hl : Antitone l) {i j m : I}
    (h : i < j) (h' : j < m) : liftPoints (familyMember ρ hl h) (familyMember ρ hl h') ≫
      (Scheme.schemePoints (.of k)).map (graphComp ρ (l m) (l j) (l i)) =
        familyMember ρ hl (h.trans h') :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.graphMul_graph h h')

/-- The graphs between three of the bundles. -/
theorem familyRestriction_familyPair {I : Type} [Preorder I] {l : I → ℕ} (hl : Antitone l)
    (φ : Fin 3 ↪o I) : familyRestriction ρ hl φ ≫ familyPair ρ (hl.comp_monotone φ.monotone) =
      liftPoints (familyMember ρ hl (φ.lt_iff_lt.2 (show (0 : Fin 3) < 1 by decide)))
        (familyMember ρ hl (φ.lt_iff_lt.2 (show (1 : Fin 3) < 2 by decide))) :=
  rfl

variable {ρ}

/-- Pairs of graphs have the maps of families. -/
theorem bijective_map_familyPair {l : Fin 3 → ℕ} (hl : Antitone l)
    (a b : (familyPoints ρ hl).obj) :
    Function.Bijective ((ofFunctorMap (familyPair ρ hl)).map : (a ⟶ b) → _) :=
  bijective_map_of_neighbours (Fin.forall_fin_two.2 ⟨⟨prod.fst, fun _ _ => prod.lift_fst _ _⟩,
    ⟨prod.snd, fun _ _ => prod.lift_snd _ _⟩⟩) a b

/-- Triples of graphs have the maps of families. -/
theorem bijective_map_familyTriple {l : Fin 4 → ℕ} (hl : Antitone l)
    (a b : (familyPoints ρ hl).obj) :
    Function.Bijective ((ofFunctorMap (familyTriple ρ hl)).map : (a ⟶ b) → _) := by
  obtain ⟨p, q, r, -, h, -⟩ := exists_threeFactors (graphAmbient ρ (l 1) (l 0))
    (graphAmbient ρ (l 2) (l 1)) (graphAmbient ρ (l 3) (l 2))
  exact bijective_map_of_neighbours (Fin.forall_fin_succ.2 ⟨⟨p, fun _ _ => (h _ _ _).1⟩,
    Fin.forall_fin_two.2 ⟨⟨q, fun _ _ => (h _ _ _).2.1⟩, ⟨r, fun _ _ => (h _ _ _).2.2⟩⟩⟩) a b

end Products

section Loci

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k H]
  [IsDomain H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)

include hH P

/-- **Families of graphs of three bundles are the pairs of graphs in the loci of loops.** -/
theorem coversLocus_familyPair {l : Fin 3 → ℕ} (hl : Antitone l) :
    CoversLocus (ofFunctorMap (familyPair ρ hl))
      {x | pointRange x ⊆ pairLocus ρ (l 2) (l 1) (l 0)} := by
  have hρ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b) := range_graphPointOver_subset hH P hg hab
  refine coversLocus_of_loops (N := familyPair ρ hl)
    (hy := fun f => ((twoPoints ρ _).map f).2) hρ
    (fun L => congrArg₂ prod.lift (graphFamily_loopLevels hl hρ L 0).symm
      (graphFamily_loopLevels hl hρ L 1).symm) (coversLocus_twoPoints ρ hH P _) fun {R} x => ?_
  rintro _ ⟨t, rfl⟩
  constructor
  · exact x.range_graph (i := 0) (j := 1) (by decide) ⟨t, congrArg
      (fun f : _ ⟶ graphAmbient ρ (l 1) (l 0) => f.left t) (prod.lift_fst _ _).symm⟩
  · exact x.range_graph (i := 1) (j := 2) (by decide) ⟨t, congrArg
      (fun f : _ ⟶ graphAmbient ρ (l 2) (l 1) => f.left t) (prod.lift_snd _ _).symm⟩

/-- **Families of graphs of four bundles are the triples of graphs in the loci of loops.** -/
theorem coversLocus_familyTriple {l : Fin 4 → ℕ} (hl : Antitone l) :
    CoversLocus (ofFunctorMap (familyTriple ρ hl))
      {x | pointRange x ⊆ tripleLocus ρ (l 3) (l 2) (l 1) (l 0)} := by
  have hρ {R : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hab : a + N ≤ b) := range_graphPointOver_subset hH P hg hab
  refine coversLocus_of_loops (N := familyTriple ρ hl)
    (hy := fun f => ((threePoints ρ _).map f).2) hρ
    (fun L => congrArg₂ prod.lift (congrArg₂ prod.lift (graphFamily_loopLevels hl hρ L 0).symm
      (graphFamily_loopLevels hl hρ L 1).symm) (graphFamily_loopLevels hl hρ L 2).symm)
      (coversLocus_threePoints ρ hH P _) fun {R} x => ?_
  obtain ⟨p, q, r, ⟨hp, hq, hr⟩, h, -⟩ := exists_threeFactors (graphAmbient ρ (l 1) (l 0))
    (graphAmbient ρ (l 2) (l 1)) (graphAmbient ρ (l 3) (l 2))
  rintro _ ⟨t, rfl⟩
  refine (mem_tripleLocus ρ hp hq hr _).2 ⟨⟨?_, ?_⟩, ?_⟩
  · exact x.range_graph _ ⟨t, congrArg (fun f => f.left t) (h _ _ _).1.symm⟩
  · exact x.range_graph _ ⟨t, congrArg (fun f => f.left t) (h _ _ _).2.1.symm⟩
  · exact x.range_graph _ ⟨t, congrArg (fun f => f.left t) (h _ _ _).2.2.symm⟩

end Loci

end SatakeTheory.OneLabel
