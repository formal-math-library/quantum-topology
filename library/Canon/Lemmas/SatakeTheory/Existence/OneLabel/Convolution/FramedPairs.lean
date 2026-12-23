import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.GraphLoci
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains

/-!
# Framed chains of two bundles and pairs of lattices

A bundle after a framed one is a lattice.  So chains of one or two bundles after a framed one, with
loops of given levels between neighbours, are lattices and pairs of lattices.  Where a scheme has
maps to the graphs of loops and to lattices, its points that come from loops give such chains.

## Main definitions and results

* `SatakeTheory.OneLabel.framedLinePoint`, `SatakeTheory.OneLabel.framedPairPoint`: the lattices, with
  the same maps.
* `SatakeTheory.OneLabel.loopPointsToFramed`: the chains of points that come from loops.
* `SatakeTheory.OneLabel.framedPairLocus`: the closure of the pairs of lattices of loops.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open DerivedGeometry DerivedGeometry.ClosedSupport
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

section Lattice

variable {ρ : MatrixRealisation k H} {R S : CommAlgCat.{u} k} {N : ℕ} {g g' : LoopGroup k H R}

/-- Lattices over another algebra. -/
theorem map_loopPointOver (hg : HasLevel ρ N g) (φ : R ⟶ S) :
    (algSpec (.of k)).map φ.op ≫ loopPointOver hg = loopPointOver (hg.push φ) := by
  rw [← graphPointOver_graphLattice hg hg (a := 0) (zero_add N).le,
    ← graphPointOver_graphLattice (hg.push φ) (hg.push φ) (a := 0) (zero_add N).le,
    ← map_graphPointOver, Category.assoc]

theorem loopPointOver_eq_iff (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g') :
    loopPointOver hg = loopPointOver hg' ↔ ∃ c, g * ArcGroup.toLoopGroup k H R c = g' := by
  rw [← windowPoint_eq_iff hg hg']
  exact ⟨fun h => congrArg (·.left) h, fun h => Over.OverMorphism.ext h⟩

/-- Loops with one lattice change by arcs. -/
theorem mem_range_of_map_loopPointOver {φ : R ⟶ S} {g' : LoopGroup k H S} (hg : HasLevel ρ N g)
    (hg' : HasLevel ρ N g')
    (e : (algSpec (.of k)).map φ.op ≫ loopPointOver hg = loopPointOver hg') :
    g'⁻¹ * (DiscChange.ofUnit φ 1).loops H g ∈ (ArcGroup.toLoopGroup k H S).range := by
  rw [map_loopPointOver, loopPointOver_eq_iff] at e
  obtain ⟨c, rfl⟩ := e
  refine ⟨c⁻¹, ?_⟩
  rw [map_inv]
  group

/-- Loops with given graphs and lattices change by arcs, the first one by arcs with trivial jets. -/
theorem exists_arcs_of_eq {a : ℕ} {φ : R ⟶ S} {h : LoopGroup k H R} {g' h' : LoopGroup k H S}
    (hg : HasLevel ρ N g) (hh : HasLevel ρ a h) (hg' : HasLevel ρ N g') (hh' : HasLevel ρ a h')
    (e : (algSpec (.of k)).map φ.op ≫ graphPointOver hg (le_refl (a + N)) =
      graphPointOver hg' le_rfl)
    (e' : (algSpec (.of k)).map φ.op ≫ loopPointOver hh = loopPointOver hh') :
    ∃ c d : ArcGroup k H S, arcJet (2 * a) c = 1 ∧
      ArcGroup.toLoopGroup k H S c = g'⁻¹ * (DiscChange.ofUnit φ 1).loops H g ∧
      ArcGroup.toLoopGroup k H S d = (g' * h')⁻¹ * (DiscChange.ofUnit φ 1).loops H (g * h) := by
  rw [map_graphPointOver, graphPointOver_eq_iff] at e
  rw [map_loopPointOver, loopPointOver_eq_iff] at e'
  obtain ⟨c, hc, rfl⟩ := e
  obtain ⟨d, rfl⟩ := e'
  obtain ⟨b, -, hb⟩ := exists_arc_mul_eq (a := 0) (hh.push φ) (zero_add a).le (c := c⁻¹)
    ((map_inv (arcJet (2 * a)) c).trans (inv_eq_one.2 hc))
  refine ⟨c⁻¹, d⁻¹ * b, (map_inv (arcJet (2 * a)) c).trans (inv_eq_one.2 hc), ?_, ?_⟩
  · rw [map_inv]
    group
  · rw [map_mul, map_inv, map_mul]
    refine Eq.trans ?_ (congrArg (fun x => (ArcGroup.toLoopGroup k H S d)⁻¹ *
      ((DiscChange.ofUnit φ 1).loops H h)⁻¹ * x) hb) |>.trans ?_
    · group
    · rw [map_inv]
      group

end Lattice

/-- Natural points of a scheme at the points of a prestack. -/
structure NaturalPoint (A : ClassicalPrestack k) (Y : Over (Spec (.of k))) where
  /-- The points. -/
  app (x : A.obj) : (algSpec (.of k)).obj (op (A.p.obj x)) ⟶ Y
  map_app {x y : A.obj} (f : x ⟶ y) : (algSpec (.of k)).map (A.p.map f).op ≫ app x = app y

/-- The points of a scheme. -/
@[reducible] def schemeFunctor (Y : Over (Spec (.of k))) : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj Y)

namespace NaturalPoint

variable {A : ClassicalPrestack k} {Y Z : Over (Spec (.of k))} (y : NaturalPoint A Y)
  (z : NaturalPoint A Z)

/-- The functor of natural points. -/
def functor : A.toBasedCategory ⥤ᵇ (schemeFunctor Y).toBasedCategory where
  toFunctor :=
    { obj := fun x => ⟨A.p.obj x, y.app x⟩
      map := fun f => ⟨A.p.map f, y.map_app f⟩
      map_id := fun x => Subtype.ext (A.p.map_id x)
      map_comp := fun f g => Subtype.ext (A.p.map_comp f g) }
  w := rfl

/-- Points of another scheme. -/
def comp (f : Y ⟶ Z) : NaturalPoint A Z :=
  ⟨fun x => y.app x ≫ f, fun g => (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ f) (y.map_app g))⟩

theorem functor_comp (f : Y ⟶ Z) : (y.comp f).functor = y.functor.comp
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (.of k)).map f)) :=
  rfl

/-- Pairs of points. -/
def prod : NaturalPoint A (Y ⨯ Z) :=
  ⟨fun x => Limits.prod.lift (y.app x) (z.app x), fun g => (prod.comp_lift _ _ _).trans
    (congrArg₂ Limits.prod.lift (y.map_app g) (z.map_app g))⟩

end NaturalPoint

variable {ρ : MatrixRealisation k H} {a N : ℕ}

section Framed

variable {n : ℕ} {L : ObjectProperty (framedChains k H n).obj}
  {hL : ∀ {P Q : (framedChains k H n).obj}, (P ⟶ Q) → L P → L Q}

/-- The lattice of a bundle of framed chains. -/
def framedLattice (i : Fin n) (h : ∀ P : FramedChain k H n, L P → HasLevel ρ N (P.loop i)) :
    NaturalPoint (restrictPoints (framedChains k H n) L hL) (ρ.latticeAmbient N k) where
  app P := loopPointOver (h P.obj P.property)
  map_app {P Q} f := by
    obtain ⟨c, hc⟩ := FramedChain.Hom.isArc f.hom i
    refine (map_loopPointOver (h P.obj P.property) (FramedChain.Hom.base f.hom)).trans
      ((loopPointOver_eq_iff _ _).2 ⟨c⁻¹, ?_⟩)
    rw [map_inv, hc]
    group

variable (ρ N)

/-- The chains of one bundle after a framed one with a loop of given level. -/
def lineLevel : ObjectProperty (framedChains k H 1).obj := fun P : FramedChain k H 1 =>
  HasLevel ρ N (P.loop 0)

variable {ρ N}

theorem lineLevel_iff {P : (framedChains k H 1).obj} :
    lineLevel ρ N P ↔ ofLevel (FramedChain.chain k H 1) ρ N 0 1 P :=
  iff_of_eq (congrArg (HasLevel ρ N)
    ((congrArg (· * FramedChain.loop P 0) inv_one).trans (one_mul _)).symm)

theorem lineLevel_of_hom {P Q : (framedChains k H 1).obj} (f : P ⟶ Q) (h : lineLevel ρ N P) :
    lineLevel ρ N Q :=
  lineLevel_iff.2 (ofLevel_of_hom f (lineLevel_iff.1 h))

variable (ρ N)

/-- The prestack of these chains. -/
@[reducible] def framedLines : ClassicalPrestack k :=
  restrictPoints (framedChains k H 1) (lineLevel ρ N) lineLevel_of_hom

/-- The lattices of these chains. -/
def framedLinePoint : NaturalPoint (framedLines ρ N) (ρ.latticeAmbient N k) :=
  framedLattice 0 fun _ h => h

end Framed

variable (ρ a N)

/-- The chains of two bundles after a framed one with loops of given levels between neighbours. -/
def pairLevel : ObjectProperty (framedChains k H 2).obj := fun P : FramedChain k H 2 =>
  HasLevel ρ N (P.loop 0) ∧ HasLevel ρ a ((P.loop 0)⁻¹ * P.loop 1)

variable {ρ a N}

theorem pairLevel_iff {P : (framedChains k H 2).obj} : pairLevel ρ a N P ↔
    ofLevel (FramedChain.chain k H 2) ρ N 0 1 P ∧ ofLevel (FramedChain.chain k H 2) ρ a 1 2 P := by
  refine and_congr (iff_of_eq (congrArg (HasLevel ρ N) ?_)) Iff.rfl
  exact ((congrArg (· * FramedChain.loop P 0) inv_one).trans (one_mul _)).symm

theorem pairLevel_of_hom {P Q : (framedChains k H 2).obj} (f : P ⟶ Q) (h : pairLevel ρ a N P) :
    pairLevel ρ a N Q :=
  pairLevel_iff.2 ⟨ofLevel_of_hom f (pairLevel_iff.1 h).1, ofLevel_of_hom f (pairLevel_iff.1 h).2⟩

variable (ρ a N)

/-- The prestack of these chains. -/
@[reducible] def framedPairs : ClassicalPrestack k :=
  restrictPoints (framedChains k H 2) (pairLevel ρ a N) pairLevel_of_hom

variable {ρ a N} in
theorem pairLevel.hasLevel {P : FramedChain k H 2} (h : pairLevel ρ a N P) (i : Fin 2) :
    HasLevel ρ (a + N) (P.loop i) := by
  fin_cases i
  · exact h.1.mono (Nat.le_add_left N a)
  · exact mul_inv_cancel_left (P.loop 0) (P.loop 1) ▸ h.1.mul h.2

/-- The pairs of lattices of these chains. -/
def framedPairPoint : NaturalPoint (framedPairs ρ a N) (pairAmbient ρ (a + N)) :=
  (framedLattice 0 fun _ h => h.hasLevel 0).prod (framedLattice 1 fun _ h => h.hasLevel 1)

variable {ρ a N} {V : Over (Spec (.of k))} (σ : V ⟶ graphAmbient ρ a (a + N))
  (τ : V ⟶ ρ.latticeAmbient a k)

/-- The points of a scheme at which given graphs and lattices are those of loops. -/
def isLoopPoint : ObjectProperty (schemeFunctor V).obj := fun z =>
  ∃ (g h : LoopGroup k H z.1) (hg : HasLevel ρ N g) (hh : HasLevel ρ a h),
    z.2 ≫ σ = graphPointOver hg le_rfl ∧ z.2 ≫ τ = loopPointOver hh

variable {σ τ}

theorem isLoopPoint_of_hom {z w : (schemeFunctor V).obj} (f : z ⟶ w) (h : isLoopPoint σ τ z) :
    isLoopPoint σ τ w := by
  obtain ⟨g, h, hg, hh, e, e'⟩ := h
  refine ⟨_, _, hg.push f.1, hh.push f.1, ?_, ?_⟩
  · exact (congrArg (· ≫ σ) f.2).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e).trans (map_graphPointOver hg _ f.1)))
  · exact (congrArg (· ≫ τ) f.2).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e').trans (map_loopPointOver hh f.1)))

variable (σ τ)

/-- The prestack of these points. -/
@[reducible] def loopPoints : ClassicalPrestack k :=
  restrictPoints (schemeFunctor V) (isLoopPoint σ τ) isLoopPoint_of_hom

namespace LoopPoint

variable {σ τ} (z : (loopPoints σ τ).obj)

/-- A loop with the graph of a point. -/
def first : LoopGroup k H z.obj.1 := z.property.choose

/-- A loop with the lattice of a point. -/
def second : LoopGroup k H z.obj.1 := z.property.choose_spec.choose

theorem exists_level : ∃ (hg : HasLevel ρ N (first z)) (hh : HasLevel ρ a (second z)),
    z.obj.2 ≫ σ = graphPointOver hg le_rfl ∧ z.obj.2 ≫ τ = loopPointOver hh :=
  z.property.choose_spec.choose_spec

/-- Maps of points change the loops by arcs, the first one by arcs with trivial jets. -/
theorem exists_arcs {w : (loopPoints σ τ).obj} (f : z ⟶ w) :
    ∃ c d : ArcGroup k H w.obj.1, arcJet (2 * a) c = 1 ∧
      ArcGroup.toLoopGroup k H w.obj.1 c =
        (first w)⁻¹ * (DiscChange.ofUnit f.hom.1 1).loops H (first z) ∧
      ArcGroup.toLoopGroup k H w.obj.1 d = (first w * second w)⁻¹ *
        (DiscChange.ofUnit f.hom.1 1).loops H (first z * second z) := by
  obtain ⟨hg, hh, e₁, e₂⟩ := exists_level z
  obtain ⟨hg', hh', e₁', e₂'⟩ := exists_level w
  refine exists_arcs_of_eq hg hh hg' hh' ?_ ?_
  · rw [← e₁, ← e₁']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ σ) f.hom.2)
  · rw [← e₂, ← e₂']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) f.hom.2)

/-- The framed chain of the loops. -/
def chain : FramedChain k H 2 :=
  ⟨z.obj.1, ![first z, first z * second z]⟩

theorem pairLevel_chain : pairLevel ρ a N (chain z) := by
  obtain ⟨hg, hh, -⟩ := exists_level z
  refine ⟨hg, ?_⟩
  change HasLevel ρ a ((first z)⁻¹ * (first z * second z))
  rwa [inv_mul_cancel_left]

/-- The map of framed chains of a map of points. -/
def mapChain {z w : (loopPoints σ τ).obj} (f : z ⟶ w) : FramedChain.Hom (chain z) (chain w) where
  base := f.hom.1
  isArc := by
    obtain ⟨c, d, -, hc, hd⟩ := exists_arcs z f
    exact Fin.forall_fin_two.2 ⟨⟨c, hc⟩, ⟨d, hd⟩⟩

end LoopPoint

/-- **The framed chains of loops with given graphs and lattices.** -/
def loopPointsToFramed :
    (loopPoints σ τ).toBasedCategory ⥤ᵇ (framedPairs ρ a N).toBasedCategory where
  toFunctor :=
    { obj := fun z => ⟨LoopPoint.chain z, LoopPoint.pairLevel_chain z⟩
      map := fun f => (pairLevel ρ a N).homMk (LoopPoint.mapChain f)
      map_id := fun _ => ObjectProperty.hom_ext _ (FramedChain.Hom.ext rfl)
      map_comp := fun _ _ => ObjectProperty.hom_ext _ (FramedChain.Hom.ext rfl) }
  w := rfl

variable {σ τ} in
/-- The pair of lattices of two loops. -/
theorem lift_loopPointOver_eq {R : CommAlgCat.{u} k} {g h : LoopGroup k H R} (hg : HasLevel ρ N g)
    (hh : HasLevel ρ a h) (hg' : HasLevel ρ (a + N) g) (hgh : HasLevel ρ (a + N) (g * h))
    {x : (algSpec (.of k)).obj (op R) ⟶ V} (e : x ≫ σ = graphPointOver hg le_rfl)
    (e' : x ≫ τ = loopPointOver hh) : prod.lift (loopPointOver hg') (loopPointOver hgh) =
      x ≫ prod.lift σ τ ≫ graphPair ρ a (a + N) := by
  rw [← Category.assoc, prod.comp_lift, e, e', graphPair, prod.comp_lift, prod.lift_fst_assoc]
  exact congrArg₂ prod.lift (graphPointOver_graphLattice hg hg' le_rfl).symm
    (graphPointOver_graphAct hg hh hgh le_rfl).symm

/-- Functors to the points of a functor agree when they do on objects. -/
theorem ofFunctor_based_ext {S : ClassicalPrestack k} {T : CommAlgCat.{u} k ⥤ Type u}
    {F F' : S.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor T).toBasedCategory}
    (h : ∀ a, F.obj a = F'.obj a) : F = F' :=
  based_ext (InfinityCat.elementsFunctor_ext (F.w.trans F'.w.symm) h)

/-- The pair of lattices of these chains. -/
theorem loopPointsToFramed_comp :
    (loopPointsToFramed σ τ).comp (framedPairPoint ρ a N).functor =
      (restrictPointsι _ _ _).comp (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints
        (.of k)).map (prod.lift σ τ ≫ graphPair ρ a (a + N)))) := by
  refine ofFunctor_based_ext fun z => Sigma.ext rfl (heq_of_eq ?_)
  obtain ⟨hg, hh, e, e'⟩ := LoopPoint.exists_level z
  have h := LoopPoint.pairLevel_chain z
  exact lift_loopPointOver_eq hg hh (h.hasLevel 0) (h.hasLevel 1) e e'

/-- Framed chains have the maps of their lattices. -/
theorem bijective_map_framedLinePoint (P Q : (framedLines ρ N).obj) :
    Function.Bijective ((framedLinePoint ρ N).functor.map : (P ⟶ Q) → _) :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ (FramedChain.Hom.ext (congrArg Subtype.val h)),
    fun f => ⟨(lineLevel ρ N).homMk (⟨f.1, Fin.forall_fin_one.2
      (mem_range_of_map_loopPointOver P.property Q.property f.2)⟩ : FramedChain.Hom P.obj Q.obj),
        rfl⟩⟩

/-- Framed chains have the maps of their pairs of lattices. -/
theorem bijective_map_framedPairPoint (P Q : (framedPairs ρ a N).obj) :
    Function.Bijective ((framedPairPoint ρ a N).functor.map : (P ⟶ Q) → _) := by
  refine ⟨fun _ _ h => ObjectProperty.hom_ext _ (FramedChain.Hom.ext (congrArg Subtype.val h)),
    fun f => ?_⟩
  have h : (algSpec (.of k)).map f.1.op ≫ prod.lift (loopPointOver (P.property.hasLevel 0))
      (loopPointOver (P.property.hasLevel 1)) = prod.lift (loopPointOver (Q.property.hasLevel 0))
        (loopPointOver (Q.property.hasLevel 1)) := f.2
  rw [prod.comp_lift] at h
  have h₁ := (prod.lift_fst _ _).symm.trans
    ((congrArg (· ≫ prod.fst) h).trans (prod.lift_fst _ _))
  have h₂ := (prod.lift_snd _ _).symm.trans
    ((congrArg (· ≫ prod.snd) h).trans (prod.lift_snd _ _))
  exact ⟨(pairLevel ρ a N).homMk (⟨f.1, Fin.forall_fin_two.2
    ⟨mem_range_of_map_loopPointOver _ _ h₁, mem_range_of_map_loopPointOver _ _ h₂⟩⟩ :
      FramedChain.Hom P.obj Q.obj), rfl⟩

variable (ρ a N) [CharZero k]

/-- The closure of the lattices of loops of level `N` in the window of level `b`. -/
@[reducible] def latticeLocus (N b : ℕ) : TopologicalSpace.Closeds (ρ.latticeAmbient b k).left :=
  .closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded N g})

/-- The closure of the pairs of lattices `(g Λ₀, g h Λ₀)`. -/
def framedPairLocus : TopologicalSpace.Closeds (pairAmbient ρ (a + N)).left :=
  .closure {x | ∃ g h : LoopGroup k H k, ρ.IsBounded N g ∧ ρ.IsBounded a h ∧
    x = (prod.lift (ρ.loopPoint (a + N) g) (ρ.loopPoint (a + N) (g * h))).left
      (IsLocalRing.closedPoint k)}

end SatakeTheory.OneLabel

end
