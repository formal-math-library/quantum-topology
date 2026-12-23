import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.JetFrames
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphChains
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphEquality
import Mathlib.Algebra.BigOperators.Fin

/-!
# Families of loops up to their graphs

Let `l 0 ≥ l 1 ≥ ⋯ ≥ l n` be levels of windows.  Families of `n` loops whose levels are the steps of
`l` have graphs between these windows.  With the maps of algebras that keep the graphs they form a
prestack, and the products of the loops of a family are a framed chain of modifications.

## Main definitions and results

* `SatakeTheory.OneLabel.loopGraphs`: the prestack of the families.
* `SatakeTheory.OneLabel.LoopGraphs.framed`: the functor to framed chains.
* `SatakeTheory.OneLabel.LoopGraphs.exists_arc`: maps that keep the graphs change the products by arcs
  with trivial jets.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSatake DerivedGeometry

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

section Graphs

variable {ρ} {R S : CommAlgCat.{u} k} {a b N : ℕ} {g : LoopGroup k H R}

/-- Loops over another algebra have the same level. -/
theorem HasLevel.push (hg : HasLevel ρ N g) (φ : R ⟶ S) :
    HasLevel ρ N ((DiscChange.ofUnit φ 1).loops H g) := by
  have h := hg.mul_loops_mul (DiscChange.ofUnit φ 1) 1 1
  rwa [map_one, one_mul, mul_one] at h

/-- Graphs over another algebra. -/
theorem map_graphPointOver (hg : HasLevel ρ N g) (hab : a + N ≤ b) (φ : R ⟶ S) :
    (algSpec (.of k)).map φ.op ≫ graphPointOver hg hab = graphPointOver (hg.push φ) hab := by
  have h := moveGraph_graphPointOver (DiscChange.ofUnit φ 1) 1 1 hg hab
  rw [DiscChange.jet_ofUnit_one, DiscChange.jet_ofUnit_one, moveGraph_one] at h
  refine h.trans ?_
  congr 1
  rw [inv_one, map_one, one_mul, mul_one]

/-- **Loops take arcs with trivial jets of high order to such arcs.** -/
theorem exists_arc_mul_eq (hg : HasLevel ρ N g) (hab : a + N ≤ b) {c : ArcGroup k H R}
    (hc : arcJet (2 * b) c = 1) : ∃ d : ArcGroup k H R, arcJet (2 * a) d = 1 ∧
      g * ArcGroup.toLoopGroup k H R d = ArcGroup.toLoopGroup k H R c * g := by
  have h := moveGraph_graphPointOver (DiscChange.id R) c 1 hg hab
  have h₁ : (DiscChange.id R).jet (2 * b) c = 1 :=
    DiscJet.ext ((congrArg (Units.map _) DiscChange.factor_id).trans (map_one _)) hc
  have h₂ := hg.mul_loops_mul (DiscChange.id R) c 1⁻¹
  rw [h₁, DiscChange.jet_id, moveGraph_one] at h
  refine (graphPointOver_eq_iff hg (g' := ArcGroup.toLoopGroup k H R c * g) ?_ hab).1 ?_
  · rwa [inv_one, map_one, mul_one] at h₂
  · refine (Category.id_comp _).symm.trans ((congrArg (· ≫ _)
      ((algSpec (.of k)).map_id _)).symm.trans (h.trans ?_))
    congr 1
    rw [inv_one, map_one, mul_one]
    rfl

end Graphs

variable {n : ℕ} {l : Fin (n + 1) → ℕ}

/-- Families of loops that have graphs between windows of given levels. -/
structure LoopGraphs (hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The loops. -/
  loop : Fin n → LoopGroup k H base
  level (i : Fin n) : HasLevel ρ (l i.castSucc - l i.succ) (loop i)

namespace LoopGraphs

variable {ρ} {hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc}

/-- The graph of one of the loops. -/
def graph (P : LoopGraphs ρ hl) (i : Fin n) :
    (algSpec (.of k)).obj (.op P.base) ⟶ graphAmbient ρ (l i.succ) (l i.castSucc) :=
  graphPointOver (P.level i) (Nat.add_sub_cancel' (hl i)).le

/-- A map of the algebras that keeps the graphs. -/
@[ext]
structure Hom (P Q : LoopGraphs ρ hl) where
  /-- The map of the algebras. -/
  base : P.base ⟶ Q.base
  map_graph (i : Fin n) : (algSpec (.of k)).map base.op ≫ P.graph i = Q.graph i

instance : Category (LoopGraphs ρ hl) where
  Hom := Hom
  id P := ⟨𝟙 _, fun _ => (congrArg (· ≫ _) ((algSpec (.of k)).map_id _)).trans (Category.id_comp _)⟩
  comp f g := ⟨f.base ≫ g.base, fun i => by
    rw [op_comp, Functor.map_comp, Category.assoc, f.map_graph, g.map_graph]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- The loops over another algebra. -/
def push (P : LoopGraphs ρ hl) {S : CommAlgCat.{u} k} (φ : P.base ⟶ S) : LoopGraphs ρ hl :=
  ⟨S, fun i => (DiscChange.ofUnit φ 1).loops H (P.loop i), fun i => (P.level i).push φ⟩

/-- The map to them. -/
def toPush (P : LoopGraphs ρ hl) {S : CommAlgCat.{u} k} (φ : P.base ⟶ S) : P ⟶ P.push φ :=
  ⟨φ, fun i => map_graphPointOver (P.level i) _ φ⟩

/-- Morphisms factor uniquely along maps of algebras. -/
theorem existsUnique_hom {P Q R : LoopGraphs ρ hl} (f : P ⟶ Q) (φ : Q.base ⟶ R.base) (g : P ⟶ R)
    (h : Hom.base g = Hom.base f ≫ φ) : ∃! χ : Q ⟶ R, Hom.base χ = φ ∧ f ≫ χ = g := by
  refine ⟨⟨φ, fun i => ?_⟩, ⟨rfl, Hom.ext h.symm⟩, fun χ hχ => Hom.ext hχ.1⟩
  have h' := Hom.map_graph g i
  rwa [h, op_comp, Functor.map_comp, Category.assoc, Hom.map_graph] at h'

variable (ρ hl) in
/-- The families over all algebras. -/
@[reducible] def overAlgebras : BasedCategory (CommAlgCat.{u} k) :=
  BasedCategory.ofFunctor
    { obj := fun P : LoopGraphs ρ hl => P.base
      map := fun f => Hom.base f }

/-- **Maps that keep the graphs change the products of the loops by arcs with trivial jets.** -/
theorem exists_arc {P Q : LoopGraphs ρ hl} (f : P ⟶ Q) (i : Fin (n + 1)) :
    ∃ d : ArcGroup k H Q.base, arcJet (2 * l i) d = 1 ∧
      (DiscChange.ofUnit (Hom.base f) 1).loops H (Fin.partialProd P.loop i) *
        ArcGroup.toLoopGroup k H Q.base d = Fin.partialProd Q.loop i := by
  induction i using Fin.induction with
  | zero => exact ⟨1, map_one _, by simp⟩
  | succ i h =>
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨c, hc, hc'⟩ := (graphPointOver_eq_iff ((P.level i).push (Hom.base f)) (Q.level i)
      (Nat.add_sub_cancel' (hl i)).le).1
        ((map_graphPointOver (P.level i) _ _).symm.trans (Hom.map_graph f i))
    obtain ⟨e, he, he'⟩ := exists_arc_mul_eq ((P.level i).push (Hom.base f))
      (Nat.add_sub_cancel' (hl i)).le hd
    refine ⟨e * c, by rw [map_mul, he, hc, one_mul], ?_⟩
    rw [Fin.partialProd_succ, Fin.partialProd_succ, ← h, ← hc', map_mul, map_mul, mul_assoc,
      ← mul_assoc _ (ArcGroup.toLoopGroup k H Q.base e), he']
    group

theorem cons_inv_mul (P : LoopGraphs ρ hl) (i : Fin n) :
    ((Fin.cons 1 fun i => Fin.partialProd P.loop i.succ : Fin (n + 1) → LoopGroup k H P.base)
      i.castSucc)⁻¹ * Fin.partialProd P.loop i.succ = P.loop i := by
  have h : (Fin.cons 1 fun i => Fin.partialProd P.loop i.succ : Fin (n + 1) → LoopGroup k H P.base) =
      Fin.partialProd P.loop := funext fun i =>
    Fin.cases (Fin.partialProd_zero P.loop).symm (fun _ => rfl) i
  rw [h, Fin.partialProd_succ, inv_mul_cancel_left]

variable (ρ hl) in
/-- **The framed chain of the products of the loops.** -/
def framed : overAlgebras ρ hl ⥤ᵇ FramedChain.overAlgebras k H n where
  toFunctor :=
    { obj := fun P : LoopGraphs ρ hl =>
        (⟨P.base, fun i => Fin.partialProd P.loop i.succ⟩ : FramedChain k H n)
      map := fun {P Q} f => (⟨Hom.base f, fun i => by
        obtain ⟨d, -, h⟩ := exists_arc f i.succ
        refine ⟨d⁻¹, ?_⟩
        rw [map_inv]
        change _ = (Fin.partialProd Q.loop i.succ)⁻¹ * _
        rw [← h]
        group⟩ : FramedChain.Hom ⟨P.base, fun i => Fin.partialProd P.loop i.succ⟩
          ⟨Q.base, fun i => Fin.partialProd Q.loop i.succ⟩)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  w := rfl

end LoopGraphs

/-- The prestack of families of loops with graphs between given windows. -/
def loopGraphs (hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc) : ClassicalPrestack k where
  toBasedCategory := LoopGraphs.overAlgebras ρ hl
  exists_lift P _ φ := ⟨LoopGraphs.push P φ, LoopGraphs.toPush P φ, IsHomLift.map
    (LoopGraphs.overAlgebras ρ hl).p (LoopGraphs.toPush P φ : P ⟶ LoopGraphs.push P φ)⟩
  isStronglyCocartesian f := ClassicalPrestack.isStronglyCocartesian_of_unique _ f
    fun φ g h => LoopGraphs.existsUnique_hom f φ g h

/-- The loops between neighbouring bundles of a framed chain have levels from one window to the
next. -/
def framedLevel (l : Fin (n + 1) → ℕ) : ObjectProperty (framedChains k H n).obj :=
  fun P : FramedChain k H n => ∀ i : Fin n, HasLevel ρ (l i.castSucc - l i.succ)
    (((Fin.cons 1 P.loop : Fin (n + 1) → LoopGroup k H P.base) i.castSucc)⁻¹ * P.loop i)

variable {ρ} in
/-- The levels of a framed chain do not change along morphisms. -/
theorem framedLevel_of_hom {P Q : (framedChains k H n).obj} (f : P ⟶ Q) (h : framedLevel ρ l P) :
    framedLevel ρ l Q := fun i => by
  have h' : LoopChain.hasLevel ρ (l i.castSucc - l i.succ) i.castSucc i.succ
    ((framedToLoops k H n).obj P) := h i
  exact h'.map ((framedToLoops k H n).map f)

/-- The framed chains with these levels. -/
@[reducible] def framedWindows (l : Fin (n + 1) → ℕ) : ClassicalPrestack k :=
  ClassicalPrestack.restrictPoints (framedChains k H n) (framedLevel ρ l) framedLevel_of_hom

/-- **Loops up to their graphs give framed chains.** -/
def graphsToFramed (hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc) :
    (loopGraphs ρ hl).toBasedCategory ⥤ᵇ (framedWindows ρ l).toBasedCategory :=
  ClassicalPrestack.restrictPointsLift (X := framedChains k H n) (Z := loopGraphs ρ hl)
    (LoopGraphs.framed ρ hl) fun P i => (LoopGraphs.cons_inv_mul P i).symm ▸ LoopGraphs.level P i

end SatakeTheory.OneLabel

end
