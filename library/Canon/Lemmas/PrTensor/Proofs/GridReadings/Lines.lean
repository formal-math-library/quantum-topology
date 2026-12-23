/-
Diagrams that are read by a plane, along lines.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CatDiagramMaps
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Reading
import Canon.Lemmas.PrTensor.Proofs.RelativeTensor.CompositeAlgebras

/-!
# Diagrams that are read by a plane, along lines

Let a diagram of the grids in `[a] × [b]` in the finite families of locally presentable linear
categories be read by a plane.  Its restriction along a line `[2] × [1] ⟶ [a] × [b]` is written by a
row of the plane, and that along a line `[1] × [2] ⟶ [a] × [b]` by a column.  So an algebra that is
read by a Morita plane is composite.

## Main definitions and results

* `PrTensor.PlaneReading.row`, `PrTensor.PlaneReading.col`: the restrictions along lines.
* `PrTensor.PlaneReading.isComposite`: composite algebras.
-/

universe u v₁ u₁

open CategoryTheory Simplicial InfinityCat Published2.DuskinNerve
open ComparisonTheorems.TCPresentation hiding spine
open SSet hiding spine
open ComparisonTheorems.CompositeAlgebra (lineShape)
open BraidedDualizability.BrTensModel
open BraidedDualizability.TensModel (Collage CollagePoint)

noncomputable section

namespace PrTensor

variable {k : Type u} [Field k]

/-- A diagram of chains, whose members are read as categories of cells of a collage, is written by
the collage if the composites of the spines with an equivalence form a transformation. -/
def CellReading.ofTrans {N : ℕ} {B : Collage k (Fin (N + 1))}
    {X : Diagram (chainShape.{u + 2} N) (PrOp2.{u} k)} (σ : CellReading B X)
    {P : CatDiagram.{u + 2, v₁, u₁} (chainShape.{u + 2} N)} {ψ : CatTrans P (totalDiagram X)}
    (hψ : ∀ s, (ψ.app s).IsEquivalence) (R : CatTrans P (pointDiagram B))
    (κ : ∀ s, R.app s ⋙ σ.spine s ≅ ψ.app s) : PointReading B X :=
  have _ (s) : (R.app s).IsEquivalence :=
    have := σ.isEquivalence_spine s
    have := Functor.isEquivalence_of_iso (κ s).symm
    Functor.isEquivalence_of_comp_right _ (σ.spine s)
  { toCellReading := σ
    restrictIso := (R.descend ψ σ.spine κ).naturality
    restrictIso_comp := (R.descend ψ σ.spine κ).naturality_comp }

/-! ### Rows and columns of points -/

section Points

variable {P Q P₀ P₁ P₂ : Type} [Preorder P] [Preorder Q] [Preorder P₀] [Preorder P₁] [Preorder P₂]

/-- The row of a point of a plane. -/
def rowFunctor (A : Plane k P Q) (p q : Q) (g : p ≤ q) :
    PlanePoint A ⥤ CollagePoint (A.row p q g) where
  obj x := x.row p q g
  map u := u.app p q g

/-- The column of a point of a plane. -/
def colFunctor (A : Plane k P Q) (i j : P) (h : i ≤ j) :
    PlanePoint A ⥤ CollagePoint (A.col i j h) where
  obj x := x.col i j h
  map u := ⟨fun _ _ g => u.box h g, fun g g' => u.vcomp_comm g g' h, fun p => u.vunit_comm p h⟩

variable {t t' : P₂ →o P₁} {s : Fin 2 →o Fin 2} {x : P₁ →o P₀} {x' : P₂ →o P₀}

/-- The rows of the restrictions of a point are the restrictions of its rows. -/
theorem rowFunctor_comp_restrictTo (A : Plane k P Q) (f : P₀ →o P) {y : Fin 2 →o Q}
    (ht : t' = t) (hs : s = OrderHom.id) (h : x.comp t = x') (h' : (f.comp x).comp t' = f.comp x')
    (g : y.comp s = y) :
    rowFunctor (A.restrict (f.comp x) y) 0 1 (Fin.zero_le 1) ⋙
        restrictTo ((A.row (y 0) (y 1) (y.monotone (Fin.zero_le 1))).restrict f) t h =
      restrictGrid A t' s h' g ⋙ rowFunctor (A.restrict (f.comp x') y) 0 1 (Fin.zero_le 1) := by
  subst hs ht h
  rfl

/-- The columns of the restrictions of a point are the restrictions of its columns. -/
theorem colFunctor_comp_restrictTo (A : Plane k Q P) (f : P₀ →o P) {y : Fin 2 →o Q}
    (ht : t' = t) (hs : s = OrderHom.id) (h : x.comp t = x') (h' : (f.comp x).comp t' = f.comp x')
    (g : y.comp s = y) :
    colFunctor (A.restrict y (f.comp x)) 0 1 (Fin.zero_le 1) ⋙
        restrictTo ((A.col (y 0) (y 1) (y.monotone (Fin.zero_le 1))).restrict f) t h =
      restrictGrid A s t' g h' ⋙ colFunctor (A.restrict y (f.comp x')) 0 1 (Fin.zero_le 1) := by
  subst hs ht h
  rfl

end Points

/-! ### Unit boxes of lines -/

section Cells

variable {S : Fin 2 → SimplexCategory} (B : PlaneData k (S 0) (S 1)) {c c' : DeltaN.Cell S}
  (h : c = c') {D : Type (u + 1)} [Category.{u} D] (F : UnitCell B c ⥤ D)

/-- A functor from the category of a plane at a unit box, for an equal unit box. -/
def cellOfEq : UnitCell B c' ⥤ D :=
  h ▸ F

/-- The functor for an equal unit box has the same values at the cells of points. -/
theorem unitCell_comp_cellOfEq : unitCell B c' ⋙ cellOfEq B h F = unitCell B c ⋙ F := by
  subst h
  rfl

/-- An equivalence is one for an equal unit box. -/
theorem isEquivalence_cellOfEq (hF : F.IsEquivalence) : (cellOfEq B h F).IsEquivalence := by
  subst h
  exact hF

/-- A cocontinuous linear functor is one for an equal unit box. -/
theorem isCocontinuousLinear_cellOfEq [Preadditive D] [Linear k D] (hF : IsCocontinuousLinear k F) :
    IsCocontinuousLinear k (cellOfEq B h F) := by
  subst h
  exact hF

end Cells

section Lines

variable {n : ℕ} {j : Fin n} {I : Fin n → SimplexCategory}
  (g : DeltaN.of.{u + 2} (lineShape j) ⟶ DeltaN.of I)

/-- The maps of grids on a line are those of chains. -/
theorem gridMap_lineMap {s s' : (chainShape.{u + 2} 2) _⦋0⦌} (e : Edge s s') (i : Fin n) :
    gridMap (e.map (lineMap g)) i =
      ((DeltaN.inclFactor j i).map ((nerve.homEquiv e).unop.left 0)).toOrderHom := by
  obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨s', rfl⟩ := nerveEquiv.symm.surjective s'
  obtain ⟨e, rfl⟩ := nerve.edgeMk_surjective e
  exact (congrArg (fun f => (f.unop.left i).toOrderHom)
    (nerve.homEquiv_edgeMk_map_nerveMap e (lineOver g).op)).trans
      (congrArg (fun f => ((DeltaN.inclFactor j i).map (f.unop.left 0)).toOrderHom)
        (nerve.homEquiv_edgeMk e)).symm

/-- The unit boxes of a grid on a line are the steps of the chain. -/
theorem unitBox_eq_inclCell (s : (chainShape.{u + 2} 2) _⦋0⦌) {m : ℕ}
    (h : m = DeltaN.numCells (gridShape ((lineMap g).app _ s))) (h' : m = chainLength s)
    (i : Fin m) : unitBox h i = DeltaN.inclCell j (nerveEquiv s).unop.left (Fin.cast h' i) :=
  (DeltaN.cellEquiv (gridShape ((lineMap g).app _ s))).injective (Fin.ext
    ((congrArg Fin.val (Equiv.apply_symm_apply _ (Fin.cast h i))).trans
      (DeltaN.cellEquiv_inclCell_val j _ (Fin.cast h' i)).symm))

end Lines

variable {I : Fin 2 → SimplexCategory} {A : PlaneData k (I 0) (I 1)}
  {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)}

/-- The family at a grid on a line has a member for every step of the chain. -/
theorem BoxReading.size_eq_chainLength (ρ : BoxReading A X) {j : Fin 2}
    (g : DeltaN.of.{u + 2} (lineShape j) ⟶ DeltaN.of I) (s : (chainShape.{u + 2} 2) _⦋0⦌) :
    ((X.comap (lineMap g)).obj s).size = chainLength s :=
  (ρ.size_eq _).trans ((DeltaN.numCells_incl j _).trans (Fin.prod_univ_one _))

/-! ### Lines in the first direction -/

section Row

variable (g : DeltaN.of.{u + 2} (lineShape (0 : Fin 2)) ⟶ DeltaN.of I)

variable (A) in
/-- The collage of a line in the first direction. -/
def rowLine : Collage k (Fin 3) :=
  (A.row ((show ⦋1⦌ ⟶ I 1 from g 1).toOrderHom 0) ((show ⦋1⦌ ⟶ I 1 from g 1).toOrderHom 1)
    ((show ⦋1⦌ ⟶ I 1 from g 1).toOrderHom.monotone (Fin.zero_le 1))).restrict
      (show ⦋2⦌ ⟶ I 0 from g 0).toOrderHom

variable (A) in
/-- The points of the plane over a grid on a line, as points of the collage over the chain. -/
def rowPoints (s : (chainShape.{u + 2} 2) _⦋0⦌) :
    ((gridDiagram A).comap (lineMap g)).obj s ⥤ (pointDiagram (rowLine A g)).obj s :=
  rowFunctor (A.restrict (gridChain ((lineMap g).app _ s) 0) (gridChain ((lineMap g).app _ s) 1))
    (0 : Fin 2) 1 (Fin.zero_le 1)

/-- The restriction of points of a plane along a line is that of points of the collage. -/
theorem rowPoints_comp_map {s s' : (chainShape.{u + 2} 2) _⦋0⦌} (e : Edge s s') :
    rowPoints A g s ⋙ (pointDiagram (rowLine A g)).map e =
      ((gridDiagram A).comap (lineMap g)).map e ⋙ rowPoints A g s' :=
  rowFunctor_comp_restrictTo A (show ⦋2⦌ ⟶ I 0 from g 0).toOrderHom
    (y := gridChain ((lineMap g).app _ s) 1) (gridMap_lineMap g e 0) (gridMap_lineMap g e 1)
    (chain_comp e) _ _

/-- The members of a diagram that is read by a plane, along a line in the first direction. -/
def BoxReading.row (ρ : BoxReading A X) : CellReading (rowLine A g) (X.comap (lineMap g)) where
  size_eq := ρ.size_eq_chainLength g
  cell s i := cellOfEq _ (unitBox_eq_inclCell g s _ (ρ.size_eq_chainLength g s) i) (ρ.cell _ i)
  isCocontinuousLinear_cell _ i :=
    isCocontinuousLinear_cellOfEq _ _ _ (ρ.isCocontinuousLinear_cell _ i)
  isEquivalence_cell _ i := isEquivalence_cellOfEq _ _ _ (ρ.isEquivalence_cell _ i)

/-- The restriction of a diagram that is read by a plane along a line in the first direction is
written by the collage of the line. -/
def PlaneReading.row (ρ : PlaneReading A X) : PointReading (rowLine A g) (X.comap (lineMap g)) :=
  (ρ.toBoxReading.row g).ofTrans (ψ := ρ.trans.comap (lineMap g))
    (fun s => ρ.isEquivalence_spine ((lineMap g).app _ s))
    (.ofEq (rowPoints A g) (rowPoints_comp_map g) (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩)
    fun _ => NatIso.pi' fun _ => eqToIso (unitCell_comp_cellOfEq _ _ _)

end Row

/-! ### Lines in the second direction -/

section Col

variable (g : DeltaN.of.{u + 2} (lineShape (1 : Fin 2)) ⟶ DeltaN.of I)

variable (A) in
/-- The collage of a line in the second direction. -/
def colLine : Collage k (Fin 3) :=
  (A.col ((show ⦋1⦌ ⟶ I 0 from g 0).toOrderHom 0) ((show ⦋1⦌ ⟶ I 0 from g 0).toOrderHom 1)
    ((show ⦋1⦌ ⟶ I 0 from g 0).toOrderHom.monotone (Fin.zero_le 1))).restrict
      (show ⦋2⦌ ⟶ I 1 from g 1).toOrderHom

variable (A) in
/-- The points of the plane over a grid on a line, as points of the collage over the chain. -/
def colPoints (s : (chainShape.{u + 2} 2) _⦋0⦌) :
    ((gridDiagram A).comap (lineMap g)).obj s ⥤ (pointDiagram (colLine A g)).obj s :=
  colFunctor (A.restrict (gridChain ((lineMap g).app _ s) 0) (gridChain ((lineMap g).app _ s) 1))
    (0 : Fin 2) 1 (Fin.zero_le 1)

/-- The restriction of points of a plane along a line is that of points of the collage. -/
theorem colPoints_comp_map {s s' : (chainShape.{u + 2} 2) _⦋0⦌} (e : Edge s s') :
    colPoints A g s ⋙ (pointDiagram (colLine A g)).map e =
      ((gridDiagram A).comap (lineMap g)).map e ⋙ colPoints A g s' :=
  colFunctor_comp_restrictTo A (show ⦋2⦌ ⟶ I 1 from g 1).toOrderHom
    (y := gridChain ((lineMap g).app _ s) 0) (gridMap_lineMap g e 1) (gridMap_lineMap g e 0)
    (chain_comp e) _ _

/-- The members of a diagram that is read by a plane, along a line in the second direction. -/
def BoxReading.col (ρ : BoxReading A X) : CellReading (colLine A g) (X.comap (lineMap g)) where
  size_eq := ρ.size_eq_chainLength g
  cell s i := cellOfEq _ (unitBox_eq_inclCell g s _ (ρ.size_eq_chainLength g s) i) (ρ.cell _ i)
  isCocontinuousLinear_cell _ i :=
    isCocontinuousLinear_cellOfEq _ _ _ (ρ.isCocontinuousLinear_cell _ i)
  isEquivalence_cell _ i := isEquivalence_cellOfEq _ _ _ (ρ.isEquivalence_cell _ i)

/-- The restriction of a diagram that is read by a plane along a line in the second direction is
written by the collage of the line. -/
def PlaneReading.col (ρ : PlaneReading A X) : PointReading (colLine A g) (X.comap (lineMap g)) :=
  (ρ.toBoxReading.col g).ofTrans (ψ := ρ.trans.comap (lineMap g))
    (fun s => ρ.isEquivalence_spine ((lineMap g).app _ s))
    (.ofEq (colPoints A g) (colPoints_comp_map g) (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩)
    fun _ => NatIso.pi' fun _ => eqToIso (unitCell_comp_cellOfEq _ _ _)

end Col

/-- **Composite algebras that are read by a plane.** An algebra of shape `([a], [b])` that is read
by a Morita plane is composite. -/
theorem PlaneReading.isComposite {E : SSet.{u + 2}}
    {t : E ⟶ duskinNerve (Chains (PrOp2.{u} k) ⦋0⦌)} {p : E ⟶ NDelta.{u + 2} 2}
    (sq : IsPullback t p (pointedRow (PrOp2.proj k)) (NDelta.cut.{u + 2} 2)) (hA : A.IsMorita)
    (ρ : PlaneReading A X) {M : NDelta.over.{u + 2} I ⟶ E} (hM : IsDeltaAlg (NDelta.overProj I) p M)
    (hX : M ≫ t = Diagram.homEquiv X ≫ firstRow _) : DeltaAlg.IsComposite p I M :=
  isComposite_of_lineReadings one_le_two sq hM hX <| Fin.forall_fin_two.2
    ⟨fun g => ⟨rowLine A g, (hA.row _ _ _).restrict _ _, ⟨ρ.row g⟩⟩,
      fun g => ⟨colLine A g, (hA.col _ _ _).restrict _ _, ⟨ρ.col g⟩⟩⟩

end PrTensor
