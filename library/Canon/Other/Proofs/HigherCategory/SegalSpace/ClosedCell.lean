import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom

/-!
# Closed cells and the endomorphisms of the unit they give

In a diagram of `n`-uple simplicial spaces over finite pointed sets, the unit is the image of
`⟨0⟩`. A closed cell is an `n`-cell with all its faces units, as a closed `n`-manifold is a
bordism between empty manifolds; up to a path it is an endomorphism of the unit of top degree.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- The multi-simplex `([1], …, [1])` indexing `n`-cells. -/
abbrev ones (n : ℕ) : MultiSimplex n := fun _ ↦ ⦋1⦌

/-- The projection of `([1], …, [1])` to its face at the end `j` of direction `i`. -/
def collapseAt (i : Fin n) (j : Fin 2) : ones n ⟶ ones n :=
  fun l ↦ if l = i then SimplexCategory.const ⦋1⦌ ⦋1⦌ j else 𝟙 _

/-- The projection of `([1], …, [1])` to the corner which keeps the directions before `i` and is
the first end in all others. -/
def collapseFrom (i : Fin n) : ones n ⟶ ones n :=
  fun l ↦ if l < i then 𝟙 _ else SimplexCategory.const ⦋1⦌ ⦋1⦌ 0

end MultiSimplex

open MultiSimplex

namespace MultiSimplicialSpace

variable {n : ℕ} (X : MultiSimplicialSpace.{u} n)

/-- An `n`-cell of a space of morphisms as an `(n + 1)`-cell. -/
def homCell {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object}
    (u : ((Hom x y).obj (op (ones n))) _⦋0⦌) : (X.obj (op (ones (n + 1)))) _⦋0⦌ :=
  (X.map (Quiver.Hom.op (V := MultiSimplex (n + 1))
    (X := ones (n + 1)) (Y := (MultiSimplex.cons n).obj (⦋1⦌, ones n))
    (Fin.cases (𝟙 _) fun _ ↦ 𝟙 _))).app _ (((homι x y).app _).app _ u)

/-- The `n`-cells that are endomorphisms in each degree: in each direction `i` the two faces are
equal and are degenerate in all later directions. -/
def iteratedEndomorphisms : (X.obj (op (ones n))).Subcomplex where
  obj m := {σ | ∀ i j,
    (X.map (collapseAt i j).op).app m σ = (X.map (collapseFrom i).op).app m σ}
  map f σ hσ i j := by
    rw [Set.mem_ofPred_eq] at hσ
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hσ i j]

end MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ} (A : GammaSpace.{u} n)

/-- The closed `n`-cells: those of which every face comes from `⟨0⟩`, hence is a unit.


-/
def closedCells : ((A.level 1).obj (op (ones n))).Subcomplex :=
  ⨅ i, ⨅ j, (SSet.Subcomplex.range ((A.levelMap ⟨Fin.elim0⟩).app (op (ones n)))).preimage
    ((A.level 1).map (collapseAt i j).op)

variable {A}

theorem mem_closedCells_iff {m : SimplexCategoryᵒᵖ}
    {σ : ((A.level 1).obj (op (ones n))).obj m} :
    σ ∈ A.closedCells.obj m ↔
      ∀ i j, ((A.level 1).map (collapseAt i j).op).app m σ ∈
        Set.range (((A.levelMap ⟨Fin.elim0⟩).app (op (ones n))).app m) := by
  simp [closedCells]

variable (A)

/-- A closed `n`-cell `x` is, as an endomorphism of the unit, the iterated endomorphism `y`: some
cell is joined to `x` by a path of closed cells and to `y` by a path of cells that are
endomorphisms in each degree.


-/
def RepresentsEndomorphism (x y : ((A.level 1).obj (op (ones n))) _⦋0⦌) : Prop :=
  ∃ (hx : x ∈ A.closedCells.obj _) (hy : y ∈ (A.level 1).iteratedEndomorphisms.obj _)
    (σ : ((A.level 1).obj (op (ones n))) _⦋0⦌) (hσ : σ ∈ A.closedCells.obj _)
    (hσ' : σ ∈ (A.level 1).iteratedEndomorphisms.obj _),
    SSet.π₀.mk (X := (A.closedCells : SSet.{u})) ⟨x, hx⟩ =
        SSet.π₀.mk (X := (A.closedCells : SSet.{u})) ⟨σ, hσ⟩ ∧
      SSet.π₀.mk (X := ((A.level 1).iteratedEndomorphisms : SSet.{u})) ⟨y, hy⟩ =
        SSet.π₀.mk (X := ((A.level 1).iteratedEndomorphisms : SSet.{u})) ⟨σ, hσ'⟩

/-- A map of diagrams takes closed cells to closed cells. -/
theorem map_mem_closedCells {A B : GammaSpace.{u} n} (F : A ⟶ B) {m : SimplexCategoryᵒᵖ}
    {σ : ((A.level 1).obj (op (ones n))).obj m} (hσ : σ ∈ A.closedCells.obj m) :
    (F.app (SegalGamma.mk 1, op (ones n))).app m σ ∈ B.closedCells.obj m := by
  refine (mem_closedCells_iff (A := B)).2 fun i j ↦ ?_
  obtain ⟨e, he⟩ := mem_closedCells_iff.1 hσ i j
  refine ⟨(F.app (SegalGamma.mk 0, op (ones n))).app m e, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality
    ((⟨Fin.elim0⟩, 𝟙 _) : (SegalGamma.mk 0, op (ones n)) ⟶ (SegalGamma.mk 1, op (ones n)))) m) e
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (F.naturality
    ((𝟙 _, (collapseAt i j).op) : (SegalGamma.mk 1, op (ones n)) ⟶
      (SegalGamma.mk 1, op (ones n)))) m) σ
  exact h₁.symm.trans ((congrArg _ he).trans h₂)

end GammaSpace

end Canon
