import Canon.Lemmas.HigherCat.Proofs.ThreeDualizable
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.DeloopingCells

/-!
# Fully dualizable objects from right adjoints

Let a set of 1-morphisms in a symmetric monoidal diagram contain duals and adjoints.  If the
2-morphisms between these have right adjoints after a map to a symmetric monoidal (∞,3)-category,
then the objects that come from the set are fully dualizable there.

## Main definitions and results

* `Supplements.HasRightAdjointCells`
* `Supplements.isFullyDualizable_of_hasRightAdjointCells`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie InfinityCat
open Canon (bindingShape)
open CobordismLurie.DualizablePart (deloopingCells map_map_app_point)
open StandardForms.AnySize (AreAdjointClasses IsAdjointIn mapCells mapCells_deloopingArrow)

noncomputable section

namespace Supplements

section Objects

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {κ : Fin n → SimplexCategory}
  {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
  (hR : ∀ w : ((A.obj (0 : ℕ)).obj (op κ)) _⦋0⦌,
    SSet.π₀.mk (((A.map (SegalGamma.foldMorphism 0)).app (op κ)).app (op ⦋0⦌) w) ∈ R)

include hR

/-- The cells cut out of a 1-morphism of the bar construction lie in a set that contains those over
`⟨0⟩` when the ones cut out by the later places do. -/
theorem deloopingSpace_map_one_mem
    (θ : (consFunctor n).obj (⦋1⦌, κ) ⟶ (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌))
    (z : ((A.obj (1 : ℕ)).obj (op fun i : Fin n =>
      (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ)) _⦋0⦌)
    (h : ∀ t : κ ⟶ fun i : Fin n => (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ,
      SSet.π₀.mk (((A.obj (1 : ℕ)).map t.op).app (op ⦋0⦌) z) ∈ R) :
    SSet.π₀.mk (((deloopingSpace A).map θ.op).app (op ⦋0⦌) z) ∈ R := by
  let κ' : Fin n → SimplexCategory := fun i => (cellIndexFunctor 1 (n + 1)).obj (⦋1⦌, ⦋0⦌) i.succ
  let f : (consFunctor n).obj (⦋1⦌, κ) ⟶ (Canon.MultiSimplex.cons n).obj (⦋1⦌, κ') :=
    Fin.cases (θ 0) fun i => θ i.succ
  exact deloopingSpace_map_mem hR (κ := κ') f h

/-- An object lies in a set of 1-morphisms, as a 1-morphism of the bar construction, when its
identity and those over `⟨0⟩` do. -/
theorem mk_deloopingArrow_mem_cellsWithin (x : ((underlyingSegal n).obj (A.obj (1 : ℕ))).Obj)
    (h : SSet.π₀.mk (((A.obj (1 : ℕ)).map (toZero κ).op).app (op ⦋0⦌)
      ((((underlyingSegalCounit n).app (A.obj (1 : ℕ))).app (op (zeroIndex n))).app _ x)) ∈ R) :
    SSet.π₀.mk (deloopingArrow (A ⋙ underlyingSegal n) x) ∈ cellsWithin A R 1 := by
  intro θ
  let y : (A.obj (1 : ℕ)).Obj :=
    (((underlyingSegalCounit n).app (A.obj (1 : ℕ))).app (op (zeroIndex n))).app _ x
  have e : mapCells (deloopingι A) 1 (SSet.π₀.mk (deloopingArrow (A ⋙ underlyingSegal n) x)) =
      SSet.π₀.mk (deloopingArrow A y) :=
    mapCells_deloopingArrow (Functor.whiskerLeft A (underlyingSegalCounit n) ≫
      (Functor.rightUnitor _).hom) x
  refine (congrArg (fun c => SSet.mapπ₀ (deloopingCell A θ) c ∈ R) e).mpr
    (deloopingSpace_map_one_mem hR θ (deloopingArrow A y) fun t => ?_)
  have ht : t ≫ toZero _ = toZero κ := funext fun _ => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  refine (congrArg (fun z => SSet.π₀.mk z ∈ R) ?_).mpr h
  exact (map_map_app_point (A.obj (1 : ℕ)) (toZero _) t y).trans
    (congrArg (fun s => ((A.obj (1 : ℕ)).map s.op).app (op ⦋0⦌) y) ht)

end Objects

/-- A morphism has a right adjoint in the bar construction when it has one in the value at `⟨1⟩`,
also after a map. -/
theorem exists_areAdjointClasses_map {n : ℕ} {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ B) (G : B ⟶ C) {k : ℕ} (hk : 0 < k) (y : levelPoint ((A.obj (1 : ℕ)).cells k) 1)
    {ω : levelPoint ((B.obj (1 : ℕ)).cells k) 4} {η ε : HoArrow (((B.obj (1 : ℕ)).cells k) _⦋1⦌)}
    (h : UnitCounitCellOf ((B.obj (1 : ℕ)).cells k) ω η ε)
    (e : SSet.π₀.mk (edgeOf ((B.obj (1 : ℕ)).cells k) ω 1 2) =
      SSet.π₀.mk (mapPoint (Bridge.cellsMap k (F.app (1 : ℕ))) y)) :
    ∃ d, AreAdjointClasses (mapCells ((deloopingSpaceFunctor n).map (F ≫ G)) (k + 1)
      (SSet.π₀.mk (mapPoint (deloopingCells A hk) y))) d := by
  let σ := Bridge.cellsMap k (G.app (1 : ℕ)) ≫ deloopingCells C hk
  refine ⟨_, _, _, _, h.map σ, (π₀_mk_edgeOf_map σ ω 1 2).trans ?_, rfl⟩
  refine (congrArg (SSet.mapπ₀ _) e).trans ((SSet.mapπ₀_mk _ _).trans ?_)
  exact congrArg (fun t => SSet.π₀.mk (mapPoint t y)) (deloopingCells_comp_cellsMap hk (F ≫ G)).symm

/-- The `k`-morphisms between 1-morphisms of a set have right adjoints after a map. -/
def HasRightAdjointCells {n : ℕ} (k : ℕ) {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⋙ underlyingSegal n ⟶ B) {κ : Fin n → SimplexCategory}
    (R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))) : Prop :=
  ∀ x : levelPoint (((underlyingSegal n).obj (A.obj (1 : ℕ))).cells k) 1,
    (∀ t, SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t
      (mapPoint (Bridge.cellsMap k ((underlyingSegalCounit n).app (A.obj (1 : ℕ)))) x)) ∈ R) →
    ∃ ω η ε, UnitCounitCellOf ((B.obj (1 : ℕ)).cells k) ω η ε ∧
      SSet.π₀.mk (edgeOf ((B.obj (1 : ℕ)).cells k) ω 1 2) =
        SSet.π₀.mk (mapPoint (Bridge.cellsMap k (F.app (1 : ℕ))) x)

/-- Then they have right adjoints in the bar construction. -/
theorem HasRightAdjointCells.exists_areAdjointClasses {n k : ℕ} (hk : 0 < k)
    {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {F : A ⋙ underlyingSegal n ⟶ B}
    {κ : Fin n → SimplexCategory} {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
    (h : HasRightAdjointCells k F R) (G : B ⟶ C)
    {c : SSet.π₀ ((((deloopingSpace (A ⋙ underlyingSegal n)).cells (k + 1)) _⦋1⦌) _⦋0⦌)}
    (hc : c ∈ cellsWithin A R (k + 1)) :
    ∃ d, AreAdjointClasses (mapCells ((deloopingSpaceFunctor n).map (F ≫ G)) (k + 1) c) d := by
  obtain ⟨z, rfl⟩ := c.mk_surjective
  obtain ⟨y, rfl⟩ := exists_deloopingCells_eq (hk := hk) (A ⋙ underlyingSegal n) z
  obtain ⟨ω, η, ε, hω, e⟩ := h y (cellFace_mem_of_mem_cellsWithin hk hc)
  exact exists_areAdjointClasses_map F G hk y hω e

/-- The image of a family of cells under a map. -/
abbrev imageCells {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⋙ underlyingSegal n ⟶ C) {κ : Fin n → SimplexCategory}
    (R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))) (k : ℕ) :
    Set (SSet.π₀ ((((deloopingSpace C).cells k) _⦋1⦌) _⦋0⦌)) :=
  mapCells ((deloopingSpaceFunctor n).map F) k '' cellsWithin A R k

/-- Right adjoints of the cells in the image. -/
theorem HasRightAdjointCells.exists_of_mem_imageCells {n k : ℕ} (hk : 0 < k)
    {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {F : A ⋙ underlyingSegal n ⟶ B}
    {κ : Fin n → SimplexCategory} {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
    (h : HasRightAdjointCells k F R) (G : B ⟶ C) :
    ∀ c ∈ imageCells (F ≫ G) R (k + 1), ∃ d, AreAdjointClasses c d := by
  rintro _ ⟨c, hc, rfl⟩
  exact h.exists_areAdjointClasses hk G hc

/-- Adjoints of the cells in the image, among them. -/
theorem isAdjointIn_imageCells {n k : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⋙ underlyingSegal n ⟶ C) {κ : Fin n → SimplexCategory}
    {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))} (h : ∀ c ∈ cellsWithin A R k,
      IsAdjointIn (cellsWithin A R) 1 2 2 3 c ∧ IsAdjointIn (cellsWithin A R) 2 3 1 2 c) :
    ∀ c ∈ imageCells F R k,
      IsAdjointIn (imageCells F R) 1 2 2 3 c ∧ IsAdjointIn (imageCells F R) 2 3 1 2 c := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨(h c hc).1.map _, (h c hc).2.map _⟩

/-- Objects in the image. -/
theorem mk_deloopingArrow_mem_imageCells {n : ℕ} {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⋙ underlyingSegal n ⟶ C) {κ : Fin n → SimplexCategory}
    {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))} {x : ((A ⋙ underlyingSegal n).obj (1 : ℕ)).Obj}
    (hx : SSet.π₀.mk (deloopingArrow (A ⋙ underlyingSegal n) x) ∈ cellsWithin A R 1) :
    SSet.π₀.mk (deloopingArrow C (((F.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x)) ∈
      imageCells F R 1 :=
  ⟨_, hx, mapCells_deloopingArrow F x⟩

/-- **Objects in a set with duals are fully dualizable** when the 2-morphisms between the
1-morphisms of the set have right adjoints.  All this is meant after a map to a symmetric monoidal
(∞,3)-category. -/
theorem isFullyDualizable_of_hasRightAdjointCells {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3}
    (hC : IsSymmetricMonoidalComplete C) (F : A ⋙ underlyingSegal 3 ⟶ B) (G : B ⟶ C)
    {κ : Fin 3 → SimplexCategory} {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
    (h : ∀ k, 0 < k → k < 3 → ∀ c ∈ cellsWithin A R k,
      IsAdjointIn (cellsWithin A R) 1 2 2 3 c ∧ IsAdjointIn (cellsWithin A R) 2 3 1 2 c)
    (h₃ : HasRightAdjointCells 2 F R) (x : ((A ⋙ underlyingSegal 3).obj (1 : ℕ)).Obj)
    (hx : SSet.π₀.mk (deloopingArrow (A ⋙ underlyingSegal 3) x) ∈ cellsWithin A R 1) :
    IsFullyDualizable C ((((F ≫ G).app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) x) := by
  have h₁ : ∀ k, 0 < k → k < 3 → ∀ c ∈ imageCells (F ≫ G) R k,
      IsAdjointIn (imageCells (F ≫ G) R) 1 2 2 3 c ∧ IsAdjointIn (imageCells (F ≫ G) R) 2 3 1 2 c :=
    fun k h₀ hk => isAdjointIn_imageCells (F ≫ G) (h k h₀ hk)
  have h₂ : ∀ c ∈ imageCells (F ≫ G) R (2 + 1), ∃ d, AreAdjointClasses c d :=
    h₃.exists_of_mem_imageCells (k := 2) two_pos G
  exact isFullyDualizable_of_rightAdjoints hC (imageCells (F ≫ G) R) h₁ h₂ _
    (mk_deloopingArrow_mem_imageCells (F ≫ G) hx)

end Supplements

end
