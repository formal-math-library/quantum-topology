import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.FibreOverContractible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Boundary

/-!
# The classes of paths between loops at the unit

For an injectively fibrant diagram over finite pointed sets whose spaces at `⟨0⟩` are contractible
the cells with boundary coming from `⟨0⟩` have the classes of paths of the loops at the unit. So
two paths from one cell to loops, through such cells, give a class of paths between the loops,
and it depends on the two paths alone.

## Main definitions

* `Canon.GammaSpace.IsOverUnit`: the boundary of a cell comes from `⟨0⟩`.
* `Canon.GammaSpace.loopClass`: the class between two loops given by paths to them from one cell.

## Main results

* `Canon.GammaSpace.isOverUnit_of_map_eq`, `Canon.GammaSpace.isOverUnit_of_isLoopAlong`
* `Canon.GammaSpace.map_loopClass_gamma`, `Canon.GammaSpace.map_loopClass_inner`: naturality.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace Canon

namespace GammaSpace

open MultiSimplicialSpace

variable {k n : ℕ} {B : GammaSpace.{0} (k + n)}

/-- The cells of the level `⟨m⟩` carrying its iterated loops at `j`. -/
abbrev loopCell (B : GammaSpace.{0} (k + n)) (m : SegalGamma) (j : MultiSimplex n) : SSet.{0} :=
  (B.levels.obj m).obj (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))

/-- The loops of the level `⟨m⟩` at the image of a point at `⟨0⟩`, among these cells. -/
abbrev unitLoops (B : GammaSpace.{0} (k + n))
    (e₀ : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) (m : SegalGamma) (j : MultiSimplex n) :
    (loopCell B m j).Subcomplex :=
  loopsSubcomplex (B.levels.obj m) (B.levelUnit e₀ m) j

/-- The boundaries of cells at `⟨0⟩` pushed into those at `⟨m⟩`. -/
abbrev unitBoundary (B : GammaSpace.{0} (k + n)) (m : SegalGamma) (j : MultiSimplex n) :
    mapSpace (collapsedDiagram k j) (B.levels.obj (SegalGamma.mk 0)) ⟶
      mapSpace (collapsedDiagram k j) (B.levels.obj m) :=
  mapSpace.postcomp _ (B.levels.map ⟨Fin.elim0⟩)

/-- The boundaries of cells at `⟨m⟩` projected to those at `⟨0⟩`. -/
abbrev unitProjection (B : GammaSpace.{0} (k + n)) (m : SegalGamma) (j : MultiSimplex n) :
    mapSpace (collapsedDiagram k j) (B.levels.obj m) ⟶
      mapSpace (collapsedDiagram k j) (B.levels.obj (SegalGamma.mk 0)) :=
  mapSpace.postcomp _ (B.levels.map ⟨fun _ ↦ none⟩)

/-- The boundary of the degenerate cell of a point at `⟨0⟩`. -/
abbrev unitBoundaryPoint (e₀ : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    (j : MultiSimplex n) :
    (mapSpace (collapsedDiagram k j) (B.levels.obj (SegalGamma.mk 0))) _⦋0⦌ :=
  (boundary (B.levels.obj (SegalGamma.mk 0)) j).app (op ⦋0⦌) (degenerate
    (X := B.levels.obj (SegalGamma.mk 0)) e₀ ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))

/-- The boundary of a cell at `⟨m⟩` comes from `⟨0⟩`. -/
abbrev IsOverUnit {m : SegalGamma} {j : MultiSimplex n} {l : SimplexCategoryᵒᵖ}
    (y : (loopCell B m j).obj l) : Prop :=
  overPaths.IsOver (boundary (B.levels.obj m) j) (unitBoundary B m j) (unitProjection B m j) y

theorem unitBoundary_comp_projection (m : SegalGamma) (j : MultiSimplex n) :
    unitBoundary B m j ≫ unitProjection B m j = 𝟙 _ := by
  have h : B.levels.map (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m) ≫ B.levels.map ⟨fun _ ↦ none⟩ =
      𝟙 _ := by
    rw [← Functor.map_comp, ← B.levels.map_id]
    exact congrArg _ (SegalGamma.Hom.ext (funext fun i ↦ i.elim0))
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  show x ≫ B.levels.map _ ≫ B.levels.map _ = x
  exact (congrArg (x ≫ ·) h).trans (Category.comp_id x)

/-- A cell whose collapsed restrictions are unchanged by passing through `⟨0⟩` is over the unit. -/
theorem isOverUnit_of_map_eq {m : SegalGamma} {j : MultiSimplex n} {l : SimplexCategoryᵒᵖ}
    {y : (loopCell B m j).obj l}
    (h : ∀ (p : MultiSimplex (k + n)) (f : p ⟶ (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j),
      CollapsesOuter f →
        (B.map (Prod.mkHom (⟨fun _ ↦ none⟩ : m ⟶ m) f.op)).app l y =
          (B.map (Prod.mkHom (𝟙 m) f.op)).app l y) :
    IsOverUnit y := by
  let b : (MultiSimplex (k + n))ᵒᵖ := op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j)
  let out : m ⟶ SegalGamma.mk 0 := ⟨fun _ ↦ none⟩
  let ins : SegalGamma.mk 0 ⟶ m := ⟨Fin.elim0⟩
  have hb : ((B.levels.map ins).app b).app l (((B.levels.map out).app b).app l y) =
      ((B.levels.map (⟨fun _ ↦ none⟩ : m ⟶ m)).app b).app l y := by
    have e : B.levels.map out ≫ B.levels.map ins = B.levels.map ⟨fun _ ↦ none⟩ :=
      (Functor.map_comp _ _ _).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e b) l) y
  refine (overPaths.isOver_of_eq (unitBoundary_comp_projection m j)
    (x := (boundary (B.levels.obj (SegalGamma.mk 0)) j).app l
      (((B.levels.map out).app b).app l y)) ?_).1
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (boundary_postcomp (X := B.levels.obj (SegalGamma.mk 0)) (B.levels.map ins)) l) _).symm
  refine boundary_eq_iff.2 fun p f hf ↦ ?_
  refine (h p f hf).symm.trans ?_
  refine Eq.trans ?_ (congrArg (((B.levels.obj m).map f.op).app l) hb.symm)
  have e : (Prod.mkHom (⟨fun _ ↦ none⟩ : m ⟶ m) f.op : (m, b) ⟶ (m, op p)) =
      Prod.mkHom (⟨fun _ ↦ none⟩ : m ⟶ m) (𝟙 b) ≫ Prod.mkHom (𝟙 m) f.op :=
    Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm
  rw [e, B.map_comp]
  rfl

/-- A path moving a cell to a loop, in the sense of `IsLoopAlong`, is over the unit. -/
theorem isOverUnit_of_isLoopAlong {A : GammaSpace.{0} (k + n)} {F : A ⟶ B}
    {e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌} {m : SegalGamma} {j : MultiSimplex n}
    {w : (A.obj (m, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋0⦌}
    {σ : (loopsSubcomplex (B.levels.obj m)
      (B.levelUnit ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) m) j :
        SSet.{0}) _⦋0⦌}
    {H : (B.obj (m, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋1⦌}
    (h : IsLoopAlong F e w σ H) : IsOverUnit (m := m) (j := j) H := by
  obtain ⟨-, -, γ, -, -, hγ⟩ := h
  have hins := (Functor.curry.map F).naturality (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m)
  refine (overPaths.isOver_of_eq (unitBoundary_comp_projection m j)
    (x := (boundary (B.levels.obj (SegalGamma.mk 0)) j).app (op ⦋1⦌)
      ((F.app (SegalGamma.mk 0,
        op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))).app (op ⦋1⦌) γ)) ?_).1
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (boundary_postcomp (X := B.levels.obj (SegalGamma.mk 0))
      (B.levels.map (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m))) (op ⦋1⦌)) _).symm
  refine boundary_eq_iff.2 fun p f hf ↦ (hγ p f hf).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hins (op p))
    (op ⦋1⦌)) _).trans ?_
  refine Eq.trans (congrArg (((B.levels.map ⟨Fin.elim0⟩).app (op p)).app (op ⦋1⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (((Functor.curry.map F).app (SegalGamma.mk 0)).naturality f.op) (op ⦋1⦌)) γ)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((B.levels.map (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m)).naturality f.op) (op ⦋1⦌)) _

variable {e₀ : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌} {m m' : SegalGamma}
  {j j' : MultiSimplex n}

/-- The loops at the unit are the cells over the boundary of the degenerate unit. -/
theorem mem_loops_iff_over (l : SimplexCategoryᵒᵖ) (y : (loopCell B m j).obj l) :
    y ∈ (unitLoops B e₀ m j).obj l ↔
      (boundary (B.levels.obj m) j).app l y =
        (unitBoundary B m j).app l ((SSet.const (unitBoundaryPoint e₀ j)).app l y) := by
  let ins := B.levels.map (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m)
  let b := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
  let d := degenerate (X := B.levels.obj (SegalGamma.mk 0)) e₀ b
  have h : (boundary (B.levels.obj m) j).app l
      (((B.levels.obj m).obj (op b)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (degenerate (B.levelUnit e₀ m) b)) =
      (unitBoundary B m j).app l ((SSet.const (unitBoundaryPoint e₀ j)).app l y) := by
    rw [show degenerate (B.levelUnit e₀ m) b = (ins.app (op b)).app (op ⦋0⦌) d from
      (map_degenerate ins e₀ b).symm, ← NatTrans.naturality_apply (ins.app (op b))]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (boundary_postcomp (j := j) ins) l) _).symm.trans (congrArg ((unitBoundary B m j).app l) ?_)
    exact NatTrans.naturality_apply (boundary (B.levels.obj (SegalGamma.mk 0)) j) _ d
  exact mem_loopsSubcomplex_iff_boundary.trans (by rw [h])

section Fibrant

variable (hB : IsInjectivelyFibrant B)

include hB

theorem fibration_loopBoundary (m : SegalGamma) (j : MultiSimplex n) :
    Fibration (boundary (B.levels.obj m) j) :=
  fibration_boundary (hB.gammaLevel m)

theorem kanComplex_unitBoundaries (j : MultiSimplex n) :
    SSet.KanComplex (mapSpace (collapsedDiagram k j) (B.levels.obj (SegalGamma.mk 0))) :=
  mapSpace.kanComplex (hB.gammaLevel _)

theorem kanComplex_loops (e₀ : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) (m : SegalGamma)
    (j : MultiSimplex n) :
    SSet.KanComplex (unitLoops B e₀ m j : SSet.{0}) :=
  have := fibration_loopBoundary hB m j
  have := kanComplex_unitBoundaries hB j
  overPaths.kanComplex_fibre (q := boundary (B.levels.obj m) j) (c := unitBoundary B m j)
    mem_loops_iff_over

theorem isWeakEquivalence_unitBoundaries
    (hB₀ : ∀ p, IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.from (B.obj (SegalGamma.mk 0, p)))) (j : MultiSimplex n) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (mapSpace (collapsedDiagram k j) (B.levels.obj (SegalGamma.mk 0)))) :=
  mapSpace.isWeakEquivalence_terminal_of_contractible _ (hB.gammaLevel _) fun p ↦ hB₀ p

end Fibrant

variable (hB : IsInjectivelyFibrant B)
  (hB₀ : ∀ p, IsWeakEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from (B.obj (SegalGamma.mk 0, p))))
  [SSet.KanComplex (unitLoops B e₀ m j : SSet.{0})]
  {σ σ' : (unitLoops B e₀ m j : SSet.{0}) _⦋0⦌}
  {y : (loopCell B m j) _⦋0⦌} {H H' : (loopCell B m j) _⦋1⦌}
  (h₁ : SimplicialObject.δ (loopCell B m j) 1 H = y)
  (h₀ : SimplicialObject.δ (loopCell B m j) 0 H = σ.1) (hH : IsOverUnit H)
  (h₁' : SimplicialObject.δ (loopCell B m j) 1 H' = y)
  (h₀' : SimplicialObject.δ (loopCell B m j) 0 H' = σ'.1) (hH' : IsOverUnit H')

omit [SSet.KanComplex (unitLoops B e₀ m j : SSet.{0})] in
include h₁ hH in
/-- The source of a path over the unit is over the unit. -/
theorem isOverUnit_source : IsOverUnit y :=
  h₁ ▸ overPaths.IsOver.map_simplex _ hH

/-- The class of paths between two loops given by paths over the unit to them from one cell. -/
noncomputable def loopClass : PathGroupoid.vertex σ ⟶ PathGroupoid.vertex σ' :=
  haveI := fibration_loopBoundary hB m j
  haveI := kanComplex_unitBoundaries hB j
  overPaths.difference (q := boundary (B.levels.obj m) j) (c := unitBoundary B m j)
    (L := unitLoops B e₀ m j) mem_loops_iff_over (unitBoundary_comp_projection m j)
    (isWeakEquivalence_unitBoundaries hB hB₀ j) (isOverUnit_source h₁ hH) h₁ h₀ hH h₁' h₀' hH'

section Naturality

variable (f : m ⟶ m') (g : j' ⟶ j)
  {σ σ' : (unitLoops B e₀ m j : SSet.{0}) _⦋0⦌} {y : (loopCell B m j) _⦋0⦌}
  {H H' : (loopCell B m j) _⦋1⦌}

omit [SSet.KanComplex (unitLoops B e₀ m j : SSet.{0})] in
/-- The strict loops act on the levels by the maps of loops. -/
theorem strictLoops_levels_map :
    ((B.strictLoops e₀).levels.map f).app (op j) =
      (loopsMapTo (B.levels.map f) (levelUnit_map e₀ f)).app (op j) :=
  (congrArg ((loopsMapTo (B.levels.map f) (levelUnit_map e₀ f)).app (op j) ≫ ·)
    ((loops (B.levels.obj m') (B.levelUnit e₀ m')).map_id (op j))).trans (Category.comp_id _)

theorem boundary_comp_gamma :
    boundary (B.levels.obj m) j ≫ mapSpace.postcomp _ (B.levels.map f) =
      (B.levels.map f).app _ ≫ boundary (B.levels.obj m') j :=
  boundary_postcomp _

theorem unitBoundary_comp_gamma :
    unitBoundary B m j ≫ mapSpace.postcomp _ (B.levels.map f) = 𝟙 _ ≫ unitBoundary B m' j := by
  have h : B.levels.map (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m) ≫ B.levels.map f =
      B.levels.map ⟨Fin.elim0⟩ := by
    rw [← Functor.map_comp]
    exact congrArg _ (SegalGamma.Hom.ext (funext fun i ↦ i.elim0))
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  show (x ≫ B.levels.map _) ≫ B.levels.map f = x ≫ B.levels.map _
  exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) h)

theorem unitProjection_comp_gamma :
    unitProjection B m j ≫ 𝟙 _ = mapSpace.postcomp _ (B.levels.map f) ≫ unitProjection B m' j := by
  have h : B.levels.map f ≫ B.levels.map (⟨fun _ ↦ none⟩ : m' ⟶ SegalGamma.mk 0) =
      B.levels.map ⟨fun _ ↦ none⟩ := by
    rw [← Functor.map_comp]
    refine congrArg _ (SegalGamma.Hom.ext (funext fun i ↦ ?_))
    show (f.toFun i).bind (fun _ ↦ none) = none
    cases f.toFun i <;> rfl
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  show x ≫ B.levels.map _ = (x ≫ B.levels.map f) ≫ B.levels.map _
  exact ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) h)).symm

/-- Being over the unit passes along maps of finite pointed sets. -/
theorem isOverUnit_map_gamma {l : SimplexCategoryᵒᵖ} {x : (loopCell B m j).obj l}
    (hx : IsOverUnit x) : IsOverUnit (((B.levels.map f).app _).app l x) :=
  overPaths.IsOver.of_map (boundary_comp_gamma f) (unitBoundary_comp_gamma f)
    (unitProjection_comp_gamma f) hx

theorem unitBoundary_comp_inner :
    unitBoundary B m j ≫ mapSpace.precomp (collapsedMap g) _ =
      mapSpace.precomp (collapsedMap g) _ ≫ unitBoundary B m j' :=
  rfl

theorem unitProjection_comp_inner :
    unitProjection B m j ≫ mapSpace.precomp (collapsedMap g) _ =
      mapSpace.precomp (collapsedMap g) _ ≫ unitProjection B m j' :=
  rfl

/-- Being over the unit passes along maps in the inner directions. -/
theorem isOverUnit_map_inner {l : SimplexCategoryᵒᵖ} {x : (loopCell B m j).obj l}
    (hx : IsOverUnit x) :
    IsOverUnit (j := j')
      (((B.levels.obj m).map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op).app l x) :=
  overPaths.IsOver.of_map (map_boundary g).symm (unitBoundary_comp_inner g)
    (unitProjection_comp_inner g) hx

theorem precomp_unitBoundaryPoint :
    (mapSpace.precomp (collapsedMap g) (B.levels.obj (SegalGamma.mk 0))).app (op ⦋0⦌)
        (unitBoundaryPoint e₀ j) = unitBoundaryPoint e₀ j' :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (map_boundary g).symm (op ⦋0⦌)) _).trans
    (congrArg ((boundary (B.levels.obj (SegalGamma.mk 0)) j').app _)
      (map_degenerate_self (X := B.levels.obj (SegalGamma.mk 0)) e₀ _))

omit [SSet.KanComplex (unitLoops B e₀ m j : SSet.{0})] in
theorem loops_map_ι :
    (loops (B.levels.obj m) (B.levelUnit e₀ m)).map g.op ≫ (unitLoops B e₀ m j').ι =
      (unitLoops B e₀ m j).ι ≫
        (B.levels.obj m).map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op :=
  rfl

/-- The classes are natural in the finite pointed set. -/
theorem map_loopClass_gamma
    [SSet.KanComplex (unitLoops B e₀ m' j : SSet.{0})]
    (h₁ : SimplicialObject.δ (loopCell B m j) 1 H = y)
    (h₀ : SimplicialObject.δ (loopCell B m j) 0 H = σ.1) (hH : IsOverUnit H)
    (h₁' : SimplicialObject.δ (loopCell B m j) 1 H' = y)
    (h₀' : SimplicialObject.δ (loopCell B m j) 0 H' = σ'.1) (hH' : IsOverUnit H') :
    let φ : (unitLoops B e₀ m j : SSet.{0}) ⟶ unitLoops B e₀ m' j :=
      (loopsMapTo (B.levels.map f) (levelUnit_map e₀ f)).app (op j)
    let ψ := (B.levels.map f).app (op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))
    (PathGroupoid.map φ).map (loopClass hB hB₀ h₁ h₀ hH h₁' h₀' hH') =
      loopClass hB hB₀ (m := m') (σ := φ.app _ σ) (σ' := φ.app _ σ')
        (H := ψ.app _ H) (H' := ψ.app _ H')
        ((NatTrans.naturality_apply ψ _ H).symm.trans (congrArg _ h₁))
        ((NatTrans.naturality_apply ψ _ H).symm.trans (congrArg _ h₀))
        (isOverUnit_map_gamma f hH)
        ((NatTrans.naturality_apply ψ _ H').symm.trans (congrArg _ h₁'))
        ((NatTrans.naturality_apply ψ _ H').symm.trans (congrArg _ h₀'))
        (isOverUnit_map_gamma f hH') := by
  have := fibration_loopBoundary hB m j
  have := fibration_loopBoundary hB m' j
  have := kanComplex_unitBoundaries hB j
  exact overPaths.map_difference (φL := (loopsMapTo (B.levels.map f) (levelUnit_map e₀ f)).app
      (op j)) mem_loops_iff_over _ (boundary_comp_gamma f) (unitBoundary_comp_gamma f) _
    (unitProjection_comp_gamma f) rfl mem_loops_iff_over _ _ rfl _ h₁ h₀ hH h₁' h₀' hH'

/-- The maps of the strict loops carry classes to classes. -/
theorem map_loopClass_levels
    [SSet.KanComplex (unitLoops B e₀ m' j : SSet.{0})]
    (h₁ : SimplicialObject.δ (loopCell B m j) 1 H = y)
    (h₀ : SimplicialObject.δ (loopCell B m j) 0 H = σ.1) (hH : IsOverUnit H)
    (h₁' : SimplicialObject.δ (loopCell B m j) 1 H' = y)
    (h₀' : SimplicialObject.δ (loopCell B m j) 0 H' = σ'.1) (hH' : IsOverUnit H')
    {χ : (unitLoops B e₀ m j : SSet.{0}) ⟶ unitLoops B e₀ m' j}
    (hχ : χ = ((B.strictLoops e₀).levels.map f).app (op j))
    {G G' : (loopCell B m' j) _⦋1⦌} {z : (loopCell B m' j) _⦋0⦌}
    (hG : ((B.levels.map f).app _).app _ H = G) (hG' : ((B.levels.map f).app _).app _ H' = G')
    (e₁ : SimplicialObject.δ (loopCell B m' j) 1 G = z)
    (e₀e : SimplicialObject.δ (loopCell B m' j) 0 G = (χ.app _ σ).1)
    (oG : IsOverUnit G) (e₁' : SimplicialObject.δ (loopCell B m' j) 1 G' = z)
    (e₀e' : SimplicialObject.δ (loopCell B m' j) 0 G' = (χ.app _ σ').1) (oG' : IsOverUnit G') :
    (PathGroupoid.map χ).map (loopClass hB hB₀ h₁ h₀ hH h₁' h₀' hH') =
      loopClass hB hB₀ (m := m') (σ := χ.app _ σ) (σ' := χ.app _ σ') e₁ e₀e oG e₁' e₀e' oG' := by
  obtain rfl : χ = (loopsMapTo (B.levels.map f) (levelUnit_map e₀ f)).app (op j) :=
    hχ.trans (strictLoops_levels_map f)
  subst hG hG'
  obtain rfl : z = ((B.levels.map f).app _).app _ y :=
    e₁.symm.trans ((NatTrans.naturality_apply ((B.levels.map f).app _) _ H).symm.trans
      (congrArg _ h₁))
  exact map_loopClass_gamma hB hB₀ f h₁ h₀ hH h₁' h₀' hH'

/-- The classes are natural in the inner directions. -/
theorem map_loopClass_inner
    [SSet.KanComplex (unitLoops B e₀ m j' : SSet.{0})]
    (h₁ : SimplicialObject.δ (loopCell B m j) 1 H = y)
    (h₀ : SimplicialObject.δ (loopCell B m j) 0 H = σ.1) (hH : IsOverUnit H)
    (h₁' : SimplicialObject.δ (loopCell B m j) 1 H' = y)
    (h₀' : SimplicialObject.δ (loopCell B m j) 0 H' = σ'.1) (hH' : IsOverUnit H') :
    let φ : (unitLoops B e₀ m j : SSet.{0}) ⟶ unitLoops B e₀ m j' :=
      (loops (B.levels.obj m) (B.levelUnit e₀ m)).map g.op
    let ψ := (B.levels.obj m).map ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).map g).op
    (PathGroupoid.map φ).map (loopClass hB hB₀ h₁ h₀ hH h₁' h₀' hH') =
      loopClass hB hB₀ (j := j') (σ := φ.app _ σ) (σ' := φ.app _ σ')
        (H := ψ.app _ H) (H' := ψ.app _ H')
        ((NatTrans.naturality_apply ψ _ H).symm.trans (congrArg _ h₁))
        ((NatTrans.naturality_apply ψ _ H).symm.trans (congrArg _ h₀))
        (isOverUnit_map_inner g hH)
        ((NatTrans.naturality_apply ψ _ H').symm.trans (congrArg _ h₁'))
        ((NatTrans.naturality_apply ψ _ H').symm.trans (congrArg _ h₀'))
        (isOverUnit_map_inner g hH') := by
  have := fibration_loopBoundary hB m j
  have := fibration_loopBoundary hB m j'
  have := kanComplex_unitBoundaries hB j
  have := kanComplex_unitBoundaries hB j'
  exact overPaths.map_difference (φL := (loops (B.levels.obj m) (B.levelUnit e₀ m)).map g.op)
    mem_loops_iff_over _ (map_boundary g).symm (unitBoundary_comp_inner g) _
    (unitProjection_comp_inner g) (precomp_unitBoundaryPoint g) mem_loops_iff_over _ _
    (loops_map_ι g) _ h₁ h₀ hH h₁' h₀' hH'

end Naturality

end GammaSpace

end Canon
