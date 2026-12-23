import Canon.Lemmas.CircleCore.Uniqueness.Refine
import Canon.Lemmas.RefinedNotions.OnceExtended.StrictLoops

/-!
# States of strict theories with the same restriction to strict loops

The states of a strict theory on closed curves, and their products, involve only the arrows with the
unit at both ends. So a map between the strict loops of two targets that carries one theory to the
other carries states to states.

## Main definitions

* `RefinedNotions.OnceExtended.pushFill`: the states of one theory as states of the other.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas AdditionalLemmas.CircleCore AdditionalLemmas.Discs
open scoped Prod

noncomputable section

namespace RefinedNotions.OnceExtended

section Cells

variable {n : ℕ} {A Q R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m m' : SegalGamma}
  {a b : ℕ} {k k' : (Fin n → SimplexCategory)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ}

/-- The cells of `R` with one step in the first direction and `a` steps in the second one. -/
abbrev Cell (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)) (m : SegalGamma) (a : ℕ)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) : Type u :=
  (((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k).obj l

/-- A cell with the unit at both ends. -/
def IsClosed (T : Cell R m a k l) : Prop :=
  ∀ i, HasUnitEnd R m (k := op ((consFunctor n).obj (⦋a⦌, k.unop))) T i

/-- A closed cell, as a cell of the strict loops. -/
def IsClosed.loop {T : Cell R m a k l} (h : IsClosed T) :
    ((((strictLoops R).obj m).curry _⦋a⦌).obj k).obj l :=
  ⟨T, h⟩

theorem gridsMap_apply (γ : m ⟶ m') (β : ⦋b⦌ ⟶ ⦋a⦌) (T : Cell R m a k l) :
    ((gridsMap γ (𝟙 ⦋1⦌) β).app k).app l T =
      ((((R.obj m').curry _⦋1⦌).curry.map β.op).app k).app l
        ((((curryMap (R.map γ)).app (op ⦋1⦌)).app
          (op ((consFunctor n).obj (⦋a⦌, k.unop)))).app l T) := by
  have e : (γ ×ₘ (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).op ×ₘ β.op) =
      (γ ×ₘ 𝟙 (op ⦋1⦌, op ⦋a⦌)) ≫ (𝟙 m' ×ₘ 𝟙 (op ⦋1⦌) ×ₘ β.op) := by
    refine Prod.ext (Category.comp_id _).symm (Prod.ext (Category.comp_id _).symm
      (Category.id_comp _).symm)
  have h := congrArg (fun t => (((grids R).map t).app k).app l T) e
  refine h.trans ?_
  rw [Functor.map_comp, grids_map_gamma, grids_map_right]
  rfl

/-- Changes of labels and structure maps in the second direction keep closed cells, and act on them
as on the strict loops. -/
theorem IsClosed.gridsMap {T : Cell R m a k l} (h : IsClosed T) (γ : m ⟶ m') (β : ⦋b⦌ ⟶ ⦋a⦌) :
    IsClosed (((AdditionalLemmas.gridsMap γ (𝟙 ⦋1⦌) β).app k).app l T) :=
  gridsMap_apply γ β T ▸ ((((((strictLoops R).obj m').curry.map β.op).app k).app l)
    ((((curryMap ((strictLoops R).map γ)).app (op ⦋a⦌)).app k).app l h.loop)).2

/-- Structure maps in the remaining directions keep closed cells. -/
theorem IsClosed.map_app {T : Cell R m a k l} (h : IsClosed T) (φ : k ⟶ k') :
    IsClosed ((((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).map φ).app l T) :=
  (((((strictLoops R).obj m).curry _⦋a⦌).map φ).app l h.loop).2

/-- Degenerate images and faces of closed cells are closed. -/
theorem IsClosed.map {T : Cell R m a k l} (h : IsClosed T) (θ : l ⟶ l') :
    IsClosed ((((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k).map θ T) :=
  (((((strictLoops R).obj m).curry _⦋a⦌).obj k).map θ h.loop).2

variable (φ : strictLoops Q ⟶ strictLoops R)

/-- The value of a closed cell under a map of strict loops. -/
def push {T : Cell Q m a k l} (h : IsClosed T) : Cell R m a k l :=
  ((((curryMap (φ.app m)).app (op ⦋a⦌)).app k).app l h.loop).1

theorem isClosed_push {T : Cell Q m a k l} (h : IsClosed T) : IsClosed (push φ h) :=
  ((((curryMap (φ.app m)).app (op ⦋a⦌)).app k).app l h.loop).2

theorem push_congr {T T' : Cell Q m a k l} (e : T = T') (h : IsClosed T) (h' : IsClosed T') :
    push φ h = push φ h' := by
  subst e
  rfl

theorem push_gridsMap {T : Cell Q m a k l} (h : IsClosed T) (γ : m ⟶ m') (β : ⦋b⦌ ⟶ ⦋a⦌) :
    push φ (h.gridsMap γ β) = ((gridsMap γ (𝟙 ⦋1⦌) β).app k).app l (push φ h) := by
  refine Eq.trans ?_ (gridsMap_apply γ β _).symm
  have h₁ := congrArg (fun t => ((((curryMap t).app (op ⦋a⦌)).app k).app l h.loop))
    (φ.naturality γ)
  have h₂ := congrArg (fun t => (t.app k).app l
    ((((curryMap ((strictLoops Q).map γ)).app (op ⦋a⦌)).app k).app l h.loop))
    (curryMap_naturality (φ.app m') β.op)
  refine (push_congr φ (gridsMap_apply γ β T) _
    ((((((strictLoops Q).obj m').curry.map β.op).app k).app l)
      ((((curryMap ((strictLoops Q).map γ)).app (op ⦋a⦌)).app k).app l h.loop)).2).trans ?_
  refine (congrArg Subtype.val h₂).trans ?_
  exact congrArg (fun t => (((((strictLoops R).obj m').curry.map β.op).app k).app l t).1) h₁

theorem push_map_app {T : Cell Q m a k l} (h : IsClosed T) (ψ : k ⟶ k') :
    push φ (h.map_app ψ) =
      (((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).map ψ).app l (push φ h) :=
  congrArg (fun t => (t.app l h.loop).1) (((curryMap (φ.app m)).app (op ⦋a⦌)).naturality ψ)

theorem push_map {T : Cell Q m a k l} (h : IsClosed T) (θ : l ⟶ l') :
    push φ (h.map θ) = (((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).obj k).map θ (push φ h) :=
  congrArg (fun t => (t h.loop).1)
    (congrArg (fun t => t.hom) ((((curryMap (φ.app m)).app (op ⦋a⦌)).app k).naturality θ))

/-- Cells with the unit at both ends, read in the grids. -/
theorem isClosed_iff {T : Cell R m a k l} : IsClosed T ↔
    ∀ i : Fin 2, ((AdditionalLemmas.gridsMap (𝟙 m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋a⦌)).app
      k).app l T ∈ (unitCells R _ k).obj l := by
  have h₂ (i : Fin 2) := congrArg (fun t => (t.app k).app l T)
    (grids_map_left R m (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (op ⦋a⦌))
  have h₁ (x) := congrArg (fun t => (t.app k).app l x)
    (grids_map_gamma R (SegalGamma.unitHom m) (op ⦋0⦌) (op ⦋a⦌))
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · obtain ⟨x, hx⟩ := h i
    exact ⟨x, (h₁ x).trans (hx.trans (h₂ i).symm)⟩
  · obtain ⟨x, hx⟩ := h i
    exact ⟨x, (h₁ x).symm.trans (hx.trans (h₂ i))⟩

/-- Fillings are closed. -/
theorem isClosed_of_isFilling {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {T : Cell R m (a + 1) k l} (h : IsFilling s T) : IsClosed T :=
  isClosed_iff.2 h.2.2

/-- Cells over `⟨0⟩` are closed. -/
theorem isClosed_zero (x : Cell R (0 : ℕ) a k l) : IsClosed x := fun i => by
  refine ⟨_, congrArg (fun t => (((curryMap t).app (op ⦋0⦌)).app _).app l
    ((((R.obj (0 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _).app l x))
      ((congrArg R.map (SegalGamma.hom_zero_ext (SegalGamma.unitHom (0 : ℕ)) (𝟙 _))).trans
        (R.map_id _)) |>.trans ?_⟩
  rw [curryMap_id]
  rfl

/-- Cells of the unit go to cells of the unit. -/
theorem push_mem_unitCells {T : Cell Q m a k l} (h : IsClosed T)
    (hT : T ∈ (unitCells Q (m, op ⦋1⦌, op ⦋a⦌) k).obj l) :
    push φ h ∈ (unitCells R (m, op ⦋1⦌, op ⦋a⦌) k).obj l := by
  obtain ⟨x, rfl⟩ := hT
  exact ⟨push φ (isClosed_zero x),
    (push_gridsMap φ (isClosed_zero x) (SegalGamma.unitHom m) (𝟙 ⦋a⦌)).symm⟩

/-- Degenerate images of a closed cell go to those of its value. -/
theorem push_mem_constCells {s : ((grids Q).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : IsClosed s)
    {T : Cell Q m a k l} (h : IsClosed T) (hT : T ∈ (constCells s k).obj l) :
    push φ h ∈ (constCells (X := (grids R).obj (m, op ⦋1⦌, op ⦋a⦌)) (push φ hs) k).obj l := by
  obtain ⟨x, rfl⟩ := hT
  exact ⟨x, (((push_map φ (hs.map_app (toZero k.unop).op) x).trans
    (congrArg _ (push_map_app φ hs (toZero k.unop).op)))).symm⟩

variable {φ} {g : A ⟶ Q} {f : A ⟶ R}

/-- A strict functor keeps closed cells. -/
theorem IsClosed.value {T : Cell A m a k l} (h : IsClosed T) (g : A ⟶ Q) :
    IsClosed ((((gridsHom g).app (m, op ⦋1⦌, op ⦋a⦌)).app k).app l T) :=
  ((((curryMap ((strictLoopsMap g).app m)).app (op ⦋a⦌)).app k).app l h.loop).2

/-- If `φ` carries the restriction of `g` to strict loops to that of `f`, then it carries the values
of closed cells under `g` to those under `f`. -/
theorem push_value (hφ : strictLoopsMap g ≫ φ = strictLoopsMap f) {T : Cell A m a k l}
    (h : IsClosed T) :
    push φ (h.value g) = (((gridsHom f).app (m, op ⦋1⦌, op ⦋a⦌)).app k).app l T :=
  congrArg (fun t : strictLoops A ⟶ strictLoops R =>
    ((((curryMap (t.app m)).app (op ⦋a⦌)).app k).app l h.loop).1) hφ

/-- Values of fillings are fillings. -/
theorem isFilling_push (hφ : strictLoopsMap g ≫ φ = strictLoopsMap f)
    {s : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : IsClosed s) {T : Cell Q m (a + 1) k l}
    (hT : IsFilling (objMap ((gridsHom g).app _) s) T) :
    IsFilling (objMap ((gridsHom f).app _) s) (push φ (isClosed_of_isFilling hT)) := by
  have h := isClosed_of_isFilling hT
  refine ⟨?_, ?_, isClosed_iff.1 (isClosed_push φ h)⟩
  · rw [← push_gridsMap]
    have e := push_mem_constCells φ (hs.value g) (h.gridsMap (𝟙 m) _) hT.1
    rwa [push_value hφ hs] at e
  · rw [← push_gridsMap]
    exact push_mem_unitCells φ _ hT.2.1

variable (φ) in
/-- The fillings of the value of a closed chain under `g`, sent along `φ` to those of its value
under `f`. -/
def pushFill (hφ : strictLoopsMap g ≫ φ = strictLoopsMap f)
    {s : ((grids A).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj} (hs : IsClosed s) : Fill g s ⟶ Fill f s where
  app k :=
    { app l := ↾fun T => ⟨push φ (isClosed_of_isFilling T.2), isFilling_push hφ hs T.2⟩
      naturality l l' θ := by
        ext T
        exact Subtype.ext (push_map φ (isClosed_of_isFilling T.2) θ) }
  naturality k k' ψ := by
    ext l T
    exact Subtype.ext (push_map_app φ (isClosed_of_isFilling T.2) ψ)

/-- A cell with a closed degenerate image is closed. -/
theorem isClosed_of_mem_constCells {s : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    {T : Cell R m a k l} (hT : T ∈ (constCells s k).obj l) (h : IsClosed T) : IsClosed s := by
  obtain ⟨x, rfl⟩ := hT
  have h₁ := (h.map (SimplexCategory.const ⦋0⦌ l.unop 0).op).map_app
    (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (k.unop i) 0 : k ⟶ op (zeroIndex n))
  have e₁ : x ≫ (SimplexCategory.const ⦋0⦌ l.unop 0).op = 𝟙 _ :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  have e₂ : (toZero k.unop).op ≫ (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (k.unop i) 0 :
      k ⟶ op (zeroIndex n)) = 𝟙 _ :=
    Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
  let X := (grids R).obj (m, op ⦋1⦌, op ⦋a⦌)
  have h₂ : (X.obj k).map (SimplexCategory.const ⦋0⦌ l.unop 0).op
      ((X.obj k).map x ((X.map (toZero k.unop).op).app _ s)) =
        (X.map (toZero k.unop).op).app _ s := by
    have := congrArg (fun t => (X.obj k).map t ((X.map (toZero k.unop).op).app _ s)) e₁
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact this
  have h₃ : (X.map (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (k.unop i) 0 :
      k ⟶ op (zeroIndex n))).app _ ((X.map (toZero k.unop).op).app _ s) = s := by
    have := congrArg (fun t => (X.map t).app (op ⦋0⦌) s) e₂
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact this
  have e : _ = s := (congrArg _ h₂).trans h₃
  exact e ▸ h₁

end Cells

section States

variable {Q R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {g : PBordFrGamma 3 3 ⟶ Q}
  {f : PBordFrGamma 3 3 ⟶ R} (φ : strictLoops Q ⟶ strictLoops R)
  (hφ : strictLoopsMap g ≫ φ = strictLoopsMap f)

/-- The functor `g` is the unit only where it must: bordisms whose values are closed are closed. -/
def ReflectsClosed (g : PBordFrGamma 3 3 ⟶ Q) : Prop :=
  ∀ {m a} (s : ((grids (PBordFrGamma 3 3)).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj),
    IsClosed (n := 1) (k := op (zeroIndex 1)) (l := op ⦋0⦌) (objMap ((gridsHom g).app _) s) →
      IsClosed (n := 1) (k := op (zeroIndex 1)) (l := op ⦋0⦌) s

end States

end RefinedNotions.OnceExtended
