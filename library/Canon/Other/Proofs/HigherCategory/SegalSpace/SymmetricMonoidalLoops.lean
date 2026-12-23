import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable
import Canon.Other.Proofs.HigherCategory.SegalSpace.LoopSpace
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.InjectiveReplacement

/-!
# Loops of a symmetric monoidal higher category at the unit

A point at `⟨0⟩` of a diagram over finite pointed sets gives an object at every `⟨m⟩`, respected
by the structure maps, so the strict loops of the levels at these objects form a diagram over
finite pointed sets again. The loops at the unit are the strict loops of the injectively fibrant
replacement of the diagram, so that their boundary fibres are homotopy fibres.

## Main definitions

* `Canon.GammaSpace.symmetricMonoidalLoops`, with `symmetricMonoidalLoopsMap`;
* `Canon.GammaSpace.IsLoopAlong`: a path moves the image of a cell with boundary at the unit, up
  to a path of units, to a strict loop.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {k n : ℕ}

namespace MultiSimplicialSpace

variable {X Y W : MultiSimplicialSpace.{u} (k + n)}

/-- The map of loops induced by a map carrying `c` to `c'`. -/
def loopsMapTo (F : X ⟶ Y) {c : X.Object} {c' : Y.Object} (h : Object.map F c = c') :
    loops X c ⟶ loops Y c' where
  app j := SSet.Subcomplex.lift ((loopsSubcomplex X c j.unop).ι ≫ F.app _) (by
    rintro m _ ⟨σ, rfl⟩
    subst h
    exact (((loopsMap F c).app j).app m σ).2)
  naturality {j j'} g := by
    ext m σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Functor.whiskerLeft (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).op F).naturality g) m) σ.1

theorem loopsMapTo_id {c : X.Object} (h : Object.map (𝟙 X) c = c) :
    loopsMapTo (𝟙 X) h = 𝟙 (loops X c) :=
  rfl

theorem loopsMapTo_comp (F : X ⟶ Y) (G : Y ⟶ W) {c : X.Object} {c' : Y.Object} {c'' : W.Object}
    (h : Object.map F c = c') (h' : Object.map G c' = c'') (h'' : Object.map (F ≫ G) c = c'') :
    loopsMapTo (F ≫ G) h'' = loopsMapTo F h ≫ loopsMapTo G h' :=
  rfl

theorem loopsMapTo_congr {F G : X ⟶ Y} (e : F = G) {c : X.Object} {c' : Y.Object}
    (h : Object.map F c = c') (h' : Object.map G c = c') : loopsMapTo F h = loopsMapTo G h' := by
  subst e
  rfl

end MultiSimplicialSpace

open MultiSimplicialSpace

namespace GammaSpace

variable {A B : GammaSpace.{u} (k + n)}

/-- The unit object of the level `⟨m⟩` given by a point at `⟨0⟩`. -/
def levelUnit (A : GammaSpace.{u} (k + n))
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) (m : SegalGamma) :
    (A.levels.obj m).Object :=
  ((A.levels.map (X := SegalGamma.mk 0) (Y := m) ⟨Fin.elim0⟩).app
    (op (MultiSimplex.zero (k + n)))).app (op ⦋0⦌) e

theorem levelUnit_map (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) {m m' : SegalGamma}
    (f : m ⟶ m') : Object.map (A.levels.map f) (A.levelUnit e m) = A.levelUnit e m' := by
  have h : (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m) ≫ f = ⟨Fin.elim0⟩ :=
    SegalGamma.Hom.ext (funext fun i ↦ i.elim0)
  refine Eq.trans ?_ (congrArg (fun g ↦
    ((A.levels.map g).app (op (MultiSimplex.zero (k + n)))).app (op ⦋0⦌) e) h)
  rw [Functor.map_comp]
  rfl

/-- The strict fibres over the units: at `⟨m⟩` the loops of the level at its unit object. -/
def strictLoops (A : GammaSpace.{u} (k + n))
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) : GammaSpace.{u} n :=
  Functor.uncurry.obj
    { obj := fun m ↦ loops (A.levels.obj m) (A.levelUnit e m)
      map := fun f ↦ loopsMapTo (A.levels.map f) (levelUnit_map e f)
      map_id := fun m ↦
        (loopsMapTo_congr (A.levels.map_id m) _
          (by rfl)).trans (loopsMapTo_id _)
      map_comp := fun f g ↦
        (loopsMapTo_congr (A.levels.map_comp f g) _ (by
          exact (congrArg (Object.map (A.levels.map g)) (levelUnit_map e f)).trans
            (levelUnit_map e g))).trans (loopsMapTo_comp _ _ _ _ _) }

theorem map_levelUnit (F : A ⟶ B) (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌)
    (m : SegalGamma) :
    Object.map ((Functor.curry.map F).app m) (A.levelUnit e m) =
      B.levelUnit ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) m :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((Functor.curry.map F).naturality (⟨Fin.elim0⟩ : SegalGamma.mk 0 ⟶ m)) _) (op ⦋0⦌)) e

/-- The map of strict loops induced by a map carrying `e` to `e'`. -/
def strictLoopsMap (F : A ⟶ B) {e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
    {e' : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}
    (he : (F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e = e') :
    A.strictLoops e ⟶ B.strictLoops e' :=
  Functor.uncurry.map
    { app := fun m ↦ loopsMapTo ((Functor.curry.map F).app m)
        ((map_levelUnit F e m).trans (congrArg (B.levelUnit · m) he))
      naturality := fun m m' f ↦ by
        subst he
        have h := congrArg (fun G ↦ Object.map G (A.levelUnit e m))
          ((Functor.curry.map F).naturality f)
        have h₁ : Object.map ((Functor.curry.obj A).map f ≫ (Functor.curry.map F).app m')
            (A.levelUnit e m) =
              B.levelUnit ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) m' :=
          (congrArg (Object.map ((Functor.curry.map F).app m')) (levelUnit_map e f)).trans
            (map_levelUnit F e m')
        exact ((loopsMapTo_comp (A.levels.map f) _ (levelUnit_map e f) _ h₁).symm.trans
          (loopsMapTo_congr ((Functor.curry.map F).naturality f) h₁ (h.symm.trans h₁))).trans
            (loopsMapTo_comp _ (B.levels.map f) _ (levelUnit_map _ f) _) }

/-- The point of the fibrant replacement given by a point at `⟨0⟩`. -/
abbrev replacedPoint (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    ((InjectiveReplacement.obj A).obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌ :=
  ((InjectiveReplacement.unit A).app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e

/-- The `k`-fold loops at the unit of a symmetric monoidal diagram, as a symmetric monoidal
diagram: at `⟨m⟩` the strict loops of the fibrant replacement of the diagram at its unit object.


-/
def symmetricMonoidalLoops (A : GammaSpace.{u} (k + n))
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) : GammaSpace.{u} n :=
  strictLoops (InjectiveReplacement.obj A) (replacedPoint e)

theorem map_replacedPoint (F : A ⟶ B) (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    ((InjectiveReplacement.map F).app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌)
        (replacedPoint e) =
      replacedPoint ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) :=
  InjectiveReplacement.map_unit_apply F _ e

/-- The map of loops at the unit induced by a map of symmetric monoidal diagrams, to the loops
at the image of the unit.

-/
def symmetricMonoidalLoopsMap (F : A ⟶ B)
    (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) :
    A.symmetricMonoidalLoops e ⟶
      B.symmetricMonoidalLoops ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) :=
  strictLoopsMap (InjectiveReplacement.map F) (map_replacedPoint F e)

/-- The path `H` moves `F w` to the loop `σ` through cells with boundary at the unit: along every
map collapsing one of the first `k` directions it restricts to the image of a path `γ` of units,
from the unit under `w` to the degenerate unit. When strict loops stand for homotopy fibres this
says which point of the homotopy fibre `w` gives. -/
def IsLoopAlong (F : A ⟶ B) (e : (A.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌) {m : SegalGamma}
    {j : MultiSimplex n}
    (w : (A.obj (m, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋0⦌)
    (σ : (loopsSubcomplex (B.levels.obj m)
      (B.levelUnit ((F.app (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e) m) j : SSet.{u}) _⦋0⦌)
    (H : (B.obj (m, op ((MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j))) _⦋1⦌) : Prop :=
  let b : MultiSimplex (k + n) := (MultiSimplex.innerIncl fun _ : Fin k ↦ ⦋1⦌).obj j
  SimplicialObject.δ (B.obj (m, op b)) 1 H = (F.app (m, op b)).app (op ⦋0⦌) w ∧
    SimplicialObject.δ (B.obj (m, op b)) 0 H = σ.1 ∧
    ∃ γ : (A.obj (SegalGamma.mk 0, op b)) _⦋1⦌,
      SimplicialObject.δ (A.obj (SegalGamma.mk 0, op b)) 1 γ =
          ((A.levels.map (X := m) (Y := SegalGamma.mk 0) ⟨fun _ ↦ none⟩).app (op b)).app (op ⦋0⦌)
            w ∧
        SimplicialObject.δ (A.obj (SegalGamma.mk 0, op b)) 0 γ =
          ((A.levels.obj (SegalGamma.mk 0)).map (MultiSimplex.toZero b).op).app (op ⦋0⦌) e ∧
        ∀ (p : MultiSimplex (k + n)) (f : p ⟶ b), CollapsesOuter f →
          ((B.levels.obj m).map f.op).app (op ⦋1⦌) H =
            (F.app (m, op p)).app (op ⦋1⦌)
              (((A.levels.map (X := SegalGamma.mk 0) (Y := m) ⟨Fin.elim0⟩).app (op p)).app (op ⦋1⦌)
                (((A.levels.obj (SegalGamma.mk 0)).map f.op).app (op ⦋1⦌) γ))

end GammaSpace

end Canon
