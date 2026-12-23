import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Fibred
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Appending a vertex to a simplex over a simplex

Appending a last vertex over `r` to the simplices over `Δ^a` is natural. So the category of
simplices ending at `r` has a weakly contractible nerve, and so does each category of those under
a fixed simplex which is closed under pullback and contains the one got by appending `r` to it.
-/

open CategoryTheory Limits Opposite

namespace Canon

variable {a : SimplexCategory}

/-- An injective map of vertices gives a closed embedding of topological simplices. -/
theorem TopologicalSimplex.isClosedEmbedding_map {b : SimplexCategory} {f : a ⟶ b}
    (hf : Function.Injective f.toOrderHom) :
    Topology.IsClosedEmbedding (TopologicalSimplex.map f) := by
  refine (TopologicalSimplex.map f).continuous.isClosedEmbedding fun s t h ↦ ?_
  refine stdSimplex.ext (funext fun i ↦ ?_)
  have := congrArg (fun u : TopologicalSimplex b.len ↦ u (f.toOrderHom i)) h
  change stdSimplex.map f.toOrderHom s (f.toOrderHom i) =
    stdSimplex.map f.toOrderHom t (f.toOrderHom i) at this
  simpa [FunOnFinite.linearMap_apply_apply, hf.eq_iff, Finset.filter_eq'] using this

/-- The simplices over `Δ^a` whose last vertex lies over `r`. -/
abbrev EndsAt (r : Fin (a.len + 1)) : ObjectProperty (Over a) := fun A ↦
  A.hom.toOrderHom (Fin.last _) = r

namespace EndsAt

variable {r : Fin (a.len + 1)} {p q : SimplexCategory}

/-- The simplex `p` with one more vertex at its end. -/
abbrev succ (p : SimplexCategory) : SimplexCategory := SimplexCategory.mk (p.len + 1)

/-- The inclusion of a simplex in the one with one more vertex. -/
def incl (p : SimplexCategory) : p ⟶ succ p :=
  SimplexCategory.mkHom Fin.castSuccOrderEmb.toOrderHom

/-- A map on a simplex extended to one more vertex at its end. -/
def snocHom (f : p ⟶ q) (x : Fin (q.len + 1)) (h : f.toOrderHom (Fin.last _) ≤ x) :
    succ p ⟶ q :=
  SimplexCategory.mkHom
    ⟨Fin.snoc (α := fun _ ↦ Fin (q.len + 1)) f.toOrderHom x,
      Fin.monotone_iff_le_succ.2 fun i ↦ by
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
          exact h
        | cast i =>
          rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact f.toOrderHom.monotone (Fin.castSucc_le_succ i)⟩

theorem snocHom_last (f : p ⟶ q) (x : Fin (q.len + 1)) (h : f.toOrderHom (Fin.last _) ≤ x) :
    (snocHom f x h).toOrderHom (Fin.last (p.len + 1)) = x :=
  Fin.snoc_last (α := fun _ ↦ Fin (q.len + 1)) x f.toOrderHom

theorem incl_snocHom (f : p ⟶ q) (x : Fin (q.len + 1)) (h : f.toOrderHom (Fin.last _) ≤ x) :
    incl p ≫ snocHom f x h = f :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦
    Fin.snoc_castSucc (α := fun _ ↦ Fin (q.len + 1)) x f.toOrderHom i))

theorem succ_hom_ext {f g : succ p ⟶ q} (h : incl p ≫ f = incl p ≫ g)
    (h' : f.toOrderHom (Fin.last (p.len + 1)) = g.toOrderHom (Fin.last (p.len + 1))) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact h'
    | cast i => exact congrArg (fun φ ↦ φ.toOrderHom i) h))

/-- A map of simplices extended by sending the added vertex to the added vertex. -/
def succMap (g : p ⟶ q) : succ p ⟶ succ q :=
  snocHom (g ≫ incl q) (Fin.last _) (Fin.le_last _)

theorem incl_succMap (g : p ⟶ q) : incl p ≫ succMap g = g ≫ incl q :=
  incl_snocHom _ _ _

theorem succMap_last (g : p ⟶ q) :
    (succMap g).toOrderHom (Fin.last (p.len + 1)) = Fin.last (q.len + 1) :=
  snocHom_last _ _ _

theorem succMap_snocHom {b : SimplexCategory} (g : p ⟶ q) {f : p ⟶ b} {f' : q ⟶ b}
    (hg : g ≫ f' = f) (x : Fin (b.len + 1)) (h : f.toOrderHom (Fin.last _) ≤ x)
    (h' : f'.toOrderHom (Fin.last _) ≤ x) : succMap g ≫ snocHom f' x h' = snocHom f x h := by
  refine succ_hom_ext ?_ ?_
  · rw [← Category.assoc, incl_succMap, Category.assoc, incl_snocHom, incl_snocHom, hg]
  · show (snocHom f' x h').toOrderHom ((succMap g).toOrderHom _) = _
    rw [succMap_last, snocHom_last, snocHom_last]

theorem succMap_comp {b : SimplexCategory} (g : p ⟶ q) (g' : q ⟶ b) :
    succMap (g ≫ g') = succMap g ≫ succMap g' := by
  refine (succMap_snocHom g (f' := g' ≫ incl b) ?_ _ _ _).symm
  rw [Category.assoc]

theorem succMap_id : succMap (𝟙 p) = 𝟙 (succ p) :=
  succ_hom_ext (by rw [incl_succMap, Category.id_comp, Category.comp_id]) (succMap_last _)

/-- A simplex over `Δ^a` with one more vertex at its end, over `r`. -/
def append (A : Over a) (h : A.hom.toOrderHom (Fin.last _) ≤ r) : (EndsAt r).FullSubcategory where
  obj := Over.mk (snocHom A.hom r h)
  property := snocHom_last A.hom r h

/-- The face opposite the appended vertex. -/
def face (A : Over a) (h : A.hom.toOrderHom (Fin.last _) ≤ r) : A ⟶ (append A h).obj :=
  Over.homMk (V := (append A h).obj) (incl A.left) (incl_snocHom A.hom r h)

theorem face_injective (A : Over a) (h : A.hom.toOrderHom (Fin.last _) ≤ r) :
    Function.Injective (face A h).left.toOrderHom :=
  fun _ _ e ↦ Fin.castSucc_injective _ e

variable {A B C : Over a} {h : A.hom.toOrderHom (Fin.last _) ≤ r}
  {h' : B.hom.toOrderHom (Fin.last _) ≤ r} {h'' : C.hom.toOrderHom (Fin.last _) ≤ r}

/-- A map extended by sending appended vertex to appended vertex. -/
def appendMap (g : A ⟶ B) : append A h ⟶ append B h' :=
  ObjectProperty.homMk (Over.homMk (U := (append A h).obj) (V := (append B h').obj)
    (succMap g.left) (succMap_snocHom g.left (Over.w g) r h h'))

theorem face_appendMap (g : A ⟶ B) :
    face A h ≫ (appendMap (h := h) (h' := h') g).hom = g ≫ face B h' :=
  Over.OverMorphism.ext (incl_succMap g.left)

theorem appendMap_comp (g : A ⟶ B) (g' : B ⟶ C) :
    appendMap (h := h) (h' := h'') (g ≫ g') =
      appendMap (h' := h') g ≫ appendMap g' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (succMap_comp g.left g'.left))

theorem appendMap_id : appendMap (h := h) (h' := h) (𝟙 A) = 𝟙 _ :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext succMap_id)

/-- The map collapsing an appended vertex onto a last vertex over the same point. -/
def collapse (A : (EndsAt r).FullSubcategory) : append A.obj A.property.le ⟶ A :=
  ObjectProperty.homMk (Over.homMk (U := (append A.obj A.property.le).obj) (V := A.obj)
    (snocHom (𝟙 A.obj.left) (Fin.last _) (Fin.le_last _))
    (succ_hom_ext
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ A.obj.hom) (incl_snocHom _ _ _)).trans
        ((Category.id_comp _).trans (incl_snocHom A.obj.hom r A.property.le).symm)))
      ((congrArg A.obj.hom.toOrderHom (snocHom_last _ _ _)).trans
        (A.property.trans (snocHom_last A.obj.hom r A.property.le).symm))))

theorem face_collapse (A : (EndsAt r).FullSubcategory) :
    face A.obj A.property.le ≫ (collapse A).hom = 𝟙 _ :=
  Over.OverMorphism.ext (incl_snocHom (𝟙 A.obj.left) _ (Fin.le_last _))

/-- The simplices ending at a given vertex form a category with weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve :
    IsWeakEquivalence (terminal.from (nerve (EndsAt r).FullSubcategory)) := by
  let K : (EndsAt r).FullSubcategory ⥤ (EndsAt r).FullSubcategory :=
    { obj := fun A ↦ append A.obj A.property.le
      map := fun g ↦ appendMap g.hom
      map_id := fun _ ↦ appendMap_id
      map_comp := fun f g ↦ appendMap_comp f.hom g.hom }
  let pt : (EndsAt r).FullSubcategory :=
    ⟨Over.mk (SimplexCategory.const (SimplexCategory.mk 0) a r), rfl⟩
  refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen pt (.trans _ K _ (.rel _ _
    ⟨{ app := fun A ↦ ObjectProperty.homMk (face A.obj A.property.le)
       naturality := fun A B g ↦ ObjectProperty.hom_ext _ (face_appendMap g.hom).symm }⟩)
    (.symm _ _ (.rel _ _ ⟨?_⟩)))
  exact
    { app := fun A ↦ ObjectProperty.homMk (Over.homMk
        (SimplexCategory.const (SimplexCategory.mk 0)
            (append A.obj A.property.le).obj.left (Fin.last _))
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
            snocHom_last A.obj.hom r A.property.le))))
      naturality := fun A B g ↦ ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
          (succMap_last g.hom.left).symm)))) }

variable {c : Over a}

/-- A class of simplices ending at a vertex under a fixed one which is closed under pullback and
contains the fixed one with that vertex appended forms a category with weakly contractible
nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_under (hc : c.hom.toOrderHom (Fin.last _) ≤ r)
    (P : ObjectProperty (StructuredArrow c (EndsAt r).ι))
    (hP : ∀ {X Y}, (X ⟶ Y) → P Y → P X)
    (h₀ : P (StructuredArrow.mk (Y := append c hc) (face c hc))) :
    IsWeakEquivalence (terminal.from (nerve P.FullSubcategory)) := by
  let K : P.FullSubcategory ⥤ P.FullSubcategory :=
    { obj := fun X ↦ ⟨StructuredArrow.mk (Y := append X.obj.right.obj X.obj.right.property.le)
        (X.obj.hom ≫ face _ _), hP (StructuredArrow.homMk (collapse X.obj.right) (by
          show (X.obj.hom ≫ face _ _) ≫ (collapse X.obj.right).hom = X.obj.hom
          exact (Category.assoc _ _ _).trans ((congrArg (X.obj.hom ≫ ·)
            (face_collapse X.obj.right)).trans (Category.comp_id _)))) X.property⟩
      map := fun {X Y} g ↦ ObjectProperty.homMk (StructuredArrow.homMk
        (appendMap g.hom.right.hom) ((Category.assoc _ _ _).trans
          ((congrArg (X.obj.hom ≫ ·) (face_appendMap g.hom.right.hom)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ face _ _) (StructuredArrow.w g.hom))))))
      map_id := fun _ ↦ ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ appendMap_id)
      map_comp := fun f g ↦ ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _
        (appendMap_comp f.hom.right.hom g.hom.right.hom)) }
  refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen ⟨_, h₀⟩ (.trans _ K _ (.rel _ _
    ⟨{ app := fun X ↦ ObjectProperty.homMk (StructuredArrow.homMk
         (ObjectProperty.homMk (face _ X.obj.right.property.le)) rfl)
       naturality := fun X Y g ↦ ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _
         (ObjectProperty.hom_ext _ (face_appendMap g.hom.right.hom).symm)) }⟩)
    (.symm _ _ (.rel _ _ ⟨?_⟩)))
  exact
    { app := fun X ↦ ObjectProperty.homMk (StructuredArrow.homMk
        (appendMap X.obj.hom) (face_appendMap X.obj.hom))
      naturality := fun X Y g ↦ ObjectProperty.hom_ext _ (StructuredArrow.hom_ext _ _ (by
        show 𝟙 _ ≫ appendMap Y.obj.hom = appendMap X.obj.hom ≫ appendMap g.hom.right.hom
        rw [Category.id_comp, ← appendMap_comp]
        exact congrArg appendMap (StructuredArrow.w g.hom).symm)) }

end EndsAt

end Canon
