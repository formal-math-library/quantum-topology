import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Products.Basic

/-!
# Products over the vertices in one direction

Restricting a diagram on multi-indices to those vanishing in a direction has a right adjoint: its
value at an index is the product, over the vertices of the entry in that direction, of the values
at the index with that entry reset to `[0]`.
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace Canon.MultiSimplex

variable {n : ℕ} (i : Fin n)

/-- Resetting the entry in a direction to `[0]`. -/
abbrev reset : MultiSimplex n ⥤ MultiSimplex n :=
  Functor.pi' fun j ↦ if j = i then (Functor.const (MultiSimplex n)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n ↦ SimplexCategory) j

theorem reset_obj_self (x : MultiSimplex n) : (reset i).obj x i = ⦋0⦌ :=
  congrArg (fun F : MultiSimplex n ⥤ SimplexCategory ↦ F.obj x) (if_pos rfl)

theorem reset_obj_of_ne {j : Fin n} (h : j ≠ i) (x : MultiSimplex n) : (reset i).obj x j = x j :=
  congrArg (fun F : MultiSimplex n ⥤ SimplexCategory ↦ F.obj x) (if_neg h)

theorem reset_map_of_ne {j : Fin n} (h : j ≠ i) {x y : MultiSimplex n} (u : x ⟶ y) :
    (reset i).map u j =
      eqToHom (reset_obj_of_ne i h x) ≫ u j ≫ eqToHom (reset_obj_of_ne i h y).symm :=
  Functor.congr_hom (if_neg h : (if j = i then (Functor.const (MultiSimplex n)).obj ⦋0⦌
    else Pi.eval (fun _ : Fin n ↦ SimplexCategory) j) = _) u

theorem reset_obj_eq_self {x : MultiSimplex n} (hx : x i = ⦋0⦌) : (reset i).obj x = x :=
  funext fun j ↦ by
    by_cases h : j = i
    · subst h
      exact (reset_obj_self _ x).trans hx.symm
    · exact reset_obj_of_ne i h x

/-- A vertex of the entry in a direction, as a map of multi-indices. -/
def vertex (x : MultiSimplex n) (a : Fin ((x i).len + 1)) : (reset i).obj x ⟶ x := fun j ↦
  if h : j = i then eqToHom ((congrArg ((reset i).obj x) h).trans (reset_obj_self i x)) ≫
    SimplexCategory.const ⦋0⦌ (x i) a ≫ eqToHom (congrArg x h.symm)
  else eqToHom (reset_obj_of_ne i h x)

theorem vertex_self (x : MultiSimplex n) (a : Fin ((x i).len + 1)) :
    vertex i x a i = eqToHom (reset_obj_self i x) ≫ SimplexCategory.const ⦋0⦌ (x i) a := by
  rw [vertex, dif_pos rfl, eqToHom_refl, Category.comp_id]

theorem vertex_of_ne {j : Fin n} (h : j ≠ i) (x : MultiSimplex n) (a : Fin ((x i).len + 1)) :
    vertex i x a j = eqToHom (reset_obj_of_ne i h x) :=
  dif_neg h

instance (x y : MultiSimplex n) : Subsingleton (x i ⟶ (reset i).obj y i) := by
  rw [reset_obj_self]
  infer_instance

/-- The vertices are natural in the multi-index. -/
theorem map_comp_vertex {x y : MultiSimplex n} (u : x ⟶ y) (a : Fin ((x i).len + 1)) :
    (reset i).map u ≫ vertex i y ((u i).toOrderHom a) = vertex i x a ≫ u := by
  funext j
  change (reset i).map u j ≫ vertex i y _ j = vertex i x a j ≫ u j
  by_cases h : j = i
  · subst h
    rw [vertex_self, vertex_self, Category.assoc, SimplexCategory.const_comp, ← Category.assoc]
    congr 1
    exact Subsingleton.elim _ _
  · rw [vertex_of_ne i h, vertex_of_ne i h, reset_map_of_ne i h, Category.assoc, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- At a multi-index vanishing in the direction the vertex is the identity. -/
theorem vertex_eq_eqToHom {x : MultiSimplex n} (hx : x i = ⦋0⦌) (a : Fin ((x i).len + 1)) :
    vertex i x a = eqToHom (reset_obj_eq_self i hx) := by
  funext j
  rw [Functor.eqToHom_proj]
  by_cases h : j = i
  · subst h
    have : Subsingleton ((reset j).obj x j ⟶ x j) := by
      rw [reset_obj_self, hx]
      infer_instance
    exact Subsingleton.elim _ _
  · exact vertex_of_ne i h x a

/-- Resetting a vertex gives the identity. -/
theorem reset_map_vertex (x : MultiSimplex n) (a : Fin ((x i).len + 1)) :
    (reset i).map (vertex i x a) = eqToHom (reset_obj_eq_self i (reset_obj_self i x)) := by
  funext j
  rw [Functor.eqToHom_proj]
  by_cases h : j = i
  · subst h
    exact Subsingleton.elim _ _
  · rw [reset_map_of_ne i h, vertex_of_ne i h, eqToHom_trans, eqToHom_trans]

end Canon.MultiSimplex

namespace Canon.vertexProducts

open MultiSimplex

variable (D : Type) [SmallCategory D] {n : ℕ} (i : Fin n)

/-- The indices vanishing in a direction. -/
abbrev Vanishing : Type :=
  ObjectProperty.FullSubcategory fun x : D × (MultiSimplex n)ᵒᵖ ↦ x.2.unop i = ⦋0⦌

/-- The inclusion of the indices vanishing in a direction. -/
abbrev incl : Vanishing D i ⥤ D × (MultiSimplex n)ᵒᵖ :=
  ObjectProperty.ι _

/-- Resetting the entry in a direction, onto the indices vanishing there. -/
abbrev retraction : D × (MultiSimplex n)ᵒᵖ ⥤ Vanishing D i :=
  ObjectProperty.lift _ ((𝟭 D).prod (reset i).op) fun x ↦ reset_obj_self i x.2.unop

/-- The map of indices given by a vertex. -/
abbrev vertexHom (x : D × (MultiSimplex n)ᵒᵖ) (a : Fin ((x.2.unop i).len + 1)) :
    x ⟶ (incl D i).obj ((retraction D i).obj x) :=
  Prod.mkHom (𝟙 x.1) (vertex i x.2.unop a).op

theorem vertexHom_naturality {x y : D × (MultiSimplex n)ᵒᵖ} (f : x ⟶ y)
    (a : Fin ((y.2.unop i).len + 1)) :
    f ≫ vertexHom D i y a = vertexHom D i x ((f.2.unop i).toOrderHom a) ≫
      (incl D i).map ((retraction D i).map f) :=
  Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Quiver.Hom.unop_inj (map_comp_vertex i f.2.unop a).symm)

variable {D i}

/-- The product over the vertices in a direction of the values at the index reset there. -/
noncomputable def obj (A : Vanishing D i ⥤ SSet.{u}) : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} where
  obj x := ∏ᶜ fun _ : Fin ((x.2.unop i).len + 1) ↦ A.obj ((retraction D i).obj x)
  map f := Pi.lift fun a ↦ Pi.π _ ((f.2.unop i).toOrderHom a) ≫ A.map ((retraction D i).map f)
  map_id x := Pi.hom_ext _ _ fun a ↦ by
    rw [Pi.lift_π, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp]
    rfl
  map_comp f g := Pi.hom_ext _ _ fun a ↦ by
    rw [Pi.lift_π, Category.assoc, Pi.lift_π, Pi.lift_π_assoc, Category.assoc,
      Functor.map_comp, Functor.map_comp]
    rfl

/-- The projection at a vertex. -/
noncomputable def proj (A : Vanishing D i ⥤ SSet.{u}) (x : D × (MultiSimplex n)ᵒᵖ)
    (a : Fin ((x.2.unop i).len + 1)) : (obj A).obj x ⟶ A.obj ((retraction D i).obj x) :=
  Pi.π (fun _ : Fin ((x.2.unop i).len + 1) ↦ A.obj ((retraction D i).obj x)) a

/-- The map into a product over the vertices with given components. -/
noncomputable def lift (A : Vanishing D i ⥤ SSet.{u}) (x : D × (MultiSimplex n)ᵒᵖ) {T : SSet.{u}}
    (c : Fin ((x.2.unop i).len + 1) → (T ⟶ A.obj ((retraction D i).obj x))) :
    T ⟶ (obj A).obj x :=
  Pi.lift c

theorem hom_ext {A : Vanishing D i ⥤ SSet.{u}} {x : D × (MultiSimplex n)ᵒᵖ} {T : SSet.{u}}
    {u v : T ⟶ (obj A).obj x} (h : ∀ a, u ≫ proj A x a = v ≫ proj A x a) : u = v :=
  Pi.hom_ext _ _ h

@[reassoc (attr := simp)]
theorem lift_proj (A : Vanishing D i ⥤ SSet.{u}) (x : D × (MultiSimplex n)ᵒᵖ) {T : SSet.{u}}
    (c : Fin ((x.2.unop i).len + 1) → (T ⟶ A.obj ((retraction D i).obj x))) (a) :
    lift A x c ≫ proj A x a = c a :=
  Pi.lift_π _ a

@[reassoc]
theorem map_proj (A : Vanishing D i ⥤ SSet.{u}) {x y : D × (MultiSimplex n)ᵒᵖ} (f : x ⟶ y)
    (a : Fin ((y.2.unop i).len + 1)) :
    (obj A).map f ≫ proj A y a =
      proj A x ((f.2.unop i).toOrderHom a) ≫ A.map ((retraction D i).map f) :=
  Pi.lift_π _ a

/-- The map of products over the vertices given by a map of diagrams. -/
noncomputable def map {A B : Vanishing D i ⥤ SSet.{u}} (p : A ⟶ B) : obj A ⟶ obj B where
  app x := lift B x fun a ↦ proj A x a ≫ p.app _
  naturality x y f := hom_ext fun a ↦ by
    rw [Category.assoc, Category.assoc, lift_proj, map_proj, map_proj_assoc, lift_proj_assoc,
      Category.assoc, p.naturality]

@[reassoc (attr := simp)]
theorem map_app_proj {A B : Vanishing D i ⥤ SSet.{u}} (p : A ⟶ B) (x : D × (MultiSimplex n)ᵒᵖ)
    (a : Fin ((x.2.unop i).len + 1)) : (map p).app x ≫ proj B x a = proj A x a ≫ p.app _ :=
  lift_proj _ _ _ a

variable (D i)

/-- The products over the vertices in a direction, as a functor. -/
noncomputable def functor :
    (Vanishing D i ⥤ SSet.{u}) ⥤ (D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) where
  obj := obj
  map := map
  map_id A := NatTrans.ext (funext fun x ↦ hom_ext fun a ↦ by simp)
  map_comp p q := NatTrans.ext (funext fun x ↦ hom_ext fun a ↦ by simp)

theorem retraction_obj_incl (k : Vanishing D i) : (retraction D i).obj ((incl D i).obj k) = k :=
  ObjectProperty.FullSubcategory.ext (Prod.ext rfl (congrArg op (reset_obj_eq_self i k.property)))

theorem incl_map_eqToHom {k l : Vanishing D i} (h : k = l) :
    (incl D i).map (eqToHom h) = eqToHom (congrArg (fun k ↦ k.obj) h) := by
  subst h
  rfl

theorem mkHom_eq_eqToHom {x y : D × (MultiSimplex n)ᵒᵖ} (h : x = y) :
    (eqToHom h : x ⟶ y) = Prod.mkHom (eqToHom (congrArg Prod.fst h))
      (eqToHom (congrArg Prod.snd h)) := by
  subst h
  rfl

/-- At an index vanishing in the direction the vertex is the identity. -/
theorem vertexHom_incl (k : Vanishing D i) (a : Fin ((k.obj.2.unop i).len + 1)) :
    vertexHom D i k.obj a = (incl D i).map (eqToHom (retraction_obj_incl D i k).symm) := by
  rw [incl_map_eqToHom, mkHom_eq_eqToHom D]
  refine Prod.ext rfl ?_
  change (vertex i k.obj.2.unop a).op = _
  rw [vertex_eq_eqToHom i k.property, eqToHom_op]

/-- Resetting a vertex gives the identity. -/
theorem retraction_map_vertexHom (x : D × (MultiSimplex n)ᵒᵖ)
    (a : Fin ((x.2.unop i).len + 1)) :
    (retraction D i).map (vertexHom D i x a) =
      eqToHom (retraction_obj_incl D i ((retraction D i).obj x)).symm := by
  apply (incl D i).map_injective
  rw [incl_map_eqToHom, mkHom_eq_eqToHom D]
  refine Prod.ext rfl ?_
  change ((reset i).map (vertex i x.2.unop a)).op = _
  rw [reset_map_vertex, eqToHom_op]

instance (k : Vanishing D i) : Subsingleton (Fin ((k.obj.2.unop i).len + 1)) := by
  rw [k.property]
  exact inferInstanceAs (Subsingleton (Fin 1))

/-- The retraction is the identity on indices vanishing in the direction. -/
theorem retraction_map_incl {k l : Vanishing D i} (g : k ⟶ l) :
    (retraction D i).map ((incl D i).map g) =
      eqToHom (retraction_obj_incl D i k) ≫ g ≫ eqToHom (retraction_obj_incl D i l).symm := by
  have h : (incl D i).map g ≫ vertexHom D i l.obj 0 = vertexHom D i k.obj _ ≫
      (incl D i).map ((retraction D i).map ((incl D i).map g)) :=
    vertexHom_naturality D i ((incl D i).map g) 0
  rw [vertexHom_incl D i l, vertexHom_incl D i k, ← Functor.map_comp, ← Functor.map_comp] at h
  rw [(incl D i).map_injective h, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The unit: a value goes to the values at the index reset at each vertex. -/
noncomputable def unit (X : D × (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) : X ⟶ obj (incl D i ⋙ X) where
  app x := lift _ x fun a ↦ X.map (vertexHom D i x a)
  naturality x y f := hom_ext fun a ↦ by
    rw [Category.assoc, Category.assoc, lift_proj, map_proj, lift_proj_assoc, ← X.map_comp,
      vertexHom_naturality D i f a, X.map_comp]
    rfl

/-- The counit: the component at the only vertex. -/
noncomputable def counit (A : Vanishing D i ⥤ SSet.{u}) : incl D i ⋙ obj A ⟶ A where
  app k := proj A k.obj 0 ≫ A.map (eqToHom (retraction_obj_incl D i k))
  naturality k l g := by
    change (obj A).map ((incl D i).map g) ≫ proj A l.obj 0 ≫ _ = (proj A k.obj 0 ≫ _) ≫ A.map g
    refine (map_proj_assoc A ((incl D i).map g) 0 _).trans ?_
    rw [Category.assoc, ← A.map_comp, ← A.map_comp, retraction_map_incl, Category.assoc,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact congrArg (fun a ↦ proj A k.obj a ≫ _) (Subsingleton.elim _ _)

/-- Restriction to the indices vanishing in a direction is left adjoint to the products over the
vertices. -/
noncomputable def adjunction :
    (Functor.whiskeringLeft (Vanishing D i) (D × (MultiSimplex n)ᵒᵖ) SSet.{u}).obj (incl D i) ⊣
      functor D i :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := unit D i
          naturality := fun X Y g ↦ NatTrans.ext (funext fun x ↦ hom_ext fun a ↦ by
            change (g.app x ≫ lift _ x _) ≫ proj _ x a = (lift _ x _ ≫ (map _).app x) ≫ proj _ x a
            rw [Category.assoc, Category.assoc, lift_proj, map_app_proj, lift_proj_assoc]
            exact (g.naturality _).symm) }
      counit :=
        { app := counit D i
          naturality := fun A B g ↦ NatTrans.ext (funext fun k ↦ by
            change (map g).app k.obj ≫ proj B k.obj 0 ≫ _ = (proj A k.obj 0 ≫ _) ≫ g.app k
            rw [map_app_proj_assoc, Category.assoc, g.naturality]) }
      left_triangle := by
        refine NatTrans.ext (funext fun X ↦ NatTrans.ext (funext fun k ↦ ?_))
        change (unit D i X).app k.obj ≫ 𝟙 _ ≫ (counit D i (incl D i ⋙ X)).app k = 𝟙 (X.obj k.obj)
        rw [Category.id_comp]
        change lift (incl D i ⋙ X) k.obj (fun a ↦ X.map (vertexHom D i k.obj a)) ≫
          proj (incl D i ⋙ X) k.obj 0 ≫
            X.map ((incl D i).map (eqToHom (retraction_obj_incl D i k))) = _
        rw [lift_proj_assoc, vertexHom_incl, ← X.map_comp, ← Functor.map_comp, eqToHom_trans,
          eqToHom_refl, CategoryTheory.Functor.map_id]
        exact X.map_id _
      right_triangle := by
        refine NatTrans.ext (funext fun A ↦ NatTrans.ext (funext fun x ↦ hom_ext fun a ↦ ?_))
        change ((unit D i (obj A)).app x ≫ 𝟙 _ ≫ (map (counit D i A)).app x) ≫ proj A x a =
          𝟙 _ ≫ proj A x a
        rw [Category.id_comp, Category.assoc, map_app_proj]
        change lift _ x _ ≫ proj _ x a ≫ _ = _
        rw [lift_proj_assoc]
        change (obj A).map (vertexHom D i x a) ≫ proj A ((retraction D i).obj x).obj 0 ≫ _ = _
        refine (map_proj_assoc A (vertexHom D i x a) 0 _).trans ?_
        rw [← A.map_comp, retraction_map_vertexHom, eqToHom_trans, eqToHom_refl,
          CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        refine congrArg (proj A x) ?_
        change (vertex i x.2.unop a i).toOrderHom 0 = a
        rw [vertex_self]
        rfl }

end Canon.vertexProducts
