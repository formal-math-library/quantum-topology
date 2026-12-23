import Canon.Lemmas.ComparisonTheorems.TCPresentation.DiagramTransport

/-!
# Diagrams of categories from push-forwards

Let a category be given at every vertex of a bisimplicial set, and let it be said, for every edge in
the first direction, when an object at its end is a push-forward of an object at its start.  If
push-forwards exist, if maps between two objects induce maps between their push-forwards,
functorially and also along the edges in the second direction, and if the push-forwards along the
edges of a triangle can be chosen to fit together, then a choice of push-forwards gives a functor
for every edge, and the functors form a coherent diagram of categories.  Nothing has to be said
about the isomorphisms of the triangles: they are determined.

## Main definitions

* `TensorCat.PushData Z`: categories at the vertices of `Z` with their push-forwards.
* `TensorCat.PushData.Cleavage`: a choice of push-forwards.
* `TensorCat.PushData.Cleavage.diagram`: the diagram of categories.
* `TensorCat.PushData.Cleavage.cell`: the transformations between its functors.

## Main results

* `TensorCat.PushData.Cleavage.isCoherent`: the diagram is normal and coherent.
-/

universe a p v u

open CategoryTheory Simplicial SSet Opposite ComparisonTheorems.TCPresentation

namespace TensorCat

section Cells

/-- The simplicial set of the simplices of a bisimplicial set that are vertices in the second
direction. -/
abbrev base (Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}) : SSet.{a} :=
  Z ⋙ (evaluation SimplexCategoryᵒᵖ (Type a)).obj (op ⦋0⦌)

/-- Two simplicial operators act as their composite. -/
theorem map_map_of_eq {X : SSet.{a}} {l m n : SimplexCategory} {f : l ⟶ m} {g : m ⟶ n} {h : l ⟶ n}
    (e : f ≫ g = h) (s : X.obj (op n)) : X.map f.op (X.map g.op s) = X.map h.op s := by
  rw [← e, op_comp, Functor.map_comp_apply]

/-- The objects of a bisimplicial set are discrete in the second direction: simplices are determined
by their first vertices. -/
def HasDiscreteObjects (Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}) : Prop :=
  ∀ l : SimplexCategory, Function.Injective
    ((Z.obj (op ⦋0⦌)).map (SimplexCategory.const ⦋0⦌ l 0).op)

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}}

/-- Simplices over the objects are equal when their second faces are. -/
theorem HasDiscreteObjects.eq_of_δ_eq (hZ : HasDiscreteObjects Z) {k : ℕ}
    {x y : (Z.obj (op ⦋0⦌)) _⦋k + 1⦌}
    (h : (Z.obj (op ⦋0⦌)).δ 1 x = (Z.obj (op ⦋0⦌)).δ 1 y) : x = y := by
  have e : SimplexCategory.const ⦋0⦌ ⦋k⦌ 0 ≫ SimplexCategory.δ 1 =
      SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0 := SimplexCategory.Hom.ext_zero_left _ _
  exact hZ _ ((map_map_of_eq e x).symm.trans ((congrArg _ h).trans (map_map_of_eq e y)))

/-- An edge over the objects is degenerate. -/
theorem HasDiscreteObjects.edge_eq (hZ : HasDiscreteObjects Z) {x y : (Z.obj (op ⦋0⦌)) _⦋0⦌}
    (e : Edge x y) : e.edge = (Z.obj (op ⦋0⦌)).σ 0 x :=
  hZ.eq_of_δ_eq (e.src_eq.trans (Edge.id x).src_eq.symm)

variable {x y z : (base Z) _⦋0⦌}

/-- The edges in the second direction between two parallel edges in the first direction. -/
abbrev Cell (e e' : Edge x y) : Type a :=
  Edge (X := Z.obj (op ⦋1⦌)) e.edge e'.edge

variable {e e' : Edge x y} {f f' : Edge y z} {g g' : Edge x z}

/-- The edges in the second direction between two triangles in the first direction. -/
abbrev Prism (t : Edge.CompStruct e f g) (t' : Edge.CompStruct e' f' g') : Type a :=
  Edge (X := Z.obj (op ⦋2⦌)) t.simplex t'.simplex

variable {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'}

/-- The face of a prism over the first edge of the triangles. -/
def Prism.first (T : Prism t t') : Cell e e' :=
  (T.map (Z.map (SimplexCategory.δ 2).op)).ofEq t.d₂ t'.d₂

/-- The face of a prism over the second edge of the triangles. -/
def Prism.second (T : Prism t t') : Cell f f' :=
  (T.map (Z.map (SimplexCategory.δ 0).op)).ofEq t.d₀ t'.d₀

/-- The face of a prism over the third edge of the triangles. -/
def Prism.third (T : Prism t t') : Cell g g' :=
  (T.map (Z.map (SimplexCategory.δ 1).op)).ofEq t.d₁ t'.d₁

/-- An operator in the first direction sends the degenerate edge of a simplex to that of its
image. -/
theorem map_id_ofEq {m n : SimplexCategory} (θ : m ⟶ n) (s : (Z.obj (op n)) _⦋0⦌)
    {s' : (Z.obj (op m)) _⦋0⦌} (h : (Z.map θ.op).app _ s = s') :
    ((Edge.id s).map (Z.map θ.op)).ofEq h h = .id s' := by
  subst h
  exact Edge.ext (congrArg Edge.edge (Edge.map_id s (Z.map θ.op)))

variable (t) in
/-- The faces of a degenerate prism are degenerate. -/
@[simp]
theorem Prism.first_id : Prism.first (.id t.simplex : Prism t t) = .id e.edge :=
  map_id_ofEq _ _ t.d₂

variable (t) in
/-- The faces of a degenerate prism are degenerate. -/
@[simp]
theorem Prism.second_id : Prism.second (.id t.simplex : Prism t t) = .id f.edge :=
  map_id_ofEq _ _ t.d₀

variable (t) in
/-- The faces of a degenerate prism are degenerate. -/
@[simp]
theorem Prism.third_id : Prism.third (.id t.simplex : Prism t t) = .id g.edge :=
  map_id_ofEq _ _ t.d₁

end Cells

set_option linter.checkUnivs false in
/-- Categories at the vertices of a bisimplicial set `Z` with push-forwards of their objects along
the edges of `Z` in the first direction. -/
structure PushData (Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}) where
  /-- The category at a vertex. -/
  obj (x : (base Z) _⦋0⦌) : Type u
  /-- The category structure. -/
  [category (x : (base Z) _⦋0⦌) : Category.{v} (obj x)]
  /-- The ways in which an object is a push-forward of another one. -/
  push {x y : (base Z) _⦋0⦌} (e : Edge x y) (X : obj x) (Y : obj y) : Type p
  /-- The map between push-forwards that a map induces. -/
  map {x y : (base Z) _⦋0⦌} {e e' : Edge x y} {X X' : obj x} {Y Y' : obj y} (s : Cell e e')
    (α : push e X Y) (β : push e' X' Y') (f : X ⟶ X') : Y ⟶ Y'
  /-- Identities induce identities. -/
  map_id {x y : (base Z) _⦋0⦌} {e : Edge x y} {X : obj x} {Y : obj y} (α : push e X Y) :
    map (.id e.edge) α α (𝟙 X) = 𝟙 Y
  /-- Composites induce composites. -/
  map_comp {x y : (base Z) _⦋0⦌} {e e' e'' : Edge x y} {X X' X'' : obj x} {Y Y' Y'' : obj y}
    {s : Cell e e'} {s' : Cell e' e''} {s'' : Cell e e''} (T : Edge.CompStruct s s' s'')
    (α : push e X Y) (β : push e' X' Y') (γ : push e'' X'' Y'') (f : X ⟶ X') (f' : X' ⟶ X'') :
    map s α β f ≫ map s' β γ f' = map s'' α γ (f ≫ f')
  /-- An object is a push-forward of itself along a degenerate edge. -/
  pushId (x : (base Z) _⦋0⦌) (X : obj x) : push (.id x) X X
  /-- Along a degenerate edge a map induces itself. -/
  map_pushId {x : (base Z) _⦋0⦌} {X X' : obj x} (f : X ⟶ X') :
    map (.id _) (pushId x X) (pushId x X') f = f
  /-- The push-forwards along the edges of a triangle that fit together. -/
  triangle {x y z : (base Z) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} {A : obj x}
    {B : obj y} {C : obj z} (t : Edge.CompStruct e f g) (α : push e A B) (β : push f B C)
    (γ : push g A C) : Prop
  /-- On such push-forwards, the map that a map induces is induced in two steps. -/
  triangle_map {x y z : (base Z) _⦋0⦌} {e e' : Edge x y} {f f' : Edge y z} {g g' : Edge x z}
    {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'} {A A' : obj x} {B B' : obj y}
    {C C' : obj z} {α : push e A B} {β : push f B C} {γ : push g A C} {α' : push e' A' B'}
    {β' : push f' B' C'} {γ' : push g' A' C'} (T : Prism t t') (h : triangle t α β γ)
    (h' : triangle t' α' β' γ') (φ : A ⟶ A') :
    map T.second β β' (map T.first α α' φ) = map T.third γ γ' φ
  /-- Along a triangle that is degenerate at its first edge an object has one push-forward. -/
  triangle_idComp {x y : (base Z) _⦋0⦌} {e : Edge x y} {X : obj x} {Y : obj y} (α : push e X Y) :
    triangle (.idComp e) (pushId x X) α α
  /-- Along a triangle that is degenerate at its second edge an object has one push-forward. -/
  triangle_compId {x y : (base Z) _⦋0⦌} {e : Edge x y} {X : obj x} {Y : obj y} (α : push e X Y) :
    triangle (.compId e) α (pushId y Y) α
  /-- Over the faces of a tetrahedron there are push-forwards of every object that fit together. -/
  exists_tetrahedron {a b c d : (base Z) _⦋0⦌} {ab : Edge a b} {bc : Edge b c} {cd : Edge c d}
    {ac : Edge a c} {bd : Edge b d} {ad : Edge a d} (t₀ : Edge.CompStruct bc cd bd)
    (t₁ : Edge.CompStruct ac cd ad) (t₂ : Edge.CompStruct ab bd ad) (t₃ : Edge.CompStruct ab bc ac)
    (s : (base Z) _⦋3⦌) (_ : (base Z).δ 0 s = t₀.simplex) (_ : (base Z).δ 1 s = t₁.simplex)
    (_ : (base Z).δ 2 s = t₂.simplex) (_ : (base Z).δ 3 s = t₃.simplex) (X : obj a) :
    ∃ (B : obj b) (C : obj c) (D : obj d) (α : push ab X B) (β : push bc B C) (γ : push cd C D)
      (α' : push ac X C) (β' : push bd B D) (δ : push ad X D),
      triangle t₃ α β α' ∧ triangle t₀ β γ β' ∧ triangle t₂ α β' δ ∧ triangle t₁ α' γ δ

namespace PushData

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{a}} (P : PushData.{a, p, v, u} Z)

instance (x : (base Z) _⦋0⦌) : Category.{v} (P.obj x) :=
  P.category x

section

variable {x y : (base Z) _⦋0⦌} {e e' e'' : Edge x y} {X X' X'' : P.obj x} {Y Y' Y'' : P.obj y}

/-- Maps between push-forwards along an edge are composed with maps along an edge in the second
direction. -/
@[reassoc (attr := simp)]
theorem id_map_comp (s : Cell e e') (α : P.push e X Y) (β : P.push e X' Y') (γ : P.push e' X'' Y'')
    (f : X ⟶ X') (f' : X' ⟶ X'') :
    P.map (.id _) α β f ≫ P.map s β γ f' = P.map s α γ (f ≫ f') :=
  P.map_comp (.idComp s) α β γ f f'

/-- Maps along an edge in the second direction are composed with maps between push-forwards along
an edge. -/
@[reassoc (attr := simp)]
theorem map_comp_id (s : Cell e e') (α : P.push e X Y) (β : P.push e' X' Y')
    (γ : P.push e' X'' Y'') (f : X ⟶ X') (f' : X' ⟶ X'') :
    P.map s α β f ≫ P.map (.id _) β γ f' = P.map s α γ (f ≫ f') :=
  P.map_comp (.compId s) α β γ f f'

/-- An isomorphism induces an isomorphism of push-forwards. -/
theorem isIso_map (α : P.push e X Y) (β : P.push e X' Y') (f : X ⟶ X') [IsIso f] :
    IsIso (P.map (.id _) α β f) :=
  ⟨P.map (.id _) β α (inv f), by rw [P.id_map_comp, IsIso.hom_inv_id, P.map_id],
    by rw [P.id_map_comp, IsIso.inv_hom_id, P.map_id]⟩

end

/-- Over the edges of a triangle there are push-forwards of every object that fit together. -/
theorem exists_triangle {x y z : (base Z) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
    (t : Edge.CompStruct e f g) (X : P.obj x) :
    ∃ (Y : P.obj y) (Z : P.obj z) (α : P.push e X Y) (β : P.push f Y Z) (γ : P.push g X Z),
      P.triangle t α β γ := by
  obtain ⟨B, C, D, α, β, γ, α', β', δ, -, -, -, h⟩ := P.exists_tetrahedron t t (.idComp g)
    (.idComp e) ((base Z).σ 0 t.simplex) ((base Z).δ_comp_σ_self_apply 0 _)
    ((base Z).δ_comp_σ_succ_apply 0 _)
    (((base Z).δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
      (congrArg ((base Z).σ 0) t.d₁))
    (((base Z).δ_comp_σ_of_gt_apply (i := 2) (j := 0) (by decide) _).trans
      (congrArg ((base Z).σ 0) t.d₂)) X
  exact ⟨C, D, α', γ, δ, h⟩

/-- A choice of push-forwards, which along degenerate edges are the objects themselves. -/
structure Cleavage where
  /-- The chosen push-forward. -/
  obj {x y : (base Z) _⦋0⦌} (e : Edge x y) (X : P.obj x) : P.obj y
  /-- The way in which it is a push-forward. -/
  push {x y : (base Z) _⦋0⦌} (e : Edge x y) (X : P.obj x) : P.push e X (obj e X)
  /-- Along degenerate edges an object is its own push-forward. -/
  obj_id (x : (base Z) _⦋0⦌) (X : P.obj x) : obj (.id x) X = X
  /-- It is so in the given way. -/
  push_id (x : (base Z) _⦋0⦌) (X : P.obj x) : HEq (push (.id x) X) (P.pushId x X)

/-- Push-forwards can be chosen. -/
theorem nonempty_cleavage : Nonempty P.Cleavage := by
  have h {x y : (base Z) _⦋0⦌} (e : Edge x y) (X : P.obj x) : ∃ s : Σ Y, P.push e X Y,
      x = y → e ≍ Edge.id (X := base Z) x → s ≍ (⟨X, P.pushId x X⟩ : Σ Y, P.push (.id x) X Y) := by
    by_cases h : x = y ∧ e ≍ Edge.id (X := base Z) x
    · obtain ⟨rfl, ⟨⟩⟩ := h
      exact ⟨_, fun _ _ => .rfl⟩
    · obtain ⟨Y, -, α, -⟩ := P.exists_triangle (.compId e) X
      exact ⟨⟨Y, α⟩, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose s hs using @h
  have hs' (x : (base Z) _⦋0⦌) (X : P.obj x) := Sigma.ext_iff.mp (eq_of_heq (hs (.id x) X rfl .rfl))
  exact ⟨fun e X => (s e X).1, fun e X => (s e X).2, fun x X => (hs' x X).1, fun x X => (hs' x X).2⟩

namespace Cleavage

variable {P} (c : P.Cleavage)

/-- The functor of an edge. -/
abbrev functor {x y : (base Z) _⦋0⦌} (e : Edge x y) : P.obj x ⥤ P.obj y where
  obj := c.obj e
  map f := P.map (.id _) (c.push e _) (c.push e _) f
  map_id _ := P.map_id _

section

variable {x y z : (base Z) _⦋0⦌} {e e' : Edge x y} {f f' : Edge y z} {g g' : Edge x z}

/-- The map from the push-forward in two steps to the push-forward along a triangle. -/
noncomputable def compHom (t : Edge.CompStruct e f g) (X : P.obj x) :
    c.obj f (c.obj e X) ⟶ c.obj g X :=
  let T := P.exists_triangle t X
  P.map (.id _) (c.push f _) T.choose_spec.choose_spec.choose_spec.choose
      (P.map (.id _) (c.push e X) T.choose_spec.choose_spec.choose (𝟙 X)) ≫
    P.map (.id _) T.choose_spec.choose_spec.choose_spec.choose_spec.choose (c.push g X) (𝟙 X)

/-- The map between the push-forwards along the third edges of two triangles that a map induces is
induced in two steps. -/
theorem compHom_map_prism {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'}
    (S : Prism t t') {X A : P.obj x} {B : P.obj y} {C : P.obj z} {α : P.push e' A B}
    {β : P.push f' B C} {γ : P.push g' A C} (T : P.triangle t' α β γ) (φ : X ⟶ A) :
    c.compHom t X ≫ P.map S.third (c.push g X) γ φ =
      P.map S.second (c.push f _) β (P.map S.first (c.push e X) α φ) := by
  have h₀ := (P.exists_triangle t X).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  rw [compHom, Category.assoc, P.id_map_comp, Category.id_comp, ← P.triangle_map S h₀ T,
    P.id_map_comp, P.id_map_comp, Category.id_comp]

/-- The map between the push-forwards along the third edge of a triangle that a map induces is
induced in two steps. -/
@[reassoc]
theorem compHom_map {t : Edge.CompStruct e f g} {X A : P.obj x} {B : P.obj y} {C : P.obj z}
    {α : P.push e A B} {β : P.push f B C} {γ : P.push g A C} (T : P.triangle t α β γ) (φ : X ⟶ A) :
    c.compHom t X ≫ P.map (.id _) (c.push g X) γ φ =
      P.map (.id _) (c.push f _) β (P.map (.id _) (c.push e X) α φ) := by
  simpa using c.compHom_map_prism (.id t.simplex : Prism t t) T φ

/-- Maps to a chosen push-forward are equal when their composites with the map to another one
are. -/
theorem hom_ext {X : P.obj x} {W Y : P.obj y} (α : P.push e X Y) {f f' : W ⟶ c.obj e X}
    (h : f ≫ P.map (.id _) (c.push e X) α (𝟙 X) = f' ≫ P.map (.id _) (c.push e X) α (𝟙 X)) :
    f = f' :=
  have := P.isIso_map (c.push e X) α (𝟙 X)
  (cancel_mono _).mp h

instance (t : Edge.CompStruct e f g) (X : P.obj x) : IsIso (c.compHom t X) := by
  obtain ⟨Y, Z, α, β, γ, T⟩ := P.exists_triangle t X
  have h := c.compHom_map T (𝟙 X)
  have := P.isIso_map (c.push e X) α (𝟙 X)
  have := P.isIso_map (c.push g X) γ (𝟙 X)
  have := P.isIso_map (c.push f _) β (P.map (.id _) (c.push e X) α (𝟙 X))
  rw [← h] at this
  exact IsIso.of_isIso_comp_right _ (P.map (.id _) (c.push g X) γ (𝟙 X))

/-- The functors along the edges of a triangle fit together. -/
noncomputable abbrev compIso (t : Edge.CompStruct e f g) :
    c.functor e ⋙ c.functor f ≅ c.functor g :=
  NatIso.ofComponents (fun X => asIso (c.compHom t X)) fun {X X'} φ => by
    obtain ⟨Y, Z, α, β, γ, T⟩ := P.exists_triangle t X'
    refine c.hom_ext γ ?_
    simp only [Functor.comp_map, asIso_hom, Category.assoc]
    rw [c.compHom_map T, P.id_map_comp, P.id_map_comp, P.id_map_comp, c.compHom_map T]

end

/-- The diagram of categories of a choice of push-forwards. -/
noncomputable abbrev diagram : CatDiagram (base Z) where
  obj := P.obj
  map := c.functor
  comp := c.compIso

/-- The transformation between the functors of two parallel edges that an edge in the second
direction gives. -/
abbrev cell {x y : (base Z) _⦋0⦌} {e e' : Edge x y} (s : Cell e e') :
    c.functor e ⟶ c.functor e' where
  app X := P.map s (c.push e X) (c.push e' X) (𝟙 X)
  naturality _ _ _ := by simp

/-- The transformation of a degenerate edge is the identity. -/
theorem cell_id {x y : (base Z) _⦋0⦌} (e : Edge x y) : c.cell (.id e.edge) = 𝟙 (c.functor e) :=
  NatTrans.ext (funext fun _ => P.map_id _)

/-- The transformations of the edges of a triangle in the second direction compose. -/
theorem cell_comp {x y : (base Z) _⦋0⦌} {e e' e'' : Edge x y} {s : Cell e e'} {s' : Cell e' e''}
    {s'' : Cell e e''} (T : Edge.CompStruct s s' s'') : c.cell s ≫ c.cell s' = c.cell s'' :=
  NatTrans.ext (funext fun X => by
    rw [NatTrans.comp_app, P.map_comp T, Category.comp_id])

/-- The isomorphisms of the triangles are compatible with the transformations. -/
theorem comp_cell {x y z : (base Z) _⦋0⦌} {e e' : Edge x y} {f f' : Edge y z} {g g' : Edge x z}
    {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'} (T : Prism t t') (X : P.obj x) :
    (c.functor f).map ((c.cell T.first).app X) ≫ (c.cell T.second).app (c.obj e' X) ≫
        (c.compIso t').hom.app X =
      (c.compIso t).hom.app X ≫ (c.cell T.third).app X := by
  obtain ⟨Y, Z, α, β, γ, h⟩ := P.exists_triangle t' X
  refine c.hom_ext γ ?_
  simp only [Category.assoc, NatIso.ofComponents_hom_app, asIso_hom]
  rw [c.compHom_map h, P.map_comp_id, P.map_comp_id, P.id_map_comp, Category.id_comp,
    c.compHom_map_prism T h, P.map_comp_id, Category.id_comp]

/-- Along a degenerate edge a map induces itself, up to the identifications of its ends. -/
theorem map_push_id {x : (base Z) _⦋0⦌} {X X' : P.obj x} (f : X ⟶ X') :
    P.map (.id _) (c.push (.id x) X) (c.push (.id x) X') f =
      eqToHom (c.obj_id x X) ≫ f ≫ eqToHom (c.obj_id x X').symm := by
  have key : ∀ {Y Y' : P.obj x} (h : Y = X) (h' : Y' = X') {α : P.push (.id x) X Y}
      {β : P.push (.id x) X' Y'}, HEq α (P.pushId x X) → HEq β (P.pushId x X') →
        P.map (.id _) α β f = eqToHom h ≫ f ≫ eqToHom h'.symm := by
    rintro _ _ rfl rfl _ _ ⟨⟩ ⟨⟩
    exact (P.map_pushId f).trans (by simp)
  exact key _ (c.obj_id x X') (c.push_id x X) (c.push_id x X')

/-- The map to the push-forward along a degenerate edge. -/
theorem map_push_pushId {x : (base Z) _⦋0⦌} (X : P.obj x) :
    P.map (.id _) (c.push (.id x) X) (P.pushId x X) (𝟙 X) = eqToHom (c.obj_id x X) := by
  have key : ∀ {Y : P.obj x} (h : Y = X) {α : P.push (.id x) X Y}, HEq α (P.pushId x X) →
      P.map (.id _) α (P.pushId x X) (𝟙 X) = eqToHom h := by
    rintro _ rfl _ ⟨⟩
    exact P.map_pushId _
  exact key _ (c.push_id x X)

/-- Equal objects have equal push-forwards. -/
theorem map_eqToHom {x y : (base Z) _⦋0⦌} (e : Edge x y) {X X' : P.obj x} (h : X = X') :
    P.map (.id _) (c.push e X) (c.push e X') (eqToHom h) = eqToHom (congrArg (c.obj e) h) := by
  subst h
  exact P.map_id _

/-- The diagram of categories is normal and coherent. -/
theorem isCoherent : c.diagram.IsCoherent where
  map_id x := CategoryTheory.Functor.ext (c.obj_id x) fun X X' f => c.map_push_id f
  comp_idComp {x y} e X := by
    refine c.hom_ext (c.push e X) ?_
    change c.compHom (.idComp e) X ≫ _ = _
    rw [c.compHom_map (P.triangle_idComp (c.push e X)) (𝟙 X), map_push_pushId, map_eqToHom,
      P.map_id, Category.comp_id]
  comp_compId {x y} e X := by
    refine c.hom_ext (c.push e X) ?_
    change c.compHom (.compId e) X ≫ _ = _
    rw [c.compHom_map (P.triangle_compId (c.push e X)) (𝟙 X), P.map_id, map_push_pushId,
      Category.comp_id]
  comp_assoc {a b c' d ab bc cd ac bd ad} t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ X := by
    obtain ⟨B, C, D, α, β, γ, α', β', δ, T₃, T₀, T₂, T₁⟩ :=
      P.exists_tetrahedron t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ X
    refine c.hom_ext δ ?_
    change (P.map _ _ _ (c.compHom t₃ X) ≫ c.compHom t₁ X) ≫ _ =
      (c.compHom t₀ (c.obj ab X) ≫ c.compHom t₂ X) ≫ _
    rw [Category.assoc, Category.assoc, c.compHom_map T₁, c.compHom_map T₂, c.compHom_map T₀,
      P.id_map_comp, c.compHom_map T₃]
    rfl

end Cleavage

end PushData

end TensorCat
