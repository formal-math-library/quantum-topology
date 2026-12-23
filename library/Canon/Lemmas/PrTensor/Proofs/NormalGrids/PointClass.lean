import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram

/-!
# Strings of grids with given vertices

A class of points in a diagram of categories of strings of grids gives the full subdiagram of the
strings all of whose vertices are in it.

## Main definitions and results

* `BraidedDualizability.BrTensModel.GridPointClass`: classes of points.
* `BraidedDualizability.BrTensModel.GridPointClass.diagram`: the subdiagram of the strings between
  them.
* `BraidedDualizability.BrTensModel.GridPointClass.isInvertibleString_iff`: if every string is
  isomorphic to one between points in the class, the invertible edges are the same.
-/

universe w

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open GridDiagram Universe

/-- The index of a diagram of strings of grids: a finite pointed set, the two lengths of grids and
the length of strings. -/
abbrev GridIndex : Type :=
  Canon.SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ

/-- A class of points in a diagram of categories of strings of grids, preserved by restriction in
the other directions. -/
structure GridPointClass (G : GridDiagram.{w}) where
  /-- The points in the class. -/
  mem : ∀ {γ a q}, G.obj (γ, a, q, op ⦋0⦌) → Prop
  /-- Their restrictions are in the class. -/
  map_mem : ∀ {γ γ' a a' q q'} (f : γ ⟶ γ') (g : a ⟶ a') (h : q ⟶ q')
    {x : G.obj (γ, a, q, op ⦋0⦌)}, mem x →
      mem ((G.map (X := (γ, a, q, op ⦋0⦌)) (Y := (γ', a', q', op ⦋0⦌))
        (f, g, h, 𝟙 _)).toFunctor.obj x)

namespace GridPointClass

variable {G : GridDiagram.{w}} (N : GridPointClass G)

/-- A vertex of a string. -/
abbrev vertex {X : GridIndex} (i : X.2.2.2 ⟶ op ⦋0⦌) (x : G.obj X) :
    G.obj (X.1, X.2.1, X.2.2.1, op ⦋0⦌) :=
  (G.map (X := X) (Y := (X.1, X.2.1, X.2.2.1, op ⦋0⦌)) (𝟙 _, 𝟙 _, 𝟙 _, i)).toFunctor.obj x

omit N in
/-- Restricting a string twice is restricting it along the composite. -/
theorem map_map_obj {X Y Z : GridIndex} (f : X ⟶ Y) (g : Y ⟶ Z) (x : G.obj X) :
    (G.map g).toFunctor.obj ((G.map f).toFunctor.obj x) = (G.map (f ≫ g)).toFunctor.obj x :=
  (Functor.congr_obj (congrArg Cat.Hom.toFunctor (G.map_comp f g)) x).symm

/-- A string is *between* points of a class if all its vertices are in the class. -/
def Between {X : GridIndex} (x : G.obj X) : Prop :=
  ∀ i : X.2.2.2 ⟶ op ⦋0⦌, N.mem (vertex i x)

variable {N}

/-- Restrictions of strings between points of the class are so too. -/
theorem Between.map {X Y : GridIndex} (f : X ⟶ Y) {x : G.obj X} (hx : N.Between x) :
    N.Between ((G.map f).toFunctor.obj x) := fun i ↦ by
  have h := N.map_mem f.1 f.2.1 f.2.2.1 (hx (f.2.2.2 ≫ i))
  rw [vertex, map_map_obj] at h ⊢
  convert h using 4
  all_goals exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

/-- A point in the class is a string between such points. -/
theorem between_of_mem {m a q : ℕ} {x : G.cat m a q 0} (h : N.mem x) : N.Between x := by
  intro i
  obtain rfl : i = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact (congrArg N.mem (Functor.congr_obj (congrArg Cat.Hom.toFunctor
    (G.map_id (Canon.SegalGamma.mk m, op ⦋a⦌, op ⦋q⦌, op ⦋0⦌))) x)).mpr h

/-- A string is between points of the class when two restrictions that cover its vertices are. -/
theorem between_of_cover {m a q b b₁ b₂ : ℕ} (g₁ : (⦋b₁⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (g₂ : (⦋b₂⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (hg : ∀ p, (∃ r, g₁.toOrderHom r = p) ∨ ∃ r, g₂.toOrderHom r = p) {x : G.cat m a q b}
    (h₁ : N.Between ((G.restrS m a q g₁).obj x)) (h₂ : N.Between ((G.restrS m a q g₂).obj x)) :
    N.Between x := fun i ↦ by
  have key : ∀ {b' : ℕ} (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
      (_ : N.Between ((G.restrS m a q g).obj x)) (r : Fin (b' + 1)),
      g.toOrderHom r = i.unop.toOrderHom 0 → N.mem (vertex i x) := fun {b'} g h r hr ↦ by
    have hi : i = g.op ≫ (SimplexCategory.const ⦋0⦌ ⦋b'⦌ r).op := by
      refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun p ↦ ?_)))
      obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hr.symm
    have := h (SimplexCategory.const ⦋0⦌ ⦋b'⦌ r).op
    rw [vertex, map_map_obj] at this
    rw [hi, vertex]
    convert this using 4
    exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) rfl))
  rcases hg (i.unop.toOrderHom 0) with ⟨r, hr⟩ | ⟨r, hr⟩
  exacts [key g₁ h₁ r hr, key g₂ h₂ r hr]

/-- An edge is between points of the class when its two ends are in it. -/
theorem between_of_ends {m a q : ℕ} {x : G.cat m a q 1}
    (h₁ : N.Between ((G.restrS m a q (SimplexCategory.δ 1)).obj x))
    (h₀ : N.Between ((G.restrS m a q (SimplexCategory.δ 0)).obj x)) : N.Between x :=
  between_of_cover _ _ (fun p ↦ by fin_cases p; exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩]) h₁ h₀

/-- A triangle is between points of the class when its two outer faces are. -/
theorem between_of_triangle {m a q : ℕ} {x : G.cat m a q 2}
    (h₂ : N.Between ((G.restrS m a q (SimplexCategory.δ 2)).obj x))
    (h₀ : N.Between ((G.restrS m a q (SimplexCategory.δ 0)).obj x)) : N.Between x :=
  between_of_cover _ _ (fun p ↦ by
    fin_cases p
    exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr ⟨1, rfl⟩]) h₂ h₀

variable (N)

/-- The strings between the points of a class, with all morphisms between them. -/
def Str (X : GridIndex) : Type w :=
  { x : G.obj X // N.Between x }

instance (X : GridIndex) : Category.{w} (N.Str X) where
  Hom x y := x.1 ⟶ y.1
  id x := 𝟙 x.1
  comp u v := u ≫ v

variable {N} in
/-- Isomorphic strings between points of the class are isomorphic in the subdiagram. -/
def isoMk {X : GridIndex} {x y : N.Str X} (e : x.1 ≅ y.1) : x ≅ y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

variable {N} in
/-- An isomorphism in the subdiagram is one of strings. -/
def ofIso {X : GridIndex} {x y : N.Str X} (e : x ≅ y) : x.1 ≅ y.1 where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The inclusion of the strings between the points of the class. -/
def incl (X : GridIndex) : N.Str X ⥤ G.obj X where
  obj x := x.1
  map u := u

/-- Restriction of the strings between the points of the class. -/
def restrict {X Y : GridIndex} (f : X ⟶ Y) : N.Str X ⥤ N.Str Y where
  obj x := ⟨(G.map f).toFunctor.obj x.1, x.2.map f⟩
  map u := (G.map f).toFunctor.map u
  map_id x := (G.map f).toFunctor.map_id x.1
  map_comp u v := (G.map f).toFunctor.map_comp u v

variable {N} in
/-- Functors to the strings between the points of the class are equal when they are so as functors
to all strings. -/
theorem functor_ext {A : Type w} [Category.{w} A] {X : GridIndex} {F H : A ⥤ N.Str X}
    (h : F ⋙ N.incl X = H ⋙ N.incl X) : F = H := by
  refine CategoryTheory.Functor.hext (fun x ↦ Subtype.ext (Functor.congr_obj h x)) fun x y u ↦ ?_
  exact congr_arg_heq (fun K : A ⥤ G.obj X ↦ K.map u) h

/-- The diagram of the strings between the points of a class. -/
def diagram : GridDiagram.{w} where
  obj X := Cat.of (N.Str X)
  map f := (N.restrict f).toCatHom
  map_id X := by
    refine Cat.Hom.ext (functor_ext ?_)
    have h := congrArg Cat.Hom.toFunctor (G.map_id X)
    exact congrArg (fun K : G.obj X ⥤ G.obj X ↦ N.incl X ⋙ K) h
  map_comp {X Y Z} f g := by
    refine Cat.Hom.ext (functor_ext ?_)
    have h := congrArg Cat.Hom.toFunctor (G.map_comp f g)
    exact congrArg (fun K : G.obj X ⥤ G.obj Z ↦ N.incl X ⋙ K) h

/-- Every string is isomorphic to one between points of the class. -/
def IsNormalForm : Prop :=
  ∀ {X} (x : G.obj X), ∃ y : G.obj X, N.Between y ∧ Nonempty (x ≅ y)

variable {N}

/-- An edge is invertible in the subdiagram exactly when it is so in the diagram. -/
theorem isInvertibleString_iff (hN : N.IsNormalForm) {γ : Canon.SegalGamma}
    {a q : SimplexCategoryᵒᵖ} (f : (N.diagram.column γ a q).obj (op ⦋1⦌)) :
    IsInvertibleString (N.diagram.column γ a q) f ↔
      IsInvertibleString (G.column γ a q) (Subtype.val (p := N.Between) f) := by
  constructor
  · rintro ⟨⟨s, z, ⟨e₁⟩, ⟨e₂⟩⟩, t, z', ⟨e₃⟩, ⟨e₄⟩⟩
    exact ⟨⟨s.1, z.1, ⟨ofIso e₁⟩, ⟨ofIso e₂⟩⟩, t.1, z'.1, ⟨ofIso e₃⟩, ⟨ofIso e₄⟩⟩
  · rintro ⟨⟨s, z, ⟨e₁⟩, ⟨e₂⟩⟩, t, z', ⟨e₃⟩, ⟨e₄⟩⟩
    obtain ⟨s', hs, ⟨u⟩⟩ := hN s
    obtain ⟨y, hy, ⟨v⟩⟩ := hN z
    obtain ⟨t', ht, ⟨u'⟩⟩ := hN t
    obtain ⟨y', hy', ⟨v'⟩⟩ := hN z'
    exact ⟨⟨⟨s', hs⟩, ⟨y, hy⟩, ⟨isoMk ((restrictFunctor (G.column γ a q) _).mapIso u.symm ≪≫ e₁)⟩,
        ⟨isoMk ((restrictFunctor (G.column γ a q) _).mapIso u.symm ≪≫ e₂ ≪≫
          (restrictFunctor (G.column γ a q) _).mapIso v)⟩⟩,
      ⟨t', ht⟩, ⟨y', hy'⟩, ⟨isoMk ((restrictFunctor (G.column γ a q) _).mapIso u'.symm ≪≫ e₃)⟩,
      ⟨isoMk ((restrictFunctor (G.column γ a q) _).mapIso u'.symm ≪≫ e₄ ≪≫
        (restrictFunctor (G.column γ a q) _).mapIso v')⟩⟩

end GridPointClass

end BraidedDualizability.BrTensModel

end
