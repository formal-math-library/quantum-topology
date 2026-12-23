import Canon.Lemmas.InfinityCat.SpacesComponents
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The values of a diagram of Kan complexes over a shape

Let `G` be a diagram of Kan complexes on a category `A`. A shape over `A` is a simplicial set whose
simplices have chains of `A`. The pairs of a simplex of the shape and a simplex of the value of `G`
at the first object of its chain, of the same dimension, form a simplicial set, as in the formula
of Bousfield and Kan for homotopy colimits.

## Main definitions

* `SatakeTheory.AnimatedEquivalence.shapeValues G X`: the pairs, with
  `SatakeTheory.AnimatedEquivalence.shapeValuesFunctor G`.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace SatakeTheory.AnimatedEquivalence

variable {A : Type} [Category.{u} A] (G : A ⥤ Kan.{u})

theorem map_map_app {a b c : A} (f : a ⟶ b) (g : b ⟶ c) {d : SimplexCategoryᵒᵖ}
    (x : (G.obj a).obj.obj d) :
    (G.map g).hom.app d ((G.map f).hom.app d x) = (G.map (f ≫ g)).hom.app d x := by
  rw [G.map_comp]
  rfl

/-- Chains of `A` with a simplex of the value at their first object. -/
def chainValues : SSet.{u} where
  obj d := Σ s : ComposableArrows A d.unop.len, (G.obj (s.obj 0)).obj.obj d
  map {d d'} θ := ↾fun z => ⟨θ.unop.toOrderHom.monotone.functor ⋙ z.1,
    (G.map (z.1.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).hom.app d'
      ((G.obj (z.1.obj 0)).obj.map θ z.2)⟩
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun z => congrArg (Sigma.mk z.1) ?_
    change (G.map (z.1.map (𝟙 _))).hom.app d ((G.obj (z.1.obj 0)).obj.map (𝟙 d) z.2) = z.2
    rw [z.1.map_id, G.map_id, Functor.map_id_apply]
    rfl
  map_comp {d d' d''} θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun z => congrArg (Sigma.mk _) ?_
    change (G.map (z.1.map _)).hom.app d'' ((G.obj (z.1.obj 0)).obj.map (θ ≫ θ') z.2) =
      (G.map (z.1.map _)).hom.app d'' ((G.obj _).obj.map θ' ((G.map (z.1.map _)).hom.app d' _))
    rw [Functor.map_comp_apply, ← NatTrans.naturality_apply, map_map_app]
    exact congrArg (fun f => (G.map f).hom.app d'' _) (z.1.map_comp _ _)

/-- The simplices of a shape over `A` with a simplex of the value at their first object. -/
def shapeValues (X : Over (nerve A)) : SSet.{u} where
  obj d := {z : X.left.obj d × (chainValues G).obj d // z.2.1 = X.hom.app d z.1}
  map θ := ↾fun z => ⟨(X.left.map θ z.1.1, (chainValues G).map θ z.1.2),
    (congrArg ((nerve A).map θ) z.2).trans (NatTrans.naturality_apply X.hom θ z.1.1).symm⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (Prod.ext (Functor.map_id_apply _ _ _) (Functor.map_id_apply _ _ _))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext
    (Prod.ext (Functor.map_comp_apply _ _ _ _) (Functor.map_comp_apply _ _ _ _))

/-- The values over the shapes, as a functor of the shapes. -/
def shapeValuesFunctor : Over (nerve A) ⥤ SSet.{u} where
  obj X := shapeValues G X
  map f :=
    { app := fun d => ↾fun z => ⟨(f.left.app d z.1.1, z.1.2),
        z.2.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f).symm d) z.1.1)⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun z => ?_
        refine Subtype.ext ?_
        exact congrArg (·, (chainValues G).map θ z.1.2) (NatTrans.naturality_apply f.left θ z.1.1) }
  map_id X := rfl
  map_comp f g := rfl

variable {G}

/-- The element of a shape at a face of a simplex that a simplex of the value at its first object
gives. -/
def valueAt (X : Over (nerve A)) {d e : SimplexCategoryᵒᵖ} (x : X.left.obj d) (φ : d ⟶ e)
    (g : (G.obj ((X.hom.app d x : ComposableArrows A _).obj 0)).obj.obj e) :
    (shapeValues G X).obj e :=
  ⟨(X.left.map φ x, ⟨φ.unop.toOrderHom.monotone.functor ⋙ X.hom.app d x,
      (G.map ((X.hom.app d x : ComposableArrows A _).map
        (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))))).hom.app e g⟩),
    (NatTrans.naturality_apply X.hom φ x).symm⟩

theorem shapeValues_ext {X : Over (nerve A)} {d : SimplexCategoryᵒᵖ}
    {z z' : (shapeValues G X).obj d} (h₁ : z.1.1 = z'.1.1) (h₂ : z.1.2 = z'.1.2) : z = z' :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem map_valueAt (X : Over (nerve A)) {d e e' : SimplexCategoryᵒᵖ} (x : X.left.obj d)
    (φ : d ⟶ e) (ψ : e ⟶ e')
    (g : (G.obj ((X.hom.app d x : ComposableArrows A _).obj 0)).obj.obj e) :
    (shapeValues G X).map ψ (valueAt X x φ g) = valueAt X x (φ ≫ ψ) ((G.obj _).obj.map ψ g) := by
  refine shapeValues_ext ?_ (congrArg (Sigma.mk _) ?_)
  · exact (Functor.map_comp_apply X.left φ ψ x).symm
  let s : ComposableArrows A d.unop.len := X.hom.app d x
  change (G.map (s.map _)).hom.app e' ((G.obj _).obj.map ψ ((G.map (s.map _)).hom.app e g)) =
    (G.map (s.map _)).hom.app e' ((G.obj _).obj.map ψ g)
  rw [← NatTrans.naturality_apply, map_map_app]
  exact congrArg (fun f => (G.map f).hom.app e' _) (s.map_comp _ _).symm

theorem valueAt_map (X : Over (nerve A)) {d d' e : SimplexCategoryᵒᵖ} (x : X.left.obj d)
    (θ : d ⟶ d') (φ : d' ⟶ e)
    (h : (X.hom.app d x : ComposableArrows A _).obj (θ.unop.toOrderHom 0) =
      (X.hom.app d' (X.left.map θ x) : ComposableArrows A _).obj 0)
    (g : (G.obj ((X.hom.app d x : ComposableArrows A _).obj 0)).obj.obj e) :
    valueAt X (X.left.map θ x) φ ((G.map ((X.hom.app d x : ComposableArrows A _).map
      (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫ eqToHom h)).hom.app e g) =
        valueAt X x (θ ≫ φ) g := by
  refine shapeValues_ext ?_ ?_
  · exact (Functor.map_comp_apply X.left θ φ x).symm
  let s : ComposableArrows A d.unop.len := X.hom.app d x
  have key : ∀ (t : ComposableArrows A d'.unop.len)
      (_ : t = θ.unop.toOrderHom.monotone.functor ⋙ s)
      (h : s.obj (θ.unop.toOrderHom 0) = t.obj 0),
      (⟨φ.unop.toOrderHom.monotone.functor ⋙ t,
        (G.map (t.map (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0))))).hom.app e
          ((G.map (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫ eqToHom h)).hom.app e g)⟩ :
        (Σ s : ComposableArrows A e.unop.len, (G.obj (s.obj 0)).obj.obj e)) =
      ⟨(θ ≫ φ).unop.toOrderHom.monotone.functor ⋙ s,
        (G.map (s.map (homOfLE (Fin.zero_le ((θ ≫ φ).unop.toOrderHom 0))))).hom.app e g⟩ := by
    rintro _ rfl h
    refine congrArg (Sigma.mk _) ?_
    rw [map_map_app]
    exact congrArg (fun f => (G.map f).hom.app e g)
      ((congrArg (· ≫ _) (Category.comp_id _)).trans (s.map_comp _ _).symm)
  exact key _ (NatTrans.naturality_apply X.hom θ x) h

/-- The element of a shape that a simplex of the value at its first object gives. -/
abbrev valueOver (X : Over (nerve A)) {d : SimplexCategoryᵒᵖ} (x : X.left.obj d)
    (g : (G.obj ((X.hom.app d x : ComposableArrows A _).obj 0)).obj.obj d) :
    (shapeValues G X).obj d :=
  ⟨(x, ⟨X.hom.app d x, g⟩), rfl⟩

theorem exists_eq_valueOver {X : Over (nerve A)} {d : SimplexCategoryᵒᵖ}
    (z : (shapeValues G X).obj d) : ∃ x g, z = valueOver X x g := by
  obtain ⟨⟨x, t, g⟩, h⟩ := z
  change t = X.hom.app d x at h
  subst h
  exact ⟨x, g, rfl⟩

theorem map_app_map {X Y : Over (nerve A)} (f : X ⟶ Y) {e e' : SimplexCategoryᵒᵖ} (ψ : e ⟶ e')
    (z : (shapeValues G X).obj e) :
    ((shapeValuesFunctor G).map f).app e' ((shapeValues G X).map ψ z) =
      (shapeValues G Y).map ψ (((shapeValuesFunctor G).map f).app e z) :=
  NatTrans.naturality_apply ((shapeValuesFunctor G).map f) ψ z

instance mono_shapeValuesFunctor_map {X Y : Over (nerve A)} (f : X ⟶ Y) [Mono f.left] :
    Mono ((shapeValuesFunctor G).map f) := by
  have : ∀ d, Mono (((shapeValuesFunctor G).map f).app d) := fun d =>
    (mono_iff_injective _).2 fun z z' h => shapeValues_ext
      ((mono_iff_injective (f.left.app d)).1 inferInstance
        (congrArg (fun w : (shapeValues G Y).obj d => w.1.1) h))
      (congrArg (fun w : (shapeValues G Y).obj d => w.1.2) h)
  exact NatTrans.mono_of_mono_app _

/-- The transport of a simplex of a value along an equality of objects. -/
abbrev castValue {a b : A} (h : a = b) {d : SimplexCategoryᵒᵖ} (g : (G.obj a).obj.obj d) :
    (G.obj b).obj.obj d :=
  Eq.rec (motive := fun b _ => (G.obj b).obj.obj d) g h

theorem castValue_map {a b c : A} (f : a ⟶ b) (h : b = c) {d : SimplexCategoryᵒᵖ}
    (g : (G.obj a).obj.obj d) : castValue h ((G.map f).hom.app d g) =
      (G.map (f ≫ eqToHom h)).hom.app d g := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

theorem map_valueOver (X : Over (nerve A)) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (x : X.left.obj d)
    (g : (G.obj ((X.hom.app d x : ComposableArrows A _).obj 0)).obj.obj d)
    (h : (X.hom.app d x : ComposableArrows A _).obj (θ.unop.toOrderHom 0) =
      (X.hom.app d' (X.left.map θ x) : ComposableArrows A _).obj 0) :
    (shapeValues G X).map θ (valueOver X x g) = valueOver X (X.left.map θ x)
      ((G.map ((X.hom.app d x : ComposableArrows A _).map
        (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫ eqToHom h)).hom.app d'
          ((G.obj _).obj.map θ g)) := by
  refine shapeValues_ext rfl ?_
  let s : ComposableArrows A d.unop.len := X.hom.app d x
  have key : ∀ (t : ComposableArrows A d'.unop.len)
      (_ : t = θ.unop.toOrderHom.monotone.functor ⋙ s)
      (h : s.obj (θ.unop.toOrderHom 0) = t.obj 0),
      (⟨θ.unop.toOrderHom.monotone.functor ⋙ s,
        (G.map (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).hom.app d'
          ((G.obj _).obj.map θ g)⟩ :
        (Σ s : ComposableArrows A d'.unop.len, (G.obj (s.obj 0)).obj.obj d')) =
      ⟨t, (G.map (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫ eqToHom h)).hom.app d'
        ((G.obj _).obj.map θ g)⟩ := by
    rintro _ rfl h
    refine congrArg (Sigma.mk _) ?_
    exact congrArg (fun f => (G.map f).hom.app d' _) (Category.comp_id _).symm
  exact key _ (NatTrans.naturality_apply X.hom θ x) h

end SatakeTheory.AnimatedEquivalence

end
